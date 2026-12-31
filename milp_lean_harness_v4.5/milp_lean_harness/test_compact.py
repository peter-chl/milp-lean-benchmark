"""Regression checks for the opt-in compact Real model."""
import gzip
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

from compare_models import compare
from milp import check_generated, snapshot
from project import create
from read_lean import parse

EX = Path(__file__).resolve().parent / "examples"


class CompactModelTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.project = self.root / "compact"
        self.model = self.project / "Model.lean"
        self.data = self.project / "data/model.tsv"
        self.mps = EX / "mixed/mixed.mps"
        self.sol = EX / "mixed/candidate.sol"

    def make(self):
        return create(self.project, self.mps, self.sol, compact_real=True)

    def test_preserves_real_model_and_goals(self):
        # Mixed maximization, signed range, offset, exact fractions, free bounds.
        report = self.make()
        original = self.root / "literal"
        create(original, self.mps, self.sol)
        self.assertEqual(parse(self.project), parse(original))
        self.assertEqual(report["payload_sha256"], sha256(self.data.read_bytes()).hexdigest())
        for name in ["Reader.lean", "Inputs.lean", "Preflight.lean", "Certificate.lean",
                     "diagnostics.json", "data/model.mps", "data/candidate.sol"]:
            self.assertEqual((original/name).read_bytes(), (self.project/name).read_bytes())
        def statement(p):
            return [line for line in (p/"Statement.lean").read_text().splitlines()
                    if not line.startswith("-- Model.lean SHA-256 ")]
        self.assertEqual(statement(original), statement(self.project))

    def test_no_solution(self):
        report = create(self.project, EX/"real/real.mps", compact_real=True)
        self.assertEqual(report["goal"], "infeasibility")
        self.assertIn("¬ ∃ x", (self.project/"Statement.lean").read_text())

    def test_no_implicit_profile_change(self):
        with self.assertRaisesRegex(ValueError, "Real-profile"):
            create(self.project, EX/"gap/gap.mps", compact_real=True)

    def test_immutable_payload(self):
        self.make()
        expected = snapshot(self.project)
        self.data.write_bytes(self.data.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "model.tsv"):
            check_generated(self.project, expected)
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            parse(self.project)

    def change_data(self, before, after):
        old = self.data.read_bytes()
        self.assertEqual(old.count(before), 1)
        new = old.replace(before, after)
        self.data.write_bytes(new)
        # Refresh the hash comment so the independent semantic checks are tested.
        self.model.write_bytes(self.model.read_bytes().replace(
            sha256(old).hexdigest().encode(), sha256(new).hexdigest().encode()))

    def test_reject_duplicate_terms(self):
        self.make()
        self.change_data(b"units\t5/4", b"units\t5/4\tunits\t1")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            parse(self.project)

    def test_cli_gzip_and_encoding_flag(self):
        model = self.root / "instance with spaces.mps.gz"
        model.write_bytes(gzip.compress(self.mps.read_bytes()))
        cli = [sys.executable, "-B", str(EX.parent / "milp.py")]
        args = [str(model), "-s", str(self.sol), "-o", str(self.project)]

        def run(action, *flags, code=0):
            res = subprocess.run([*cli, action, *args, *flags], text=True, capture_output=True)
            self.assertEqual(res.returncode, code, res.stdout + res.stderr)

        run("prepare", "--compact-real")
        audit = json.loads((self.project / "audit.json").read_text())
        self.assertEqual(audit["model_encoding"], "compact-real-v1")
        run("check", "--compact-real")
        run("check", code=2)
        self.data.write_bytes(self.data.read_bytes() + b"\n")
        run("check", "--compact-real", code=2)

    def test_same_model_at_tolerance_boundary(self):
        path = EX / "rounded"
        report = create(self.project, path/"rounded.mps", path/"candidate.sol", compact_real=True)
        self.assertEqual(report["status_of_candidate"], "tolerance_only")
        self.assertEqual(report["omitted_count"], 1)
        self.assertEqual((self.project/"data/candidate.sol").read_bytes(),
                         (path/"candidate.sol").read_bytes())
        self.assertIn("¬ Within originalQ 0", (self.project/"Statement.lean").read_text())

    def test_wrapper_rejects_extra_code(self):
        self.make()
        self.model.write_bytes(self.model.read_bytes() + b"def extra := 1\n")
        with self.assertRaisesRegex(ValueError, "wrapper"):
            parse(self.project)

    def test_preserves_empty_terms_explicit_zero_and_missing_bounds(self):
        mps = self.root / "empty.mps"
        mps.write_text("NAME test\nROWS\n N cost\n E empty\n L check\nCOLUMNS\n"
                       " x check 0\nBOUNDS\n FR b x\nENDATA\n")
        create(self.project, mps, compact_real=True)
        m = parse(self.project)
        self.assertEqual(m["objective"]["coefficients"], {})
        self.assertEqual(m["rows"]["empty"]["coefficients"], {})
        self.assertEqual(m["rows"]["check"]["coefficients"], {"x": "0"})
        self.assertIsNone(m["variables"]["x"]["lower"])
        self.assertIsNone(m["variables"]["x"]["upper"])

    def test_invalid_compact_record(self):
        self.make()
        self.change_data(b"flow\t-3/10", b"flow")
        with self.assertRaisesRegex(ValueError, "odd coefficient"):
            parse(self.project)

    def lean(self, module, ok=True):
        res = subprocess.run(["lean", "-s", "65536", "-o", module+".olean", "./"+module+".lean"],
                             env={**os.environ, "LEAN_PATH": str(self.project)},
                             cwd=self.project, capture_output=True, text=True, timeout=120)
        msg = res.stdout + res.stderr
        self.assertEqual(res.returncode == 0, ok, msg)
        if not ok:
            print(f"Expected rejection in {module}.lean\n{msg}")
        return msg

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4.19.0")
    def test_valid_but_wrong_coefficient(self):
        self.make()
        original = parse(self.project)
        self.change_data(b"units\t2\tflow", b"units\t3\tflow")
        self.assertNotEqual(compare(original, parse(self.project))["status"], "MATCH")
        # Intentionally compile the altered fixture directly, in isolation.
        # It parses, but Lean must reject ModelMatch against the unchanged MPS.
        self.lean("Model")
        self.lean("Reader")
        msg = self.lean("Inputs", ok=False)
        self.assertIn("is false", msg)
        self.assertIn("parsed = some (readBack Portable.model)", msg)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4.19.0")
    def test_bad_denominator_cannot_supply_default_model(self):
        self.make()
        self.change_data(b"units\t5/4", b"units\t5/0")
        msg = self.lean("Model", ok=False)
        self.assertIn("is false", msg)
        self.assertIn("decoded.isSome = true", msg)


if __name__ == "__main__":
    unittest.main(verbosity=2)
