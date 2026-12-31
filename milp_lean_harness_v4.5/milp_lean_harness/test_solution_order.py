"""Check agreement with Source.parseSolution on unordered named assignments."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from project import create


class SolutionOrderTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def fixture(self, profile, mode, entries):
        # The MPS order z, a, m differs from both alphabetical and solution order.
        nat = profile == "Nat"
        case = self.root / profile / mode
        case.mkdir(parents=True)
        mps, sol = case / "test.mps", case / "test.sol"
        first = " M1 'MARKER' 'INTORG'\n" if nat else ""
        last = " M2 'MARKER' 'INTEND'\n" if nat else ""
        rhs, cost = ("5", "3") if nat else ("3.5", "3/2")
        mps.write_text(
            "NAME order\nROWS\n N cost\n E total\nCOLUMNS\n" + first +
            " z cost 1 total 1\n a total 2\n m total 3\n" + last +
            f"RHS\n rhs total {rhs}\nBOUNDS\n UP b z 3\n UP b a 1\n UP b m 1\nENDATA\n",
            encoding="utf8")
        sol.write_text(f"=obj= {cost}\n" + entries.format(cost=cost), encoding="utf8")
        dest = case / "work"
        report = create(dest, mps, sol, sparse=mode, compact_real=(profile == "compact"))
        self.assertEqual(report["profile"], "Nat" if nat else "Real")
        self.assertEqual(report["status_of_candidate"], "original_exact")
        self.assertEqual((dest / "data/candidate.sol").read_bytes(), sol.read_bytes())
        return dest

    def test_nonzero_follows_columns(self):
        for profile in ("Nat", "Real", "compact"):
            for mode, entries in (("auto", "a 1\nz {cost}\n"),
                                  ("sparse", "a 1\nz {cost}\n"),
                                  ("dense", "m 0\na 1\nz {cost}\n")):
                with self.subTest(profile=profile, mode=mode):
                    work = self.fixture(profile, mode, entries)
                    literal = '(3,1)' if profile == "Nat" else '(3,2)'
                    expected = f'def nonzero : Terms := ([[("z",{literal}), ("a",(1,1))]] : List Terms).flatten'
                    self.assertIn(expected, (work / "Inputs.lean").read_text(encoding="utf8"))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4.19.0")
    def test_lean_accepts_unordered_entries(self):
        for profile in ("Nat", "Real", "compact"):
            with self.subTest(profile=profile):
                work = self.fixture(profile, "auto", "a 1\nz {cost}\n")
                for module in ("Model", "Reader", "Inputs"):
                    run = subprocess.run(
                        ["lean", "-s", "65536", "-o", module + ".olean", "./" + module + ".lean"],
                        cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                        capture_output=True, text=True, timeout=120)
                    self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
