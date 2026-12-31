"""Exercise the raw-input CLI, immutable target checks and the final axiom check."""
import gzip
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from milp import VERSION, check_axioms

HERE=Path(__file__).resolve().parent
EX=HERE/"examples"


class ProjectTests(unittest.TestCase):
    def setUp(self):
        folder=tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root=Path(folder.name)
        self.work=self.root/"work"

    def call(self, action, *args, ok=True):
        p=subprocess.run([sys.executable,"-B",str(HERE/"milp.py"),action,*map(str,args),"-o",str(self.work)],
                         capture_output=True,text=True)
        self.assertEqual(p.returncode,0 if ok else 2,p.stdout+p.stderr)
        return p

    def test_release_version(self):
        banner = f"MILP Lean harness v{VERSION}"
        archive = f"milp_lean_harness_v{VERSION}.zip"
        cli = [sys.executable, "-B", str(HERE / "milp.py")]
        self.assertEqual(subprocess.check_output(cli + ["--version"], text=True).strip(), banner)
        self.assertIn(banner, subprocess.check_output(cli + ["--help"], text=True))
        for file in ("README.md", "VALIDATION.md", "SYSTEM_PROMPT.md"):
            with self.subTest(file=file):
                self.assertIn(banner, (HERE / file).read_text(encoding="utf8"))
        prompt = (HERE / "SYSTEM_PROMPT.md").read_text(encoding="utf8")
        self.assertIn(f"[{archive}](../../{archive})", prompt)
        self.assertIn(f"python3 -m zipfile -e {archive} tools", prompt.splitlines())
        self.assertIn('python3 -B "$H" --version', prompt.splitlines())

    def test_dense_roundtrip(self):
        m=EX/"gap/gap.mps"
        s=EX/"gap/candidate.sol"
        gz=self.root/"model.mps.gz"
        gz.write_bytes(gzip.compress(m.read_bytes()))
        args=[gz,"--solution",s,"--gap-percent","0.01"]
        self.call("prepare",*args)
        self.call("check",*args)
        self.assertIn("def DualBound",(self.work/"Statement.lean").read_text(encoding="utf8"))
        self.assertFalse((self.work/"Derivation.lean").exists())
        self.call("prepare",*args,ok=False)
        self.call("verify",*args,ok=False)
        self.call("check",gz,"-s",s,ok=False)
        for f in ["Model.lean","Inputs.lean","Statement.lean","Certificate.lean","data/candidate.sol"]:
            file=self.work/f
            data=file.read_bytes()
            file.write_bytes(data+b"\n")
            self.call("check",*args,ok=False)
            file.write_bytes(data)
        self.call("check",*args)

    def test_no_solution(self):
        m=EX/"infeasible/infeasible.mps"
        self.call("prepare",m,"--gap","0.01%",ok=False)
        self.call("prepare",m,"--solution",self.root/"missing",ok=False)
        self.call("prepare",m)
        self.assertIn("¬ ∃ x",(self.work/"Statement.lean").read_text(encoding="utf8"))

    def test_real(self):
        self.call("prepare",EX/"mixed/mixed.mps","-s",EX/"mixed/candidate.sol")
        self.assertEqual(json.loads((self.work/"audit.json").read_text())["profile"],"Real")
        stmt=(self.work/"Statement.lean").read_text(encoding="utf8")
        self.assertIn("scalar (Source.lookup v)",stmt)
        self.assertIn("objective x ≤ objective solution",stmt)

    def test_aliases_and_defaults(self):
        m=self.root/"test.mps"
        m.write_text("NAME test\nROWS\n N rows\n L cap-1\nCOLUMNS\n M 'MARKER' 'INTORG'\n x rows 1 cap-1 3\n M2 'MARKER' 'INTEND'\nENDATA\n")
        self.call("prepare",m,"--marker-upper","reject",ok=False)
        self.call("prepare",m,"--marker-upper","infinity")
        model=(self.work/"Model.lean").read_text(encoding="utf8")
        self.assertIn('⟨"cap-1", .le',model)
        self.assertIn('⟨true, "rows",',model)
        self.assertIn("LO x 0",model)

    def test_deps(self):
        start="'verified_milp' depends on axioms: "
        check_axioms(start+"[Lean.ofReduceBool, Quot.sound]")
        for text in ("",start+"[sorryAx]",start+"[myAxiom]",start+"[propext]\n"+start+"[propext]"):
            with self.assertRaises(ValueError):
                check_axioms(text)

if __name__=="__main__":
    unittest.main(verbosity=2)
