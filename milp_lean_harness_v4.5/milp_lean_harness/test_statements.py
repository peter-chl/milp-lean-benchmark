"""Run with python3 -B test_statements.py alongside test_audit.py."""
import gzip
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from generate_statement import generate, parse_percent, percent_label, threshold

HERE = Path(__file__).resolve().parent
MIXED = HERE/"examples"/"mixed"
EMPTY = HERE/"examples"/"infeasible"


class Statements(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.model = self.root/"Model.lean"
        self.sol = self.root/"candidate.sol"
        core = (HERE/"templates"/"named_core.txt").read_text(encoding="utf8")
        self.model.write_text(core + '''
def Obj : Form := [("x", 1)]
def c1 : MatrixRow := ⟨"c1", .le, [("x", 1)], [], 500⟩
def rows : List MatrixRow := [c1]
def bounds : List Limit := limits "
UP x 500
UP z 2
"
def model : Matrix := ⟨true, "Obj", Obj, rows, bounds⟩
abbrev Feasible := model.ok
end Cert
''', encoding="utf8")
        self.sol.write_text("=obj= 302\nx 302\nz 0\n", encoding="utf8")

    def make(self, gap=None, sparse=False):
        return generate(self.model, self.sol, gap, sparse, "Statement")[0]

    def test_optimal_and_zero_gap(self):
        target = self.make()
        self.assertEqual(target, self.make("0.00%"))
        self.assertIn("Feasible solution",target)
        self.assertIn("objective solution = 302",target)
        self.assertIn("objective solution ≤ objective x",target)
        self.assertNotIn("sorry",target)

    def test_named_gap(self):
        self.assertEqual(parse_percent("0.01%"), Fraction(1,10000))
        self.assertEqual(percent_label(Fraction(1,10000)), "0.01%")
        out = self.make("0.01")
        self.assertIn("3020000 ≤ 10001 * objective x", out)
        self.assertIn("10000 * (max a b - min a b) ≤ 1 * min a b", out)
        self.assertEqual(out,self.make("1e-2%"))

    def test_boundary(self):
        folder = HERE/"examples"/"gap"
        out,_ = generate(folder/"Model.lean",folder/"candidate.sol","0.01%",False,"Gap")
        self.assertEqual(out,(folder/"Gap.lean").read_text(encoding="utf8"))
        self.assertIn("objective solution = 10001",out)
        self.assertIn("10000 ≤ 1 * objective x",out)
        self.assertIn("1 * (max a b - min a b) = 1 * 1",out)
        self.assertIn("10000 * (max a b - min a b) = 1 * min a b",out)

    def test_signed_thresholds(self):
        gap = Fraction(1,10000)
        for sense in ("min", "max"):
            for p in [Fraction(0), Fraction(302), Fraction(-302), Fraction(4,7), Fraction(-9,8)]:
                d = threshold(p,sense,gap)
                self.assertTrue(d <= p if sense == "min" else d >= p)
                if not p:
                    self.assertEqual(d, 0)
                else:
                    self.assertGreater(d*p,0)
                    self.assertEqual(abs(p-d)/min(abs(p),abs(d)),gap)
        self.assertEqual(threshold(Fraction(-1,2),"max",gap),Fraction(-5000,10001))

    def test_zero_primal(self):
        self.sol.write_text("x 0\nz 0\n")
        out = self.make("5")
        self.assertIn("0 ≤ 1 * objective x",out)
        self.assertIn("(a = 0 ∧ b = 0)",out)

    def test_infeasible(self):
        out,_ = generate(EMPTY/"Model.lean",None,None,False,"Infeasible")
        self.assertEqual(out,(EMPTY/"Infeasible.lean").read_text(encoding="utf8"))
        self.assertIn("¬ ∃ x : Val, Feasible x",out)
        for gap, sparse in [("0.01",False),(None,True)]:
            with self.assertRaises(ValueError):
                generate(self.model,None,gap,sparse,"Statement")

    def test_mixed_max(self):
        for label, gap in [("Optimal",None),("Gap","0.01%")]:
            out,_ = generate(MIXED/"Model.lean",MIXED/"candidate.sol",gap,False,label)
            self.assertEqual(out,(MIXED/(label+".lean")).read_text(encoding="utf8"))
            self.assertIn("objective solution = (21 / 4)",out)
            self.assertIn("objective x ≤",out)
            self.assertIn("String → ℝ",out)
        self.sol.write_text("units 1\nflow 0\nenable 1\n")
        negative,_ = generate(MIXED/"Model.lean",self.sol,"0.01",False,"Negative")
        self.assertIn("dual : ℝ := (-5000 / 10001)",negative)
        self.assertIn("0 < P * dual",negative)

    def test_reject_invalid_input(self):
        for bad in ("-0.01","NaN","1/0","9%%"):
            with self.assertRaises(ValueError):
                self.make(bad)
        for vector in ["x 1\n", "x 1\nx 2\nz 0", "x 1\nz 0\ny 3", "=obj= 4\nx 3\nz 0",
                       "x 0.4\nz 0", "x 501\nz 0", "", "x 0\nz -1"]:
            self.sol.write_text(vector)
            with self.subTest(vector=vector),self.assertRaises(ValueError):
                self.make()

    def test_compressed_sparse_scip(self):
        expected = self.make()
        self.sol.write_bytes(gzip.compress(b"objective value: 302\nx 3.02E2 (obj:1)\n"))
        self.assertEqual(self.make(sparse=True),expected)

    def test_check_mode(self):
        cmd = [sys.executable,"-B",str(HERE/"generate_statement.py"),str(self.model),"-s",str(self.sol)]
        def run(*args):
            return subprocess.run(cmd + list(args),capture_output=True).returncode
        self.assertEqual(run(),0)
        self.assertEqual(run("--check"),0)
        self.assertEqual(run("--check","--gap-percent","0.01"),2)
        self.assertEqual(run("--gap-percent","0.01"),2)
        self.assertEqual(run("--force","--gap-percent","0.01"),0)
        self.assertEqual(run("--check","--gap","0.01%"),0)
        (self.root/"Statement.lean").write_text("def Target : Prop := True")
        self.assertEqual(run("--check","--gap","0.01%"),2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
