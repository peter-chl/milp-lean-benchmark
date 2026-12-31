"""V4 CLI and exact feasibility tests including boundary and negative controls."""
import json
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from feasibility import diagnose,rows,tolerance
from read_mps import parse

HERE=Path(__file__).resolve().parent
EX=HERE/"examples/rounded"


class V4(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base=Path(tmp.name)
        self.work=self.base/"work"
        self.mps=EX/"rounded.mps"
        self.sol=EX/"candidate.sol"

    def call(self,*opts,ok=True,action="prepare"):
        cmd=[sys.executable,"-B",HERE/"milp.py",action,self.mps,"-s",self.sol,"-o",self.work,*opts]
        r=subprocess.run(cmd,capture_output=True,text=True)
        self.assertEqual(r.returncode,0 if ok else 2,r.stderr+r.stdout)
        return json.loads((self.work/"diagnostics.json").read_text())

    def test_default_boundary_unmodified(self):
        d=self.call()
        self.assertEqual(d["tolerance"],"1/1000000")
        self.assertEqual(d["status"],"tolerance_only")
        self.assertEqual(d["omitted_zero"],["x"])
        self.assertEqual(d["original"]["max_violation"],d["tolerance"])
        self.assertEqual(d["candidate_source"],"supplied")
        self.assertFalse(d["original"]["exact"])
        self.assertEqual((self.work/"data/candidate.sol").read_bytes(),self.sol.read_bytes())
        self.assertEqual(list((self.work/"data").glob("*.sol")),[self.work/"data/candidate.sol"])
        self.call("--feas-tol","0.000001",action="check")
        self.call("--feas-tol","2e-6",action="check",ok=False)
        (self.work/"data/candidate.sol").write_text("y 0")
        self.call(action="check",ok=False)

    def test_strict(self):
        d=self.call("--feasibility-tolerance","0",ok=False)
        self.assertEqual(d["original"]["outside_tolerance"],1)
        self.assertFalse((self.work/"Statement.lean").exists())

    def test_dense(self):
        d=self.call("--dense",ok=False)
        self.assertEqual(d["omitted_count"],1)

    def test_no_repair(self):
        d=self.call("--gap-percent","0.01")
        self.assertEqual(d["status"],"tolerance_only")
        t=(self.work/"Statement.lean").read_text()
        self.assertIn("¬ Within originalQ 0",t)
        self.assertNotIn("Feasible solution",t)
        self.assertIn("∀ x : Val, Feasible x →",t)
        self.assertNotIn("SCIP gap at most",t)
        self.assertFalse((self.work/"data/reconstructed.sol").exists())

    def test_full_diagnostic_and_integrality(self):
        self.sol=self.base/"other.sol"
        self.sol.write_text("x 1.00000001\ny 2\n")
        d=self.call(action="diagnose",ok=False)
        self.assertEqual(d["original"]["counts"],{"integrality":1,"bound":2,"row":1})
        self.assertEqual(d["original"]["outside_tolerance"],2)
        self.assertEqual(d["status"],"rejected")

    def test_integrality_threshold_and_original_cost(self):
        self.sol=self.base/"partial.sol"
        self.sol.write_text("x 0.999999\ny 0.333333\n")
        d=self.call()
        self.assertEqual(d["status"],"tolerance_only")
        self.assertEqual(d["original"]["objective"],"999999/1000000")
        self.assertEqual(d["original"]["counts"],{"integrality":1,"row":1})
        self.work=self.base/"outside"
        self.sol.write_text("x 0.999998999\ny 0.333333\n")
        self.assertEqual(self.call(ok=False)["original"]["outside_tolerance"],1)

    def test_header_is_diagnostic(self):
        self.sol=self.base/"with-header.sol"
        self.sol.write_text("=obj= 5\nx 1\ny 1/3\n")
        d=self.call()
        self.assertEqual(d["status"],"original_exact")
        self.assertFalse(d["original"]["header_matches"])
        self.assertEqual(d["original"]["objective"],"1")

    def test_outside_boundary(self):
        self.sol=self.base/"outside.sol"
        self.sol.write_text("y 0.333332999999999999\n")
        d=self.call(ok=False)
        self.assertEqual(d["status"],"rejected")

    def test_variable_bound_preserves_decimal(self):
        self.mps=self.base/"bound.mps"
        self.mps.write_text("NAME m\nROWS\n N z\nCOLUMNS\n y z -2\nBOUNDS\n UP b y 1\nENDATA\n")
        self.sol=self.base/"bound.sol"
        self.sol.write_text("y 1.0000001\n")
        d=self.call()
        self.assertEqual(d["original"]["objective"],"-10000001/5000000")
        self.assertEqual(d["status"],"tolerance_only")
        self.assertEqual((self.work/"data/candidate.sol").read_bytes(),self.sol.read_bytes())

    def test_signed_range_and_inequalities(self):
        m=parse("NAME m\nROWS\n N z\n E c\n L l\n G g\nCOLUMNS\n y c 1 l 1\n y g 1\nRHS\n r c 2 l 1\n r g 0\nRANGES\n u c -2\nENDATA\n")
        for y,count in [("-0.000001",2),("1.000001",1)]:
            d=diagnose(m,rows(m),{"y":Q(y)},Q("1e-6"))
            self.assertEqual(d["counts"]["row"],count)
            self.assertTrue(d["within_tolerance"])
            self.assertFalse(d["exact"])

    def test_nat_sparse_auto(self):
        self.mps=HERE/"examples/gap/gap.mps"
        self.sol=self.base/"short.sol"
        self.sol.write_text("x 10001\n")
        self.assertEqual(self.call()["status"],"original_exact")

    def test_invalid_tolerances(self):
        for v in ("-1e-9","NaN","inf","1/0","0.01%"):
            with self.assertRaises(ValueError):
                tolerance(v)

if __name__=="__main__":
    unittest.main()
