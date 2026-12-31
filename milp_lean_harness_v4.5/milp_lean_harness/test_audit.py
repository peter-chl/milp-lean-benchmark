"""Regression tests, runnable with python3 -B test_audit.py."""
import copy
import gzip
import tempfile
import unittest
from pathlib import Path

from compare_models import compare
from model_io import read_json, text_input, validate
from read_lean import parse as lean
from read_mps import parse as mps

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE/"examples"/"mixed"
MPS = (EXAMPLE/"mixed.mps").read_text(encoding="utf8")
LEAN = (EXAMPLE/"Model.lean").read_text(encoding="utf8")


def fixed_card(code="", first="", second="", x="", third="", y=""):
    return f" {code:<2} {first:<8}  {second:<8}  {x:<12}   {third:<8}  {y:<12}".rstrip()


class Audit(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.temp = Path(temp.name)

    def lean_text(self, text):
        p = self.temp/"Model.lean"
        p.write_text(text, encoding="utf8")
        return lean(p)

    def test_mixed_exact(self):
        a = validate(mps(MPS))
        b = self.lean_text(LEAN)
        self.assertEqual(compare(a,b)["status"], "MATCH")
        self.assertEqual(a["objective"]["coefficients"]["flow"], "-3/10")
        self.assertEqual(a["objective"]["offset"], "1/4")
        self.assertEqual(a["rows"]["balance"]["range"], "-3")
        self.assertEqual(a["variables"]["flow"], {"type":"continuous","lower":None,"upper":None})
        self.assertEqual(a["variables"]["enable"], {"type":"integer","lower":"0","upper":"1"})

    def test_gzip(self):
        file = self.temp/"example.mps.gz"
        file.write_bytes(gzip.compress(MPS.encode()))
        self.assertEqual(mps(text_input(file)), lean(EXAMPLE))

    def test_named_profile(self):
        src = (HERE/"templates"/"named_core.txt").read_text(encoding="utf8") + '''
def Obj : Form := [("a", 3)]
def test : MatrixRow := ⟨"test", .le, terms "
2 a
", [("b", 1)], 4⟩
def rows : List MatrixRow := [test]
def bounds : List Limit := limits "
UP a 5
FX b 0
"
def model : Matrix := ⟨true, "Obj", Obj, rows, bounds⟩
abbrev Feasible := model.ok
end Cert
'''
        a = self.lean_text(src)
        self.assertEqual(a["rows"]["test"]["coefficients"], {"a":"2","b":"-1"})
        self.assertEqual(a["variables"]["b"]["upper"], "0")
        with self.assertRaises(ValueError):
            self.lean_text(src.replace("String → Nat","String → Int"))
        with self.assertRaises(ValueError):
            self.lean_text(src.replace(":= [test]",":= []"))

    def test_fixed_continuation_and_blank_vectors(self):
        rows = ["NAME demo", "ROWS", fixed_card("N","C"),fixed_card("L","A B"),
                fixed_card("E","R"),"COLUMNS",fixed_card("","X","C","1","A B","2"),
                fixed_card("","","R","-1"),"RHS",fixed_card("","","A B","4"),
                "BOUNDS",fixed_card("UP","","X","5"),"ENDATA"]
        m = validate(mps("\n".join(rows),"fixed"))
        self.assertEqual(m["rows"]["A B"]["rhs"],"4")
        self.assertEqual(m["rows"]["R"]["coefficients"]["X"],"-1")
        self.assertEqual(m["rows"]["R"]["rhs"],"0")

    def test_implicit_bounds(self):
        text = MPS.replace(" UP bnd units 10\n","")
        self.assertEqual(mps(text)["variables"]["units"]["upper"],"1")
        self.assertIsNone(mps(text,marker_upper="infinity")["variables"]["units"]["upper"])
        with self.assertRaises(ValueError):
            mps(text,marker_upper="reject")
        for cards,lo,hi,kind in [("MI bnd flow\n UP bnd flow -2",None,"-2","continuous"),
                                 ("LI bnd flow -5\n UI bnd flow 7","-5","7","integer"),
                                 ("LO bnd flow -2\n PL bnd flow","-2",None,"continuous")]:
            m = mps(MPS.replace("FR bnd flow",cards))
            self.assertEqual(m["variables"]["flow"], {"type":kind,"lower":lo,"upper":hi})

    def test_unsupported_or_malformed_mps(self):
        for old,new in [("ENDATA","QUADOBJ\nENDATA"),("ENDATA",""),("INTEND","INTORG"),
                        ("BV bnd enable","SC bnd enable 3"),("rhs coverage","other coverage"),
                        ("units coverage 1","units budget 1"),("flow COST","flow NO_SUCH_ROW"),
                        ("N COST","N COST\n N extra"),("UP bnd units 10","UP bnd units 0.5x")]:
            with self.subTest(new=new), self.assertRaises(ValueError):
                mps(MPS.replace(old,new))

    def test_unsupported_lean_and_dropped_row(self):
        for old,new in [("budget, coverage, balance","budget, balance"),
                        ("(1,4)","(1,0)"),("end Portable","unsafe def oops := 1\nend Portable"),
                        ("(-2,1)","(1+1,1)"),("def coverage","def budget")]:
            with self.subTest(new=new),self.assertRaises(ValueError):
                self.lean_text(LEAN.replace(old,new))

    def test_diff_locations_and_precision(self):
        a = mps(MPS)
        for path,value in [(("variables","units","type"),"continuous"),
                           (("variables","flow","lower"),"0"),(("variables","units","upper"),"11"),
                           (("objective","offset"),"0"),(("objective","sense"),"min"),
                           (("objective","name"),"X"),(("objective","coefficients","units"),"1"),
                           (("rows","coverage","rhs"),"3"),(("rows","budget","sense"),"G"),
                           (("rows","balance","range"),"3"),
                           (("rows","budget","coefficients","units"),"20000000000000001/10000000000000000")]:
            b = copy.deepcopy(a)
            cur = b
            for key in path[:-1]:
                cur = cur[key]
            cur[path[-1]] = value
            report = compare(a,b)
            self.assertEqual(report["difference_count"],1)
            self.assertEqual(report["differences"][0]["path"],list(path))

    def test_added_removed_zero(self):
        a = mps(MPS)
        b = copy.deepcopy(a)
        del b["rows"]["coverage"]
        b["rows"]["budget"]["coefficients"]["enable"]="0"
        b["variables"]["extra"]={"type":"continuous","lower":"0","upper":None}
        diff = compare(a,b,1)
        self.assertEqual(diff["difference_count"],3)
        self.assertTrue(diff["truncated"])

    def test_duplicate_json_key(self):
        p = self.temp/"bad.json"
        p.write_text('{"row":1,"row":2}',encoding="utf8")
        with self.assertRaises(ValueError):
            read_json(p)


if __name__ == "__main__":
    unittest.main(verbosity=2)
