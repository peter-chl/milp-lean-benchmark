"""Run identical FR/BV examples through the Python and Lean MPS readers."""
import json
from pathlib import Path
import shutil
import subprocess
import unittest

from read_mps import parse


ROOT = Path(__file__).resolve().parent
HEAD = "NAME t\nROWS\n N obj\nCOLUMNS\n x obj 1\n y obj 2\nBOUNDS\n"
VALID = [
    " FR b x\n BV b y",
    " FR x\n BV y",
    " FR b x .000000\n BV b y 1.000000",
    " FR b x -0.0D+1\n BV b y 10e-1",
    " FR b x +0\n BV b y",
    " FR b x\n BV b y +1",
]
INVALID = [
    " FR b x 1", " BV b y 0",
    " FR b x -1e-80", " BV b y 1.00000000000000000001",
    " FR b x wrong", " BV b y 1/1", " FR b x 0 0", " BV b y 1 1",
    " MI b x 0", " PL b y 1", " FX b x",
    " FR b x 0\n UP b x 2", " BV b y 1\n BV b y",
    " FR b x 0\n BV other y 1",
]


def deck(cards):
    return HEAD + cards + "\nENDATA\n"


class BoundFields(unittest.TestCase):
    def test_free(self):
        expected = parse(deck(VALID[0]))
        self.assertEqual(expected["variables"], {
            "x": {"type": "continuous", "lower": None, "upper": None},
            "y": {"type": "integer", "lower": "0", "upper": "1"},
        })
        for cards in VALID:
            with self.subTest(cards=cards):
                self.assertEqual(parse(deck(cards)), expected)
        for cards in INVALID:
            with self.subTest(cards=cards), self.assertRaises(ValueError):
                parse(deck(cards))

    def test_fixed(self):
        head = ("NAME t\nROWS\n N  obj\nCOLUMNS\n"
                "    x         obj       1\n    y         obj       2\nBOUNDS\n")
        for label in ("b", ""):
            def fixed(fr, bv):
                return (head + f" FR {label:<8}  x         {fr}\n"
                        f" BV {label:<8}  y         {bv}\nENDATA\n")
            with self.subTest(label=label):
                self.assertEqual(parse(fixed(".000000", "1.000000"), "fixed"),
                                 parse(deck(VALID[0])))
                with self.assertRaises(ValueError):
                    parse(fixed("1", "1"), "fixed")
                with self.assertRaises(ValueError):
                    parse(fixed("0", ".9999999"), "fixed")

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4.19.0")
    def test_lean(self):
        # Check exact column records, including both missing endpoints of x.
        source = (ROOT/"templates"/"Reader.lean").read_text(encoding="utf8")
        checks = [source, 'open Source', '''
def expectedColumns : List Column :=
  [⟨"x", false, none, none⟩, ⟨"y", true, some zero, some one⟩]
''']
        for cards in VALID + INVALID:
            expected = "some expectedColumns" if cards in VALID else "none"
            checks.append(f"example : (Source.parse {json.dumps(deck(cards))} true).map "
                          f"Deck.columns = {expected} := by native_decide")
        run = subprocess.run(["lean", "-s", "65536", "--stdin"], input="\n".join(checks),
                             text=True, capture_output=True, cwd=ROOT, timeout=180)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
