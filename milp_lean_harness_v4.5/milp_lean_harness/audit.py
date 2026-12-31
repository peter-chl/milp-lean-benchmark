"""Run the two independent readers, then compare their serialized results."""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path
from model_io import main_guard, require, save
from read_mps import options

HERE = Path(__file__).resolve().parent


def run(script,*args):
    return subprocess.run([sys.executable, "-B", str(HERE/script), *map(str,args)]).returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mps",type=Path)
    parser.add_argument("lean",type=Path)
    parser.add_argument("--out",type=Path,help="retain both JSON models and report in a dedicated directory")
    parser.add_argument("--limit",type=int,default=25)
    options(parser)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="milp-audit-") as tmp:
        out = args.out or Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        a,b,report = [out/f for f in ("mps.json","lean.json","comparison.json")]
        for path in (a,b,report):
            require(path.resolve() not in (args.mps.resolve(), args.lean.resolve()),
                    "output paths must differ from input paths")
        save(report,{"status":"INCOMPLETE"})
        for label,script,src,target,extra in [
            ("MPS","read_mps.py",args.mps,a,["--format",args.format,"--marker-upper",args.marker_upper]),
            ("Lean","read_lean.py",args.lean,b,[])]:
            if run(script,src,"-o",target,*extra) != 0:
                save(report,{"status":"ERROR","stage":label})
                return 2
        code = run("compare_models.py",a,b,"--report",report,"--limit",args.limit)
        if code not in (0,1):
            save(report,{"status":"ERROR","stage":"compare"})
            return 2
        return code


if __name__ == "__main__":
    raise SystemExit(main_guard(main))
