"""Read a single-objective linear MPS or MPS.gz into exact named-milp/v1 JSON."""
import argparse
import re
from fractions import Fraction
from pathlib import Path
from model_io import SCHEMA, emit, main_guard, require, text_input

ORDER = ["NAME", "OBJSENSE", "OBJNAME", "ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "ENDATA"]
VALUE_BOUNDS = {"LO", "UP", "FX", "LI", "UI"}
OTHER_BOUNDS = {"FR", "MI", "PL", "BV"}
OPTIONAL_BOUND_VALUES = {"FR": "0", "BV": "1"}


def numeric(s):
    require(re.fullmatch(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eEdD][+-]?\d+)?", s),
            f"invalid MPS number {s!r}")
    t = s.lower().replace("d", "e")
    if "e" in t:
        require(abs(int(t.split("e")[1])) <= 4000, f"exponent too large in {s!r}")
    return str(Fraction(t))


def fixed(line, section, previous):
    """Classic 1-based fields 2–3, 5–12, 15–22, 25–36, 40–47 and 50–61."""
    sections = [(1, 3), (4, 12), (14, 22), (24, 36), (39, 47), (49, 61)]
    code, first, second, x, third, y = [line[a:b].strip() for a, b in sections]
    for a,b in [(0,1),(3,4),(12,14),(22,24),(36,39),(47,49),(61,72)]:
        require(not line[a:b].strip(), "unexpected text outside fixed fields")
    require(not line[80:].strip(), "fixed card exceeds 80 columns")
    if section == "ROWS":
        require(code and first and not any([second,x,third,y]), "invalid fixed ROWS card")
        return [code,first]
    if section == "BOUNDS":
        require(code and second and not third and not y, "invalid fixed BOUNDS card")
        return [code, first, second] + ([x] if x else [])
    require(not code and second, "invalid fixed coefficient card")
    if section == "COLUMNS" and second == "'MARKER'":
        require(not x and not y and first and third, "malformed fixed marker")
        return [first,second,third]
    if section == "COLUMNS" and not first:
        require(previous is not None, "missing initial column")
        first = previous
    require(x and bool(third) == bool(y), "missing row or coefficient in fixed card")
    return [first, second, x] + ([third,y] if third else [])


def parse(text, fmt="free", marker_upper="one"):
    rows, columns, rhs, ranges, limits, vectors = {}, {}, {}, {}, {}, {}
    section = None
    seen = set()
    direction = objective = specified = last_column = None
    integral = False
    count = 0

    def vector(tag):
        require(vectors.setdefault(section, tag) == tag, f"multiple {section} vectors")

    def option(field):
        nonlocal direction, specified
        if section == "OBJSENSE":
            require(direction is None and field.upper() in ("MIN","MAX","MINIMIZE","MAXIMIZE"),
                    "invalid or duplicate objective sense")
            direction = field.lower()[:3]
        else:
            require(specified is None, "duplicate OBJNAME")
            specified = field

    for count, raw in enumerate(text.splitlines(), 1):
        if not raw.strip() or raw.lstrip().startswith("*"):
            continue
        line = re.sub(r"\s+\$.*$", "", raw).rstrip()
        if not line:
            continue
        words = line.split()
        tag = words[0]
        try:
            require(section != "ENDATA", "data after ENDATA")
            header = (tag in ORDER and
                      ((len(words) == 1 and (fmt == "free" or not line[0].isspace()))
                       or (tag in ("NAME","OBJNAME","OBJSENSE") and
                           (section in (None,"NAME","OBJNAME","OBJSENSE")))))
            if header:
                require(tag not in seen and (section is not None or tag == "NAME"),
                        f"unexpected section {tag}")
                if section and not {section, tag} <= {"OBJNAME","OBJSENSE"}:
                    require(ORDER.index(tag) > ORDER.index(section), f"out-of-order {tag}")
                require(not integral, "unclosed INTORG")
                seen.add(tag)
                section = tag
                if tag in ("OBJNAME","OBJSENSE") and len(words) > 1:
                    require(len(words) == 2, f"malformed {tag}")
                    option(words[1])
                elif tag == "NAME":
                    require(len(words) <= 2, "unsupported NAME extension")
                continue
            if section in ("OBJSENSE", "OBJNAME"):
                require(len(words) == 1, f"invalid {section}")
                option(words[0])
                continue
            require(section in ("ROWS","COLUMNS","RHS","RANGES","BOUNDS"),
                    f"unsupported section or record {tag!r}")
            if fmt == "fixed":
                words = fixed(line, section, last_column)
            if section == "ROWS":
                require(len(words) == 2 and words[0] in ("N","E","L","G"), "invalid row type or arity")
                k, r = words
                require(r not in rows, f"duplicate row {r}")
                if k == "N":
                    require(objective is None, "multiple free/objective rows")
                    objective = r
                rows[r] = {"sense": k, "coefficients": {}}
            elif section == "COLUMNS":
                if len(words) == 3 and words[1] == "'MARKER'":
                    require(words[2] == ("'INTEND'" if integral else "'INTORG'"), "bad marker nesting")
                    integral = not integral
                    last_column = None
                    continue
                require(len(words) in (3,5), "unsupported COLUMNS card or section")
                v = words[0]
                if v != last_column:
                    require(v not in columns, f"noncontiguous column {v}")
                    columns[v] = integral
                    last_column = v
                for r, n in zip(words[1::2], words[2::2]):
                    require(r in rows, f"unknown row {r}")
                    terms = rows[r]["coefficients"]
                    require(v not in terms, f"duplicate coefficient {r}/{v}")
                    terms[v] = numeric(n)
            elif section in ("RHS", "RANGES"):
                if len(words) in (2,4):
                    words.insert(0, "")
                require(len(words) in (3,5), f"invalid {section} card")
                vector(words[0])
                target = rhs if section == "RHS" else ranges
                for r, n in zip(words[1::2], words[2::2]):
                    require(r in rows and r not in target, f"unknown or repeated row {r}")
                    require(section != "RANGES" or r != objective, "range on objective")
                    target[r] = numeric(n)
            else:
                k = words[0]
                require(k in VALUE_BOUNDS | OTHER_BOUNDS, f"unsupported bound or section {k}")
                # Some writers fill the numeric field even for FR and BV.
                # Validate it exactly, then use the ordinary valueless bound.
                if len(words) == 4 and k in OPTIONAL_BOUND_VALUES:
                    expected = OPTIONAL_BOUND_VALUES[k]
                    require(numeric(words[3]) == expected,
                            f"optional {k} value must equal {expected}")
                    words = words[:3]
                length = 4 if k in VALUE_BOUNDS else 3
                if len(words) == length-1:
                    words.insert(1, "")
                require(len(words) == length, f"invalid {k} bound")
                vector(words[1])
                v = words[2]
                require(v in columns, f"unknown bound column {v}")
                d = limits.setdefault(v, {})
                sides = {"LO":["lo"],"LI":["lo"],"MI":["lo"],"UP":["up"],"UI":["up"],
                         "PL":["up"]}.get(k, ["lo","up"])
                for side in sides:
                    require(side not in d, f"duplicate or conflicting {side} bound on {v}")
                    d[side] = (k, numeric(words[3]) if k in VALUE_BOUNDS else None)
        except ValueError as exc:
            raise ValueError(f"line {count} [{section}]: {exc}") from exc
    require({"NAME","ROWS","COLUMNS","ENDATA"} <= seen and objective is not None, "incomplete MPS")
    require("OBJSENSE" not in seen or direction is not None, "empty OBJSENSE")
    require("OBJNAME" not in seen or specified == objective, "OBJNAME does not select the sole N row")
    obj = rows.pop(objective)
    obj.update(name=objective, sense=direction or "min", offset=str(-Fraction(rhs.get(objective, "0"))))
    for r, row in rows.items():
        row.update(rhs=rhs.get(r,"0"), range=ranges.get(r))
    variables = {}
    for v, marked in columns.items():
        d = limits.get(v,{})
        lo, lower = d.get("lo", ("", "0"))
        hi, upper = d.get("up", ("", None))
        integer = marked or lo in ("LI","BV") or hi == "UI"
        if lo == "BV":
            lower, upper = "0", "1"
        if not hi and marked:
            if marker_upper == "reject":
                raise ValueError(f"{v}: implicit integer marker upper bound")
            upper = "1" if marker_upper == "one" else None
        if not lo and hi in ("UP","UI") and Fraction(upper) < 0:
            raise ValueError(f"{v}: negative upper bound requires explicit lower bound or MI")
        variables[v] = {"type": "integer" if integer else "continuous", "lower":lower, "upper":upper}
    return {"schema":SCHEMA,"variables":variables,"objective":obj,"rows":rows}


def options(parser):
    parser.add_argument("--format", choices=("free","fixed"), default="free")
    parser.add_argument("--marker-upper", choices=("one","infinity","reject"), default="one",
                        help="for integer-marker columns with no upper bound card")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("-o", "--output", required=True, type=Path)
    options(parser)
    args = parser.parse_args()
    require(args.source.resolve() != args.output.resolve(), "output would overwrite the source")
    emit(parse(text_input(args.source), args.format, args.marker_upper), args.output)


if __name__ == "__main__":
    raise SystemExit(main_guard(main))
