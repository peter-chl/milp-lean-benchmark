"""Shared exact interchange format. No MPS or Lean parsing occurs here."""
import gzip
import hashlib
import json
import os
import re
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

SCHEMA = "named-milp/v1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text_input(path):
    path = Path(path)
    with path.open("rb") as f:
        compressed = f.read(2) == b"\x1f\x8b"
    opener = gzip.open if compressed else open
    with opener(path, "rt", encoding="utf-8-sig") as f:
        return f.read()


def unique_dict(pairs):
    d = {}
    for key, value in pairs:
        require(key not in d, f"duplicate JSON key {key!r}")
        d[key] = value
    return d


def read_json(path):
    return json.loads(text_input(path), object_pairs_hook=unique_dict)


def save(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(tmp, "wt", encoding="utf-8", newline="\n") as f:
            json.dump(data, f, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False)
            f.write("\n")
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def number(s, where):
    require(isinstance(s, str) and re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", s),
            f"{where}: expected a rational string, got {s!r}")
    require(str(Fraction(s)) == s, f"{where}: noncanonical rational {s!r}")


def name(s):
    require(isinstance(s, str) and s and not any(ord(c) < 32 for c in s),
            f"invalid name {s!r}")


def fields(d, keys, where):
    require(isinstance(d, dict) and set(d) == set(keys.split()), f"{where}: expected {keys}")


def validate(m):
    fields(m, "schema variables objective rows", "model")
    require(m["schema"] == SCHEMA, "unsupported schema")
    vs, obj, rows = m["variables"], m["objective"], m["rows"]
    require(isinstance(vs, dict) and isinstance(rows, dict), "expected variable and row maps")
    fields(obj, "name sense offset coefficients", "objective")
    name(obj["name"])
    require(obj["name"] not in rows, "objective and row names collide")
    require(obj["sense"] in ("min", "max"), "invalid objective sense")
    number(obj["offset"], "objective.offset")
    for v, b in vs.items():
        name(v)
        fields(b, "type lower upper", v)
        require(b["type"] in ("integer", "continuous"), f"{v}: invalid variable type")
        for side in ("lower", "upper"):
            if b[side] is not None:
                number(b[side], f"{v}.{side}")

    def check_terms(r, terms):
        require(isinstance(terms, dict), f"{r}: expected a coefficient map")
        for v, c in terms.items():
            require(v in vs, f"{r}: unknown column {v!r}")
            number(c, f"{r}[{v}]")
    check_terms(obj["name"], obj["coefficients"])
    for r, row in rows.items():
        name(r)
        fields(row, "sense rhs range coefficients", r)
        require(row["sense"] in ("E", "L", "G"), f"{r}: invalid row sense")
        number(row["rhs"], r)
        if row["range"] is not None:
            number(row["range"], r)
        check_terms(r, row["coefficients"])
    return m


def summary(m):
    obj, rows, vs = m["objective"], m["rows"], m["variables"]
    encoded = json.dumps(m, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
    return {"variables": len(vs), "integer": sum(v["type"] == "integer" for v in vs.values()),
            "rows": len(rows), "matrix_entries": sum(len(r["coefficients"]) for r in rows.values()),
            "objective_entries": len(obj["coefficients"]), "objective": obj["name"],
            "sense": obj["sense"], "sha256": hashlib.sha256(encoded).hexdigest()}


def emit(model, path):
    validate(model)
    save(path, model)
    print(path, json.dumps(summary(model), sort_keys=True))


def main_guard(main):
    try:
        return main()
    except (OSError, EOFError, ValueError, ArithmeticError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
