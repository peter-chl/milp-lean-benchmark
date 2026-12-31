"""Emit literal Lean models or a compact Real wrapper with its exact TSV data."""
import re
from fractions import Fraction
from hashlib import sha256
from model_io import require
from read_lean import TEMPLATES, source


def natural(x):
    return x is not None and x.isascii() and x.isdigit()


def fits_nat(m):
    obj = m["objective"]
    return (obj["offset"] == "0" and all(natural(c) for c in obj["coefficients"].values())
            and all(v["type"] == "integer" and natural(v["lower"]) and
                    (v["upper"] is None or natural(v["upper"])) for v in m["variables"].values())
            and all(r["sense"] in ("E","L") and not r["range"] and natural(r["rhs"])
                    and all("/" not in c for c in r["coefficients"].values()) for r in m["rows"].values()))


def pair(q):
    q = Fraction(q)
    return f"({q.numerator},{q.denominator})"


def optional(q):
    return "none" if q is None else "some " + pair(q)


def form(items):
    if len(items) <= 12:
        return "["+", ".join(f'("{v}", {n})' for v,n in items)+"]"
    return 'terms "\n'+"".join(f"{n} {v}\n" for v,n in items)+'"'


def literal_list(items):
    items = list(items)
    if len(items) <= 128:
        return "[" + ", ".join(items) + "]"
    return "List.flatten [\n  " + ",\n  ".join(
        "["+", ".join(items[i:i+128])+"]" for i in range(0,len(items),128)) + "]"


def real_form(items):
    return literal_list(f'("{v}", {pair(n)})' for v,n in items.items())


def limits(v,info):
    a,b=info["lower"],info["upper"]
    if a == b:
        yield f"FX {v} {a}"
    else:
        if a != "0" or b is None:
            yield f"LO {v} {a}"
        if b is not None:
            yield f"UP {v} {b}"


def checked_parts(m):
    obj,vs,rows = m["objective"],m["variables"],m["rows"]
    names = [obj["name"], *rows, *vs]
    for n in names:
        require(re.fullmatch(r'[!-~]+',n) and '"' not in n and chr(92) not in n
                and not n.startswith(("$","*","#")), f"unsupported name {n!r}")
    return obj, vs, rows


def render_compact(m):
    """Encode only the Real model. Preserve MPS order, exact strings and missing bounds."""
    obj, vs, rows = checked_parts(m)

    def optional_field(q):
        return "_" if q is None else q

    def form_line(head, coefficients):
        return "\t".join(head + [x for entry in coefficients.items() for x in entry])

    lines = [form_line(["O", obj["name"], obj["offset"]], obj["coefficients"])]
    for name, v in vs.items():
        lines.append("\t".join(["V", name, v["type"], optional_field(v["lower"]),
                                optional_field(v["upper"])]))
    for name, r in rows.items():
        lines.append(form_line(["R", name, r["sense"], r["rhs"], optional_field(r["range"])],
                               r["coefficients"]))
    data = "\n".join(lines)
    digest = sha256(data.encode("utf-8")).hexdigest()
    # Keep the direction definitionally reducible for the existing finish theorem.
    text = (source(TEMPLATES / "portable_core.txt") + source(TEMPLATES / "compact_real.txt")
            + f"-- data/model.tsv SHA-256 {digest}\n"
            + f'def model : MILP := Compact.assemble .{obj["sense"]}\nend Portable\n')
    return text, data


def render(m, force_real=False):
    obj, vs, rows = checked_parts(m)
    nat = fits_nat(m) and not force_real
    lines = [source(TEMPLATES / ("named_core.txt" if nat else "portable_core.txt"))]
    # Keep names in string fields verbatim. Use quoted Lean identifiers except for collisions.
    reserved = set("Form Limit MatrixRow Matrix LimitKind RowKind Term Val rows bounds model Feasible eval tot terms limits MILP Row Sense Variable Direction Terms Domain Scalar".split())
    taken = {obj["name"], *rows, *vs}
    def ident(n,i):
        if n not in reserved:
            return '«'+n+'»'
        s = "mpsRef"+str(i)
        while s in taken:
            s += "_"
        taken.add(s)
        return s
    o = ident(obj["name"],0)
    if nat:
        lines.append(f'def {o} : Form := '+form(list(obj["coefficients"].items())))
    ids = []
    for i,(r,row) in enumerate(rows.items(),1):
        rid = ident(r,i)
        ids.append(rid)
        sense={"E":"eq","L":"le","G":"ge"}[row["sense"]]
        coef = row["coefficients"]
        if nat:
            pos = form([(v,c) for v,c in coef.items() if not c.startswith("-")])
            neg = form([(v,c[1:]) for v,c in coef.items() if c.startswith("-")])
            lines.append(f'def {rid} : MatrixRow := ⟨"{r}", .{sense}, {pos}, {neg}, {row["rhs"]}⟩')
        else:
            lines.append(f'def {rid} : Row := ⟨"{r}", .{sense}, {pair(row["rhs"])}, '
                         f'{optional(row["range"])}, {real_form(coef)}⟩')
    refs = literal_list(ids)
    if nat:
        lines.append('def rows : List MatrixRow := '+refs)
        lines.append('def bounds : List Limit := limits "')
        for v,info in vs.items():
            lines.extend(limits(v,info))
        lines.append('"')
        direction = str(obj["sense"]=="min").lower()
        lines.append(f'def model : Matrix := ⟨{direction}, "{obj["name"]}", {o}, rows, bounds⟩')
        lines.append("abbrev Feasible := model.ok\nend Cert")
    else:
        varlist = literal_list(f'⟨"{v}", .{b["type"]}, {optional(b["lower"])}, {optional(b["upper"])}⟩'
                                 for v,b in vs.items())
        lines.append(f'def model : MILP := ⟨.{obj["sense"]}, "{obj["name"]}", {pair(obj["offset"])}, '
                     f'{real_form(obj["coefficients"])},\n  {varlist},\n  {refs}⟩\nend Portable')
    return "\n".join(lines)+"\n",nat
