"""Read literal Lean models or the fixed compact wrapper and its data. No MPS is used."""
import argparse
import re
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from model_io import SCHEMA, emit, main_guard, require, validate

TEMPLATES = Path(__file__).resolve().parent / "templates"
TOKEN = re.compile(r'\s+|--[^\n]*|"[^"\\]*"|«[^«»\n]+»|:=|[A-Za-z_][A-Za-z_0-9\']*|[0-9]+|[⟨⟩(),:\[\].-]')
SENSE = {"eq":"E", "le":"L", "ge":"G"}


def source(path):
    return path.read_text(encoding="utf-8-sig")


def split_layout(root):
    core = source(TEMPLATES / "named_core.txt")
    mps = source(root / "MPS.lean")
    require(mps.startswith(core + "def tokens "), "unrecognized MPS.lean semantics")
    body = []
    for file in ("Rows.lean", "Bounds.lean"):
        text = source(root / file).strip()
        head = "import MPS\n\nnamespace Cert\n"
        require(text.startswith(head) and text.endswith("end Cert"), f"unexpected wrapper in {file}")
        body.append(text[len(head):-len("end Cert")])
    text = source(root / "Inputs.lean")
    head = "import Rows\nimport Bounds\n\nnamespace Cert\n"
    require(text.startswith(head) and "\ndef rawMPS " in text, "unexpected Inputs.lean assembly")
    body.append(text[len(head):].split("\ndef rawMPS ",1)[0])
    return "\n".join(body) + "\nend Cert\n"


class Reader:
    """Recognize only the data declarations specified by the two source profiles."""
    def __init__(self, text):
        self.text = text
        self.i = 0
        self.advance()

    def advance(self):
        while self.i < len(self.text):
            m = TOKEN.match(self.text, self.i)
            if not m:
                raise ValueError(f"unsupported Lean syntax near {self.text[self.i:self.i+45]!r}")
            self.i = m.end()
            self.token = m.group()
            if not self.token.isspace() and not self.token.startswith("--"):
                return
        self.token = None

    def take(self, expected=None):
        token = self.token
        if token is None or (expected is not None and token != expected):
            raise ValueError(f"expected {expected!r}, got {str(token)[:80]!r}")
        self.advance()
        return token

    def ident(self):
        v = self.take()
        if v.startswith("«"):
            return v[1:-1]
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", v), f"invalid identifier {v!r}")
        return v

    def string(self):
        t = self.take()
        require(t.startswith('"'), "expected an unescaped Lean string literal")
        return t[1:-1]

    def nat(self):
        n = self.take()
        require(n.isascii() and n.isdigit(), f"expected natural number, found {n!r}")
        return int(n)

    def enum(self, allowed):
        self.take(".")
        word = self.ident()
        require(word in allowed, f"unexpected constructor {word!r}")
        return word

    def sequence(self, item):
        if self.token == "List":
            self.take("List")
            self.take(".")
            self.take("flatten")
            return [x for group in self.sequence(lambda: self.sequence(item)) for x in group]
        self.take("[")
        result = []
        if self.token != "]":
            result.append(item())
            while self.token == ",":
                self.advance()
                result.append(item())
        self.take("]")
        return result

    def scalar(self):
        self.take("(")
        sign = 1
        if self.token == "-":
            self.advance()
            sign = -1
        num = sign*self.nat()
        self.take(",")
        den = self.nat()
        self.take(")")
        require(den > 0, "zero denominator")
        return str(Fraction(num, den))

    def optional(self):
        if self.token == "none":
            self.advance()
            return None
        self.take("some")
        return self.scalar()

    def term(self, portable=False):
        self.take("(")
        v = self.string()
        self.take(",")
        n = self.scalar() if portable else str(self.nat())
        self.take(")")
        return v,n

    def block(self, function, width):
        self.take(function)
        for line in self.string().split("\n"):
            if not line:
                continue
            parts = line.split(" ")
            require(len(parts) == width and all(parts), f"malformed {function} line {line!r}")
            yield parts

    def form(self):
        if self.token != "terms":
            return self.sequence(self.term)
        result = []
        for n,v in self.block("terms", 2):
            require(re.fullmatch("[0-9]+", n), f"bad coefficient {n!r}")
            result.append((v,str(int(n))))
        return result

    def row(self, portable):
        self.take("⟨")
        name = self.string()
        self.take(",")
        sense = SENSE[self.enum(SENSE if portable else ("eq","le"))]
        self.take(",")
        if portable:
            rhs = self.scalar()
            self.take(",")
            span = self.optional()
            self.take(",")
            terms = self.sequence(lambda: self.term(True))
        else:
            terms = self.form()
            self.take(",")
            terms.extend((v,str(-int(n))) for v,n in self.form())
            self.take(",")
            rhs, span = str(self.nat()), None
        self.take("⟩")
        return name, {"sense":sense, "rhs":rhs, "range":span, "coefficients":unpack(terms,name)}

    def variable(self):
        self.take("⟨")
        name = self.string()
        self.take(",")
        kind = self.enum(("integer","continuous"))
        self.take(",")
        lo = self.optional()
        self.take(",")
        hi = self.optional()
        self.take("⟩")
        return name, {"type":kind, "lower":lo, "upper":hi}

    def declaration(self):
        self.take("def")
        key = self.ident()
        self.take(":")
        kind = self.ident()
        return key,kind

    def named(self):
        row_defs = {}
        obj_id,kind = self.declaration()
        require(kind == "Form", "expected the objective Form first")
        self.take(":=")
        cost = unpack(self.form(), obj_id)
        while True:
            key,kind = self.declaration()
            if kind == "List":
                require(key == "rows", "expected rows list")
                break
            require(kind == "MatrixRow" and key not in row_defs, f"invalid row declaration {key}")
            self.take(":=")
            row_defs[key] = self.row(False)
        self.take("MatrixRow")
        self.take(":=")
        rows = resolve(row_defs, self.sequence(self.ident))
        require(self.declaration() == ("bounds","List"), "expected bounds")
        self.take("Limit")
        self.take(":=")
        variables = {}
        assigned = set()
        for kind,v,n in self.block("limits",3):
            require(kind in ("LO","UP","FX") and re.fullmatch("[0-9]+",n), f"invalid bound on {v}")
            info = variables.setdefault(v, {"type":"integer","lower":"0","upper":None})
            for side in {"LO":["lower"],"UP":["upper"],"FX":["lower","upper"]}[kind]:
                require((v,side) not in assigned, f"duplicate {side} bound on {v}")
                info[side] = str(int(n))
                assigned.add((v,side))
        require(self.declaration() == ("model","Matrix"), "expected model : Matrix")
        self.take(":=")
        self.take("⟨")
        direction = self.take()
        require(direction in ("true","false"), "expected literal minimization flag")
        self.take(",")
        name = self.string()
        self.take(",")
        require(self.ident() == obj_id, "objective reference mismatch")
        for token in (",","rows",",","bounds","⟩","abbrev","Feasible",":=","model",".","ok","end","Cert"):
            self.take(token)
        require(self.token is None, "unexpected declarations following model")
        # String → Nat also gives columns without explicit bounds a lower bound of zero.
        for form in [cost] + [r["coefficients"] for r in rows.values()]:
            for v in form:
                variables.setdefault(v, {"type":"integer","lower":"0","upper":None})
        objective = {"name":name, "sense":"min" if direction=="true" else "max",
                     "offset":"0", "coefficients":cost}
        return {"schema":SCHEMA,"variables":variables,"rows":rows,"objective":objective}

    def portable(self):
        defs = {}
        while True:
            key,kind = self.declaration()
            self.take(":=")
            if (key,kind) == ("model","MILP"):
                break
            require(kind == "Row" and key not in defs, f"invalid declaration {key}")
            defs[key] = self.row(True)
        self.take("⟨")
        sense = self.enum(("min","max"))
        self.take(",")
        obj = self.string()
        self.take(",")
        offset = self.scalar()
        self.take(",")
        cost = unpack(self.sequence(lambda: self.term(True)),obj)
        self.take(",")
        variables = unpack(self.sequence(self.variable), "variables")
        self.take(",")
        rows = resolve(defs,self.sequence(self.ident))
        self.take("⟩")
        self.take("end")
        self.take("Portable")
        require(self.token is None, "unexpected text following model")
        return {"schema":SCHEMA,"variables":variables,"rows":rows,
                "objective":{"name":obj,"sense":sense,"offset":offset,"coefficients":cost}}


def unpack(items, context):
    result = {}
    for key,value in items:
        require(key not in result, f"{context}: duplicate {key!r}")
        result[key] = value
    return result


def resolve(definitions, ids):
    require(len(ids) == len(set(ids)), "duplicate row reference in model")
    unknown = set(ids) - definitions.keys()
    missing = definitions.keys() - set(ids)
    require(not unknown and not missing,
            f"row list mismatch: undefined {sorted(unknown)[:5]}, omitted {sorted(missing)[:5]}")
    return unpack((definitions[i] for i in ids), "rows")


def read_compact(path, tail):
    """Reconstruct from generated files alone. Check the entire template and payload."""
    match = re.fullmatch(r"-- data/model\.tsv SHA-256 ([a-f0-9]{64})\n"
                         r"def model : MILP := Compact\.assemble \.(min|max)\nend Portable\n", tail)
    require(match, "invalid compact model wrapper")
    data = (path.parent / "data" / "model.tsv").read_bytes()
    require(sha256(data).hexdigest() == match[1], "compact model hash mismatch")
    lines = iter(data.decode("utf-8").split("\n"))

    def optional(s):
        return None if s == "_" else s

    def terms(xs, name):
        require(len(xs) % 2 == 0, f"odd coefficient list for {name}")
        return unpack(zip(xs[::2], xs[1::2]), name)

    head = next(lines).split("\t")
    require(len(head) >= 3 and head[0] == "O", "expected compact objective")
    obj = dict(name=head[1], sense=match[2], offset=head[2], coefficients=terms(head[3:], head[1]))
    variables, rows = {}, {}
    for line in lines:
        fields = line.split("\t")
        if fields[0] == "V":
            require(len(fields) == 5 and not rows, "invalid or misplaced column")
            _, name, domain, lo, hi = fields
            require(name not in variables, f"duplicate column {name}")
            variables[name] = dict(type=domain, lower=optional(lo), upper=optional(hi))
        else:
            require(len(fields) >= 5 and fields[0] == "R", "invalid compact row")
            _, name, sense, rhs, span = fields[:5]
            require(name not in rows, f"duplicate row {name}")
            rows[name] = dict(sense=sense, rhs=rhs, range=optional(span),
                              coefficients=terms(fields[5:], name))
    return validate(dict(schema=SCHEMA, variables=variables, objective=obj, rows=rows))


def parse(path):
    path = Path(path)
    if path.is_dir():
        if not (path/"Model.lean").exists():
            return Reader(split_layout(path)).named()
        path = path/"Model.lean"
    text = source(path)
    for profile in ("named","portable"):
        core = source(TEMPLATES / (profile+"_core.txt"))
        if text.startswith(core):
            body = text[len(core):]
            if profile == "portable":
                decoder = source(TEMPLATES / "compact_real.txt")
                if body.startswith(decoder):
                    return read_compact(path, body[len(decoder):])
            reader = Reader(body)
            return reader.named() if profile == "named" else reader.portable()
    raise ValueError("unrecognized model preamble or altered semantics, see templates/")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path, help="Model.lean or project directory. Compact models need the adjacent data/model.tsv")
    parser.add_argument("-o","--output",type=Path,required=True)
    args = parser.parse_args()
    require(args.output.suffix != ".lean" and args.source.resolve() != args.output.resolve(),
            "output must be separate from Lean sources")
    emit(parse(args.source),args.output)


if __name__ == "__main__":
    raise SystemExit(main_guard(main))
