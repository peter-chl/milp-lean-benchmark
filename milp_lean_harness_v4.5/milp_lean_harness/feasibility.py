"""Exact diagnostics on the supplied vector. No entries are modified."""
from fractions import Fraction as Q
from collections import Counter
from model_io import require
from solution_io import read_solution, scalar


def tolerance(s):
    t = scalar(s)
    require(t >= 0, "feasibility tolerance must be nonnegative")
    return t


def interval(row):
    b = Q(row["rhs"])
    k = row["sense"]
    if row["range"] is None:
        return (None if k == "L" else b, None if k == "G" else b)
    r = Q(row["range"])
    if k == "L":
        return b-abs(r),b
    if k == "G":
        return b,b+abs(r)
    return min(b,b+r),max(b,b+r)


def rows(m):
    return [(name,{v:Q(n) for v,n in r["coefficients"].items() if Q(n)},*interval(r))
            for name,r in m["rows"].items()]


def dot(a,x):
    return sum((c*x[v] for v,c in a.items() if x[v]),Q(0))


def endpoint(s):
    return Q(s) if s is not None else None


def show(q):
    return str(q) if q is not None else None


def diagnose(m,rs,x,tol,header=None):
    violations=[]
    def test(kind,name,value,lo,hi):
        d=max(Q(0),lo-value if lo is not None else Q(0),value-hi if hi is not None else Q(0))
        if d:
            violations.append(dict(kind=kind,name=name,value=str(value),lower=show(lo),upper=show(hi),
                                   violation=str(d),within_tolerance=d<=tol))
    for v,b in m["variables"].items():
        n=x[v]
        if b["type"]=="integer" and n.denominator!=1:
            # The nearest integer is used only to measure distance. Rows and cost use n.
            k=Q((2*n.numerator+n.denominator)//(2*n.denominator))
            test("integrality",v,n,k,k)
        test("bound",v,n,endpoint(b["lower"]),endpoint(b["upper"]))
    for name,a,lo,hi in rs:
        test("row",name,dot(a,x),lo,hi)
    obj=m["objective"]
    p=Q(obj["offset"])+dot({v:Q(c) for v,c in obj["coefficients"].items()},x)
    violations.sort(key=lambda rec:-Q(rec["violation"]))
    return dict(objective=str(p),header=show(header),header_matches=(header==p if header is not None else None),
                exact=not violations,within_tolerance=all(v["within_tolerance"] for v in violations),
                counts=dict(Counter(v["kind"] for v in violations)),violation_count=len(violations),
                max_violation=violations[0]["violation"] if violations else "0",
                outside_tolerance=sum(not v["within_tolerance"] for v in violations),violations=violations)


def analyze(m,path,tol=Q(1,1000000),sparse="auto"):
    missing=[]
    x,header=read_solution(path,m["variables"],True,missing)
    orig=diagnose(m,rows(m),x,tol,header)
    info=dict(tolerance=str(tol),integer_policy="distance_to_integer",sparse_policy=sparse,
              omitted_count=len(missing),omitted_zero=missing,original=orig,
              status="rejected",candidate_source="supplied")
    if sparse=="dense" and missing:
        info["reason"]="dense solution required"
    elif not orig["within_tolerance"]:
        info["reason"]="one or more violations exceed feasibility tolerance"
    else:
        info["status"]="original_exact" if orig["exact"] else "tolerance_only"
    return info,x,header
