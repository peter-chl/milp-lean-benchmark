import Std

namespace Source
abbrev Q := Int × Nat
abbrev Terms := List (String × Q)
def zero : Q := (0,1)
def one : Q := (1,1)

def canon (n : Int) (d : Nat) : Option Q := do
  guard (d > 0)
  let g := Nat.gcd n.natAbs d
  return (n / (g : Int),d / g)

def signed (s : String) : Option Int :=
  if s.startsWith "+" then (s.drop 1).toNat?.map Int.ofNat else s.toInt?

def amount (s : String) : Option Q := do
  if let [p,q] := s.splitOn "/" then
    return ← canon (← signed p) (← q.toNat?)
  let parts := ((s.toLower.replace "d" "e").splitOn "e")
  let (m,e) ← match parts with
    | [m] => some (m, (0 : Int))
    | [m,k] => do pure (m, ← signed k)
    | _ => none
  guard (e.natAbs ≤ 4000)
  let digits := if m.startsWith "-" || m.startsWith "+" then m.drop 1 else m
  let (a,b) ← match digits.splitOn "." with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  let n ← (a ++ b).toNat?
  let shift := e - (b.length : Int)
  let z := (if m.startsWith "-" then -(n : Int) else (n : Int)) * 10 ^ shift.toNat
  canon z (10 ^ (-shift).toNat)

structure Column where
  name : String
  integer : Bool
  lower : Option Q
  upper : Option Q
deriving DecidableEq
structure Row where
  name : String
  kind : String
  rhs : Q
  span : Option Q
  coefficients : Terms
deriving DecidableEq
structure Deck where
  minimize : Bool
  objective : String
  offset : Q
  cost : Terms
  columns : List Column
  rows : List Row
deriving DecidableEq

def words (s : String) := (s.split Char.isWhitespace).filter (· != "")

def pairs : List String → Option Terms
  | [r,x] => do pure [(r, ← amount x)]
  | [r,x,t,y] => do pure [(r, ← amount x),(t, ← amount y)]
  | _ => none

structure Bounds where
  lo : Option (Option Q) := none
  hi : Option (Option Q) := none
  integer : Bool := false
deriving Inhabited

def addBound (b : Bounds) (k : String) (rest : List String) : Option Bounds := do
  let q ← match rest with
    | [] => some none
    | [x] => do
      let value ← amount x
      if k == "FR" || k == "BV" then
        -- Optional MPS numeric field, never a new endpoint (especially for FR).
        guard (!x.contains '/' && value == (if k == "FR" then zero else one))
        pure none
      else
        pure (some value)
    | _ => none
  guard (q.isSome == ["UP","UI","LO","LI","FX"].contains k)
  match k with
  | "LO" | "LI" | "MI" =>
    guard b.lo.isNone
    return {b with lo := some q, integer := b.integer || k == "LI"}
  | "UP" | "UI" | "PL" =>
    guard b.hi.isNone
    return {b with hi := some q, integer := b.integer || k == "UI"}
  | "BV" | "FX" | "FR" =>
    guard (b.lo.isNone && b.hi.isNone)
    if k == "BV" then return ⟨some (some zero), some (some one), true⟩
    return ⟨some q,some q,false⟩
  | _ => none

def parse (text : String) (markerOne : Bool) : Option Deck := do
  let mut sectionName := ""
  let mut sections : Std.HashSet String := {}
  let mut sets : Std.HashMap String String := {}
  let mut dir : Option Bool := none
  let mut selected : Option String := none
  let mut obj : Option String := none
  let mut rs : Array (String × String) := #[]
  let mut rowNames : Std.HashSet String := {}
  let mut vs : Array (String × Bool) := #[]
  let mut names : Std.HashSet String := {}
  let mut prev := ""
  let mut inside := false
  let mut cs : Std.HashMap String Terms := {}
  let mut rh : Std.HashMap String Q := {}
  let mut ranges : Std.HashMap String Q := {}
  let mut limits : Std.HashMap String Bounds := {}
  let mut used : Std.HashSet (String × String) := {}
  for line in text.splitOn "\n" do
    let ws := (words line).takeWhile (fun w => !w.startsWith "$")
    let tag :: tail := ws | continue
    if tag.startsWith "*" then continue
    guard (sectionName != "ENDATA")
    let head := (tail.isEmpty && ["ROWS","COLUMNS","RHS","RANGES","BOUNDS","ENDATA"].contains tag) ||
      (["","NAME","OBJSENSE","OBJNAME"].contains sectionName && ["NAME","OBJSENSE","OBJNAME"].contains tag)
    if head then
      guard (!inside && !sections.contains tag)
      sections := sections.insert tag
      sectionName := tag
      if tag == "NAME" || tail.isEmpty then continue
    let args := if head then tail else ws
    match sectionName with
    | "OBJSENSE" =>
      let [v] := args | none
      guard dir.isNone
      guard (["MIN","MINIMIZE","MAX","MAXIMIZE"].contains v.toUpper)
      dir := some (v.toUpper.startsWith "MIN")
    | "OBJNAME" =>
      let [v] := args | none
      guard selected.isNone
      selected := some v
    | "ROWS" =>
      let [k,r] := ws | none
      guard (!rowNames.contains r)
      rowNames := rowNames.insert r
      if k == "N" then
        guard obj.isNone
        obj := some r
      else
        guard (["E","L","G"].contains k)
        rs := rs.push (r,k)
    | "COLUMNS" =>
      if let ["'MARKER'",mark] := tail then
        guard (mark == if inside then "'INTEND'" else "'INTORG'")
        inside := !inside
        prev := ""
      else
        if prev != tag then
          guard (!names.contains tag)
          names := names.insert tag
          vs := vs.push (tag,inside)
          prev := tag
        for (r,q) in ← pairs tail do
          guard (rowNames.contains r && !used.contains (tag,r))
          used := used.insert (tag,r)
          let old := cs.getD r []
          cs := cs.insert r ((tag,q) :: old)
    | "RHS" | "RANGES" =>
      let (label,records) := if ws.length % 2 == 0 then ("",ws) else (tag,tail)
      guard (sets.getD sectionName label == label)
      sets := sets.insert sectionName label
      for (r,q) in ← pairs records do
        guard (rowNames.contains r)
        if sectionName == "RHS" then
          guard (!rh.contains r)
          rh := rh.insert r q
        else
          guard (!ranges.contains r && some r != obj)
          ranges := ranges.insert r q
    | "BOUNDS" =>
      let n := if ["LO","LI","UP","UI","FX"].contains tag then 2 else 1
      let label :: v :: suffix := (if tail.length == n then "" :: tail else tail) | none
      guard (names.contains v && sets.getD sectionName label == label)
      sets := sets.insert sectionName label
      let b ← addBound (limits.getD v {}) tag suffix
      limits := limits.insert v b
    | _ => failure
  guard (["NAME","ROWS","COLUMNS","ENDATA"].all (sections.contains ·))
  guard (sections.contains "OBJSENSE" == dir.isSome && sections.contains "OBJNAME" == selected.isSome)
  let o ← obj
  guard (selected.getD o == o)
  let (num,den) := rh.getD o zero
  let columns := vs.toList.map fun (v,marked) =>
    let b := limits.getD v {}
    Column.mk v (marked || b.integer) (b.lo.getD (some zero))
      (b.hi.getD (if marked && markerOne then some one else none))
  let rows := rs.toList.map fun (r,k) =>
    Row.mk r k (rh.getD r zero) ranges[r]? (cs.getD r []).reverse
  return ⟨dir.getD true, o, (-num,den), (cs.getD o []).reverse, columns, rows⟩

/-- Read a complete vector in MPS column order, filling omitted zeroes only in sparse mode.
    Return the header and exactly the nonzero entries, after checking all names. -/
def parseSolution (text : String) (names : List String) (sparse : Bool) :
    Option (Option Q × Terms) := do
  let mut vals : Std.HashMap String Q := {}
  let mut header : Option Q := none
  let known := Std.HashSet.ofList names
  guard (known.size == names.length)
  for line in text.splitOn "\n" do
    let l := line.trim
    if l.isEmpty || l.startsWith "#" || l.toLower.startsWith "solution status:" then continue
    if l.toLower.startsWith "=obj=" || l.toLower.startsWith "objective value:" then
      guard header.isNone
      let suffix := l.drop (if l.startsWith "=" then 5 else 16)
      header := some (← amount suffix.trim)
    else
      let raw := (l.splitOn "(obj:").headD ""
      let [v,x] := words raw | none
      guard (known.contains v && !vals.contains v)
      vals := vals.insert v (← amount x)
  guard (sparse || vals.size == names.length)
  let result := names.filterMap fun v =>
    let q := vals.getD v zero
    if q == zero then none else some (v,q)
  return (header,result)

end Source
