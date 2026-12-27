import Fixtures.TypedWalks
import Whitefoot.KnownReferents

/-!
# The references whose referent the source fixes

`KnownThere` (`Whitefoot/KnownReferents.lean`) decided after every prefix of the acts of
every edge of whole programs: the two of `FirstCase.lean` and `SecondCase.lean`, and ones
whose functions take a reference to a value or to a run, copy it, borrow a binding, use
the reference in a loop, or assign another reference to a parameter.
-/

namespace KnownReferents

open Kernel Fixture DeclaredPlaces

section Comparing

variable {σ : StateSetting}

/-- Of the bindings of a function with a version in a state: those whose referent the
source fixes at the position, and those among them that the state says otherwise of. -/
def told (f : SourceFn) (pos : SPos) (st : State σ) : List (String × String) × List (String × String) :=
  let known := (bindingRoots f).filterMap fun r => do
    let ver ← st.rootVer r
    let root ← referentAt f pos r
    return ((r, root), st.refersWhole ver root && st.passedKept root)
  (known.map (·.1), (known.filter fun x => !x.2).map (·.1))

/-- For each function that has any: its references with a known referent, and the ones
that have another. -/
def compared (src : Source) (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (String × List (String × String) × List (String × String)) :=
  let all := c.transfers derives
  (src.fns.map fun f =>
    let found := (all.filter (·.1.fn == f.name)).flatMap fun (p, st, acts) =>
      match st with
      | none => []
      | some st => (List.range (acts.length + 1)).map fun n => told f p.pos (st.applyAll (acts.take n))
    (f.name, (found.flatMap (·.1)).eraseDups, (found.flatMap (·.2)).eraseDups)).filter fun x => !x.2.1.isEmpty

end Comparing

def ofText (text : String) : List (String × List (String × String) × List (String × String)) :=
  ((treeOf text).map fun tree => compared (readSource tree) (symOf tree) srcDerives).getD []

private def two := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let n = 2_u64;"]

/-- Two parameters, one a run, their copies, and a loop that writes through both. -/
def parameters : String := program ("fn fill(slot: &u64, part: &[u64]) -> made: u64 writes(slot), writes(part) {\n" ++
    "  let s = slot;\n  let q = part;\n  let t = &slot^;\n  for (i in 0_u64..2_u64) {\n    set q^[i] = 7_u64;\n" ++
    "    set t^ = i;\n    let u = s;\n    set u^ = 3_u64;\n  }\n  let e = s^;\n  return e;\n}\n\n")
  (two ++ ["  let e = fill(slot: &n, part: &v[0_u64..3_u64]);", "  let g = e;"])

/-- References to a binding, one bound in a loop and one in an arm, and one that is
assigned, whose referent is known nowhere. -/
def borrowed : String := program choiceDecl (two ++ ["  let r = &n;", "  let o = &v;", "  let w = &n;",
  "  let m = choose(count: 6_u64);", "  loop {", "    let k = r;", "    set k^ = 4_u64;", "    if n == 4_u64 {",
  "      break;", "    }", "  }", "  match m {", "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {",
  "      let h = &a;", "      set r^ = h^;", "    }", "  }", "  set w = r;", "  let e = w^;", "  set o^[1_u64] = e;"])

/-- A parameter that is assigned another reference. -/
def assigned : String := program ("fn other(slot: &u64, last: &u64) -> made: u64 reads(slot), reads(last) {\n" ++
    "  let kept = last;\n  let k = 5_u64;\n  set slot = &k;\n  let e = slot^;\n  let g = kept^;\n  return g;\n}\n\n")
  (two ++ ["  let k = 6_u64;", "  let e = other(slot: &n, last: &k);", "  let g = e;"])

/-- The names the source gives the references of a function that the comparison found a
known referent of, with the names of the referents. -/
def named (rs : List (String × String)) : List (String × String) :=
  let bare := fun (r : String) => (r.takeWhile (· != '@')).toString ++ (if r.endsWith "^" && r.contains '@' then "^" else "")
  (rs.map fun (r, root) => (bare r, bare root)).mergeSort fun a b => a.1 ≤ b.1

private def expect (what : String) (got : List (String × List (String × String) × List (String × String)))
    (want : List (String × List (String × String))) : List String :=
  if got.map (fun x => (x.1, named x.2.1)) == want && got.all (·.2.2.isEmpty) then []
  else [s!"{what}: {repr got}"]

#eval show IO Unit from do
  let bad := unfinished "parameters" parameters ++ unfinished "borrowed" borrowed ++ unfinished "assigned" assigned ++
    expect "parameters" (ofText parameters)
      [("fill", [("part", "part^"), ("q", "part^"), ("s", "slot^"), ("slot", "slot^"), ("t", "slot^"), ("u", "slot^")])] ++
    expect "borrowed" (ofText borrowed) [("main", [("h", "a"), ("k", "n"), ("o", "v"), ("r", "n")])] ++
    expect "assigned" (ofText assigned) [("other", [("kept", "last^"), ("last", "last^")])]
  unless bad.isEmpty do throw (IO.userError ("referents the source fixes:\n" ++ "\n".intercalate bad))

#eval show IO Unit from do
  let first := compared firstCaseSource firstCaseSym firstCaseDerives
  let second := compared secondCaseSource secondCaseSym secondCaseDerives
  unless !first.isEmpty && !second.isEmpty && (first ++ second).all (·.2.2.isEmpty) do
    throw (IO.userError s!"referents the source fixes, in the whole programs:\n{repr first}\n{repr second}")

/-! ## A state that says otherwise -/

/-- A version with two targets, as after a join of two references, refers to neither
root alone. -/
def joined : State StateCounter.cx :=
  { nodes := [{ name := "r1", kind := .val (.ref [{ cond := [], root := "a", ver := "a0", path := [] },
      { cond := [], root := "b", ver := "b0", path := [] }]), ty := RelProbe.T.ref RelProbe.u64 },
      { name := "r2", kind := .val (.ref [{ cond := [], root := "a", ver := "a0", path := [] }]),
        ty := RelProbe.T.ref RelProbe.u64 }] }

#guard !joined.refersWhole "r1" "a" && !joined.refersWhole "r1" "b"
#guard joined.refersWhole "r2" "a" && !joined.refersWhole "r2" "b"

end KnownReferents
