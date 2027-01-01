import Fixtures.SiteStates
import Fixtures.States
import Whitefoot.LocalRanges

/-! # Lexical requirements at local certificate steps -/

namespace LocalRanges

open Kernel

def program (step : String) (before after : List String) : Source :=
  SiteStates.programOf (["fn test(n: u64) -> result: unit pure contract {",
    "  requires n <= 8_u64;", "  requires forall small(k in 0_u64..1_u64): k <= n;", "} {"] ++
    before ++ ["  invariant low: 0_u64 <= n {", "    use " ++ step ++ "(0_u64);", "  }"] ++
    after ++ ["  return unit;", "}"])

def formation (src : Source) : List String :=
  match src.fn? "test" with
  | none => []
  | some f =>
    let sp := siteStateParams src
    (bodyPositions f.body).filterMap fun p => do
      let inv ← sp.localInvariant f p
      let steps ← inv.certificate
      let l := LocalScope.atPoint sp f p
      let sc := l.scope (stepScope (I := siteInput src) {})
      match formSteps (l.setting (stepSetting (siteInput src) [])) sc steps with
      | .ok [_] => some "formed"
      | .ok _ => some "wrong count"
      | .error e => some e.rule

def branch := ["  if n == 0_u64 {", "    let a = 1_u64;", "  }", "  let gap = 0_u64;"]
def loops := ["  for (i in 0_u64..n, invariant forall outer(k in 0_u64..1_u64): k <= n) {",
              "    for (j in 0_u64..n, invariant forall inner(k in 0_u64..1_u64): k <= n) {"]
def ends := ["    }", "  }"]

#eval show IO Unit from do
  for (name, before, after, want) in [("small", [], [], "formed"), ("small", branch, [], "formed"),
      ("small", loops, ends, "formed"), ("outer", loops, ends, "formed"), ("inner", loops, ends, "formed"),
      ("outer", loops ++ ends.take 1, ends.drop 1, "formed"),
      ("inner", loops ++ ends.take 1, ends.drop 1, "PRF-2"),
      ("outer", loops ++ ends, [], "PRF-2"),
      ("unknown", loops, ends, "PRF-2")] do
    let got := formation (program name before after)
    unless got == [want] do throw <| IO.userError s!"{name} after {before}: {got}, expected {want}"

/-- A declaration without a saved instance still owes ordinary derivation. -/
def unsaved (src : Source) (limit : Int) : String :=
  let c : RangeClause :=
    { name := "low", binders := [{ var := "k", lo := .lit 64 false 0, hi := .lit 64 false 2 }],
      guards := [], concl := [.cmp .le (.name "k") (.lit 64 false limit)] }
  let l : LocalScope := ⟨[.range c], []⟩
  let C := l.setting (stepSetting (siteInput src) [])
  let st := l.bindReads (σ := siteStateSetting src) {}
  match formSteps C (l.scope (stepScope (I := siteInput src) st)) [.named "low" [.lit 64 false 1]] with
  | .error e => e.rule
  | .ok steps =>
    match deriveSteps C st steps with
    | .error e => e.rule
    | .ok [_] => "derived"
    | _ => "wrong count"

#eval show IO Unit from do
  let src := program "small" [] []
  let got := [unsaved src 2, unsaved src 0]
  unless got == ["derived", "PRF-1"] do throw <| IO.userError s!"unsaved: {got}"

/-- The source variable now names one. The entry fact still reads zero. -/
def saved (x : String) : RangeClause :=
  { name := "before", binders := [{ var := "k", lo := .lit 64 false 0, hi := .lit 64 false 1 }],
    guards := [], concl := [.cmp .eq (.name x) (.name "k")] }

def point : LocalScope := ⟨[.rel falsumRel, .range (saved "x")], []⟩

def written : State StateProbe.stSetting :=
  let st : State StateProbe.stSetting := {}
  let st := st.applyAll [.lit "old" (.int 64 false 0) RelProbe.u64,
    .lit "new" (.int 64 false 1) RelProbe.u64, .declare "x" "x" "new" "x1"]
  st.addRead "entry requirement 1" [] (.range (saved "old")) .entry

def captured (l : LocalScope) : Option (List String) :=
  (l.held (l.bindReads written) (saved "x") [.lit 64 false 0]).map Stated.names

#guard captured point == some [heldName "old"]
#guard captured { point with loops := [([0], [.range (saved "x")])] } == none

end LocalRanges
