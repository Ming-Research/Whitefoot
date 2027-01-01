import Fixtures.WholeValuesProbe
import Fixtures.DerivedObligationsTesting

namespace WidthProbe

open Kernel RelProbe StateProbe DerivedObligationsTesting
open DerivedObligations (le at_)

def name (i : Nat) : String := s!"g{i}"
def wideField (w : Nat) : T → String → Option (Nat × T)
  | .pair, f => ((List.range w).find? fun i => name i == f).map fun i => (i, u64)
  | t, f => tField t f
def wideSteps (w : Nat) : T → List (SStep × T)
  | .pair => (List.range w).map fun i => (.field (name i), u64)
  | t => tPartSteps t
def setting (w : Nat) : StateSetting :=
  { stSetting with toRelSetting := { RelProbe.setting with field := wideField w }, partSteps := wideSteps w }

def start (w : Nat) (reqs : List Stated) : State (setting w) :=
  stateAtEntry (setting w)
    { fn := "f", params := [("xs", .arr .pair, false), ("ys", .arr .pair, false), ("i", u64, false)],
      contract := { params := ["xs", "ys", "i"], result := "result", requires := .rel (eq (len (n "xs")) (len (n "ys"))) :: .rel (.cmp .lt (n "i") (len (n "xs"))) :: reqs, ensures := [] },
      ctx := {} }

def clause (concl : List Rel) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := len (n "xs") }], guards := [], concl }
def part (x : String) (i : Nat) : Term := .field (at_ x "k") (name i)
def each (count : Nat) : List Stated := (List.range count).map fun i => clause [eq (part "xs" i) (part "ys" i)]
def whole : Stated := clause [eq (at_ "xs" "k") (at_ "ys" "k")]
def back : Stated := clause [eq (at_ "ys" "k") (at_ "xs" "k")]
def low : Stated := clause [le (part "xs" 0) (lit 3)]
def beside : Stated := clause [eq (at_ "xs" "k") (at_ "ys" "k"), le (part "xs" 0) (lit 3)]

def problemFor {σ : StateSetting} (st : State σ) (g : Stated) : Option Der.Problem :=
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion st) (some us)
  (g.checkedValues σ m []).bind fun g' =>
    ObligationProblem.problemOf t (ObligationProblem.mappedTyped st t m us) [] false g' [] (ObligationProblem.mappedMade m us)

def timed (what : String) (st : (w : Nat) → List Stated) (g : Stated) : IO Unit := do
  let mut last := 0
  for w in [2, 3, 4, 6, 8, 12, 16, 24, 33] do
    if last < 6000 then
      let t0 ← IO.monoMsNow
      let p := problemFor (start w (st w)) g
      let size := match p with
        | some p => s!"{p.facts.length} facts {p.schemas.length} schemas {p.reads.length} reads"
        | none => "no problem"
      IO.print s!"WIDTH {what} {w}: {size} "
      let t1 ← IO.monoMsNow
      let r := match p with
        | some p => Der.provedBy p
        | none => false
      IO.print s!"{r} "
      let t2 ← IO.monoMsNow
      IO.println s!"translate {t1 - t0} ms, derive {t2 - t1} ms"
      last := t2 - t0

#eval timed "one element" each (.rel (eq (at_ "xs" "i") (at_ "ys" "i")))
#eval timed "one element less one" (fun w => each (w - 1)) (.rel (eq (at_ "xs" "i") (at_ "ys" "i")))
#eval timed "beside one element" (fun _ => [beside]) (.rel (le (.field (at_ "xs" "i") (name 0)) (lit 3)))
#eval timed "beside one element, too low" (fun _ => [beside]) (.rel (le (.field (at_ "xs" "i") (name 0)) (lit 2)))
#eval show IO Unit from throw (IO.userError "probe ends")

end WidthProbe
