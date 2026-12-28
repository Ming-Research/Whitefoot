import Fixtures.SelectedRuns
import Fixtures.WrittenValues

/-!
# The subscripts of the path a reference is formed with

`ReferencesSelect` says that each subscript on the path of a selected target is a value of
`u64`, the type of every offset [OP-4]. The state gives a subscript no type, and
`contentIndex` takes an integer of any width, so the place the path selects does not say
it: the act that forms the reference asks it (`PathCounted`).

Here `xs` is an array of nine elements and `r` is formed of `&xs[i]`. Where `i` is a
value of another integer type, the act meets every other condition and `r` selects the
element, but the subscript is no `u64`. Where it is a local value of `u64` or a named
constant, the act is taken. A loop's counter and a local are subscripts in the programs
below, taken act by act along their runs.

The acts are written by hand where no program has them: the type rules admit no subscript
of another type.
-/

namespace CountedSubscripts

open Kernel RelProbe StateProbe StateCounter StatementInstances TemporaryWays

theorem counted_iff {σ : StateSetting} [DecidableEq σ.Ty] {st : State σ} {v : SValuation} {path : SPath} :
    PathCounted σ st v path ↔ countedB st v path = true := by
  refine ⟨fun h => List.all_eq_true.2 fun x mem => ?_, countedB_sound⟩
  obtain ⟨z, eq, ok⟩ := h x mem
  dsimp only
  rw [eq]
  exact ok

/-- An array of nine elements. -/
def nine : Owned :=
  .agg false 0 (Parts.ofList [some (u 9), some (u 9), some (u 0),
    some (.agg false 0 (Parts.ofList ((List.range 9).map fun k => some (u k))))])

def array : Cx := ({} : Cx).applyAll [.lit "b" nine (T.arr u64), .declare "xs" "xs" "b" "xs0"]

def entered : ArrivalAt cx :=
  let s := storeOf [("xs", .owned nine)]
  { store := s, entry := s, history := ([rootOf "xs"] : List Root), took := fun _ => none, place := fun x => some (pl x) }

/-- `&xs[i]` -/
def form : Act cx := .form "r" "xs" [.index "i"] (T.ref u64) none

/-- With `i` made by `made`: whether the act meets its conditions but for that on the
subscript, whether the reference selects its target, whether the subscript is counted, and
whether the act is taken. -/
def judged (made : Act cx) (constants : List (String × Owned) := []) : Bool × Bool × Bool × Bool :=
  let st := array.perform made
  let v := val entered constants
  let after := st.perform form
  (st.WellFormed && form.formedIn st && newNodesB st v form && formalValid st entered "xs" &&
      extentAt cx st v entered "xs" [.index "i"] (T.ref u64) none &&
      decide ((contentIn (evalAll cx v after) "r").map Held.selectors = some (rootKeys st entered "xs")),
    selectsB after v entered.store "r", countedB st v [.index "i"], (takeActs v st [form] entered v).isSome)

#guard judged (.lit "i" (u 1) u64) == (true, true, true, true)
#guard judged (.lit "i" (.int 8 false 1) (.int 8 false)) == (true, true, false, false)
#guard judged (.lit "i" (.int 64 true 1) (.int 64 true)) == (true, true, false, false)
-- The named constant `N`, which is 8.
#guard judged (.constant "i" "N") [(State.constVersion "N", u 8)] == (true, true, true, true)

open Fixture DeclaredPlaces in
def programs : List (String × String) :=
  let array := "  let v = array_filled::<u64, 3>(value: 1_u64);"
  [("a loop's counter", program "" [array, "  for (i in 0_u64..3_u64) {", "    let r = &v[i];", "    set r^ = 5_u64;",
      "  }", "  let e = v[1_u64];", "  let g = e;"]),
   ("a run from a loop's counter", program "" [array, "  for (i in 0_u64..2_u64) {", "    let part = &v[i..3_u64];",
      "    let r = &part^[i];", "    set r^ = 5_u64;", "  }", "  let e = v[1_u64];", "  let g = e;"]),
   ("a local", program "" [array, "  let i = 2_u64;", "  let r = &v[i];", "  let e = r^;", "  let g = e;"])]

#eval show IO Unit from do
  let bad := programs.flatMap fun (what, text) => (SelectedRuns.wrong text).map fun x => s!"{what}: {x}"
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end CountedSubscripts
