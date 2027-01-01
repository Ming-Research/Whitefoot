import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Whitefoot.DescribeStatements.References
import Whitefoot.DescribeStatements.StartedCalls
import Whitefoot.DescribeProof.ReferencesSelect.Leads

/-!
# A parameter that refers to a descriptor word

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says that a valid
reference selects one target, which resolves to the place it holds. The target's
steps are looked up again by the words of the layouts they pass, so the statement
needs that no write changes such a word while the reference is valid. The acts of
an activation do not give that alone.

Here `f(p: &u64, r: &Array)`, whose row writes `p` and does not name `r`, is
entered with `p` at the word that holds the length of what `r` refers to. An
entry as `EntryArrival` has it may be so: its comparison of the arguments accepts
it, since nothing is read through `r`. In `f`, `let q = &r^[0]; set p^ = 0;` is
taken, the state after it covers the arrival, `q` is valid, and `q` selects no
target, since the length admits no element.

No program makes that entry, since no reference a program passes for writing is
to such a word [TYPE-2]. `ArgumentsLed`, which `WaysKept` says of each beginning
of an activation, refuses it (`not_led`), and holds of an entry with `p` at an
element of the array (`element_led`). A later machine of an activation can meet
all that an entry asks and be so, where the body gave `p` such a reference to
read through. So a run begins where its activation does (`Reader.BeginsAt`).
-/

namespace WordReferents

open Kernel RelProbe StateProbe StateCounter StatementInstances

def σ : StateSetting := { cx with rowWrites := fun _ => [("p", { path := [] })] }

instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq T)

def sig : EntrySig σ :=
  { fn := "f", params := ([("p", T.ref u64, true), ("r", T.ref (T.arr u64), true)] : List (String × T × Bool)),
    ctx := { params := ([("p", T.ref u64), ("r", T.ref (T.arr u64))] : List (String × T)) },
    contract := { params := ["p", "r"], result := "result", requires := [], ensures := [] } }

/-- The word of the length of `obj`. -/
def len : Place := (pl "obj").below [Layout.len]

def entered : ArrivalAt σ :=
  let s := storeOf [("p", .ref len), ("r", .ref (pl "obj")), ("obj", .owned (arrV [1, 2]))]
  { store := s, entry := s, history := ([rootOf "p", rootOf "r", rootOf "q"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "p^" then len else if x == "r^" then pl "obj" else pl x) }

def values : SValuation :=
  { base := fun x => ([("entry p^", u 2), ("entry r^", arrV [1, 2])] : List (String × Owned)).lookup x,
    own := fun _ => none, took := entered.took, place := entered.place }

def start : State σ := stateAtEntry σ sig

def apart : Bool := comparedApart σ sig entered.entry (entryFrame σ sig entered).roots

/-- `let q = &r^[0];` -/
def formed : List (Act σ) :=
  [.lit "i" (u 0) u64, .form "b" "r^" [.index "i"] (T.ref u64) none, .declare "q" "q" "b" "q1"]

/-- And `set p^ = z;`. -/
def acts (z : Int) : List (Act σ) := formed ++ [.lit "z" (u z) u64, .write "p^" [] (.value "z") "p1"]

def covered (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (checkCovers σ st a v fun _ => "").problems.isEmpty

/-- Whether `q`'s version selects one target, which resolves to the place it
holds, where the statement speaks of it. -/
def selects (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Option Bool := do
  let memo := evalAll σ v st
  let ver ← st.rootVer "q"
  let h ← contentIn memo ver
  let ty ← (st.tyOf ver).bind σ.referent
  guard (st.readsTarget ver && st.placesKnown ver)
  return match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
    | [t] => targetAt σ st v a.store t h ty
    | _ => false

/-- After acts: whether the state covers the arrival, whether `q`'s binding is
valid, and whether `q` selects its target; none where an act is not taken. -/
def after (done : List (Act σ)) (z : Int) : Option (Bool × Bool × Option Bool) :=
  (takeActs { base := fun x => ([("z", u z), ("i", u 0)] : List (String × Owned)).lookup x, own := fun _ => none,
              took := entered.took, place := entered.place }
    start done entered values).map fun (b, w) =>
      (covered (start.applyAll done) b w, σ.refValid b.history (rootOf "q"), selects (start.applyAll done) b w)

-- The entry: formed, the arguments' comparison accepts them, and it is covered.
#guard sig.formed && start.WellFormed && start.actsFormed (acts 0)
#guard apart && covered start entered values
-- `q` selects the first element once it is bound.
#guard after formed 0 == some (true, true, some true)
-- With no element left by the length, `q` is valid and selects none.
#guard after (acts 0) 0 == some (true, true, some false)
-- The control: a length that admits the element.
#guard after (acts 1) 1 == some (true, true, some true)

/-! ## What `ArgumentsLed` says of it -/

/-- No step of an array of words leads to the word of its length. -/
theorem not_to_length {tags : Path → Option Nat} : ¬ TypeLeads σ tags (T.arr u64) [Layout.len] u64 := by
  intro way
  rcases DescribeProof.ReferencesSelect.leads_first way with ⟨empty, _⟩ | ⟨t, u, mid, path, step, _⟩
  · cases empty
  · cases step with
    | field f i _ found => exact nomatch (show (none : Option (Nat × σ.Ty)) = some (i, mid) from found)
    | payload vn f vs i _ _ found _ _ => exact nomatch (show (none : Option (Nat × σ.Ty)) = some (i, mid) from found)
    | slot k _ _ | entry k _ _ =>
      have short := congrArg List.length path
      have two : (σ.toRelSetting.slotPath (T.arr u64) k).length = 2 := rfl
      rw [List.length_append, two] at short
      simp only [List.length_singleton] at short
      omega

theorem measured_part (ty : T) (w : Owned) (m : String) : tMeasurePath ty w m ≠ some [] := by
  unfold tMeasurePath
  split <;> simp

/-- The word of a measure is a proper part of its value. -/
theorem word_ne_nil {ty : σ.Ty} {w : Owned} {m : String} {z : Path} (word : σ.measurePath ty w m = some z) :
    z ≠ [] := by
  rintro rfl
  exact measured_part ty w m word

/-- The entry with `p` at the length is not one an activation begins with. -/
theorem not_led : ¬ ArgumentsLed σ sig entered := by
  rintro ⟨⟨types, _, led⟩, _⟩
  have array := led "r" (T.ref (T.arr u64)) (pl "r") (.ref (pl "obj")) (T.arr u64) (.tail _ (.head _))
    (by decide +kernel) (by decide +kernel) rfl (pl "obj", T.arr u64) (.head _)
  have root : types (pl "obj").root = some (T.arr u64) := by
    rcases array with ⟨ty, typed, way⟩ | ⟨_, ⟨d, el, w, z, _, _, word, eq⟩, _⟩
    · rcases DescribeProof.ReferencesSelect.leads_first way with ⟨_, same⟩ | ⟨t, u, mid, path, step, _⟩
      · exact typed.trans (congrArg some same)
      · have none_ : t ++ u = [] := Eq.symm path
        exact absurd (List.append_eq_nil_iff.1 none_).1 (DescribeProof.ReferencesSelect.typeStep_ne_nil step)
    · have none_ : d.path ++ z = [] := (congrArg Place.path eq).symm
      exact absurd (List.append_eq_nil_iff.1 none_).2 (word.elim (fun ⟨_, h⟩ => word_ne_nil h) (nomatch ·))
  rcases led "p" (T.ref u64) (pl "p") (.ref len) u64 (.head _) (by decide +kernel) (by decide +kernel) rfl
    (len, u64) (.head _) with ⟨ty, typed, way⟩ | ⟨unwritten, _⟩
  · have same : ty = T.arr u64 := Option.some.inj (typed.symm.trans root)
    subst same
    exact not_to_length way
  · exact unwritten { path := [] } (.head _)

/-- Steps lead from the array to its first element. -/
theorem element_led : PlaceLed σ (fun _ => some (T.arr u64)) entered.store ((pl "obj").below [Layout.slots, 0]) u64 := by
  have way : TypeLeads σ (tagsAt entered.store ⟨(pl "obj").root, []⟩) (T.arr u64)
      (σ.toRelSetting.slotPath (T.arr u64) 0 ++ []) u64 := .cons _ _ _ _ (.slot 0 u64 rfl) (.nil _ _)
  exact ⟨T.arr u64, rfl, way⟩

/-! ## A run passed for a parameter -/

def runSig : EntrySig σ :=
  { fn := "f", params := ([("r", T.ref (T.projection u64), true)] : List (String × T × Bool)),
    ctx := { params := ([("r", T.ref (T.projection u64))] : List (String × T)) },
    contract := { params := ["r"], result := "result", requires := [], ensures := [] } }

/-- An entry whose parameter was passed the elements `es` of an array. -/
def passed (es : List Place) : ArrivalAt σ :=
  let s := storeOf [("r", .range (pl "obj").run es), ("obj", .owned (arrV [1, 2]))]
  { store := s, entry := s, history := ([rootOf "r"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "r^" then pl "obj" else pl x) }

/-- The root and path clause of `ArgumentsLed` alone allows a run to list
its own base as an element. The root type assigned to the base can be
the element type, with no step to take. -/
theorem whole_led_without_slots :
    let a := passed [pl "obj"]
    ∃ types : Root → Option σ.Ty,
      (∀ x ty isRef p, (x, ty, isRef) ∈ runSig.params → a.place x = some p →
        p.path = [] ∧ types p.root = some ty) ∧
      ∀ x tx p h ty, (x, tx, true) ∈ runSig.params → a.place x = some p → a.store.get? p = some h →
        σ.referent tx = some ty → ∀ u ∈ h.typedPlaces ty, PlaceLed σ types a.store u.1 u.2 ∨
          (∀ row, (x, row) ∉ σ.rowWrites runSig.fn) ∧ PlaceWord σ types a.store u.1 := by
  let types : Root → Option σ.Ty := fun r =>
    if r == rootOf "r" then some (T.ref (T.projection u64)) else some u64
  refine ⟨types, ?_, ?_⟩
  · intro x ty isRef p mem place
    have eq : (x, ty, isRef) = ("r", T.ref (T.projection u64), true) := List.mem_singleton.1 mem
    cases eq
    obtain rfl : pl "r" = p := Option.some.inj place
    exact ⟨rfl, by unfold types; decide +kernel⟩
  · intro x tx p h ty mem place held ref u hu
    have eq : (x, tx, true) = ("r", T.ref (T.projection u64), true) := List.mem_singleton.1 mem
    cases eq
    obtain rfl : pl "r" = p := Option.some.inj place
    obtain rfl : Held.range (pl "obj").run [pl "obj"] [] = h := Option.some.inj held
    obtain rfl : T.projection u64 = ty := Option.some.inj ref
    obtain rfl : u = (pl "obj", u64) := List.mem_singleton.1 hu
    exact .inl ⟨u64, by unfold types; decide +kernel, .nil _ _⟩

/-- The array is no element of a run of its own elements. -/
theorem whole_not_led : ¬ ArgumentsLed σ runSig (passed [pl "obj"]) := fun led =>
  absurd (led.2 "r" (T.ref (T.projection u64)) (pl "r") (pl "obj").run [pl "obj"] [] (T.projection u64) (.head _)
    (by decide +kernel) (by decide +kernel) rfl (pl "obj") (.head _)).2 (by decide +kernel)

-- Each of its slots is one.
#guard [0, 1].all fun k => (slotUnder σ (T.projection u64) (((pl "obj").below [Layout.slots, k]).path.drop
  (pl "obj").path.length)).isSome

end WordReferents
