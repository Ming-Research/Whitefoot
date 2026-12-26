import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Whitefoot.DescribeStatements
import Whitefoot.StateProof.Beside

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

/-- Steps from an array of words to a word pass a slot. -/
theorem through_slot {idx : String → Option Int} {path : SPath} {w : Owned} {q : Path}
    (walk : walkPath σ idx w (T.arr u64) path = some (q, u64)) :
    ∃ k r, q = σ.toRelSetting.slotPath (T.arr u64) k ++ r := by
  cases path with
  | nil =>
    simp only [walkPath] at walk
    have same : T.arr u64 = u64 := congrArg Prod.snd (Option.some.inj walk)
    exact absurd same (by decide)
  | cons s rest =>
    obtain ⟨o, tp, el, first, part, ends⟩ := StateProof.Writes.walk_uncons walk
    have slot : ∃ k, tp = σ.toRelSetting.slotPath (T.arr u64) k := by
      cases s with
      | field f =>
        obtain rfl : ObservationStep.field f = o := Option.some.inj first
        exact nomatch (show (none : Option (Path × σ.Ty)) = some (tp, el) from part)
      | payload vn f =>
        obtain rfl : ObservationStep.payload vn f = o := Option.some.inj first
        exact nomatch (show (none : Option (Path × σ.Ty)) = some (tp, el) from part)
      | index x =>
        obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 first
        have elem : σ.element (T.arr u64) = some u64 := rfl
        cases at_ : σ.slot (T.arr u64) w z with
        | none =>
          have shown : ObservationStep.part σ w (T.arr u64) (.index z) = none := by
            simp only [ObservationStep.part, elem, at_]
          exact nomatch shown.symm.trans part
        | some k =>
          have shown : ObservationStep.part σ w (T.arr u64) (.index z) =
              some (σ.toRelSetting.slotPath (T.arr u64) k, u64) := by
            simp only [ObservationStep.part, elem, at_]
            rfl
          exact ⟨k, (congrArg Prod.fst (Option.some.inj (shown.symm.trans part))).symm⟩
    obtain ⟨k, rfl⟩ := slot
    rcases ends with ⟨_, r, _, _, eq⟩ | ⟨_, eq, _⟩
    · exact ⟨k, r, eq⟩
    · exact ⟨k, [], by rw [eq, List.append_nil]⟩

/-- The entry with `p` at the length is not one an activation begins with. -/
theorem not_led : ¬ ArgumentsLed σ sig entered := by
  intro led
  have both := led "p" (T.ref u64) "r" (T.ref (T.arr u64)) (.head _) (.tail _ (.head _))
    ⟨{ path := [] }, .head _⟩ (pl "p") (.ref len) u64 (pl "r") (.ref (pl "obj")) (T.arr u64)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) rfl
    (len, u64) (.head _) (pl "obj", T.arr u64) (.head _)
  obtain ⟨idx, path, w, q, _, walk, eq⟩ := both.1 (by decide +kernel)
  obtain ⟨k, r, whole⟩ := through_slot walk
  have one : [Layout.len] = q := congrArg Place.path eq
  have short := congrArg List.length (one.trans whole)
  rw [List.length_append] at short
  have two : (σ.toRelSetting.slotPath (T.arr u64) k).length = 2 := rfl
  rw [two] at short
  simp only [List.length_singleton] at short
  omega

/-- Steps lead from the array to its first element. -/
theorem element_led : LedTo σ entered.store (pl "obj") (T.arr u64) ((pl "obj").below [Layout.slots, 0]) u64 :=
  ⟨fun _ => some 0, [.index "i"], arrV [1, 2], [Layout.slots, 0], by decide +kernel, by decide +kernel, rfl⟩

end WordReferents
