module

public import Whitefoot.OwnProofs.PassedFits
public import Whitefoot.OwnProofs.StartAgrees

/-!
# The activation the program starts with (#2030)

The implementation calls the entry as a caller does [PROG-3], but no machine
of the run makes that call. `starting` states the entry's activation as
`Ongoing` states a call's: no frame waits below it, and what it may write are
the places its row's writes select in the start's store. `start_begun` and
`start_checked` give of it what `call_begun` and the checks of a calling row
give of a call, from what the implementation establishes (`EntryRealized`). So
`Begun.kept` and `Begun.fits` speak of the entry's return too.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open StartState

variable {C P Ty : Type} [Code C P]

/-- The entry's activation, whose body is `b`. -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
def starting (R : Realized C P Ty) (b : Body Ty) : Ongoing R where
=======
def starting (R : SeqRun C P Ty) (b : Body Ty) : Ongoing R where
>>>>>>> de7dcff8b2
  call := ⟨[], 0, (Code.entryStart (P := P) R.code).act, 0⟩
  positive := .inr rfl
  body := b
  chosen := fun c =>
    c ∈ writeEntryPlaces (Machine.start R.code : Machine P).store b (Code.entryStart (P := P) R.code).act
  held := []
  below := []

variable [DecidableEq Ty] {R : SeqRun C P Ty} {b : Body Ty}

/-- The start begins the entry's activation. -/
theorem start_begun (reach : R.Reached (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) :
    Begun (starting R b) (Machine.start R.code : Machine P) (before (P := P) R.code)
      (Code.entryStart (P := P) R.code).args := by
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨body, ⟨within_writes, ?_, ?_⟩, rfl,
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    Ongoing.drops_empty (running R).2.2.1 (running R).2.2.2.1,
    ?_⟩, rfl, reach, ⟨_, _, running R, rfl⟩, store_eq R.code, (Code.entryStart_formed (P := P) R.code).args, ?_⟩
=======
    ?_⟩, reach, ⟨_, _, ⟨reach.2.2.1, (running (R := R) reach.2.2.1).2⟩, rfl⟩,
    store_eq R.code, (Code.entryStart_formed (P := P) R.code).args, ?_⟩
>>>>>>> de7dcff8b2
  · exact ⟨{ id := [], frames := [frame R.code] }, rfl, [], frame R.code, [], rfl, rfl,
      fun _ h => (by cases h), fun _ h => (by cases h), rfl, 0, point⟩
  · intro y hy ne
    have hy : y ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := hy
    obtain rfl := List.mem_singleton.mp hy
    exact absurd rfl ne
  · exact ⟨{ id := [], frames := [frame R.code] }, [], frame R.code, rfl, rfl, rfl, fun _ h => (by cases h),
      fun _ => rfl, fun _ _ _ _ _ host => (by cases host)⟩
  · intro x v ts arg ht
    rw [trace_eq]
    exact bindEvents_valid _ _ _ _ _ rfl (.inr ⟨x, v, ts, arg, ht, rfl⟩)

/-- What the implementation establishes of the entry's arguments. -/
theorem start_checked (reach : R.Reached (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) :
    Checked (starting R b) (before (P := P) R.code) (Code.entryStart (P := P) R.code).args
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) := by
  have real := reach.1
  have args := (realized real).args b body
  have bound := bindings (SeqRun.EntryChecks.of_realizes real reach.2.2.1 (Or.inr ⟨trivial, rfl⟩)) body
  have begun := start_begun reach body
  have values := args.values
  have apart := args.apart
  have store := store_eq (P := P) R.code
  rw [store] at apart
  have values : ArgumentValues R.tc (before (P := P) R.code)
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) b
      (Code.entryStart (P := P) R.code).args := by
    refine ArgumentValues.unbind (act := (Code.entryStart (P := P) R.code).act) ?_
      fun x v arg q hq y => outside R.code arg hq y
    rw [← store]
    exact values
  have ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true := by
    have agrees := (startAgrees C P Ty R reach).2 rfl [] _ (running reach.2.2.1).2.2.1
    obtain ⟨_, _, _, _, _, _, _, held⟩ := agrees.1
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at held
    exact held.1.2.2.2
  refine ⟨bound, ?_, apart, values, ?_⟩
  · rintro ⟨x, v⟩ arg r
    have one := List.all_eq_true.mp ranges _ (EntryStart.mem_of_lookup (begun.root arg))
    cases v with
    | owned => rfl
    | ref => rfl
    | range => exact one
  · intro c chosen
    have chosen : c ∈ writeEntryPlaces (Machine.start R.code : Machine P).store b
        (Code.entryStart (P := P) R.code).act := chosen
    unfold writeEntryPlaces at chosen
    obtain ⟨e, inRow, hc⟩ := List.mem_flatMap.mp chosen
    split at hc
    · rename_i cat
      obtain ⟨T, param⟩ := rowParameter (reached_rows reach) (List.mem_of_getElem? body) inRow
      obtain ⟨u, _, copy, _⟩ := entry_pair bound.names bound.copies param
      have root := begun.root copy
      have root : (Machine.start R.code : Machine P).store.root?
          (.binding (Code.entryStart (P := P) R.code).act (entryName e.path.param)) = some u := root
      rw [root] at hc
      exact ⟨e, inRow, beq_iff_eq.mp cat, u, copy, hc⟩
    · cases hc

end CallWrites
end Kernel
