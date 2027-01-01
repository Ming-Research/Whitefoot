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
def starting {R : SeqRun C P Ty} (here : R.At (Machine.start R.code : Machine P)) (b : Body Ty) : Ongoing R where
  call := ⟨[], 0, (Code.entryStart (P := P) R.code).act, 0⟩
  rising := .of_lawful here.lawful (.inr here.root)
  body := b
  chosen := fun c =>
    c ∈ writeEntryPlaces (Machine.start R.code : Machine P).store b (Code.entryStart (P := P) R.code).act
  held := []
  below := []

variable [DecidableEq Ty] {R : SeqRun C P Ty} {b : Body Ty}

/-- The start begins the entry's activation. -/
theorem start_begun (reach : R.Reached (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) :
    Begun (starting reach.2.2.1 b) (Machine.start R.code : Machine P) (before (P := P) R.code)
      (Code.entryStart (P := P) R.code).args := by
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨body, ⟨within_writes, ?_, ?_⟩, rfl,
    Ongoing.drops_empty (running (R := R) reach.2.2.1).2.2.1 (running (R := R) reach.2.2.1).2.2.2.1,
    ?_⟩, rfl, reach, ⟨_, _, ⟨reach.2.2.1, (running (R := R) reach.2.2.1).2⟩, rfl⟩,
    store_eq R.code, (Code.entryStart_formed (P := P) R.code).args, ?_⟩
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

private theorem checked_inputs (here : R.At (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) (rows : rowsOnRefParams R.prog = true)
    {support : String → Held → Prop}
    (args : EntryInputs R.tc (Machine.start R.code : Machine P).store
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) b
      (Code.entryStart (P := P) R.code).act (Code.entryStart (P := P) R.code).args support)
    (keys : entryKeysApart (Machine.start R.code : Machine P).store b (Code.entryStart (P := P) R.code).act)
    (ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true)
    (values : ArgumentValues R.tc (before (P := P) R.code)
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) b
      (Code.entryStart (P := P) R.code).args ((starting here b).argumentSupport (before (P := P) R.code))) :
    Checked (starting here b) (before (P := P) R.code) (Code.entryStart (P := P) R.code).args
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) := by
  have bound : EntryBindings b (before (P := P) R.code) (Code.entryStart (P := P) R.code).act
      (Code.entryStart (P := P) R.code).args :=
    ⟨before_fresh R.code, by rw [← args.names]; exact (Code.entryStart_formed (P := P) R.code).args,
      args.names, args.copies⟩
  have rootOf {x : String} {v : Held} (arg : (x, v) ∈ (Code.entryStart (P := P) R.code).args) :
      (Machine.start R.code : Machine P).store.root? (.binding (Code.entryStart (P := P) R.code).act x) = some v := by
    rw [store_eq R.code]
    exact bound.lookup arg
  have apart := args.apart
  rw [store_eq R.code] at apart keys
  refine ⟨bound, ?_, apart, values, keys, ?_⟩
  · rintro ⟨x, v⟩ arg r
    have one := List.all_eq_true.mp ranges _ (EntryStart.mem_of_lookup (rootOf arg))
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
      obtain ⟨T, param⟩ := rowParameter rows (List.mem_of_getElem? body) inRow
      obtain ⟨u, _, copy, _⟩ := entry_pair bound.names bound.copies param
      have root := rootOf copy
      have root : (Machine.start R.code : Machine P).store.root?
          (.binding (Code.entryStart (P := P) R.code).act (entryName e.path.param)) = some u := root
      rw [root] at hc
      exact ⟨e, inRow, beq_iff_eq.mp cat, u, copy, hc⟩
    · cases hc

/-- Check the external activation directly from the entry inputs. The
saved copy of an unused argument needs its actual source only at entry. -/
theorem external_checked (here : R.At (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) (rows : rowsOnRefParams R.prog = true)
    (args : EntryInputs R.tc (Machine.start R.code : Machine P).store
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) b
      (Code.entryStart (P := P) R.code).act (Code.entryStart (P := P) R.code).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start R.code : Machine P).store.get? a) = true))
    (keys : entryKeysApart (Machine.start R.code : Machine P).store b (Code.entryStart (P := P) R.code).act)
    (kept : FrozenKept b (Code.entryStart (P := P) R.code)) :
    Checked (starting here b) (before (P := P) R.code) (Code.entryStart (P := P) R.code).args
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) := by
  have frameOk := (external_frame R.code args kept (R.val (Machine.start R.code) (frame R.code))).1
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at frameOk
  have values := (EntryInputs.external (c := R.code) args kept).2
  refine checked_inputs here body rows args keys frameOk.1.2.2.2
    ⟨values.owned, values.reference, ?_, values.parts⟩
  intro x t param v arg
  have src := values.selectors x t param v arg
  cases used : b.inRow x with
  | false => exact .inr ⟨rfl, used, src⟩
  | true =>
    refine Or.inl ?_
    change LiveSupport (lentObjects R.prog[0]? (Code.entryStart (P := P) R.code)) _ x v
    rw [body]
    exact EntryAnchors.live_of_used kept param arg used src.1

/-- What the implementation establishes of the entry's arguments. -/
theorem start_checked (reach : R.Reached (Machine.start R.code : Machine P)) (body : R.prog[0]? = some b) :
    Checked (starting reach.2.2.1 b) (before (P := P) R.code) (Code.entryStart (P := P) R.code).args
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) := by
  have real := reach.1
  have args := (realized real).args b body
  have values := args.values
  have store := store_eq (P := P) R.code
  have values : ArgumentValues R.tc (before (P := P) R.code)
      (stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store) b
      (Code.entryStart (P := P) R.code).args (LiveSupport R.lent (before (P := P) R.code)) := by
    refine ArgumentValues.unbind (act := (Code.entryStart (P := P) R.code).act) ?_
      fun x v arg q hq y => outside R.code arg hq y
    rw [← store]
    exact values
  have ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true := by
    have agrees := (startAgrees C P Ty R reach).2 rfl [] _ (running reach.2.2.1).2.2.1
    obtain ⟨_, _, _, _, _, _, _, held⟩ := agrees.1
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at held
    exact held.1.2.2.2
  exact checked_inputs reach.2.2.1 body (reached_rows reach) args.toEntryInputs args.keys ranges
    ⟨values.owned, values.reference, fun x t p v a => .inl (values.selectors x t p v a), values.parts⟩

end CallWrites
end Kernel
