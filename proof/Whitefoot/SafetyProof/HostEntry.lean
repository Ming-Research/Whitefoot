import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.OwnStatements
import Whitefoot.StartTyped

namespace Kernel.MemberEntry

variable {C P : Type} [Code C P]

/-- The start admits targets and support separately. In particular, the
base of an empty range and its selectors are outside the entry activation. -/
theorem entryPassedOutside (c : C) :
    passedRefsOutside (Machine.start c : Machine P).store (Code.entryStart (P := P) c).act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r,h⟩ mem
  cases refs : h.targets with
  | none =>
    cases h with
    | owned => cases r <;> simp [passedOutside, Held.targets, Held.support, RefSupport.places,
        Held.base, Held.selectors]
    | ref | range => cases refs
  | some ts =>
    obtain ⟨x, rfl, _⟩ := Machine.start_reference mem refs
    have outside : ∀ q : Place, q ∈ ts ∨ q ∈ h.support.places →
        outsideAct (Code.entryStart (P := P) c).act q = true :=
      fun _ hq => DescribeProof.EntryRecords.admitted_outside (Machine.start_admits mem refs hq)
    have targets : ts.all (outsideAct (Code.entryStart (P := P) c).act) = true :=
      List.all_eq_true.mpr (fun q hq => outside q (.inl hq))
    have support : h.support.places.all (outsideAct (Code.entryStart (P := P) c).act) = true :=
      List.all_eq_true.mpr (fun q hq => outside q (.inr hq))
    simp [passedOutside, refs, targets, support]

/-- At the initial machine the only ranges to check are the actual
arguments. Caller storage, object states and code constants are owned. -/
theorem entryRanges (c : C) :
    rangesWellFormed (Machine.start c : Machine P).store = true ↔
      ∀ x h, (x,h) ∈ (Code.entryStart (P := P) c).args →
        rangeHeldOk (.binding (Code.entryStart (P := P) c).act x, h) = true := by
  constructor
  · intro all x h arg
    have held : (Code.entryStart (P := P) c).Holds
        (.binding (Code.entryStart (P := P) c).act x) h := .arg arg
    apply List.all_eq_true.mp all
    exact List.mem_append_left _ (EntryStart.mem_of_holds held)
  · intro args
    apply List.all_eq_true.mpr
    rintro ⟨r,h⟩ mem
    cases h with
    | owned | ref => rfl
    | range b es ks =>
      obtain ⟨x, rfl, arg⟩ := Machine.start_reference mem (ts := es) rfl
      exact args x _ arg

/-- Only the constant branch bypasses the storage layout test.
The same shape applies to the entry alias and the current binding. -/
theorem startRangeShape {T : Type} [DecidableEq T] {tc : TypeCells T}
    {start : EntryStart} {caller : String → T} {objects : Nat → T} {b : Body T}
    {x : String} {ty : T} {base : RunBase} {es keys : List Place}
    (typed : StartTyped tc (some b) start caller objects)
    (param : (x, ty, BindMode.ref) ∈ b.params)
    (arg : (x, Held.range base es keys) ∈ start.args)
    (ordinary : ∀ n, base.root ≠ .constant n) (r : Root) :
    rangeHeldOk (r, .range base es keys) = true := by
  have test := (Bool.and_eq_true_iff.mp (typed.refs b rfl x ty param _ arg)).1
  have placed : argPlaced tc { roots := start.roots } (startRootTy caller objects)
      b x ty (.elems base es) = true := by
    simp only [Held.sel?, Option.any_some] at test
    cases root : base.root with
    | constant n => exact False.elim (ordinary n root)
    | _ => rw [root] at test; exact test
  have sel : RowEdit.selectionTyped tc { roots := start.roots } (startRootTy caller objects)
      ty (.elems base es) = true := by
    rcases Bool.or_eq_true_iff.mp placed with good | read
    · exact good
    · have h := (Bool.and_eq_true_iff.mp read).2
      simpa [RowEdit.selectionPlaced] using h
  exact (Bool.and_eq_true_iff.mp sel).2

#print axioms startRangeShape
#print axioms entryPassedOutside
#print axioms entryRanges

end Kernel.MemberEntry
