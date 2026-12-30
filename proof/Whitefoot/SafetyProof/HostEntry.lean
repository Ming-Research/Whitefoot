import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.OwnStatements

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

#print axioms entryPassedOutside
#print axioms entryRanges

end Kernel.MemberEntry
