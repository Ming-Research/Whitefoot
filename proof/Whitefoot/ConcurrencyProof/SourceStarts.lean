module

public import Whitefoot.ConcurrencyProof.SourceDomains
public import Whitefoot.ConcurrencyProof.PartActions
public import Whitefoot.ConcurrencyProof.OrderedMembers

/-! # Starting the member comparison at source cells

Both alternatives use the declaration of the actual launch. An isolated
member may replace entire private roots, even for a family of elements.
The ordered comparison varies only the selected position. -/

@[expose] public section


namespace Kernel.SourceDomains

open Varied

variable {b : MemberSite SourcePt} {y : StrandId} {c : Started SiteCode}
  {s : Bool → Store}

def privateCopies (b : MemberSite SourcePt) (y : StrandId) (p : Place) : Prop :=
  ∃ i, i < b.cells.length ∧ p.root = (copyPlace (y, 0) i).root

theorem copyOutside {u : Store} (start : b.CopyStarts sourceDomain y u) :
    Outside (privateCopies b y) b.start.store u := by
  rcases start.1 with rfl | ⟨init, rfl⟩
  · exact fun p _ => StorePut.Agrees.refl _ p
  suffices h : ∀ n, n ≤ b.cells.length → Outside (privateCopies b y) b.start.store
      (Segments.copyStore b.start.store y init n) from h _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ p _ => StorePut.Agrees.refl _ p
  | succ n ih =>
    intro bound
    rw [Segments.copyStore_succ]
    refine (ih (Nat.le_of_succ_le bound)).trans ?_
    exact Outside.changed (p := copyPlace (y, 0) n) ⟨n, bound, rfl⟩ (Store.put_root _ _ _)

theorem copies {env : Env} {m : Machine SourcePt} (occ : b.Occurs c env m)
    (start : ∀ j, b.CopyStarts sourceDomain y (s j)) :
    LayoutAt (copiesAt b.cells y sourceDomain) (privateCopies b y) ∧
    PartStores (privateCopies b y) none (fun i => (replace b.start s i).store) ∧
    Progress (copiesAt b.cells y sourceDomain) some none (replace b.start s) (replace b.start s) := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  refine ⟨LayoutAt.copies _ _ _ (fun x hx => ⟨x.index, hx.bound, rfl⟩), ?_, ?_⟩
  · rintro (_ | j)
    · exact fun p _ => StorePut.Agrees.refl _ p
    · exact copyOutside (start j)
  · refine ⟨fun x hx => shared_start (lawful (c := c) row hx) _ ?_, fun _ _ _ _ _ _ => rfl⟩
    exact fun j => ((start j).2 x hx).1

theorem ordered {r : StrandReach} {pt : SourcePt} {act : ActId}
    {u t : Store} {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt} {x : CellPart} {m : Machine SourcePt}
    (row : execRow r (Code.rowAt c pt act) u [] = .ok t evs (.overlap ms cells next))
    (part : x.In cells) (w : Bool → Option Held)
    (typed : ∀ j, x.family.Starts (sourceDomain x) (w j))
    (put : ∀ j, m.store.put x.cell (w j) = some (s j)) :
    LayoutAt (orderedAt x (sourceDomain x)) (· = x.cell) ∧
    PartStores (· = x.cell) none (fun i => (replace m s i).store) ∧
    Progress (orderedAt x (sourceDomain x)) some none (replace m s) (replace m s) := by
  refine ⟨LayoutAt.ordered _ _ rfl, ?_, ?_⟩
  · rintro (_ | j)
    · exact fun p _ => StorePut.Agrees.refl _ p
    · exact Outside.changed rfl (put j)
  · refine ⟨?_, fun _ _ _ _ _ _ => rfl⟩
    intro z hz
    change z = x at hz
    subst z
    apply shared_start (lawful (c := c) row part)
    intro j
    change x.family.Starts (sourceDomain x) ((s j).get? x.cell)
    rw [StateProof.get?_put_self (put j)]
    exact typed j

#print axioms copies
#print axioms ordered

end Kernel.SourceDomains
