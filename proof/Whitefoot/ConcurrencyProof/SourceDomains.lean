module

public import Whitefoot.ConcurrencyProof.CellLaws
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinCopies
public import Whitefoot.ConcurrencyProof.OneCell
public import Whitefoot.SourceLaunches

/-! # Value domains at a source launch

Recover the declaration from the row before choosing any replacement values.
The current source reader emits one place per binding. Only the extraction
from this reader uses that restriction. -/

@[expose] public section


namespace Kernel.SourceDomains

open Varied

variable {c : Started SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId}
  {s t : Store} {evs : List RowEvent} {ms : List (SourcePt × List (String × Held))}
  {cells : List Cell} {next : SourcePt}

theorem declarations
    (row : execRow r (Code.rowAt c pt act) s [] = .ok t evs (.overlap ms cells next)) :
    OnePlaceCells cells ∧ ∀ x : CellPart, x.In cells →
      ∃ d, d ∈ (c.code.siteAt pt).toList.flatMap
        (fun site => site.cells c.code.base.params c.code.base.source) ∧
        d.how.family? = some x.family := by
  obtain ⟨site, found, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  subst cells
  have one : OnePlaceCells (site.launchCells c.code.base.params c.code.base.source pt act) := by
    intro cl mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  refine ⟨one, fun x part => ?_⟩
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp part
  obtain ⟨d, mem, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
  exact ⟨d, by simpa [found] using mem, SourceSite.cells_family mem⟩

theorem lawful
    (row : execRow r (Code.rowAt c pt act) s [] = .ok t evs (.overlap ms cells next))
    {x : CellPart} (part : x.In cells) : x.family.Lawful (sourceDomain x) := by
  obtain ⟨d, _, family⟩ := (declarations (c := c) row).2 x part
  cases h : d.how with
  | op o ty =>
    rw [h] at family
    exact (sourceDomain_op (x := x) family).2
  | mark v =>
    rw [h, CellBy.family?] at family
    rw [← Option.some.inj family]
    exact True.intro

/-- The copy read from the actual child activation has the family's initial
value, including the absence of a mark. -/
theorem initial {b : MemberSite SourcePt} {env : Env} {m : Machine SourcePt}
    {z : StrandId} {k : MemberKey} (names : CopiesUnnamedIn c env m)
    (occ : b.Occurs c env m) (child : b.Starts z k) :
    ∀ x : CellPart, x.In b.cells → b.start.store.get? (x.copy (z, 0)) = x.family.initialCopy := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  have one := (declarations (c := c) row).1
  intro x part
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp part
  have root := JoinProtection.copyRoot names occ child at_
  rw [OneCell.initialCopy (one cl (List.mem_of_getElem? at_))] at root
  exact root

theorem starts {b : MemberSite SourcePt} {env : Env} {m : Machine SourcePt}
    {z : StrandId} {k : MemberKey} (names : CopiesUnnamedIn c env m)
    (occ : b.Occurs c env m) (child : b.Starts z k) :
    b.CopyStarts sourceDomain z b.start.store := by
  obtain ⟨evs, row⟩ := occ.2.2.2.2.2.1
  have one := (declarations (c := c) row).1
  refine ⟨.inl rfl, fun x part => ?_⟩
  have legal := Segments.legal_initial (lawful (c := c) row part)
  dsimp only
  rw [initial names occ child x part]
  obtain ⟨_, _, _, rfl⟩ := (CellPart.in_one one).mp part
  exact ⟨legal.1, legal.2, .inl rfl⟩

#print axioms starts

end Kernel.SourceDomains
