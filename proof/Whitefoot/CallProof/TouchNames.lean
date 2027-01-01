module

public import Whitefoot.CallProof.Renamings
public import Whitefoot.CallProof.Touches

/-! # Storage a cover or a location touches, under other names [EFF-5] -/

@[expose] public section


namespace Kernel.CallProof

open Joins RowComparison

variable {g back : Root → Root} (N : Naming g back)
include N

theorem Naming.inside {x : Sel} {w : Place} (h : Inside x w) :
    Inside (MemberSelections.renamed g x) (w.renamed g) := by
  refine ⟨fun p hp => ?_, ?_, (MemberSelections.frozenRoot N.names w).trans h.ordinary⟩
  · rw [MemberSelections.places] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨cov, ne⟩ := h.1 p' hp'
    exact ⟨(Place.covers_renamed N.inj w p').trans cov, fun eq => ne (MemberSelections.place_inj N.inj eq)⟩
  · rw [storage_renamed, Place.covers_renamed N.inj]
    exact h.2

theorem Naming.meets {x : Sel} {w : Place} (h : Meets x w) :
    Meets (MemberSelections.renamed g x) (w.renamed g) := by
  intro u there apart
  refine h (MemberSelections.renamed back u) ?_ ?_
  · rw [← N.holds, N.symm.sel]
    exact there
  · have away := N.symm.apart apart
    rwa [N.sel] at away

variable {T : Type} [DecidableEq T] {s : Store} {a b : ActId} {tc : TypeCells T} {v : Valuation}

section
variable {K : Type} [TypeSys T] [ContractReads K] {self : Boundary T K} {o : OverlapAt T}

theorem Naming.touched {k : Bool} {w : Place} (entry : ∀ x, g (.binding a (entryName x)) = .binding b (entryName x))
    (H : CoverTouches k self o v s a w) : CoverTouches k self o v (s.renamed g) b (w.renamed g) := by
  have root := fun x => N.param (s := s) x (entry x)
  cases k with
  | true => exact N.named entry H
  | false =>
    obtain ⟨e, he, ts, res, n, x, plain, hx, meets, side⟩ := H
    exact ⟨e, he, ts, res, n, _, plain, (N.stands (root e.root)).mpr ⟨x, rfl, hx⟩, N.meets meets,
      side.imp_right fun no out => no (N.outside_iff.mp out)⟩

end

variable {tg tg' : Nat × String → Option Sel} {l : Loc T}

theorem Naming.locTouches {k : Bool} {w : Place} (root : rootSel (s.renamed g) b l.known.root =
      (rootSel s a l.known.root).map (MemberSelections.renamed g))
    (targets : ∀ t, tg' t = (tg t).map (MemberSelections.renamed g))
    (h : LocTouches k tc v s a tg l w) : LocTouches k tc v (s.renamed g) b tg' l (w.renamed g) := by
  obtain ⟨c, us, x, rfl, nd, held, target, sel, how⟩ := h
  rw [extend_root] at root
  refine ⟨c, us, MemberSelections.renamed g x, rfl, nd, (N.locHeld root targets).trans held,
    (N.locTarget root targets).trans target, ?_, ?_⟩
  · rw [N.locSelect root targets, sel]
    rfl
  · cases k with
    | true =>
      rcases how with ⟨empty, there⟩ | ⟨t, p, eq, last, rfl⟩
      · exact .inl ⟨empty, (N.holds x w).trans there⟩
      · exact .inr ⟨t, p, eq, last, rfl⟩
    | false =>
      obtain ⟨plain, meets, side⟩ := how
      exact ⟨plain, N.meets meets, side.imp_right fun no out => no (N.outside_iff.mp out)⟩

omit N in
/-- What touches a storage where a starter's cover is read under both frames'
names touches it under the starter's alone. -/
theorem touches_back {P K : Type} [FrameNaming P] [TypeSys T] [ContractReads K] {self : Boundary T K}
    {o : OverlapAt T} {k : Bool} {fr g : Frame P} {w : Place}
    (entry : ∀ x, (fr.rooted ∘ g.rooted) (.binding a (entryName x)) = .binding b (entryName x))
    (h : CoverTouches k self o v (s.renamed (fr.rooted ∘ g.rooted)) b (w.renamed fr.rooted)) :
    CoverTouches k self o v s a (w.renamed g.rooted) := by
  have N := g.naming.after fr.naming
  have there := N.symm.touched (b := a) (fun x => by rw [← entry x]; exact N.left _) h
  rwa [N.store, place_back] at there

#print axioms Naming.touched
#print axioms Naming.locTouches

end Kernel.CallProof
