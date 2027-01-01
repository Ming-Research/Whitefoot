module

public import Whitefoot.OwnProofs.NamedSelections
public import Whitefoot.OwnProofs.Reach

/-! # Static locations at the store before a member access -/

@[expose] public section


namespace Kernel.MemberSelections

variable {g : Root → Root} {ok : Held → Prop} {s t : Store}
  {locate : String → ActId} {base : ActId} {T : Type}

theorem containsPlace (inj : ∀ a b, g a = g b → a = b) (ps : List Place) (q : Place) :
    (ps.map (Place.renamed g)).contains (q.renamed g) = ps.contains q := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨_, mem, eq⟩ => place_inj inj eq ▸ mem, fun mem => ⟨_, mem, rfl⟩⟩

theorem holdsPlace (inj : ∀ a b, g a = g b → a = b) (z : Sel) (q : Place) :
    (renamed g z).holds (q.renamed g) = z.holds q := by
  simp only [Sel.holds, places, List.any_map, Function.comp_def, Place.covers_renamed inj]
  cases z with
  | one => rfl
  | elems b es =>
    have neq : (q.renamed g != (b.below [Layout.lengths]).renamed g) =
        (q != b.below [Layout.lengths]) := by
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne, bne_iff_ne]
      exact not_congr ⟨place_inj inj, congrArg (Place.renamed g)⟩
    simp only [renamed, show (b.toPlace.renamed g).below [Layout.lengths] =
      (b.below [Layout.lengths]).renamed g from rfl, Place.covers_renamed inj, neq, RunBase.keyed]

theorem lengths (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    (tc : TypeCells T) (v : Valuation) (z : Option Sel) (steps : List (StepR T)) :
    leavesStorage tc v t (z.map (renamed g)) steps = leavesStorage tc v s z steps := by
  induction steps generalizing z with
  | nil => rfl
  | cons a rest ih =>
    cases z with
    | none => cases a <;> simp [leavesStorage] <;> exact ih none
    | some x =>
      have next := ih (selStep tc v s x a)
      rw [← step seen names inj tc v x a] at next
      cases x <;> cases a <;>
        simp only [leavesStorage, Option.map_some, renamed, Option.bind_some, Bool.false_or, Bool.true_or] <;>
        exact next

variable (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
  (eq : ∀ n, g (.binding (locate n) n) = .binding base n)

include seen names inj eq

theorem stored (tc : TypeCells T) (v : Valuation) (l : Loc T) (q : Place) :
    l.stored tc v t base (q.renamed g) =
      l.stored tc v s (rootAct locate base l.known.root) q := by
  unfold Loc.stored
  rw [path seen names inj eq, root seen names eq, lengths seen names inj]
  cases concretize tc v s (rootAct locate base l.known.root) l.known with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.getD_some, places, List.any_map, Function.comp_def, Place.covers_renamed inj]

omit eq in
theorem enters (p q : Place) : (p.renamed g).enters t (q.renamed g) = p.enters s q := by
  have handle (o) : HandleIn t (p.renamed g) o ↔ HandleIn s p o := by
    unfold HandleIn
    rw [seen.get]
    cases s.get? p with
    | none => simp
    | some h => cases h <;> simp [Held.renamed]
  have frozen (x v) : t.root? (.frozen x) = some (.owned v) ↔ s.root? (.frozen x) = some (.owned v) := by
    have h := seen.root (.frozen x)
    rw [names.frozen] at h
    rw [h]
    cases s.root? (.frozen x) with
    | none => simp
    | some z => cases z <;> simp [Held.renamed]
  rw [Bool.eq_iff_iff, entered_iff, entered_iff]
  constructor
  · rintro ⟨xs, o, root, chain⟩
    exact ⟨xs, o, inj _ _ (root.trans (names.frozen o).symm),
      chain.carry (fun x => (handle x).mp) (fun x v h _ => (frozen x v).mp h)⟩
  · rintro ⟨xs, o, root, chain⟩
    exact ⟨xs, o, (congrArg g root).trans (names.frozen o),
      chain.carry (fun x => (handle x).mpr) (fun x v h _ => (frozen x v).mpr h)⟩

theorem concrete (tc : TypeCells T) (v : Valuation) (l : Loc T) (q : Place) :
    concretizesB tc v t base l (q.renamed g) =
      concretizesB tc v s (rootAct locate base l.known.root) l q := by
  cases l with
  | path p =>
    simp only [concretizesB, Loc.known, path seen names inj eq]
    cases concretize tc v s (rootAct locate base p.root) p with
    | none => rfl
    | some z => simp only [Option.map_some, Option.getD_some, places, containsPlace inj]
  | cover p _ _ _ =>
    simp only [concretizesB, Loc.known, path seen names inj eq]
    cases concretize tc v s (rootAct locate base p.root) p with
    | none => rfl
    | some z => simp only [Option.map_some, Option.any_some, holdsPlace inj, reach, List.any_map, Function.comp_def,
        enters seen names inj]

theorem bounded (tc : TypeCells T) (v : Valuation) (l : Loc T) :
    l.boundedAt tc v t base = l.boundedAt tc v s (rootAct locate base l.known.root) := by
  unfold Loc.boundedAt boundedIn shapedAlong
  have cut (n : Nat) : concretize tc v t base (l.known.take n) =
      (concretize tc v s (rootAct locate base l.known.root) (l.known.take n)).map (renamed g) :=
    path seen names inj eq tc v _
  have len (n : Nat) : lenOf tc v t base (l.known.take n) =
      lenOf tc v s (rootAct locate base l.known.root) (l.known.take n) := by
    unfold lenOf
    rw [cut]
    cases concretize tc v s (rootAct locate base l.known.root) (l.known.take n) with
    | none => rfl
    | some z => cases z <;> simp only [Option.map_some, renamed, word seen, List.length_map]
  congr 1
  · apply congrArg (List.all (List.range l.known.steps.length))
    funext n
    cases l.known.steps[n]? with
    | none => rfl
    | some a =>
      cases a <;> first | rfl | simp only [Query.holds, len, cut]
      cases concretize tc v s (rootAct locate base l.known.root) (l.known.take n) with
      | none => rfl
      | some z => cases z <;> simp only [Option.map_some, Option.any, renamed, Sel.pageBound, word seen]
  · apply congrArg (List.all (List.range l.known.steps.length))
    funext n
    cases l.known.steps[n]? with
    | none => rfl
    | some a =>
      simp only [cut]
      cases concretize tc v s (rootAct locate base l.known.root) (l.known.take n) with
      | none => rfl
      | some z => exact shape seen tc v z a

#print axioms stored
#print axioms concrete
#print axioms bounded

end Kernel.MemberSelections
