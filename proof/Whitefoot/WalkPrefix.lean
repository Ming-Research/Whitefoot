module

public import Whitefoot.TypingStatements

/-! # The sites of a subexpression form a prefix of the sites seen so far -/

@[expose] public section


namespace Kernel.RowProgress
variable {T A B : Type}

/-- A walk never forgets a key recorded earlier, even if it stops. -/
def Grows (w : Walk T A) : Prop :=
  ∀ s, s.sites <+: ((ExceptT.run w).run s).2.sites

theorem Grows.bind {w : Walk T A} {k : A → Walk T B}
    (h : Grows w) (next : ∀ a, Grows (k a)) : Grows (w >>= k) := by
  intro s
  have first := h s
  simp only [ExceptT.run_bind, StateT.run_bind]
  cases eq : (ExceptT.run w).run s with
  | mk res t =>
    rw [eq] at first
    cases res with
    | error => exact first
    | ok a => exact first.trans (next a t)

theorem Grows.pure (a : A) : Grows (T := T) (Pure.pure a) := fun _ => List.prefix_refl _
theorem Grows.out (why : String) : Grows (T := T) (Walk.outside (α := A) why) := fun _ => List.prefix_refl _
theorem Grows.fault : Grows (T := T) (Walk.untyped (α := A)) := fun _ => List.prefix_refl _
theorem Grows.get : Grows (T := T) (MonadState.get : Walk T (WalkState T)) := fun _ => List.prefix_refl _

theorem Grows.next : Grows (T := T) Walk.next := by
  rintro ⟨rest,off,sites⟩
  match rest with
  | [] | none :: _ | some .keyByte :: _ | some .ref :: _ | some (.value _) :: _ | some (.run _) :: _ =>
    exact List.prefix_refl _

theorem Grows.skip : Grows (T := T) Walk.skip := by
  rintro ⟨rest,off,sites⟩
  match rest with
  | [] | none :: _ | some .keyByte :: _ | some .ref :: _ | some (.value _) :: _ | some (.run _) :: _ =>
    exact List.prefix_refl _

theorem Grows.block (a ev) : Grows (T := T) (Walk.keyBlock a ev) := by
  rintro ⟨rest,off,sites⟩
  match rest with
  | some .keyByte :: _ => exact ⟨[_],rfl⟩
  | [] | none :: _ | some .ref :: _ | some (.value _) :: _ | some (.run _) :: _ =>
    exact List.prefix_refl _

variable [DecidableEq T] (x : SourceTypes T) (tc : TypeCells T) (prm : RowParams) (src : Source)
  (sc : List (String × String))

local macro "grow " ha:ident hp:ident hs:ident hr:ident ht:ident he:ident : tactic =>
  `(tactic| (repeat' first
    | with_reducible exact Grows.pure _
    | with_reducible exact Grows.out _
    | with_reducible exact Grows.fault
    | with_reducible exact Grows.next
    | with_reducible exact Grows.skip
    | with_reducible exact Grows.get
    | with_reducible exact Grows.block _ _
    | (with_reducible refine Grows.bind ?_ (fun a => ?_))
    | with_reducible exact $ha _ _
    | with_reducible exact $hp _ _
    | with_reducible exact $hs _ _
    | with_reducible exact $hr _ _
    | with_reducible exact $ht _ _ _ _
    | with_reducible exact $he _ _
    | split))

set_option maxHeartbeats 900000 in
theorem growsOperands (fuel : Nat) :
    (∀ before n, Grows (Walk.atom x tc prm src sc before fuel n)) ∧
    (∀ before n, Grows (Walk.place x tc prm src sc before fuel n)) ∧
    (∀ before ss, Grows (Walk.steps x tc prm src sc before fuel ss)) ∧
    (∀ before b, Grows (Walk.runOf x tc prm src sc before fuel b)) ∧
    (∀ before a s ss, Grows (Walk.rangeStep x tc prm src sc before fuel a s ss)) ∧
    (∀ before ss, Grows (Walk.element x tc prm src sc before fuel ss)) := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
      simp only [Walk.atom,Walk.place,Walk.steps,Walk.runOf,Walk.rangeStep,Walk.element] <;> exact Grows.out _
  | succ fuel ih =>
    obtain ⟨ha,hp,hs,hr,ht,he⟩ := ih
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro before n
      simp only [Walk.atom,Walk.literal,Walk.keySet,Walk.selected,Walk.wordOf,Walk.count,Walk.descriptor,Walk.slot,Walk.word]
      grow ha hp hs hr ht he
    · intro before n; simp only [Walk.place]; grow ha hp hs hr ht he
    · intro before ss; cases ss <;> simp only [Walk.steps,Walk.slot,Walk.word] <;> grow ha hp hs hr ht he
    · intro before b; simp only [Walk.runOf,Walk.between,Walk.slot,Walk.word]; grow ha hp hs hr ht he
    · intro before a s ss; simp only [Walk.rangeStep,Walk.between,Walk.slot,Walk.word]; grow ha hp hs hr ht he
    · intro before ss; cases ss <;> simp only [Walk.element] <;> grow ha hp hs hr ht he

theorem growAtom (before fuel n) : Grows (Walk.atom x tc prm src sc before fuel n) :=
  (growsOperands x tc prm src sc fuel).1 before n

theorem growPlace (before fuel n) : Grows (Walk.place x tc prm src sc before fuel n) :=
  (growsOperands x tc prm src sc fuel).2.1 before n

theorem growSteps (before fuel n) : Grows (Walk.steps x tc prm src sc before fuel n) :=
  (growsOperands x tc prm src sc fuel).2.2.1 before n

theorem growRange (before fuel a s ss) : Grows (Walk.rangeStep x tc prm src sc before fuel a s ss) :=
  (growsOperands x tc prm src sc fuel).2.2.2.2.1 before a s ss

theorem growElement (before fuel ss) : Grows (Walk.element x tc prm src sc before fuel ss) :=
  (growsOperands x tc prm src sc fuel).2.2.2.2.2 before ss

macro "growWalk" : tactic =>
  `(tactic| (repeat' first
    | with_reducible exact Grows.pure _
    | with_reducible exact Grows.out _
    | with_reducible exact Grows.fault
    | with_reducible exact Grows.next
    | with_reducible exact Grows.skip
    | with_reducible exact Grows.get
    | with_reducible exact Grows.block _ _
    | with_reducible exact growAtom _ _ _ _ _ _ _ _
    | with_reducible exact growPlace _ _ _ _ _ _ _ _
    | with_reducible exact growSteps _ _ _ _ _ _ _ _
    | with_reducible exact growRange _ _ _ _ _ _ _ _ _ _
    | with_reducible exact growElement _ _ _ _ _ _ _ _
    | (with_reducible refine Grows.bind ?_ (fun a => ?_))
    | split))

theorem growAtoms (before fuel ns) : Grows (Walk.atoms x tc prm src sc before fuel ns) := by
  induction ns generalizing before with
  | nil => rw [Walk.atoms]; exact Grows.pure _
  | cons a ns ih =>
    rw [Walk.atoms]
    exact Grows.bind (growAtom x tc prm src sc before fuel a) fun _ => Grows.bind (ih _) fun _ => Grows.pure _

theorem growExpr (before fuel e) : Grows (Walk.expr x tc prm src sc before fuel e) := by
  simp only [Walk.expr,Walk.operate,Walk.literal]
  repeat' first | with_reducible exact growAtoms _ _ _ _ _ _ _ _ | growWalk; done | (with_reducible refine Grows.bind ?_ (fun a => ?_)) | split

theorem growExprs (before fuel es) : Grows (Walk.exprs x tc prm src sc before fuel es) := by
  induction es generalizing before with
  | nil => rw [Walk.exprs]; exact Grows.pure _
  | cons a es ih =>
    rw [Walk.exprs]
    exact Grows.bind (growExpr x tc prm src sc before fuel a) fun _ => Grows.bind (ih _) fun _ => Grows.pure _

macro "growSuffix" : tactic =>
  `(tactic| (repeat' first
    | with_reducible exact growAtoms _ _ _ _ _ _ _ _
    | with_reducible exact growExprs _ _ _ _ _ _ _ _
    | (with_reducible refine Grows.bind ?_ (fun a => ?_))
    | (solve | growWalk)
    | (unfold Walk.literal <;> growWalk)
    | (unfold Walk.operate <;> growWalk)
    | (unfold Walk.count <;> growWalk)
    | (unfold Walk.selected <;> growWalk)
    | (unfold Walk.keySet <;> growWalk)
    | (unfold Walk.wordOf <;> growWalk)
    | (unfold Walk.between <;> simp only [Walk.slot,Walk.word] <;> growWalk)
    | (simp only [Walk.descriptor,Walk.slot,Walk.word] <;> growWalk)
    | split))

end Kernel.RowProgress
