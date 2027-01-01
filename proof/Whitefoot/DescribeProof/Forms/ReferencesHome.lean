module

public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Made

/-!
# Where the references stand once an operand has its value (part L8, #2123)

An operand reads, forms or constructs values, and it takes whole owners
(`OperandActs`). So a reference the arrival after its acts holds stood at that place
before them (`eaten_references`). A reference that a root of the state held at the
row stood in the whole of the root's own binding, so one does after them
(`references_home`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

section Acts

variable {σ : StateSetting}

/-- The arrival `b` holds no reference but where `a` holds it. -/
def ReferencesFrom (a b : ArrivalAt σ) : Prop :=
  ∀ q held, b.store.get? q = some held → held.targets.isNone = false → a.store.get? q = some held

/-- A reference stands in a whole root. -/
private theorem whole_reference {t : Store} {q : Place} {h : Held} (got : t.get? q = some h)
    (refers : h.targets.isNone = false) : t.root? q.root = some h := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact got
  | cons i rest =>
    exfalso
    unfold Store.get? at got
    dsimp only at got
    split at got
    · next empty => exact absurd empty (List.cons_ne_nil _ _)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 got
      cases refers
    · cases got

/-- Clearing a place or writing an owned value adds no reference. -/
theorem put_no_reference {s t : Store} {p : Place} {value : Option Held}
    (put : s.put p value = some t) (plain : ∀ v, value = some v → v.targets.isNone = true)
    {q : Place} {held : Held}
    (got : t.get? q = some held) (refers : held.targets.isNone = false) : s.get? q = some held := by
  have whole := whole_reference got refers
  have away : p.root ≠ q.root := by
    intro same
    obtain ⟨root, path⟩ := p
    have same : root = q.root := same
    subst same
    cases path with
    | nil =>
      have gone : t.root? q.root = value := by simpa [Store.get?] using StateProof.get?_put_self put
      rw [plain held (gone.symm.trans whole)] at refers
      cases refers
    | cons i rest =>
      obtain ⟨_, _, v, _, _, _, eq⟩ := StateProof.put_part put
      rw [eq, Store.root?_setRoot_self] at whole
      cases whole
      cases refers
  have off : p.overlaps q = false := by
    have there : (q.root == p.root) = false := beq_eq_false_iff_ne.2 (Ne.symm away)
    have back : (p.root == q.root) = false := beq_eq_false_iff_ne.2 away
    simp [Place.overlaps, Place.covers, there, back]
  exact (StateProof.get?_put_apart put off).symm.trans got

theorem act_references {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ} (eaten : outsideOperand act = false)
    (taken : ActTaken σ st v a b act) : ReferencesFrom a b := by
  intro q held got refers
  by_cases still : leavesStore act = true
  · have within : crosses act = false := by cases act <;> first | rfl | cases eaten
    rw [act_store taken still within] at got
    exact got
  · cases act with
    | write root path w ver =>
      cases w with
      | consumed =>
        obtain ⟨p, h, _, _, gives, put, _⟩ := taken
        obtain rfl : h = none := gives
        exact put_no_reference put (fun _ eq => nomatch eq) got refers
      | value | effect => cases path <;> cases eaten
    | through => cases eaten
    | declare => cases eaten
    | _ => exact absurd rfl still

/-- An operand's acts put no reference anywhere. -/
theorem eaten_references {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (eaten : OperandActs acts)
    (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) : ReferencesFrom a b := by
  induction taken with
  | nil => exact fun _ _ got _ => got
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨batch, _, one⟩ := here v holds covers
    exact fun q held got refers => act_references (eaten act List.mem_cons_self) one q held
      (ih (fun x mem => eaten x (List.mem_cons_of_mem _ mem)) some_ q held got refers) refers
  | known st act acts a a' a'' prior x h out _ here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨batch, _, one, _⟩ := here v holds covers
    exact fun q held got refers => act_references (eaten act List.mem_cons_self) one q held
      (ih (fun x mem => eaten x (List.mem_cons_of_mem _ mem)) some_ q held got refers) refers

end Acts

section Home

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {acts : List (Act (R.setting src))}
  {a : ArrivalAt (R.setting src)}

/-- After an operand's acts a reference that a root of the state holds stands in
the whole of the root's own binding. -/
theorem references_home (H : Here R src m prior s f strand fn s0 st0 inputs) (others : OthersKeep R src env m prior)
    (laws : StateLaws (R.setting src)) (along : Along R src m prior s f st0 inputs acts a out) (eaten : OperandActs acts)
    (formed : st0.actsFormed acts = true) :
    ∀ r ∈ (st0.applyAll acts).roots, ∀ p, a.place r.1 = some p → ∀ held, a.store.get? p = some held →
      held.targets.isNone = false → p = .binding f.readAct r.1 := by
  intro r mem p at_ held got refers
  obtain ⟨r', mem', same⟩ := rootless_roots eaten.rootless st0 r mem
  have covered := acts_covered laws along.taken H.wellFormed formed along.admits
  have got : m.store.get? p = some held := eaten_references along.taken eaten covered.2 p held got refers
  rw [(acts_keep laws along.taken H.wellFormed formed along.admits).2.2 r.1 (unplaced eaten.rootless r.1),
    ← same] at at_
  rw [← same]
  exact others.placed s f H.ready st0 H.state r' mem' p at_ (.inr ⟨held, got, refers⟩)

end Home

end FormsProof

end Kernel
