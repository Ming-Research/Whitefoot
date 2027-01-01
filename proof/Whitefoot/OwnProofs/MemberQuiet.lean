module

public import Whitefoot.OwnProofs.MemberFacts
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.UnnamedRoots

/-!
# A member that ends holds nothing to release

The first activation of an in-order member is above every one the run's frames
run (`Ordered.tops`), so what it holds is what its launch gave it, references to
the starter's bindings (`UnnamedRoots.lean`). Its end therefore never stops for
an owner it still holds. The numbering of the steps before the last machine can
leave out a step the strand would take there (`cleared`), as a strand that stops
takes none.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

section
variable {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env} {u n : Machine P} {extra : Extra}
  {s : StrandId} {st : Strand P}

/-- The numbering of a path says nothing of the step a strand would take at its
end. -/
theorem cleared (reach : Reaches c env (Machine.start c) u) (path : StepPath (Timed c env extra) u n)
    (limit : NoneTaken n) (live : n.ended = none) (found : n.strand? s = some st) :
    StepPath (Timed c env (fun t k => if t = s ∧ k = st.steps then 0 else extra t k)) u n := by
  have forget : ∀ {a b : Machine P}, StepPath (Timed c env extra) a b → Reaches c env a b := by
    intro a b p
    induction p with
    | refl => exact .refl _
    | step _ _ _ _ h _ ih => exact .step _ _ _ _ h.1 ih
  induction path with
  | refl => exact .refl _
  | step a b d src first rest ih =>
    refine .step a b d src ⟨first.1, ?_⟩ (ih (reach.tail first.1) limit live found)
    intro t eq x look
    have ne : ¬ (t = s ∧ x.steps = st.steps) := by
      rintro ⟨here, same⟩
      rw [here] at look eq
      subst eq
      have past : b.ended.isSome = true ∨ ∃ y, b.strand? s = some y ∧ x.steps < y.steps := by
        rcases StrandSteps.ownCount (s := s) reach first.1 look with done | ⟨y, there, inc⟩
        · exact .inl done
        · exact .inr ⟨y, there, by omega⟩
      rcases counted_along (reach.tail first.1) (forget rest) limit past with done | ⟨y, there, lt⟩
      · rw [live] at done
        cases done
      · obtain rfl := Option.some.inj (found.symm.trans there)
        omega
    simp only [ite_eq_right ne]
    exact first.2 t eq x look

end

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "S" => inOrder R sizes last

/-- Where the run takes a step of the machine, a member's first activation is
above every one a frame runs. -/
theorem Ordered.tops (h : Ordered R sizes last) {w w' : Machine (Point P)} {src : StepSource} (at_ : (S).At w)
    (goes : (S).Goes w src w') (step : stepAt (S).code (S).env w src = some w') {a : ActId} (zero : a.2 = 0)
    (member : (S).order.home a.1 ≠ a.1) : UnnamedRoots.Above (S) w a := by
  have read : ∃ u, w = view u ∧ Passed R sizes last u := by
    have goes : schedule R sizes last (Piece R sizes last) w src w' := goes
    rcases goes with ⟨u, v, start, timed, finish, eq, _, _⟩ | ⟨u, t, v, _, _, _, rfl, _⟩
    · exact ⟨u, eq, start, .step _ _ _ _ timed.1 finish⟩
    · obtain ⟨_, _, next⟩ := stepBy_next (show stepBy (S).code (S).env w t.id = some w' from step)
      exact h.boundary at_ (at_.calm (stepStrand_next_shape next).2.2)
  obtain ⟨u, rfl, p⟩ := read
  intro y mem g there
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨k, hk, reads, act⟩ := (h.stood p x hx).1.owners R.code g there
  have found := strand?_of_nodup (distinct_of_reaches p.reach).strands hx
  have growth := StrandTrace.growth p.reach p.finish
  have inv := FrameStep.inv_reaches p.reach (FrameStep.inv_start R.code)
  rw [act]
  refine rank_top growth (fun first => ?_) (inv.acts _ (StrandOrigins.frameLive p.reach found hk)).1 zero member
  have home := (h.stood p x hx).1.first k hk reads first
  rw [home]
  exact ⟨home_present growth ⟨x, found⟩, ⟨x, found⟩⟩

/-- A member's first activation holds nothing whose release does work. -/
theorem Ordered.member_quiet (h : Ordered R sizes last) (premises : (S).premises (view last)) {a : ActId}
    (zero : a.2 = 0) (member : (S).order.home a.1 ≠ a.1) :
    (last.store.activation a).any Held.releaseWork = false := by
  have reach := SeqRun.reached_of_premises premises
  have run := allAgree_of_agreeing returnAgrees (S) (view last) reach
  exact (UnnamedRoots.refs_along (fun _ _ _ at_ goes step _ z m => h.tops at_ goes step z m) reach run).quiet
    reach.2.2.1.wellFormed.2.1 zero member

end Kernel.InOrder
