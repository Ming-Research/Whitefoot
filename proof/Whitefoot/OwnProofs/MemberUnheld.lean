module

public import Whitefoot.OwnProofs.MemberHandover

/-!
# No second drop of an in-order member

Projection can remove an activation from the stack but cannot add one.
At a member's end the projected stack uses only activations of the tail.
The other strands and their pending drops are disjoint by origin.
-/

@[expose] public section


namespace Kernel.InOrder

open StrandOrigins

variable {P Ty : Type} [PointReading P] {n : NodeMap P Ty}

theorem stack_acts {fs : List (Frame P)} {g : Frame (Point P)}
    (mem : g ∈ stack n fs) : g.act ∈ fs.map Frame.act := by
  induction fs generalizing g with
  | nil => cases mem
  | cons f fs ih =>
    change g ∈ push n f (stack n fs) at mem
    rw [List.map_cons, List.mem_cons]
    cases eq : stack n fs with
    | nil =>
      rw [eq, push, List.mem_singleton] at mem
      exact .inl (congrArg Frame.act mem)
    | cons h hs =>
      rw [eq, push] at mem
      split at mem
      · rename_i test
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1).2
        rcases List.mem_cons.mp mem with rfl | tail
        · right
          change f.readAct ∈ fs.map Frame.act
          rw [same]
          exact ih (g := h) (by rw [eq]; exact List.mem_cons_self)
        · exact .inr (ih (by rw [eq]; exact List.mem_cons_of_mem _ tail))
      · rcases List.mem_cons.mp mem with rfl | tail
        · exact .inl rfl
        · exact .inr (ih (by rw [eq]; exact tail))

private theorem drop_mem {a : ActId} {ps : List Pending} (h : Pending.drop a ∈ ps) :
    a ∈ dropsOf ps := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact List.mem_cons_self
    · cases p <;> simp only [dropsOf] <;> first | exact ih mem | exact List.mem_cons_of_mem _ (ih mem)

variable {C : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
  {t : Strand P} {f below : Frame P} {tail : List (Frame P)}

theorem member_unheld (clock : Numbering)
    (reach : Reaches c env (Machine.start c) m)
    (found : m.strand? t.id = some t) (frames : t.frames = f :: below :: tail)
    (exposed : Exposes n f below tail)
    (ends : MemberControl.ends n f below (Code.rowAt c f.point f.act) = true) :
    ∀ y ∈ (project clock n m).strands,
      (∀ g ∈ y.frames, g.act ≠ f.act) ∧ Pending.drop f.act ∉ y.pending := by
  have all := everyone reach
  have top := all t.id t found
  have held : f.act ∈ heldOf t.frames t.pending := by
    rw [frames, heldOf, List.map_cons, List.cons_append]
    exact List.mem_cons_self
  have absent := top.nodup
  rw [frames, heldOf, List.map_cons, List.cons_append, List.nodup_cons] at absent
  have only (x : Strand P) (hx : x ∈ m.strands) (mem : f.act ∈ heldOf x.frames x.pending) : x = t := by
    have look := strand?_of_nodup (distinct_of_reaches reach).strands hx
    have same := ((all x.id x look).owner _ mem).unique (top.owner _ held) ⟨x, look⟩ ⟨t, found⟩
    rw [same, found] at look
    exact (Option.some.inj look).symm
  intro y hy
  change y ∈ m.strands.map (strand Point.own (stack n) clock.number) at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  constructor
  · intro g hg eq
    change g ∈ stack n x.frames at hg
    have mem := stack_acts hg
    rw [eq] at mem
    have same := only x hx (List.mem_append_left _ mem)
    subst x
    obtain ⟨h, hs, shape, _, act, pointEq, _⟩ := speaking_head c exposed.2.2
    obtain ⟨old, _⟩ := returning_stack ends exposed.1 exposed.2.1 shape act pointEq
    rw [frames, old] at hg
    apply absent.1
    apply List.mem_append_left
    rw [← eq]
    rcases List.mem_cons.mp hg with rfl | later
    · exact stack_acts (n := n) (g := h) (by rw [shape]; exact List.mem_cons_self)
    · exact stack_acts (n := n) (g := g) (by rw [shape]; exact List.mem_cons_of_mem _ later)
  · intro drop
    have mem : f.act ∈ dropsOf x.pending := drop_mem drop
    have same := only x hx (List.mem_append_right _ mem)
    subst x
    exact absent.1 (List.mem_append_right _ mem)

end Kernel.InOrder
