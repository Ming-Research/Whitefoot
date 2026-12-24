import Whitefoot.ConcurrencyProof.MemberLineage.Paths

/-! # The first different branch

Compare the protected member's path at birth with the path of the
strand taking a step. The waiting mode identifies the same list of
direct children from either side of a fork.
-/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {x y s : StrandId} {st t parent : Strand P} {ids : List StrandId}
  {cells : List Cell} {next : P}

def SameContext (m : Machine P) (x y : StrandId) : Prop :=
  ∀ z, IsContext m z → (z <+: x ↔ z <+: y)

theorem State.below (h : State c env last u) (hp : u.strand? parent.id = some parent)
    (mode : parent.mode = .joining ids cells next)
    (ht : u.strand? t.id = some t) (live : t.completed = false)
    (pre : parent.id <+: t.id) (diff : parent.id ≠ t.id)
    (contexts : ∀ z, IsContext u z → z <+: t.id → z <+: parent.id) :
    ∃ w ∈ ids, w <+: t.id := by
  revert pre diff contexts
  refine h.climb (fun a => parent.id <+: a.id → parent.id ≠ a.id →
    (∀ z, IsContext u z → z <+: a.id → z <+: parent.id) → ∃ w ∈ ids, w <+: a.id)
    ?_ ?_ t ht live
  · intro a ha _ ctx sub ne above
    exact False.elim (ne (equal sub (lengthLe (above _ ⟨_, ha, ctx⟩ (self _)))))
  · intro a _ _ _ b p js _ _ wait ih sub ne above
    have ok := h.get wait.lookup
    have edge := (wait.above ok).1
    have par : parent.id <+: p.id :=
      ((wait.edge ok).parent ok.owner ⟨_, hp⟩ sub).resolve_right ne
    by_cases same : parent.id = p.id
    · have eq := wait.atParent
      rw [← same] at eq
      have e := Option.some.inj (hp.symm.trans eq)
      subst p
      have lists := (Mode.joining.inj (mode.symm.trans wait.mode)).1
      exact ⟨a.id, by rw [lists]; exact wait.listed, self _⟩
    · obtain ⟨w, hw, sub'⟩ := ih par same (fun z hz pre => above z hz (List.IsPrefix.trans pre edge))
      exact ⟨w, hw, List.IsPrefix.trans sub' edge⟩

theorem Advance.notBlocked (a : Advance c env last u v s)
    (get : u.strand? parent.id = some parent) (mode : parent.mode = .joining ids cells next)
    (pending : parent.pending = []) (mem : x ∈ ids) (live : Active u x) :
    parent.id ≠ s := by
  intro eq
  subst s
  obtain ⟨t, ht, _, clear⟩ := a.stepping
  cases Option.some.inj (get.symm.trans ht)
  exact clear _ _ _ mode pending _ mem live

theorem Advance.origin (a : Advance c env last u v s) (h : State c env last u) :
    s <+: u.originOf s := by
  obtain ⟨t, ht, _, _⟩ := a.stepping
  unfold Machine.originOf
  rw [ht]
  have pre := (h.get ht).owner.under
  rw [Machine.strand?_id ht] at pre
  exact pre

def Fork (c : C) (env : Env) (last m : Machine P) (x y : StrandId) : Prop :=
  ∃ b : MemberSite P, ∃ z w k l, b.Occurs c env last ∧ Reaches c env b.start m ∧
    b.Starts z k ∧ b.Starts w l ∧ k.index ≠ l.index ∧
    (z, k) ∈ m.members ∧ (w, l) ∈ m.members ∧ z <+: x ∧ w <+: y

theorem Fork.extend {z : StrandId} (h : Fork c env last m x y) (pre : x <+: z) :
    Fork c env last m z y := by
  obtain ⟨b, d, w, k, l, occ, path, left, right, diff, mem, mem', sub, sub'⟩ := h
  exact ⟨b, d, w, k, l, occ, path, left, right, diff, mem, mem', List.IsPrefix.trans sub pre, sub'⟩

theorem siblings {b : MemberSite P} {k l : MemberKey}
    (left : b.Starts x k) (right : b.Starts y l) (diff : x ≠ y) : k.index ≠ l.index := by
  intro eq
  obtain ⟨a, _, _, _, ex, _⟩ := left
  obtain ⟨d, _, _, _, ey, _⟩ := right
  apply diff
  rw [ex, ey, a, d, eq]

theorem Preserves.recorded (steps : Preserves c env last) {b : MemberSite P} {k : MemberKey}
    (occ : b.Occurs c env last) (path : Reaches c env b.start m)
    (after : Reaches c env m last) (start : b.Starts x k) : (x, k) ∈ m.members := by
  obtain ⟨before, _, _, _, _, _, _, step, tail⟩ := occ
  have reached := Reaches.append before (.step _ _ _ (.strand b.starter.id) step (.refl _))
  have span := (steps.interval reached (steps.state ⟨reached, tail⟩) path after).2
  exact span.records _ start.2.2.2.2.2.2

theorem Preserves.fork (steps : Preserves c env last) (h : State c env last m)
    (hu : State c env last u) (after : Reaches c env m last) (path : Span m u)
    (a : Advance c env last u v s) (get : m.strand? st.id = some st)
    (live : st.completed = false) (active : Active u st.id)
    (same : SameContext u st.id s) (outside : ¬ st.id <+: s) :
    Fork c env last m st.id (u.originOf s) := by
  revert active same outside
  refine h.climb (fun t => Active u t.id → SameContext u t.id s → ¬ t.id <+: s →
    Fork c env last m t.id (u.originOf s)) ?_ ?_ st get live
  · intro t ht _ ctx _ same outside
    exact False.elim (outside ((same t.id (path.context ⟨_, ht, ctx⟩)).mp (self _)))
  · intro t ht _ member b p js occ reached wait ih active same outside
    obtain ⟨d, hd, unchanged⟩ := path.strand _ _ ht
    have current : d.completed = false := by
      obtain ⟨w, hw, unfinished⟩ := active
      cases Option.some.inj (hd.symm.trans hw)
      exact unfinished
    have now := path.waiting _ _ _ _ ht member wait d hd current
    have ok := hu.get now.lookup
    have sub := (wait.above (h.get wait.lookup)).1
    have above : SameContext u p.id s := by
      intro z hz
      rw [← same z hz]
      refine ⟨fun hz => List.IsPrefix.trans hz sub, ?_⟩
      intro hz'
      obtain ⟨ctx, found, context⟩ := hz
      rw [← unchanged.id] at hz'
      rcases (now.edge ok).parent ok.owner ⟨_, found⟩ hz' with pre | eq
      · exact pre
      · rw [eq, unchanged.id, hd] at found
        cases Option.some.inj found
        simp [unchanged.member, member] at context
    by_cases pre : p.id <+: s
    · obtain ⟨r, hr, moving, _⟩ := a.stepping
      have diff := a.notBlocked now.atParent now.mode now.pending now.listed
        (show Active u d.id by rw [unchanged.id]; exact active)
      have rid := Machine.strand?_id hr
      obtain ⟨w, hw, branch⟩ := hu.below now.atParent now.mode (lookupSelf hr) moving
        (by rw [rid]; exact pre) (by rw [rid]; exact diff)
        (fun z hz sub => (above _ hz).mpr (by rw [rid] at sub; exact sub))
      rw [rid] at branch
      obtain ⟨k, left⟩ := wait.siblings t.id wait.listed
      obtain ⟨l, right⟩ := wait.siblings w hw
      have ne : t.id ≠ w := fun eq => outside (eq.symm ▸ branch)
      exact ⟨b, t.id, w, k, l, occ, reached, left, right, siblings left right ne,
        steps.recorded occ reached after left, steps.recorded occ reached after right,
        self _, List.IsPrefix.trans branch (a.origin hu)⟩
    · exact (ih ⟨_, now.atParent, now.active⟩ above pre).extend sub

theorem Preserves.divergence (steps : Preserves c env last) (h : State c env last m)
    (hu : State c env last u) (after : Reaches c env m last) (path : Span m u)
    (a : Advance c env last u v s) (get : m.strand? x = some st)
    (live : st.completed = false) (active : Active u x) (outside : ¬ x <+: u.originOf s) :
    MemberDivergence c env m last u x s := by
  by_cases sep : ∃ z, z ≠ [] ∧ IsContext u z ∧ ¬ (z <+: x ↔ z <+: s)
  · exact .inl sep
  have same : SameContext u x s := by
    intro z hz
    by_cases root : z = []
    · subst z
      exact ⟨fun _ => ⟨s, rfl⟩, fun _ => ⟨x, rfl⟩⟩
    · exact Classical.byContradiction (fun bad => sep ⟨z, root, hz, bad⟩)
  have diff : ¬ x <+: s := fun pre => outside (List.IsPrefix.trans pre (a.origin hu))
  right
  rw [← Machine.strand?_id get] at active same diff ⊢
  exact steps.fork h hu after path a (lookupSelf get) live active same diff

end Kernel.Lineage
