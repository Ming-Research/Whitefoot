module

public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant

/-! # Transport from birth to an unfinished position

The premises about rows and launches apply to prefixes of a fixed
execution endpoint. Every induction step retains its suffix to that
endpoint. A join is blocked throughout an interval if its child is
still unfinished at the end.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {x y s : StrandId} {k : MemberKey} {st t parent : Strand P}
  {ids : List StrandId} {b : MemberSite P}

theorem initial (c : C) (env : Env) (last : Machine P) : State c env last (Machine.start c) := by
  let f : Frame P := { point := Code.entry c, act := (Code.entryStart c).act, origin := [] }
  let root : Strand P := { id := [], frames := [f] }
  have only : ∀ t : Strand P, (Machine.start c).strand? t.id = some t → t = root := by
    intro t h
    exact List.mem_singleton.mp (List.mem_of_find?_eq_some h)
  have used : Reserved (Machine.start c) [] := by
    intro o i pre
    have := lengthLe pre
    simp at this
  have frame : FrameAt (Machine.start c) [] f := by
    exact ⟨⟨used, self _, fun _ _ sub => sub⟩, rfl,
      (Machine.start_acts (EntryStart.act_mem (Code.entryStart c))).2, EntryStart.act_mem _, by simp [f], by simp [f]⟩
  have roots : Roots (Machine.start c : Machine P).store := by
    unfold Roots
    intro d hd
    intro q hq
    obtain ⟨x, e, _, adm⟩ := Machine.start_selects (r := d.1) (h := d.2) hd hq
    refine ⟨_, x, e, fun a n root => ?_⟩
    rw [(EntryStart.admits_binding adm root).1]
    exact ⟨[], rfl⟩
  refine ⟨roots, Machine.start_acts_pos c true,
    ?_, by simp [Machine.start, Machine.startAt], by simp [Taken, Machine.start, Machine.startAt], ?_, ?_, ?_⟩
  · intro t get
    obtain rfl := only t get
    exact ⟨used, by simp [root], by simp [Result, root], by simp [Redirects, root], fun _ => ⟨rfl, rfl⟩,
      fun _ => rfl, ⟨by simp [root], by simpa [root] using frame⟩, by simp [root],
      by simp [root], by simp [root, Queue], by simp [root], by simp [root], by simp [root]⟩
  · intro t get
    rw [only t get]
    simp [root]
  · intro t get _ z hz _
    obtain ⟨v, hv⟩ := hz
    exact ⟨v, hv, by rw [only v (lookupSelf hv)]⟩
  · intro t get _ key tk
    exact False.elim (List.not_mem_nil tk.1)

/-- The interval version keeps a launch chosen at its left endpoint.
It does not require uniqueness of the path between the endpoints. -/
structure Span (m n : Machine P) : Prop where
  strand : ∀ x t, m.strand? x = some t → ∃ v, n.strand? x = some v ∧ Continues t v
  records : ∀ d ∈ m.members, d ∈ n.members
  waiting : ∀ (t : Strand P) p ids b, m.strand? t.id = some t → t.member = true →
    Waiting b m t p ids → ∀ v, n.strand? t.id = some v → v.completed = false →
      Waiting b n v p ids

theorem Span.refl (m : Machine P) : Span m m := by
  refine ⟨fun _ t ht => ⟨t, ht, .refl _⟩, fun _ h => h, ?_⟩
  intro t p ids b get _ wait v hv _
  cases Option.some.inj (get.symm.trans hv)
  exact wait

theorem Progress.thenSpan (g : Progress m n) (rest : Span n u) : Span m u := by
  refine ⟨?_, fun d hd => rest.records d (g.records d hd), ?_⟩
  · intro x t ht
    obtain ⟨v, hv, tv⟩ := g.strand _ _ ht
    obtain ⟨w, hw, vw⟩ := rest.strand _ _ hv
    exact ⟨w, hw, tv.trans vw⟩
  · intro t p ids b get mem wait w hw live
    obtain ⟨v, hv, tv⟩ := g.strand _ _ get
    obtain ⟨w', hw', vw⟩ := rest.strand _ _ hv
    cases Option.some.inj (hw.symm.trans hw')
    have first := wait.move g get (tv.completed (vw.completed live)) mem tv
    have endGet : u.strand? v.id = some w := by rw [tv.id]; exact hw
    exact rest.waiting v _ _ _ (lookupSelf hv) (tv.member.trans mem) first w endGet live

theorem Preserves.interval (steps : Preserves c env last) (before : Reaches c env (Machine.start c) m)
    (start : State c env last m) (path : Reaches c env m n) (after : Reaches c env n last) :
    State c env last n ∧ Span m n := by
  induction path with
  | refl => exact ⟨start, .refl _⟩
  | step a d z s run tail ih =>
    have first := steps a d s before run (append tail after) start
    have reached := append before (.step a d d s run (.refl d))
    obtain ⟨endState, span⟩ := ih reached first.state after
    exact ⟨endState, first.toProgress.thenSpan span⟩

theorem Preserves.state (steps : Preserves c env last) (path : PassesThrough c env last m) :
    State c env last m :=
  (steps.interval (.refl _) (initial c env last) path.1 path.2).1

theorem Span.live (path : Span m n) (get : m.strand? x = some st) (active : Active n x) :
    st.completed = false := by
  obtain ⟨t, ht, keep⟩ := path.strand _ _ get
  obtain ⟨u, hu, ready⟩ := active
  cases Option.some.inj (ht.symm.trans hu)
  exact keep.completed ready

theorem Span.context (path : Span m n) (ctx : IsContext m x) : IsContext n x := by
  obtain ⟨t, ht, mem⟩ := ctx
  obtain ⟨v, hv, same⟩ := path.strand _ _ ht
  exact ⟨v, hv, same.member.trans mem⟩

theorem State.holder (h : State c env last m) (get : m.strand? st.id = some st)
    (live : st.completed = false) :
    ∀ o ∈ st.reach.holding, ∃ t ∈ m.strands, t.id <+: st.id ∧ o ∈ t.holding := by
  refine h.climb (fun v => ∀ o ∈ v.reach.holding, ∃ t ∈ m.strands, t.id <+: v.id ∧ o ∈ t.holding)
    ?_ ?_ st get live
  · intro t ht _ ctx o ho
    refine ⟨t, List.mem_of_find?_eq_some ht, self _, ?_⟩
    unfold Strand.reach at ho
    split at ho
    · simp [((h.get ht).within ctx).1] at ho
    · exact ho
  · intro t _ _ _ site par js _ _ wait ih o ho
    rw [wait.holding] at ho
    obtain ⟨w, hw, pre, held⟩ := ih o ho
    exact ⟨w, hw, chain pre (wait.above (h.get wait.lookup)).1, held⟩

theorem suffixTrans {α : Type} {xs ys zs : List α} (h : xs <:+ ys) (j : ys <:+ zs) :
    xs <:+ zs := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨d, rfl⟩ := j
  exact ⟨d ++ a, List.append_assoc ..⟩

/-- Find any enclosing taken launch, possibly several edges up. -/
theorem State.ancestor (h : State c env last m) (get : m.strand? st.id = some st)
    (live : st.completed = false) (tk : Taken m x k) (pre : x <+: st.id) :
    ∃ (t : Strand P) (b : MemberSite P), ∃ parent ids, m.strand? x = some t ∧
      t.completed = false ∧ b.Occurs c env last ∧ b.Starts x k ∧ Reaches c env b.start m ∧
      Waiting b m t parent ids ∧ t.redirect <:+ st.redirect := by
  obtain ⟨child, hc, member⟩ := h.taken _ _ tk
  revert pre
  refine h.climb (fun v => x <+: v.id →
    ∃ (t : Strand P) (b : MemberSite P), ∃ parent ids, m.strand? x = some t ∧
      t.completed = false ∧ b.Occurs c env last ∧ b.Starts x k ∧ Reaches c env b.start m ∧
      Waiting b m t parent ids ∧ t.redirect <:+ v.redirect) ?_ ?_ st get live
  · intro v hv _ ctx sub
    obtain ⟨u, hu, nonmember⟩ := h.contexts v hv ctx x ⟨_, hc⟩ sub
    cases Option.some.inj (hc.symm.trans hu)
    simp [member] at nonmember
  · intro v hv unfinished _ site par js _ _ wait ih sub
    have ok := h.get wait.lookup
    rcases (wait.edge ok).parent ok.owner ⟨_, hc⟩ sub with above | eq
    · obtain ⟨t, launch, p, keys, ht, active, occ, starts, reached, suspended, suffix⟩ := ih above
      have inherited := wait.inherited
      rw [reachRedirect] at inherited
      exact ⟨t, launch, p, keys, ht, active, occ, starts, reached, suspended,
        suffixTrans suffix inherited⟩
    · subst x
      obtain ⟨launch, occ, starts, reached, p, keys, suspended⟩ := h.launch _ hv unfinished _ tk
      exact ⟨v, launch, p, keys, hv, unfinished, occ, starts, reached, suspended, ⟨[], rfl⟩⟩

theorem Waiting.joining {r : StrandReach} (wait : Waiting b m st parent ids)
    (h : State c env last m) (get : m.strand? x = some st) (live : st.completed = false)
    (suffix : st.redirect <:+ r.redirect) : b.Joining m x r := by
  have ok := h.get wait.lookup
  refine ⟨st, parent, ids, get, live, wait.starter, ?_, wait.mode, ?_, wait.frames,
    fun f hf => (ok.stack.frame _ hf).live, wait.reach, wait.holding, wait.readOnly,
    wait.inherited, suffix, ?_⟩
  · rw [wait.starter]; exact wait.lookup
  · rw [← foundId get]; exact wait.listed
  · rw [← foundId get]; exact wait.copies

end Kernel.Lineage
