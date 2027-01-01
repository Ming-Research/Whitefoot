module

public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
public import Whitefoot.ConcurrencyProof.MemberLineage.Lookup
public import Whitefoot.ConcurrencyProof.MemberLineage.Access

/-! # Preserving the state when one strand steps

Old strands keep their identity. For an unfinished member the parent
cannot take the step, so the same launch still explains its suspension.
A new taken record must come with the entire launch.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P}
  {st t v : Strand P} {extra : List (Strand P)} {x : StrandId}

structure Turn (c : C) (env : Env) (last m n : Machine P) (st : Strand P) : Prop where
  state : State c env last m
  before : Reaches c env (Machine.start c) m
  run : stepBy c env m st.id = some n ∨
    (stepAt c env m (.host st.id) = some n ∧ st.mode ≠ .run)
  after : Reaches c env n last
  get : m.strand? st.id = some st
  live : st.completed = false
  clear : ∀ js cells next, st.mode = .joining js cells next → st.pending = [] → Clear m js

theorem Turn.ok (d : Turn c env last m n st) : Sound m st := d.state.get d.get

theorem Turn.present (d : Turn c env last m n st) : Present m st.id := ⟨_, d.get⟩

theorem Turn.follow (d : Turn c env last m n st) {u : Machine P} (rest : Reaches c env n u) :
    Reaches c env m u := by
  rcases d.run with strand | ⟨host, _⟩
  · exact .step _ _ _ (.strand st.id) strand rest
  · exact .step _ _ _ (.host st.id) host rest

theorem Turn.path (d : Turn c env last m n st) : PassesThrough c env last m :=
  ⟨d.before, d.follow d.after⟩

theorem Turn.rowRun (d : Turn c env last m n st) (mode : st.mode = .run) :
    stepBy c env m st.id = some n :=
  d.run.resolve_right fun h => h.2 mode

theorem Turn.taken (d : Turn c env last m n st) (mode : st.mode = .run) :
    StepTaken c env last m st.id :=
  ⟨d.before, _, d.rowRun mode, d.after⟩

theorem Turn.progress (d : Turn c env last m n st) (upd : Update m n t extra)
    (same : Continues st t) (records : ∀ a ∈ m.members, a ∈ n.members) :
    Progress m n := by
  refine ⟨?_, records, ?_⟩
  · intro x v hv
    by_cases eq : x = st.id
    · subst x
      cases Option.some.inj (d.get.symm.trans hv)
      exact ⟨t, by rw [← same.id]; exact upd.here, same⟩
    · exact ⟨v, upd.other hv (by rw [same.id]; exact eq), .refl _⟩
  · intro p get pending js cells next mode x hx active
    apply upd.other get
    rw [same.id]
    intro eq
    rw [eq, d.get] at get
    cases Option.some.inj get
    exact d.clear _ _ _ mode pending _ hx active

theorem Sound.moveStack (h : Sound m st) (g : Growth m n)
    (stack : Stack n st.id st.frames) : Sound n st := by
  refine ⟨g.reserved h.used, fun e he => g.owner (h.windowOwners e he), h.result, h.redirects, h.within, h.empty, stack, h.draining,
    h.finished, h.pending, h.host, h.atomic, ?_⟩
  intro js cells next mode
  obtain ⟨kids, targets⟩ := h.joining _ _ _ mode
  exact ⟨fun j hj => g.child (kids j hj), targets⟩

theorem Sound.move (h : Sound m st) (g : Growth m n)
    (live : st.completed = false → Survives m n st.id) : Sound n st := by
  apply h.moveStack g
  cases done : st.completed with
  | false => exact h.stack.move g (live done)
  | true =>
    rw [h.finished done]
    exact ⟨by simp, by simp⟩

theorem openOfReaches (path : Reaches c env n last) (openEnd : last.ended = none) :
    n.ended = none := by
  cases h : n.ended with
  | none => rfl
  | some _ =>
    rw [reaches_from_ended path (by simp [h]), h] at openEnd
    contradiction

theorem Progress.context (g : Progress m n) (ctx : IsContext m x) : IsContext n x := by
  obtain ⟨a, ha, member⟩ := ctx
  obtain ⟨b, hb, same⟩ := g.strand _ _ ha
  exact ⟨_, hb, same.member.trans member⟩

/-- Obligations only for newly allocated identities. An in-order batch
has new records but no new strands. A context has no new record. -/
structure Added (c : C) (env : Env) (last m n : Machine P) (st : Strand P)
    (extra : List (Strand P)) : Prop where
  strand : ∀ v ∈ extra, Sound n v ∧
    (v.member = false → st.member = false ∧ Child n st.origin v.id) ∧
    (v.member = true → ∃ k, Taken n v.id k)
  record : ∀ x k, (x, k) ∈ n.members → (x, k) ∉ m.members →
    Reserved n x ∧ (k.taken = true →
      ∃ b : MemberSite P, b.Occurs c env last ∧ b.start = n ∧ b.Starts x k ∧
        ∃ t p ids, n.strand? x = some t ∧ t.member = true ∧ Waiting b n t p ids)

theorem Added.none (eq : n.members = m.members) : Added c env last m n st [] := by
  refine ⟨by simp, ?_⟩
  intro x k new old
  exact False.elim (old (eq ▸ new))

theorem Turn.finish (d : Turn c env last m n st) (upd : Update m n t extra)
    (same : Continues st t) (records : ∀ a ∈ m.members, a ∈ n.members)
    (growth : Growth m n) (roots : Roots n.store) (sound : Sound n t)
    (keep : ∀ x, Active m x → x ≠ st.id → Survives m n x)
    (added : Added c env last m n st extra)
    (locality : ∃ ids, Trace Any st.origin ids m n ∧ Changes m n st.origin ids ∧
      (∀ x ∈ ids, Child m st.origin x) ∧ Clear m ids) :
    Advance c env last m n st.id := by
  have g := d.progress upd same records
  have old : ∀ v : Strand P, n.strand? v.id = some v → v ∉ extra →
      ∃ a, m.strand? v.id = some a ∧ Continues a v := by
    intro v hv prev
    rcases upd.classify hv with rfl | ⟨ha, _⟩ | mem
    · exact ⟨st, by rw [same.id]; exact d.get, same⟩
    · exact ⟨v, ha, .refl _⟩
    · contradiction
  refine ⟨g, growth, ?_, ?_, ⟨st, d.get, d.live, d.clear⟩, ?_, ?_⟩
  · refine ⟨roots, fun o => Nat.lt_of_lt_of_le (d.state.positive o) (growth.numbers o),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases upd.classify hv with rfl | ⟨before, ne⟩ | mem
      · exact sound
      · exact (d.state.get before).move growth (fun live =>
          keep _ ⟨_, before, live⟩ (by rw [← same.id]; exact ne))
      · exact (added.strand _ mem).1
    · intro x k hx
      by_cases earlier : (x, k) ∈ m.members
      · exact growth.reserved (d.state.records x k earlier)
      · exact (added.record x k hx earlier).1
    · intro x k tk
      by_cases earlier : (x, k) ∈ m.members
      · obtain ⟨v, hv, mem⟩ := d.state.taken x k ⟨earlier, tk.2⟩
        obtain ⟨a, ha, ct⟩ := g.strand _ _ hv
        exact ⟨a, ha, ct.member.trans mem⟩
      · obtain ⟨_, _, _, _, a, _, _, ha, mem, _⟩ := (added.record x k tk.1 earlier).2 tk.2
        exact ⟨a, ha, mem⟩
    · intro v hv mem
      by_cases fresh : v ∈ extra
      · exact (added.strand _ fresh).2.2 mem
      obtain ⟨a, ha, ct⟩ := old _ hv fresh
      obtain ⟨k, tk⟩ := d.state.marked _ (lookupSelf ha) (ct.member.symm.trans mem)
      rw [ct.id]
      exact ⟨k, records _ tk.1, tk.2⟩
    · intro v hv ctx x hx pre
      by_cases fresh : v ∈ extra
      · obtain ⟨starter, child⟩ := (added.strand _ fresh).2.1 ctx
        rcases child.parent (growth.owner d.ok.owner) hx pre with above | rfl
        · have was := growth.old _ (d.ok.used.above above) hx
          exact g.context (d.state.contexts _ d.get starter x was above)
        · exact ⟨_, hv, ctx⟩
      obtain ⟨a, ha, ct⟩ := old _ hv fresh
      rw [ct.id] at pre
      have was := growth.old _ ((d.state.get ha).used.above pre) hx
      exact g.context (d.state.contexts _ (lookupSelf ha) (ct.member.symm.trans ctx) x was pre)
    · intro v hv live k tk
      by_cases earlier : (v.id, k) ∈ m.members
      · obtain ⟨a, ha, mem⟩ := d.state.taken _ _ ⟨earlier, tk.2⟩
        obtain ⟨w, hw, ct⟩ := g.strand _ _ ha
        cases Option.some.inj (hv.symm.trans hw)
        have prior : Taken m a.id k := by rw [foundId ha]; exact ⟨earlier, tk.2⟩
        obtain ⟨b, occ, starts, path, p, js, wait⟩ :=
          d.state.launch a (lookupSelf ha) (ct.completed live) k prior
        exact ⟨b, occ, by rw [ct.id]; exact starts,
          append path (d.follow (.refl _)), p, js,
          wait.move g (lookupSelf ha) (ct.completed live) mem ct⟩
      · obtain ⟨b, occ, eq, starts, a, p, js, ha, _, wait⟩ :=
          (added.record _ _ tk.1 earlier).2 tk.2
        cases Option.some.inj (hv.symm.trans ha)
        exact ⟨b, occ, starts, by rw [eq]; exact .refl _, p, js, wait⟩
  · intro x k tk fresh
    obtain ⟨b, occ, eq, starts, _⟩ := (added.record _ _ tk.1 fresh).2 tk.2
    exact ⟨b, occ, eq, starts⟩
  · unfold Machine.originOf
    rw [d.get]
    obtain ⟨ids, trace, changes, children, done⟩ := locality
    exact fun x live outside =>
      protect trace changes children done live (d.state.used live.present) outside
  · unfold Machine.originOf
    rw [d.get]
    exact locality

end Kernel.Lineage
