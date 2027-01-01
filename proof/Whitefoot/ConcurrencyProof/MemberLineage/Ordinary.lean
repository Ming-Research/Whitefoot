module

public import Whitefoot.ConcurrencyProof.MemberLineage.Advance
public import Whitefoot.ConcurrencyProof.MemberLineage.Launch
public import Whitefoot.ConcurrencyProof.MemberLineage.Access

/-! # Ordinary steps and pending work

Object, host and input counters do not affect activation numbers or
strand allocation. An ordinary step can therefore prove its new strand
sound in the old machine, then transport it across the update.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ps : List Pending}

/-- The result selected by the scheduling check in stepBy. -/
def Yields (n : Machine P) : StrandStep P → Prop
  | .next u eff => n = commit u eff
  | _ => False

structure Edit (m : Machine P) (st t : Strand P) : Prop where
  same : Continues st t
  sound : Sound m t

theorem Edit.pending (h : Sound m st) (ps : List Pending) (done : Bool)
    (wasLive : done = false → st.completed = false)
    (finished : done = true → st.frames = [])
    (draining : done = false → st.frames = [] → ∃ qs act, ps = qs ++ [.drop act])
    (ok : Queue st.origin (st.frames.map Frame.act) ps) :
    Edit m st { st with steps := st.steps + 1, pending := ps, completed := done } :=
  ⟨⟨rfl, rfl, wasLive, fun _ => rfl, rfl⟩, h.used, h.windowOwners, h.result, h.redirects, h.within, h.empty,
    h.stack, draining, finished, ok, h.host, h.atomic, h.joining⟩

theorem Edit.prependPending (h : Sound m st) {p : Pending} (work : st.pending = p :: ps)
    (keepsDrop : ∀ act, p ≠ .drop act) (new : List Pending)
    (ok : Queue st.origin (st.frames.map Frame.act) (new ++ ps)) :
    Edit m st { st with steps := st.steps + 1, pending := new ++ ps } := by
  refine Edit.pending h _ _ id h.finished ?_ ok
  intro live frames
  rcases h.pendingTail work live frames with ⟨qs, act, eq⟩ | ⟨act, eq, _⟩
  · exact ⟨new ++ qs, act, by rw [eq, List.append_assoc]⟩
  · exact (keepsDrop act eq).elim

theorem Sound.withWindows (h : Sound m st) (ws : List (ActId × List WindowExtent))
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1) :
    Sound m { st with windows := ws } :=
  ⟨h.used, owners, h.result, h.redirects, h.within, h.empty, h.stack, h.draining, h.finished,
    h.pending, h.host, h.atomic, h.joining⟩

theorem Edit.withWindows (h : Edit m st t) (ws : List (ActId × List WindowExtent))
    (owners : ∀ e ∈ ws, Owner m st.id e.1.1) :
    Edit m st { t with windows := ws } :=
  ⟨⟨h.same.id, h.same.member, h.same.completed, h.same.inheritReach, h.same.starter⟩, h.sound.withWindows ws (by rw [h.same.id]; exact owners)⟩

theorem Edit.go (h : Sound m st) (frames : st.frames = f :: fs) (next : P)
    (queue : Queue f.origin ((f :: fs).map Frame.act) ps) :
    Edit m st { st with
      steps := st.steps + 1, mode := .run, pending := ps,
      frames := { f with point := next } :: fs } := by
  have stack := h.stack
  rw [frames] at stack
  refine ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.windowOwners, h.result, h.redirects, h.within,
    h.empty, stack.point next, by simp, ?_, queue, ?_, ?_, ?_⟩
  · intro done
    have bad := h.finished done
    rw [frames] at bad
    contradiction
  all_goals intros; contradiction

theorem Edit.resume (h : Sound m st) (live : st.completed = false) (ready : st.pending = []) (next : P) :
    Edit m st (Strand.goto { st with steps := st.steps + 1, mode := .run } next) := by
  obtain ⟨f, fs, frames⟩ := h.running live ready
  have queue := h.pending
  rw [Strand.origin, frames] at queue
  unfold Strand.goto
  simp only [frames]
  exact Edit.go h frames next queue

theorem Edit.mode (h : Sound m st) (mode : Mode P)
    (host : ∀ k d writes next produced, mode = .host k d writes next produced →
    Local st.origin d ∧ (∀ p ∈ writes, Local st.origin p) ∧
    (∀ v, produced = some v → v.targets = none) ∧ st.member = false)
    (atomic : ∀ o header seen next, mode = .atomic o header seen next →
      st.member = false ∧ seen.length ≤ header.words.length)
    (joining : ∀ js cells next, mode = .joining js cells next →
      (∀ j ∈ js, Child m st.origin j) ∧ (∀ cl ∈ cells, Local st.origin cl.cell)) :
    Edit m st { st with steps := st.steps + 1, mode := mode } :=
  ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.windowOwners, h.result, h.redirects, h.within, h.empty,
    h.stack, h.draining, h.finished, h.pending, host, atomic, joining⟩

theorem Edit.atomic (h : Sound m st) (ctx : st.member = false) (o : ObjId)
    (header : Atomic) (seen : List (Held × Nat)) (next : P)
    (bound : seen.length ≤ header.words.length) :
    Edit m st { st with steps := st.steps + 1, mode := .atomic o header seen next } :=
  .mode h _ (by simp) (by
    intro _ _ _ _ eq
    cases eq
    exact ⟨ctx, bound⟩) (by simp)

theorem Edit.hold (h : Sound m st) (frames : st.frames = f :: fs)
    (holding : List ObjId) (ro : Bool) (next : P)
    (attempt : Option (GuardAttempt P)) (states : Option (List (Option Held))) (turn : Option Nat)
    (empty : st.member = true → holding = []) (queue : Queue f.origin ((f :: fs).map Frame.act) ps) :
    Edit m st { st with
      steps := st.steps + 1, mode := .run, pending := ps, holding := holding, readOnly := ro,
      attempt := attempt, waitStates := states, waitTurn := turn,
      frames := { f with point := next } :: fs } := by
  have go := (Edit.go h frames next queue).sound
  refine ⟨⟨rfl, rfl, fun e => e, ?_, rfl⟩, h.used, h.windowOwners, h.result, h.redirects, h.within, empty,
    go.stack, go.draining, go.finished, queue, go.host, go.atomic, go.joining⟩
  intro mem
  simp [Strand.reach, empty mem, h.empty mem]

theorem Turn.ordinary (d : Turn c env last m n st) (edit : Edit m st t)
    (upd : Update m n t []) (members : n.members = m.members)
    (numbers : ∀ x, (n.counts x).acts = (m.counts x).acts)
    (started : ∀ x, (n.counts x).started = (m.counts x).started)
    (roots : Roots n.store) (acts : n.store.acts = m.store.acts) (trace : Trace Any st.origin [] m n) :
    Advance c env last m n st.id := by
  have g := upd.growth (fun x => Nat.le_of_eq (numbers x).symm)
    (fun x => Nat.le_of_eq (started x).symm)
  have keep : ∀ x, Survives m n x := by
    intro _ _ _ live
    rw [acts]
    exact live
  refine d.finish upd edit.same (fun a ha => by rw [members]; exact ha)
    g roots (edit.sound.move g (fun _ => keep _)) (fun _ _ _ => keep _) (.none members) ?_
  exact ⟨[], trace, .same acts, by simp, by simp [Clear]⟩

theorem Turn.quiet (d : Turn c env last m n st) (q : Quiet Any st.origin [] m u)
    (edit : Edit m st t) {eff : List Effect}
    (eq : n = commit (u.setStrand t) eff) : Advance c env last m n st.id := by
  subst n
  have post := q.store d.state.roots
  refine d.ordinary edit ⟨?_, ?_, by simp⟩ q.members
    (fun x => congrArg Counts.acts (q.count x)) (fun x => congrArg Counts.started (q.count x))
    post.1 post.2 q.trace
  · simp only [commit, Machine.setStrand, q.strands, List.append_nil]
  · rw [edit.same.id]; exact d.present

theorem Turn.counted (d : Turn c env last m n st) (q : Quiet Any st.origin [] m u)
    (edit : Edit m st t) (counts : Counts)
    (acts : counts.acts = (u.counts st.origin).acts)
    (starts : counts.started = (u.counts st.origin).started) {eff : List Effect}
    (eq : n = commit ((u.setCounts st.origin counts).setStrand t) eff) :
    Advance c env last m n st.id := by
  subst n
  have post := q.store d.state.roots
  refine d.ordinary edit ⟨?_, ?_, by simp⟩ q.members ?_ ?_ post.1 post.2 q.trace
  · simp only [commit, Machine.setStrand, Machine.setCounts, q.strands, List.append_nil]
  · rw [edit.same.id]; exact d.present
  · intro x
    change ((u.setCounts st.origin counts).counts x).acts = _
    rw [countsSet]
    split
    · subst x; rw [acts, q.count]
    · rw [q.count]
  · intro x
    change ((u.setCounts st.origin counts).counts x).started = _
    rw [countsSet]
    split
    · subst x; rw [starts, q.count]
    · rw [q.count]

theorem Turn.pending (d : Turn c env last m n st) {p : Pending}
    (pending : st.pending = p :: ps)
    (run : Yields n (pendingStep m { st with steps := st.steps + 1, pending := ps } p)) :
    Advance c env last m n st.id := by
  have owes := d.ok.pending
  rw [pending] at owes
  have head := owes _ List.mem_cons_self
  have tail : Queue st.origin (st.frames.map Frame.act) ps := fun x hx => owes x (List.mem_cons_of_mem _ hx)
  cases p with
  | release place walk =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs release
      obtain ⟨q, safe⟩ := Quiet.releasePlace (N := Any) (stack := st.frames.map Frame.act) (o := st.origin) head release
      exact d.quiet q (.prependPending d.ok pending (by simp) _ (safe.append tail)) run
    · cases run
  | endOfLife obj dest =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs life
      obtain ⟨q, safe⟩ := Quiet.life (N := Any) (stack := st.frames.map Frame.act) (o := st.origin) head life
      exact d.quiet q (.prependPending d.ok pending (by simp) _ (safe.append tail)) run
    · cases run
  | drop act =>
    simp only [pendingStep] at run
    split at run
    · cases run
    · let b := m.emit st.id (activationEnd m act)
      let t := { st with
        steps := st.steps + 1
        pending := ps
        completed := st.completed || (st.frames.isEmpty && ps.isEmpty) }
      change n = commit ((b.dropActivation act).setStrand t) [] at run
      obtain ⟨origin, gone⟩ : act.1 = st.origin ∧ act ∉ st.frames.map Frame.act := head
      have q : Quiet Any st.origin [] m b := .emit _ _ _ (scopeKinds _ _ (.inl origin))
      have pre := q.store d.state.roots
      have upd : Update m n t [] := by
        refine ⟨?_, d.present, by simp⟩
        rw [run]
        simp only [commit, Machine.setStrand, Machine.dropActivation, Machine.dropActivations,
          q.strands, List.append_nil]
      have counts : ∀ x, n.counts x = m.counts x := by
        intro x
        rw [run]
        exact q.count x
      have growth := upd.growth (fun x => by simp [counts]) (fun x => by simp [counts])
      have members : n.members = m.members := by rw [run]; exact q.members
      have keep : ∀ a, a ≠ act → (a ∈ m.store.acts ↔ a ∈ n.store.acts) := by
        intro a ne
        rw [run]
        change _ ↔ a ∈ (b.store.dropActivation act).acts
        simp [Store.dropActivation, pre.2, ne]
      have stack : Stack n st.id st.frames := by
        refine ⟨d.ok.stack.nodup, ?_⟩
        intro f hf
        have old := d.ok.stack.frame f hf
        exact old.move growth ((keep f.act (fun eq => gone (List.mem_map.mpr ⟨f, hf, eq⟩))).mp old.live)
      have live : t.completed = false → st.completed = false := fun h => (Bool.or_eq_false_iff.mp h).1
      have done : t.completed = true → st.frames = [] := by
        simp only [t, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff]
        exact fun h => h.elim d.ok.finished And.left
      have edit : Edit m st t := by
        refine Edit.pending d.ok ps t.completed live done ?_ tail
        intro active frames
        rcases d.ok.pendingTail pending (live active) frames with prior | ⟨_, _, empty⟩
        · exact prior
        · simp [t, frames, empty] at active
      have owner : Owner m st.id act.1 := by rw [origin]; exact d.ok.owner
      refine d.finish upd edit.same (fun a ha => by rw [members]; exact ha) growth
        (by rw [run]; exact pre.1.drop act) (edit.sound.moveStack growth stack)
        (fun _ live ne => survivesPop owner d.present live.present ne keep) (.none members) ?_
      exact ⟨[], (by rw [run]; exact q.trace), .pop origin keep, by simp, by simp [Clear]⟩

end Kernel.Lineage
