import Whitefoot.ConcurrencyProof.MemberLineage.Advance
import Whitefoot.ConcurrencyProof.MemberLineage.Launch
import Whitefoot.ConcurrencyProof.MemberLineage.Access

/-! # Steps without activation changes

Object, host and input counters do not affect activation numbers or
strand allocation. An ordinary step can therefore prove its new strand
sound in the old machine, then transport it across the update.
-/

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

theorem Edit.pending (h : Sound m st) (ps : List Pending) (ok : Queue st.origin ps) :
    Edit m st { st with steps := st.steps + 1, pending := ps } :=
  ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.result, h.redirects, h.within, h.empty,
    h.stack, h.running, h.finished, ok, h.host, h.atomic, h.joining⟩

theorem Edit.go (h : Sound m st) (frames : st.frames = f :: fs) (next : P)
    (queue : Queue f.origin ps) :
    Edit m st { st with
      steps := st.steps + 1, mode := .run, pending := ps,
      frames := { f with point := next } :: fs } := by
  have stack := h.stack
  rw [frames] at stack
  refine ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.result, h.redirects, h.within,
    h.empty, stack.point next, fun _ => ⟨_, _, rfl⟩, ?_, queue, ?_, ?_, ?_⟩
  · intro done
    have bad := h.finished done
    rw [frames] at bad
    contradiction
  all_goals intros; contradiction

theorem Edit.resume (h : Sound m st) (next : P) :
    Edit m st (Strand.goto { st with steps := st.steps + 1, mode := .run } next) := by
  cases eq : st.frames with
  | nil =>
    unfold Strand.goto
    simp only [eq]
    exact ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.result, h.redirects, h.within,
      h.empty, h.stack, h.running, h.finished, h.pending, by simp, by simp, by simp⟩
  | cons f fs =>
    have queue := h.pending
    rw [Strand.origin, eq] at queue
    unfold Strand.goto
    simp only [eq]
    exact Edit.go h eq next queue

theorem Edit.mode (h : Sound m st) (mode : Mode P)
    (host : ∀ d next, mode = .host d next → Local st.origin d)
    (atomic : ∀ o header seen next, mode = .atomic o header seen next →
      st.member = false ∧ seen.length ≤ header.words.length)
    (joining : ∀ js cells next, mode = .joining js cells next →
      (∀ j ∈ js, Child m st.origin j) ∧ (∀ cl ∈ cells, Local st.origin cl.cell)) :
    Edit m st { st with steps := st.steps + 1, mode := mode } :=
  ⟨⟨rfl, rfl, fun e => e, fun _ => rfl, rfl⟩, h.used, h.result, h.redirects, h.within, h.empty,
    h.stack, h.running, h.finished, h.pending, host, atomic, joining⟩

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
    (empty : st.member = true → holding = []) (queue : Queue f.origin ps) :
    Edit m st { st with
      steps := st.steps + 1, mode := .run, pending := ps, holding := holding, readOnly := ro,
      frames := { f with point := next } :: fs } := by
  have go := (Edit.go h frames next queue).sound
  refine ⟨⟨rfl, rfl, fun e => e, ?_, rfl⟩, h.used, h.result, h.redirects, h.within, empty,
    go.stack, go.running, go.finished, queue, go.host, go.atomic, go.joining⟩
  intro mem
  simp [Strand.reach, empty mem, h.empty mem]

theorem Turn.ordinary (d : Turn c env last m n st) (edit : Edit m st t)
    (upd : Update m n t []) (members : n.members = m.members)
    (numbers : ∀ x, (n.counts x).acts = (m.counts x).acts)
    (started : ∀ x, (n.counts x).started = (m.counts x).started)
    (roots : Roots n.store) (acts : n.store.acts = m.store.acts) (trace : Trace st.origin [] m n) :
    Advance c env last m n st.id := by
  have g := upd.growth (fun x => Nat.le_of_eq (numbers x).symm)
    (fun x => Nat.le_of_eq (started x).symm)
  have keep : ∀ x, Survives m n x := by
    intro _ _ _ live
    rw [acts]
    exact live
  refine d.finish upd edit.same (fun a ha => by rw [members]; exact ha)
    g roots (edit.sound.move g (fun _ => keep _)) (fun _ _ _ => keep _) (.none members) ?_
  intro x live outside
  exact protect trace (.same acts) (by simp) (by simp [Clear]) live (d.state.used live.present) outside

theorem Turn.quiet (d : Turn c env last m n st) (q : Quiet st.origin [] m u)
    (edit : Edit m st t) {eff : List Effect}
    (eq : n = commit (u.setStrand t) eff) : Advance c env last m n st.id := by
  subst n
  have post := q.store d.state.roots
  refine d.ordinary edit ⟨?_, ?_, by simp⟩ q.members
    (fun x => congrArg Counts.acts (q.count x)) (fun x => congrArg Counts.started (q.count x))
    post.1 post.2 q.trace
  · simp only [commit, Machine.setStrand, q.strands, List.append_nil]
  · rw [edit.same.id]; exact d.present

theorem Turn.counted (d : Turn c env last m n st) (q : Quiet st.origin [] m u)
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
  have tail : Queue st.origin ps := fun x hx => owes x (List.mem_cons_of_mem _ hx)
  cases p with
  | release place walk =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs release
      obtain ⟨q, safe⟩ := Quiet.releasePlace (o := st.origin) head release
      exact d.quiet q (.pending d.ok _ (safe.append tail)) run
    · cases run
  | endOfLife obj dest =>
    simp only [pendingStep] at run
    split at run
    · rename_i u qs life
      obtain ⟨q, safe⟩ := Quiet.life (o := st.origin) head life
      exact d.quiet q (.pending d.ok _ (safe.append tail)) run
    · cases run

end Kernel.Lineage
