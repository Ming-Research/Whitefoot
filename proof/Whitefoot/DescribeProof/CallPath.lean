module

public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.OwnProofs.CallWrites

/-!
# The machines of a call in an execution (part L8)

The statements about a return name the machine that made the call as the last
one at which the caller executed a row next (`CallRow`), and the callee's end
as a later machine whose stack has the caller waiting under the callee
(`CalleeEnds`). Chapter 7's statements about a call speak of the machines its
strand reaches while it has more frames than the caller's (`ReachesAbove`).
`callee_path` gives the second from the first: between the two machines the
caller's frame waits under another (`Waits`), since a frame gets above the
caller's only by a row the caller executes, and it executed none.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof CallWrites

namespace DescribeProof

section Path

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n n₁ made : Machine P} {earlier : List (Machine P)}
  {src : StepSource} {s : StrandId} {a : ActId} {j : Nat}

/-- Strand `s` has a frame of activation `a` under its running one. -/
def Waits (m : Machine P) (s : StrandId) (a : ActId) : Prop :=
  ∃ x k A, m.strand? s = some x ∧ FrameReach.keys x = k :: A ∧ a ∈ A.map (·.1)

/-- No frame under the running one is of its activation. -/
theorem running_apart (w : FrameReach.Struct m) {x : Strand P} (mem : x ∈ m.strands) {k : FrameReach.Key}
    {A : List FrameReach.Key} (shape : FrameReach.keys x = k :: A) : k.1 ∉ A.map (·.1) := by
  have once := w.once x mem
  unfold FrameReach.owned at once
  rw [shape, List.map_cons, List.cons_append, List.nodup_cons] at once
  exact fun h => once.1 (List.mem_append_left _ h)

/-- A strand whose frame waits under another has more frames than those up to
it. -/
theorem waits_deep (w : FrameReach.Struct m) (at_ : FrameReach.At m s j a) (waits : Waits m s a) :
    FrameReach.Deep m s (j + 1) := by
  obtain ⟨x, ks, A, look, suf, len, _⟩ := at_
  obtain ⟨x', k, N, look', shape, inside⟩ := waits
  obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
  intro y hy
  obtain rfl : x = y := Option.some.inj (look.symm.trans hy)
  have size : x.frames.length = N.length + 1 := by
    have e := congrArg List.length shape
    simpa only [FrameReach.keys, List.length_map, List.length_cons] using e
  have apart := running_apart w (List.mem_of_find?_eq_some look) shape
  rw [shape] at suf
  rcases List.suffix_cons_iff.mp suf with eq | low
  · have top : a = k.1 := congrArg Prod.fst (List.cons.inj eq).1
    exact absurd (top ▸ inside) apart
  · have le := low.length_le
    rw [List.length_cons] at le
    omega

/-- A step after which a frame waits under another keeps the place it had. -/
theorem at_step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (h : FrameReach.At m s j a) (waits : Waits n s a) : FrameReach.At n s j a := by
  obtain ⟨x, ks, A, look, suf, len, calm⟩ := h
  have w := FrameReach.struct_reaches reach
  have mem := List.mem_of_find?_eq_some look
  rcases FrameReach.record reach step look with same | ⟨X, new, gone, B, found, moved⟩
  · exact ⟨x, ks, A, same, suf, len, calm⟩
  by_cases below : ((a, ks) :: A).length < (FrameReach.keys x).length
  · obtain ⟨suf', calm'⟩ := moved.turn.lower suf below
    exact ⟨X, ks, A, found, suf', len, calm'⟩
  have top : (a, ks) :: A = FrameReach.keys x := suf.eq_of_length (by
    have := suf.length_le
    omega)
  have quiet := calm top.symm
  have apart : a ∉ A.map (·.1) := running_apart w mem top.symm
  obtain ⟨X', k, N, found', shape, inside⟩ := waits
  obtain rfl : X = X' := Option.some.inj (found.symm.trans found')
  have turn := moved.turn
  clear moved
  cases turn with
  | same hk hd => exact ⟨X, ks, A, found, by rw [hk]; exact suf, len, fun _ => by rw [hd]; exact quiet⟩
  | drop hk hd =>
    rw [quiet] at hd
    cases hd
  | joined _ hk hp => exact ⟨X, ks, A, found, by rw [hk]; exact suf, len, fun _ => by rw [hp]; rfl⟩
  | push _ _ hk hK _ _ _ hp =>
    refine ⟨X, ks, A, found, ?_, len, fun _ => by rw [hp]; rfl⟩
    rw [hK, ← hk, ← top]
    exact List.suffix_append _ _
  | pop _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (top.trans hk)
    rw [hK, ← rest] at shape
    refine absurd ?_ apart
    rw [shape]
    exact List.mem_cons_of_mem _ inside
  | discard _ _ _ hK =>
    rw [hK] at shape
    cases shape
  | tail _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (top.trans hk)
    obtain ⟨_, rest'⟩ := List.cons.inj (hK.symm.trans shape)
    rw [← rest', ← rest] at inside
    exact absurd inside apart
  | link _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (top.trans hk)
    obtain ⟨_, rest'⟩ := List.cons.inj (hK.symm.trans shape)
    rw [← rest', ← rest] at inside
    exact absurd inside apart

/-- A frame that waits under another after a step did before it, where its
activation was there and executed no row by the step. -/
theorem waits_before (step : stepAt c env m src = some n) (reach : Reaches c env (Machine.start c) m)
    (there : ∃ x, m.strand? s = some x) (old : FrameStep.Allocated m a)
    (idle : ∀ g : Frame P, g.act = a → ¬ Ready m s g) (waits : Waits n s a) : Waits m s a := by
  obtain ⟨x, look⟩ := there
  obtain ⟨X', k, N, found', shape, inside⟩ := waits
  rcases FrameReach.record reach step look with same | ⟨X, new, gone, B, found, moved⟩
  · obtain rfl : x = X' := Option.some.inj (same.symm.trans found')
    exact ⟨x, k, N, look, shape, inside⟩
  obtain rfl : X = X' := Option.some.inj (found.symm.trans found')
  have live := moved.live
  have turn := moved.turn
  clear moved
  cases turn with
  | same hk => exact ⟨x, k, N, look, hk.symm.trans shape, inside⟩
  | drop hk => exact ⟨x, k, N, look, hk.symm.trans shape, inside⟩
  | joined _ hk => exact ⟨x, k, N, look, hk.symm.trans shape, inside⟩
  | push hm hp hk hK _ _ fresh =>
    have there : a ∈ (FrameReach.keys X).map (·.1) := by
      rw [shape]
      exact List.mem_cons_of_mem _ inside
    rw [hK, List.map_append, List.mem_append, List.map_cons, List.mem_cons] at there
    rcases there with first | top | low
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp first
      exact absurd (eq ▸ old) (fresh e he).1
    · exfalso
      cases hf : x.frames with
      | nil =>
        rw [FrameReach.keys, hf] at hk
        cases hk
      | cons f rest =>
        rw [FrameReach.keys, hf, List.map_cons] at hk
        have act : f.act = a := (congrArg Prod.fst (List.cons.inj hk).1).trans top.symm
        exact idle f act ⟨running_of_stepAt step, x, look, live, hp, hm, rest, hf⟩
    · exact ⟨x, _, _, look, hk, low⟩
  | pop _ _ hk hK =>
    refine ⟨x, _, _, look, hk, ?_⟩
    rw [← hK, shape]
    exact List.mem_cons_of_mem _ inside
  | discard _ _ _ hK =>
    rw [hK] at shape
    cases shape
  | tail _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (hK.symm.trans shape)
    exact ⟨x, _, _, look, hk, by rw [rest]; exact inside⟩
  | link _ _ hk hK =>
    obtain ⟨_, rest⟩ := List.cons.inj (hK.symm.trans shape)
    exact ⟨x, _, _, look, hk, by rw [rest]; exact inside⟩

/-- A strand's record and an activation once begun are there at every machine
after. -/
theorem there_step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (h : (∃ x, m.strand? s = some x) ∧ FrameStep.Allocated m a) :
    (∃ x, n.strand? s = some x) ∧ FrameStep.Allocated n a := by
  obtain ⟨⟨x, look⟩, old⟩ := h
  have rel := FrameStep.stepAt_rel (FrameReach.struct_reaches reach).inv step
  refine ⟨?_, Nat.lt_of_lt_of_le old.1 (rel.grow a.1).1, FrameStep.reservedGrow old.2 fun y => (rel.grow y).2⟩
  rcases FrameReach.record reach step look with same | ⟨X, _, _, _, found, _⟩
  · exact ⟨x, same⟩
  · exact ⟨X, found⟩

theorem there_from : ∀ (before : List (Machine P)) (m : Machine P), Execution c env (m :: before) →
    (made :: earlier) <:+ (m :: before) → (∃ x, made.strand? s = some x) ∧ FrameStep.Allocated made a →
      (∃ x, m.strand? s = some x) ∧ FrameStep.Allocated m a := by
  intro before
  induction before with
  | nil =>
    intro m _ sub h
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact h
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons m0 before ih =>
    intro m ex sub h
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact h
    · exact there_step (newest_reached older) step (ih m0 older shorter h)

theorem above_snoc {d : Nat} (path : DirectPath c env s d m n) {n' : Machine P} (step : stepAt c env n src = some n')
    (direct : Direct c env n)
    (deep : ∀ st, n'.strand? s = some st → d < st.frames.length) : DirectPath c env s d m n' := by
  induction path with
  | refl => exact .step _ _ _ src step deep direct (.refl _)
  | step m m' n t first above old _ ih => exact .step _ _ _ t first above old (ih step direct)

theorem above_append {d : Nat} (path : ReachesAbove c env s d m n) {n' : Machine P} (step : stepAt c env n src = some n')
    (deep : ∀ st, n'.strand? s = some st → d < st.frames.length) : ReachesAbove c env s d m n' := by
  induction path with
  | refl => exact .step _ _ _ src step deep (.refl _)
  | step m m' n t first above _ ih => exact .step _ _ _ t first above (ih step)

/-- The first step and the stack depths belong to this particular list
of machines. A path between the same endpoints alone would not suffice
to bound writes by the steps of this execution. -/
structure AboveIn (s : StrandId) (d : Nat) (first made : Machine P)
    (earlier whole : List (Machine P)) : Prop where
  starts : (first :: made :: earlier) <:+ whole
  deep : ∀ k l, (k :: l) <:+ whole → earlier.length + 1 < l.length → FrameReach.Deep k s d

/-- Split at the first replacement at this depth. Both halves name
positions of the recorded execution, including the installation step.
Nested replacements and steps of other strands stay in the same half. -/
theorem AboveIn.first_transfer {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty} {w : Ongoing R}
    {later : List (Machine P)}
    (segment : AboveIn w.call.strand w.call.depth n₁ made earlier (n :: later))
    (ex : Execution R.code R.env (n :: later)) (reach : R.Reached n) (first : w.At n₁) :
    w.At n ∨ ∃ u l v st k, ∃ lt : w.call.act.2 < k,
      AboveIn w.call.strand w.call.depth n₁ made earlier (u :: l) ∧ w.At u ∧
      R.StepFrom u w.call.strand st v ∧ w.Transfer u w.call.strand st k ∧
      (w.atNumber k (Nat.le_of_lt lt)).At v ∧
      AboveIn w.call.strand w.call.depth v u l (n :: later) := by
  induction later generalizing n with
  | nil =>
    have size := segment.starts.length_le
    simp only [List.length_cons, List.length_nil] at size
    omega
  | cons m before ih =>
    rcases List.suffix_cons_iff.mp segment.starts with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .inl first
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    have prior : AboveIn w.call.strand w.call.depth n₁ made earlier (m :: before) :=
      ⟨shorter, fun k l sub => segment.deep k l (sub.trans (List.suffix_cons _ _))⟩
    have here := reach.earlier (newest_reached older) (.step _ _ _ src step (.refl _))
    rcases ih prior older here with now | ⟨u, l, v, st, k, lt, pre, atU, row, moved, atV, post⟩
    · rcases now.advance here (reach.edge here.2.2.1 step) step
          (segment.deep n _ (List.suffix_refl _) shorter.length_le) with kept | ⟨s, st, k, lt, _, row, moved, atV⟩
      · exact .inl kept
      have same := moved.2.1
      subst s
      refine .inr ⟨m, before, n, st, k, lt, prior, now, row, moved, atV, List.suffix_refl _, ?_⟩
      intro z l sub len
      have size := shorter.length_le
      simp only [List.length_cons] at size
      exact segment.deep z l sub (by omega)
    · refine .inr ⟨u, l, v, st, k, lt, pre, atU, row, moved, atV,
        post.starts.trans (List.suffix_cons _ _), ?_⟩
      intro z rest sub len
      have size := pre.starts.length_le
      simp only [List.length_cons] at size
      exact segment.deep z rest sub (by omega)

/-- Only a transfer of this activation can displace it above its waiter.
Other strands and calls nested above it may transfer freely. -/
theorem AboveIn.fixed {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty} {w : Ongoing R}
    {later : List (Machine P)}
    (segment : AboveIn w.call.strand w.call.depth n₁ made earlier (n :: later))
    (ex : Execution R.code R.env (n :: later)) (reach : R.Reached n) (first : w.At n₁)
    (quiet : ∀ m l, (m :: l) <:+ (n :: later) → ∀ s st k, ¬ w.Transfer m s st k) :
    w.At n := by
  rcases segment.first_transfer ex reach first with kept | ⟨u, l, _, st, k, _, _, _, _, moved, _, post⟩
  · exact kept
  · exact (quiet u l ((List.suffix_cons _ _).trans post.starts) _ st k moved).elim

/-- Forget the indices only after locating the segment of interest. -/
theorem AboveIn.path {d : Nat} {later : List (Machine P)}
    (segment : AboveIn s d n₁ made earlier (n :: later)) (ex : Execution c env (n :: later)) :
    ReachesAbove c env s d n₁ n := by
  induction later generalizing n with
  | nil =>
    have size := segment.starts.length_le
    simp only [List.length_cons, List.length_nil] at size
    omega
  | cons m before ih =>
    rcases List.suffix_cons_iff.mp segment.starts with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have prior : AboveIn s d n₁ made earlier (m :: before) :=
      ⟨shorter, fun k l sub => segment.deep k l (sub.trans (List.suffix_cons _ _))⟩
    exact above_append (ih prior older) step (segment.deep n _ (List.suffix_refl _) shorter.length_le)

/-- A later first-ready machine inherits the same lower stack bound. -/
theorem AboveIn.from_later {d : Nat} {whole prior : List (Machine P)} {u v : Machine P}
    (segment : AboveIn s d n₁ made earlier whole) (sub : (u :: v :: prior) <:+ whole)
    (after : (n₁ :: made :: earlier) <:+ (u :: v :: prior)) : AboveIn s d u v prior whole := by
  refine ⟨sub, fun k l pos len => segment.deep k l pos ?_⟩
  have size := after.length_le
  simp only [List.length_cons] at size
  omega

/-- Specialize the recorded interval when none of its rows transfers. -/
theorem AboveIn.directPath {d : Nat} {later : List (Machine P)}
    (segment : AboveIn s d n₁ made earlier (n :: later)) (ex : Execution c env (n :: later))
    (direct : ∀ k l, (k :: l) <:+ later → Direct c env k) : DirectPath c env s d n₁ n := by
  induction later generalizing n with
  | nil =>
    have size := segment.starts.length_le
    simp only [List.length_cons, List.length_nil] at size
    omega
  | cons m before ih =>
    rcases List.suffix_cons_iff.mp segment.starts with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact .refl _
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have prior : AboveIn s d n₁ made earlier (m :: before) :=
      ⟨shorter, fun k l sub => segment.deep k l (sub.trans (List.suffix_cons _ _))⟩
    have path := ih prior older fun k l sub => direct k l (sub.trans (List.suffix_cons _ _))
    exact above_snoc path step (direct m before (List.suffix_refl _))
      (segment.deep n _ (List.suffix_refl _) shorter.length_le)

/-- From the last machine at which an activation executed a row next to a later
one at which its frame waits under another: the strand has more frames than
the activation's at every machine between. -/
theorem waiting_path : ∀ (later : List (Machine P)) (n : Machine P), Execution c env (n :: later) →
    (made :: earlier) <:+ later → (∃ x, made.strand? s = some x) ∧ FrameStep.Allocated made a →
    FrameReach.At made s j a →
    (∀ k l, (k :: l) <:+ (n :: later) → earlier.length < l.length → ∀ g : Frame P, g.act = a → ¬ Ready k s g) →
    Waits n s a →
    (∃ n₁ from_, stepAt c env made from_ = some n₁ ∧ Waits n₁ s a ∧ ReachesAbove c env s (j + 1) n₁ n ∧
      AboveIn s (j + 1) n₁ made earlier (n :: later)) ∧
      FrameReach.At n s j a := by
  intro later
  induction later with
  | nil =>
    intro n _ sub
    exact absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)
  | cons m0 before ih =>
    intro n ex sub first here idle waits
    obtain ⟨⟨from_, step⟩, older⟩ := execution_tail ex
    have reach := newest_reached older
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      refine ⟨⟨n, from_, step, waits, .refl _, List.suffix_refl _, ?_⟩, at_step reach step here waits⟩
      intro k l sub' gt
      have le := sub'.length_le
      simp only [List.length_cons] at le
      omega
    · have old := there_from before m0 older sub first
      have size : earlier.length < before.length := shorter.length_le
      have waits0 := waits_before step reach old.1 old.2 (idle m0 before (List.suffix_cons _ _) size) waits
      obtain ⟨⟨n₁, from₁, step₁, waits₁, path, prior⟩, now⟩ := ih m0 older shorter first here
        (fun k l sub' => idle k l (sub'.trans (List.suffix_cons _ _))) waits0
      have next := at_step reach step now waits
      have deep := waits_deep (FrameReach.struct_reaches (reach.tail step)) next waits
      refine ⟨⟨n₁, from₁, step₁, waits₁, above_append path step deep,
        prior.starts.trans (List.suffix_cons _ _), ?_⟩, next⟩
      intro k l sub' gt
      rcases List.suffix_cons_iff.mp sub' with eq | low
      · exact (List.cons.inj eq).1.symm ▸ deep
      · exact prior.deep k l low gt

/-- The step after which the frame a ready strand ran waits under another is
the strand's own. -/
theorem waiting_step (reach : Reaches c env (Machine.start c) made) {g : Frame P} (ready : Ready made s g)
    (step : stepAt c env made src = some n₁) (live : n₁.ended = none) (waits : Waits n₁ s g.act) :
    stepBy c env made s = some n₁ := by
  obtain ⟨_, st, running, _, _, hm, callers, hf⟩ := ready
  have changed : ¬ n₁.strand? s = made.strand? s := by
    intro same
    obtain ⟨x, k, A, look, shape, inside⟩ := waits
    rw [same] at look
    obtain rfl : st = x := Option.some.inj (running.symm.trans look)
    have top : k.1 = g.act := by
      rw [FrameReach.keys, hf, List.map_cons] at shape
      exact (congrArg Prod.fst (List.cons.inj shape).1).symm
    exact running_apart (FrameReach.struct_reaches reach) (List.mem_of_find?_eq_some running) shape (top ▸ inside)
  have own : src.concerns = s := by
    by_cases own : src.concerns = s
    · exact own
    · have := ((frameRecords C P c env made n₁ src reach step).1 s (Ne.symm own) changed).1
      rw [running] at this
      cases this
  cases src with
  | host t =>
    obtain rfl : t = s := own
    simp only [stepAt] at step
    split at step
    · simp [produceStep, running, hm] at step
    · cases step
  | terminate =>
    have e := terminate_ended step
    rw [live] at e
    cases e
  | strand t =>
    obtain rfl : t = s := own
    exact step

/-- **The machines of a call.** From `made`, the last machine at which the
activation of `g` executed a row next, to a later one at which its frame waits
under the strand's running frame: the strand steps from `made`, and has more
frames than it had there at every machine up to the later one. -/
theorem call_path {before : List (Machine P)} {g : Frame P} {st : Strand P} (ex : Execution c env (n :: before))
    (sub : (made :: earlier) <:+ before) (ready : Ready made s g) (running : made.strand? s = some st)
    (idle : ∀ k l, (k :: l) <:+ (n :: before) → earlier.length < l.length → ∀ g' : Frame P, g'.act = g.act →
      ¬ Ready k s g')
    (live : n.ended = none) (waits : Waits n s g.act) :
    ∃ n₁, stepBy c env made s = some n₁ ∧ ReachesAbove c env s st.frames.length n₁ n ∧
      AboveIn s st.frames.length n₁ made earlier (n :: before) := by
  have reach := newest_reached (execution_suffix _ made earlier ex (sub.trans (List.suffix_cons _ _)))
  have w := FrameReach.struct_reaches reach
  obtain ⟨_, st', running', _, pending, _, callers, hf⟩ := id ready
  obtain rfl : st' = st := Option.some.inj (running'.symm.trans running)
  have shape : FrameReach.keys st' = (g.act, g.children) :: callers.map FrameReach.key := by
    rw [FrameReach.keys, hf, List.map_cons]
    rfl
  have old : FrameStep.Allocated made g.act := by
    refine w.inv.acts _ (w.alive st' (List.mem_of_find?_eq_some running) _ ?_)
    unfold FrameReach.owned
    rw [shape]
    exact List.mem_append_left _ List.mem_cons_self
  have here : FrameReach.At made s callers.length g.act :=
    ⟨st', g.children, callers.map FrameReach.key, running, by rw [shape]; exact List.suffix_refl _,
      List.length_map _, fun _ => by rw [pending]; rfl⟩
  obtain ⟨⟨n₁, from_, step, waits₁, path, segment⟩, _⟩ :=
    waiting_path before n ex sub ⟨⟨st', running⟩, old⟩ here idle waits
  have live₁ : n₁.ended = none := by
    cases path with
    | refl => exact live
    | step _ _ _ _ next _ _ => exact running_of_stepAt next
  refine ⟨n₁, waiting_step reach ready step live₁ waits₁, ?_⟩
  rw [hf, List.length_cons]
  exact ⟨path, segment⟩

end Path

/-! ## The call of a body -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The machines from a call that ran a body to its callee's end. The caller's
frame is read in one activation at each of them (`kept`), a member's frame in
that of its statement and any other frame in its own. -/
theorem callee_segment {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId}
    {made n atEnd : Machine SourcePt} {earlier later : List (Machine SourcePt)} {g h below : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    {rs : List Owned} {callers : List (Frame SourcePt)}
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (returns : FrameReturns R src prior s under n later h rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = h :: below :: callers) (caller : below.act = g.act)
    (kept : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct) :
    ∃ n₁, stepBy (R.started src start received) env made s = some n₁ ∧
      ReachesAbove (R.started src start received) env s strand.frames.length n₁ n ∧
      AboveIn s strand.frames.length n₁ made earlier (n :: later) := by
  have older := execution_suffix _ n later ex (returns.before.trans (List.suffix_cons _ _))
  have sub : (made :: earlier) <:+ later := by
    refine List.suffix_of_suffix_length_le row.before ((List.suffix_cons _ _).trans returns.before) ?_
    exact after
  refine call_path older sub row.ready row.running ?_ returns.ready.1 ?_
  · intro k l sub' lt g' own now
    have there := sub'.trans returns.before
    exact row.last k l there lt g' ((kept k l there g' now own).trans row.own) now
  · refine ⟨under, FrameReach.key h, FrameReach.key below :: callers.map FrameReach.key, returns.running, ?_, ?_⟩
    · rw [FrameReach.keys, frames, List.map_cons, List.map_cons]
    · rw [List.map_cons, ← caller]
      exact List.mem_cons_self

/-- The endpoint path used by the ownership proof. -/
theorem callee_path {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made n atEnd : Machine SourcePt} {earlier later : List (Machine SourcePt)} {g h below : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    {rs : List Owned} {callers : List (Frame SourcePt)}
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (returns : FrameReturns R src prior s under n later h rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = h :: below :: callers) (caller : below.act = g.act)
    (kept : ∀ k l, (k :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready k s g' → g'.act = g.act →
      g'.readAct = g.readAct) :
    ∃ n₁, stepBy (R.started src start received) env made s = some n₁ ∧
      DirectPath (R.started src start received) env s strand.frames.length n₁ n := by
  obtain ⟨n₁, step, _, segment⟩ := callee_segment ex row returns after frames caller kept
  exact ⟨n₁, step, segment.directPath (execution_suffix _ n later ex (returns.before.trans (List.suffix_cons _ _)))
    fun k l sub => direct k l (sub.trans ((List.suffix_cons _ _).trans returns.before))⟩

end DescribeProof
end Kernel
