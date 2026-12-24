import Whitefoot.ConcurrencyProof.SerialRows
import Whitefoot.ConcurrencyProof.SerialCalls
import Whitefoot.ConcurrencyProof.SerialPending
import Whitefoot.ConcurrencyProof.SerialLaunch
import Whitefoot.ConcurrencyProof.SerialOthers
import Whitefoot.ConcurrencyProof.SerialBack
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.WalkChoice

/-!
# A serial execution gives the in-order result

`serialMatchesInOrder_of` proves `SerialMatchesInOrder`, piece 1 of the
simulation, from the seven parts between two adjacent levels of nesting
(`SerialLevels.lean`). One level is an induction on the execution
(`Levels.descend`, `Levels.ascend`); all levels, an induction on `L`: down from the permitted choice for (b), up from the choice that
overlaps nothing for (a). `Env.below env 0` is `env.inOrder`, and a finite
execution under `env` is one under `Env.below env B` where every origin it
reached is shorter than `B` (`Levels.Shallow`).
-/

namespace Kernel
namespace Levels

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {a b m n m' n' : Machine P}

theorem trans (h : SerialReaches c env a b) (j : SerialReaches c env b n) : SerialReaches c env a n := by
  induction h with
  | refl => exact j
  | step m m' m'' s late first _ ih => exact .step m m' n s late first (ih j)

theorem single {s : StepSource} (late : ¬ AfterIncomplete m (m.originOf s.concerns))
    (step : stepAt c env m s = some n) : SerialReaches c env m n :=
  .step m n n s late step (.refl n)

/-! ## Two choices that agree at a step's origin -/

theorem rowStep_level {g : StrandId → Nat → Bool} {st : Strand P}
    (h : ∀ f fs, st.frames = f :: fs → ∀ k, env.overlap f.origin k = g f.origin k) :
    rowStep c env m st = rowStep c { env with overlap := g } m st := by
  cases hf : st.frames with
  | nil => simp [rowStep, hf]
  | cons f fs =>
    cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck why => simp [rowStep, hf, hr]
    | ok store evs ctl =>
      simp only [rowStep, hf, hr]
      cases ctl with
      | overlap ms cells next => exact applyControl_overlap (h f fs hf _)
      | _ => rfl

theorem stepStrand_level {g : StrandId → Nat → Bool} {s : StrandId}
    (h : ∀ st, m.strand? s = some st → ∀ k, env.overlap st.origin k = g st.origin k) :
    stepStrand c env m s = stepStrand c { env with overlap := g } m s := by
  have room : m.exhausted { env with overlap := g } = m.exhausted env := rfl
  cases he : m.ended with
  | some _ => simp [stepStrand, he]
  | none =>
    cases hs : m.strand? s with
    | none => simp [stepStrand, he, hs]
    | some st =>
      cases hc : st.completed with
      | true => simp [stepStrand, he, hs, hc]
      | false =>
        cases hx : m.exhausted env with
        | true => simp [stepStrand, he, hs, hc, hx, room]
        | false =>
          cases hp : st.pending with
          | cons p ps => simp [stepStrand, he, hs, hc, hx, room, hp]
          | nil =>
            cases hm : st.mode with
            | run =>
              simp only [stepStrand, he, hs, hc, hx, room, hp, hm, Bool.false_eq_true, ite_false]
              refine rowStep_level fun f fs hf k => ?_
              have at' : st.origin = f.origin := by
                have hf' : st.frames = f :: fs := hf
                simp [Strand.origin, hf']
              rw [← at']
              exact h st hs k
            | joining _ _ _ => simp [stepStrand, he, hs, hc, hx, room, hp, hm]
            | host _ _ _ _ _ => simp [stepStrand, he, hs, hc, hx, room, hp, hm]
            | atomic _ _ _ _ => simp [stepStrand, he, hs, hc, hx, room, hp, hm]

/-- Two environments that differ only in the choice, and agree on it at the
origin a source's strand runs in, allow the same step of the source. -/
theorem stepAt_level {g : StrandId → Nat → Bool} {s : StepSource}
    (h : ∀ st, m.strand? s.concerns = some st → ∀ k, env.overlap st.origin k = g st.origin k) :
    stepAt c env m s = stepAt c { env with overlap := g } m s := by
  cases s with
  | strand t =>
    have e := stepStrand_level (c := c) (g := g) (s := t) h
    show stepBy c env m t = stepBy c { env with overlap := g } m t
    unfold stepBy
    rw [e]
    rfl
  | host t => rfl
  | terminate => rfl

/-! ## The origins a finite execution reached are bounded -/

/-- Every origin that started a strand is shorter than `B - 1`, so every
origin a strand or a frame has is shorter than `B`. -/
def Shallow (B : Nat) (m : Machine P) : Prop :=
  0 < B ∧ ∀ o, (m.counts o).started ≠ 0 → o.length + 1 < B

theorem shallow_exists (m : Machine P) : ∃ B, Shallow B m := by
  have bound : ∀ l : List (StrandId × Counts), ∃ B, 0 < B ∧ ∀ x ∈ l, x.1.length + 1 < B := by
    intro l
    induction l with
    | nil => exact ⟨1, Nat.one_pos, by simp⟩
    | cons x xs ih =>
      obtain ⟨B, pos, hB⟩ := ih
      refine ⟨B + x.1.length + 2, by omega, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hB y hy
        omega
  obtain ⟨B, pos, hB⟩ := bound m.origins
  refine ⟨B, pos, ?_⟩
  intro o ne
  unfold Machine.counts at ne
  cases hf : m.origins.find? (·.1 == o) with
  | none => simp [hf] at ne
  | some e =>
    have key : e.1 = o := by simpa using List.find?_some hf
    rw [← key]
    exact hB e (List.mem_of_find?_eq_some hf)

theorem Shallow.of_counts {B : Nat} (h : Shallow B n) (e : ∀ o, m.counts o = n.counts o) : Shallow B m :=
  ⟨h.1, fun o ne => h.2 o (by rw [← e]; exact ne)⟩

theorem Shallow.back {B : Nat} (path : Reaches c env m n) (inv : FrameStep.Inv m) (h : Shallow B n) :
    Shallow B m := by
  induction path with
  | refl => exact h
  | step m m' m'' s first _ ih =>
    have rel := FrameStep.stepAt_rel inv first
    obtain ⟨pos, short⟩ := ih rel.now h
    refine ⟨pos, fun o ne => short o ?_⟩
    have := (rel.grow o).2
    omega

theorem Shallow.origin {B : Nat} (h : Shallow B m) (inv : FrameStep.Inv m) {s : StrandId} {st : Strand P}
    (found : m.strand? s = some st) : st.origin.length < B := by
  have used := inv.origin found
  have e : m.originOf s = st.origin := by simp [Machine.originOf, found]
  rw [e] at used
  rcases List.eq_nil_or_concat st.origin with nil | ⟨init, i, last⟩
  · rw [nil]
    exact h.1
  · simp only [List.concat_eq_append] at last
    have lt := used init i (by rw [last]; exact List.prefix_refl _)
    have short := h.2 init (by omega)
    rw [last]
    simpa using short

theorem Shallow.step {B : Nat} {g : StrandId → Nat → Bool} (h : Shallow B m) (inv : FrameStep.Inv m)
    (agree : ∀ o k, o.length < B → env.overlap o k = g o k) (s : StepSource) :
    stepAt c env m s = stepAt c { env with overlap := g } m s :=
  stepAt_level fun _ found k => agree _ k (h.origin inv found)

/-- A serial execution is one under every choice that agrees at the origins
shorter than a bound of those it reached. -/
theorem Shallow.serial {B : Nat} {g : StrandId → Nat → Bool} (path : SerialReaches c env m n)
    (inv : FrameStep.Inv m) (h : Shallow B n)
    (agree : ∀ o k, o.length < B → env.overlap o k = g o k) :
    SerialReaches c { env with overlap := g } m n := by
  induction path with
  | refl => exact .refl _
  | step m m' m'' s late first rest ih =>
    have here := Shallow.back (.step m m' m'' s first rest.reaches) inv h
    exact .step m m' m'' s late (by rw [← here.step inv agree s]; exact first)
      (ih (FrameStep.stepAt_rel inv first).now h)

theorem below_agrees {B : Nat} (o : StrandId) (k : Nat) (h : o.length < B) :
    env.overlap o k = (env.below B).overlap o k := by
  simp [Env.below, h]

theorem below_zero : env.below 0 = env.inOrder := by
  simp [Env.below, Env.inOrder]

/-! ## An execution that overlaps nothing takes no site -/

theorem untaken_from (none : ∀ o k, env.overlap o k = false) (path : Reaches c env m n)
    (reached : Reaches c env (Machine.start c) m) (valid : Launch.Valid m)
    (h : ∀ x ∈ m.members, x.2.taken = false) : ∀ x ∈ n.members, x.2.taken = false := by
  induction path with
  | refl => exact h
  | step m m' m'' s first _ ih =>
    refine ih (reached.tail first) (Launch.progressAt valid first).1 ?_
    rintro ⟨z, key⟩ mem
    cases s with
    | strand s =>
      cases taken : key.taken with
      | false => rfl
      | true =>
        by_cases old : (z, key) ∈ m.members
        · have := h _ old
          simp [taken] at this
        · obtain ⟨_, site, occurs, _⟩ :=
            (Launch.progress valid first).birth z key mem old taken m' reached (.refl _)
          have chosen := occurs.2.2.2.2.2.2.1
          rw [none] at chosen
          cases chosen
    | host t =>
      rw [Birth.host_members first] at mem
      exact h _ mem
    | terminate =>
      rw [Birth.terminate_members first] at mem
      exact h _ mem

theorem untaken (path : Reaches c env.inOrder (Machine.start c) m) : ∀ x ∈ m.members, x.2.taken = false :=
  untaken_from (fun _ _ => rfl) path (.refl _) (Launch.initial c) (by simp [Machine.start, Machine.startAt])

theorem not_late (h : ∀ x ∈ m.members, x.2.taken = false) (x : StrandId) : ¬ AfterIncomplete m x := by
  rintro ⟨k, ⟨y, _, mem⟩, taken, _⟩
  have := h _ mem
  simp [taken] at this

theorem inOrder_serial_from (path : Reaches c env.inOrder m n)
    (reached : Reaches c env.inOrder (Machine.start c) m) : SerialReaches c env.inOrder m n := by
  induction path with
  | refl => exact .refl _
  | step m m' m'' s first _ ih =>
    exact .step m m' m'' s (not_late (untaken reached) _) first (ih (reached.tail first))

/-! ## One level -/

section
variable {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}

theorem start_pair (c : C) (env : Env) (T : Place → Owned → Prop) (L : Nat) :
    LevelPair (P := P) c env T L (Machine.start c) (Machine.start c) := by
  refine ⟨.refl _, .refl _, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
    [], List.nodup_nil, by simp, ?_, by simp, ?_⟩
  · intro st _ z member
    simp [Machine.levelMember, Machine.start, Machine.startAt] at member
  · exact ⟨fun _ => .nil, fun _ => .nil,
      fun _ member => by simp [Machine.levelMember, Machine.start, Machine.startAt] at member,
      fun _ _ => .nil, fun _ => by simp [Machine.start, Machine.startAt]⟩

/-- Six of the parts, which give a serial step above a serial execution
below. -/
structure Down : Prop where
  rows : SerialRows
  calls : SerialCalls
  pending : SerialPending
  launch : SerialLaunch
  join : SerialJoin
  others : SerialOthers

/-- A source whose step is a join is a strand at a ready join. -/
theorem join_ready {s : StepSource} (kind : serialKind c n s = .join) (step : stepAt c env n s = some n') :
    ∃ t, s = .strand t ∧ n.JoinReady t := by
  cases s with
  | host _ => cases kind
  | terminate => cases kind
  | strand t =>
    refine ⟨t, rfl, ?_⟩
    obtain ⟨u, e, took⟩ : ∃ u e, stepStrand c env n t = .next u e := by
      change stepBy c env n t = some n' at step
      unfold stepBy at step
      split at step
      · exact ⟨_, _, by assumption⟩
      · cases step
    cases ended : n.ended with
    | some _ => simp [stepStrand, ended] at took
    | none =>
      cases found : n.strand? t with
      | none => simp [stepStrand, ended, found] at took
      | some st =>
        cases done : st.completed with
        | true => simp [stepStrand, ended, found, done] at took
        | false =>
          cases spent : n.exhausted env with
          | true => simp [stepStrand, ended, found, done, spent] at took
          | false =>
            cases owed : st.pending with
            | cons p ps => simp [serialKind, found, owed] at kind
            | nil =>
              cases mode : st.mode with
              | run =>
                cases frames : st.frames with
                | nil => simp [serialKind, found, owed, mode, frames] at kind
                | cons f fs =>
                  exfalso
                  simp only [serialKind, found, owed, mode, frames, List.isEmpty_nil, Bool.not_true,
                    Bool.false_eq_true, ite_false] at kind
                  split at kind
                  · rename_i ctl _
                    cases ctl <;> cases kind
                  · cases kind
              | host _ _ _ _ _ => simp [serialKind, found, owed, mode] at kind
              | atomic _ _ _ _ => simp [serialKind, found, owed, mode] at kind
              | joining ids cells next =>
                refine ⟨ended, st, ids, cells, next, found, done, owed, mode, ?_⟩
                cases wait : waitingAtJoin n ids with
                | none => rfl
                | some _ =>
                  simp [stepStrand, ended, found, done, spent, owed, mode, wait] at took

theorem Down.step (d : Down) (facts : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    {s : StepSource} (late : ¬ AfterIncomplete n (n.originOf s.concerns))
    (step : stepAt c (env.below (L + 1)) n s = some n') :
    ∃ m', SerialReaches c (env.below L) m m' ∧ LevelRelated c env T L m' n' := by
  have one : ∀ kind, SerialStepsMatch kind → serialKind c n s = kind →
      ∃ m', SerialReaches c (env.below L) m m' ∧ LevelRelated c env T L m' n' := by
    intro kind part is
    obtain ⟨late', m', step', related⟩ :=
      (part C P Q c env J T L m n facts pair).1 s n' late is step
    exact ⟨m', single late' step', related⟩
  cases kind : serialKind c n s with
  | rows => exact one _ d.rows kind
  | calls => exact one _ d.calls kind
  | owed => exact one _ d.pending kind
  | launch => exact one _ d.launch kind
  | others => exact one _ d.others kind
  | join =>
    obtain ⟨t, rfl, ready⟩ := join_ready kind step
    have parts := d.join C P Q c env J T L m n facts pair
    by_cases waits : m.AtJoin t
    · obtain ⟨late', m', step', related⟩ := parts.2 t n' late kind step waits
      exact ⟨m', single (s := .strand t) late' step', related⟩
    · obtain ⟨_, u, step', related⟩ := parts.1 t ready waits
      cases step.symm.trans step'
      exact ⟨m, .refl _, related⟩

theorem descend_from (d : Down) (facts : ChoiceFaithful (P := P) c env J T)
    (path : SerialReaches c (env.below (L + 1)) a b) :
    ∀ m, LevelPair c env T L m a → ∃ m', LevelPair c env T L m' b := by
  induction path with
  | refl => exact fun m pair => ⟨m, pair⟩
  | step n n' n'' s late first _ ih =>
    intro m pair
    obtain ⟨m', below, related⟩ := d.step facts pair late first
    exact ih m' ⟨trans pair.inside below, trans pair.outside (single late first), related⟩

theorem descend (d : Down) (facts : ChoiceFaithful (P := P) c env J T)
    (path : SerialReaches c (env.below (L + 1)) (Machine.start c) n) : ∃ m, LevelPair c env T L m n :=
  descend_from d facts path _ (start_pair c env T L)

/-- What `SerialBack` gives of one pair. -/
abbrev Back (c : C) (env : Env) (T : Place → Owned → Prop) (L : Nat) : Prop :=
  ∀ m n : Machine P, LevelPair c env T L m n →
    (∀ (s : StepSource) (m' : Machine P), ¬ AfterIncomplete m (m.originOf s.concerns) →
      stepAt c (env.below L) m s = some m' →
      ∃ n', SerialReaches c (env.below (L + 1)) n n' ∧ LevelRelated c env T L m' n' ∧
        (n'.ended ≠ none → ∀ t, ¬ SiteReady L n' t)) ∧
    (Final c (env.below L) m → MembersReturned m → (n.ended ≠ none → ∀ t, ¬ SiteReady L n t) →
      ∃ n', SerialReaches c (env.below (L + 1)) n n' ∧ LevelRelated c env T L m n' ∧
        Final c (env.below (L + 1)) n' ∧ MembersReturned n' ∧ SameStore m.store n'.store) ∧
    (NoSerialStep c (env.below (L + 1)) n n →
      NoSerialStep c (env.below L) m m ∧
      (∀ o, (∀ st ∈ n.strands, o ∉ st.holding) →
        (∀ st ∈ m.strands, o ∉ st.holding) ∧ m.store.root? (.state o) = n.store.root? (.state o)) ∧
      (n.Settled → m.Settled ∧ SameStore m.store n.store))

theorem ascend_from (back : Back (P := P) c env T L) (path : SerialReaches c (env.below L) a b) :
    ∀ n, LevelPair c env T L a n → (n.ended ≠ none → ∀ t, ¬ SiteReady L n t) →
      ∃ n', LevelPair c env T L b n' ∧ (n'.ended ≠ none → ∀ t, ¬ SiteReady L n' t) := by
  induction path with
  | refl => exact fun n pair joined => ⟨n, pair, joined⟩
  | step m m' m'' s late first _ ih =>
    intro n pair _
    obtain ⟨n', above, related, joined⟩ := (back m n pair).1 s m' late first
    exact ih n' ⟨trans pair.inside (single late first), trans pair.outside above, related⟩ joined

/-- A final machine of the level below whose members all returned gives one
of the level above with the same store, end and history. -/
theorem ascend (back : Back (P := P) c env T L) (path : SerialReaches c (env.below L) (Machine.start c) m)
    (final : Final c (env.below L) m) (returned : MembersReturned m) :
    ∃ n, SerialReaches c (env.below (L + 1)) (Machine.start c) n ∧ Final c (env.below (L + 1)) n ∧
      MembersReturned n ∧ SameStore m.store n.store ∧ m.LevelShared n := by
  obtain ⟨n, pair, joined⟩ := ascend_from back path _ (start_pair c env T L) fun ne => absurd rfl ne
  obtain ⟨n', above, related, final', returned', same⟩ := (back m n pair).2.1 final returned joined
  exact ⟨n', trans pair.outside above, final', returned', same, related.1⟩

/-! ## Every level -/

/-- What (b) says between the choice that overlaps nothing and level `L`. -/
theorem descend_all (d : Down) (back : ∀ L, Back (P := P) c env T L)
    (facts : ChoiceFaithful (P := P) c env J T) :
    ∀ (L : Nat) (n : Machine P), SerialReaches c (env.below L) (Machine.start c) n →
      ∃ m, SerialReaches c (env.below 0) (Machine.start c) m ∧ m.ended = n.ended ∧
        (history m.trace).map Event.proj = (history n.trace).map Event.proj ∧
        (NoSerialStep c (env.below L) n n → NoSerialStep c (env.below 0) m m ∧
          (∀ o, (∀ st ∈ n.strands, o ∉ st.holding) →
            (∀ st ∈ m.strands, o ∉ st.holding) ∧ m.store.root? (.state o) = n.store.root? (.state o)) ∧
          (n.Settled → m.Settled ∧ SameStore m.store n.store))
  | 0, n, path => ⟨n, path, rfl, rfl, fun none => ⟨none, fun _ free => ⟨free, rfl⟩, fun s => ⟨s, fun _ => rfl⟩⟩⟩
  | L + 1, n, path => by
    obtain ⟨u, pair⟩ := descend d facts path
    obtain ⟨m, low, ended, shown, rest⟩ := descend_all d back facts L u pair.inside
    have shared := pair.related.1
    refine ⟨m, low, ended.trans shared.ended.1, shown.trans shared.history, fun none => ?_⟩
    obtain ⟨none', free, settled⟩ := (back L u n pair).2.2 none
    obtain ⟨none'', free', settled'⟩ := rest none'
    refine ⟨none'', fun o unheld => ?_, fun s => ?_⟩
    · obtain ⟨here, eq⟩ := free o unheld
      obtain ⟨there, eq'⟩ := free' o here
      exact ⟨there, eq'.trans eq⟩
    · obtain ⟨here, same⟩ := settled s
      obtain ⟨there, same'⟩ := settled' here
      exact ⟨there, fun r => (same' r).trans (same r)⟩

/-- What (a) says between the choice that overlaps nothing and level `L`. -/
theorem ascend_all (back : ∀ L, Back (P := P) c env T L)
    (path : SerialReaches c (env.below 0) (Machine.start c) m)
    (final : Final c (env.below 0) m) (returned : MembersReturned m) :
    ∀ L, ∃ n, SerialReaches c (env.below L) (Machine.start c) n ∧ Final c (env.below L) n ∧
      MembersReturned n ∧ SameStore m.store n.store ∧ n.ended = m.ended ∧
      (history m.trace).map Event.proj = (history n.trace).map Event.proj ∧ ∀ o, n.counts o = m.counts o
  | 0 => ⟨m, path, final, returned, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  | L + 1 => by
    obtain ⟨u, path', final', returned', same, ended, shown, counts⟩ := ascend_all back path final returned L
    obtain ⟨n, above, last, back', same', shared⟩ := ascend (back L) path' final' returned'
    exact ⟨n, above, last, back', fun r => (same r).trans (same' r), shared.ended.1.symm.trans ended,
      shown.trans shared.history, fun o => (shared.counts o).symm.trans (counts o)⟩

end

end Levels

open Levels in
/-- Piece 1 of the simulation, from the seven parts between two adjacent
levels. -/
theorem serialMatchesInOrder_of (rows : SerialRows) (calls : SerialCalls) (pending : SerialPending)
    (launch : SerialLaunch) (join : SerialJoin) (others : SerialOthers) (backward : SerialBack) :
    SerialMatchesInOrder := by
  intro C P Q _ c env J T facts
  have back : ∀ L, Back (P := P) c env T L := fun L m n pair =>
    backward rows calls pending launch join others C P Q c env J T L m n facts pair
  have start : FrameStep.Inv (Machine.start c : Machine P) := FrameStep.inv_start c
  refine ⟨fun m path final returned => ?_, fun n path _ => ?_⟩
  · obtain ⟨B, short⟩ := shallow_exists m
    have low : SerialReaches c (env.below 0) (Machine.start c) m := by
      rw [below_zero]
      exact inOrder_serial_from path (.refl _)
    obtain ⟨n, above, last, _, same, ended, shown, counts⟩ :=
      ascend_all back low (by rw [below_zero]; exact final) returned B
    have short' : Shallow B n := short.of_counts counts
    have whole : { env.below B with overlap := env.overlap } = env := rfl
    have agree : ∀ o k, o.length < B → (env.below B).overlap o k = env.overlap o k :=
      fun o k h => (below_agrees o k h).symm
    have path' := Shallow.serial (g := env.overlap) above start short' agree
    rw [whole] at path'
    refine ⟨n, path', fun s => ?_, same, ended, shown⟩
    have inv := FrameStep.inv_reaches above.reaches start
    have e := short'.step (c := c) (g := env.overlap) inv agree s
    rw [whole] at e
    rw [← e]
    exact last s
  · obtain ⟨B, short⟩ := shallow_exists n
    have path' : SerialReaches c (env.below B) (Machine.start c) n :=
      Shallow.serial path start short below_agrees
    obtain ⟨m, low, ended, shown, rest⟩ :=
      descend_all ⟨rows, calls, pending, launch, join, others⟩ back facts B n path'
    rw [below_zero] at low rest
    refine ⟨m, low.reaches, ended, shown.symm, fun none => ?_⟩
    have inv := FrameStep.inv_reaches path.reaches start
    have none' : NoSerialStep c (env.below B) n n := fun s late => by
      have e : stepAt c env n s = stepAt c (env.below B) n s := short.step inv below_agrees s
      rw [← e]
      exact none s late
    obtain ⟨stopped, free, settled⟩ := rest none'
    exact ⟨fun s => stopped s (not_late (untaken low.reaches) _), fun o unheld => (free o unheld).2,
      fun s r => ((settled s).2 r).symm⟩

end Kernel
