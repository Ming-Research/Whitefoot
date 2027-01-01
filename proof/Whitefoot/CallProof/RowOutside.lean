module

public import Whitefoot.CallProof.Kept
public import Whitefoot.CallProof.RowSources
public import Whitefoot.ConcurrencyProof.HeldApart
public import Whitefoot.ConcurrencyProof.OwedReceivers
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.CallProof.RowPlaces

/-!
# No write from outside reaches the storage of a row [EFF-5, WAIT-3, SHARE-2]

`untouched` proves `RowUntouchedFromOutside` of an execution that took no
permission to overlap the members of a run. From the turn an activation first
runs a row, a strand with a frame begun from it runs one (`Sorted`): what began
beside it, the members of a run in order before it, has ended. So a write made
for another activation is made on a strand that a started context separates from
the activation's (`standing_of`). A binding a parameter refers to is on the
activation's side of each context, and each access of a binding is on the side
of the strand that makes it. The state of an object that a parameter refers to
is held by the activation's strand (`PassedStatesHeldAt`), and one statement
holds it at a time.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Lineage StrandOrder StrandTrace HeldLive

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {ms : Nat → Machine P} {p : Nat} {A : ActId}

/-! ## The activation a strand's next step is made for -/

omit [Code C P] in
theorem framed_cons {y : Strand P} {f : Frame P} {rest : List (Frame P)} (frames : y.frames = f :: rest) :
    framed y = f.act :: rest.map (·.act) := by
  unfold framed FrameReach.keys
  rw [frames]
  simp [FrameReach.key]

omit [Code C P] in
theorem actor_cases {y : Strand P} {a : ActId} (act : y.actor = some a) :
    a ∈ FrameReach.drops y.pending ∨ ∃ l, framed y = a :: l := by
  have found : ∀ ps : List Pending, (∃ b, ps.findSome? Pending.retires = some b ∧ b ∈ FrameReach.drops ps) ∨
      ps.findSome? Pending.retires = none := by
    intro ps
    induction ps with
    | nil => exact .inr rfl
    | cons o ps ih =>
      cases o with
      | drop b => exact .inl ⟨b, rfl, show b ∈ b :: FrameReach.drops ps from List.mem_cons_self⟩
      | _ => exact ih
  rcases found y.pending with ⟨b, e, mem⟩ | e
  · have is : y.actor = some b := by
      unfold Strand.actor
      rw [e]
      rfl
    obtain rfl := Option.some.inj (is.symm.trans act)
    exact .inl mem
  · unfold Strand.actor at act
    rw [e, Option.none_or] at act
    cases frames : y.frames with
    | nil =>
      rw [frames] at act
      cases act
    | cons f rest =>
      rw [frames] at act
      obtain rfl : f.act = a := Option.some.inj act
      exact .inr ⟨_, framed_cons frames⟩

/-- What a strand owes the end of ran on it, and where the strand still has a
frame, one was begun from it: the activation a self-tail transfer began. -/
structure Retiring (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (y : Strand P) : Prop where
  ran : ∀ d ∈ FrameReach.drops y.pending, Ran c env ms t y.id d
  next : ∀ d ∈ FrameReach.drops y.pending, framed y ≠ [] → ∃ b ∈ framed y, BegunFrom c env ms t d b

theorem retiring (run : RunTo c env ms p) : ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, Retiring c env ms t y := by
  intro t
  induction t with
  | zero =>
    intro _ y hy
    rw [run.1] at hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | succ t ih =>
    intro upto y hy
    have less : t < p := upto
    have old := ih (Nat.le_of_lt less)
    have le : t ≤ t + 1 := Nat.le_succ t
    have reach := run.started (Nat.le_of_lt less)
    have w := FrameReach.struct_reaches reach
    obtain ⟨src, step⟩ := run.2 t less
    have stays : y ∈ (ms t).strands → Retiring c env ms (t + 1) y := fun was =>
      ⟨fun d hd => ((old y was).ran d hd).mono le, fun d hd has =>
        let ⟨b, hb, from_⟩ := (old y was).next d hd has
        ⟨b, hb, from_.mono le⟩⟩
    have quiet : FrameReach.drops y.pending = [] → Retiring c env ms (t + 1) y := fun none_ =>
      ⟨fun d hd => absurd (none_ ▸ hd) List.not_mem_nil, fun d hd => absurd (none_ ▸ hd) List.not_mem_nil⟩
    by_cases live : src = .terminate
    · subst live
      rw [terminateStrands step] at hy
      exact stays hy
    rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
    · rw [same] at hy
      exact stays hy
    have hx := List.mem_of_find?_eq_some look
    have O := old x hx
    rcases moved.strands y hy with eq | ⟨was, _⟩ | born
    · have id : y.id = x.id := by rw [eq, moved.id]
      have keep : framed X = framed x → (∀ d ∈ FrameReach.drops X.pending, d ∈ FrameReach.drops x.pending) →
          Retiring c env ms (t + 1) y := by
        intro e sub
        rw [← eq] at e sub
        refine ⟨fun d hd => ?_, fun d hd has => ?_⟩
        · rw [id]
          exact (O.ran d (sub d hd)).mono le
        · rw [e] at has ⊢
          obtain ⟨b, hb, from_⟩ := O.next d (sub d hd) has
          exact ⟨b, hb, from_.mono le⟩
      have none_ : X.pending = [] → Retiring c env ms (t + 1) y := fun e => quiet (by rw [eq, e]; rfl)
      cases moved.turn with
      | same hk hd _ => exact keep (by unfold framed; rw [hk]) fun d mem => hd ▸ mem
      | drop hk hd _ => exact keep (by unfold framed; rw [hk]) fun d mem => hd ▸ List.mem_cons_of_mem _ mem
      | joined _ _ hP _ _ _ => exact none_ hP
      | push _ _ _ _ _ _ _ hP _ => exact none_ hP
      | pop _ _ _ _ _ hP _ => exact none_ hP
      | link _ _ _ _ hP _ _ _ _ _ => exact none_ hP
      | @discard a _ _ hk hK hd _ =>
        have ex : framed x = [a] := by unfold framed; rw [hk]; rfl
        have eX : framed y = [] := by rw [eq]; unfold framed; rw [hK]; rfl
        refine ⟨fun d mem => ?_, fun d _ has => absurd eX has⟩
        rw [eq, hd] at mem
        rw [List.mem_singleton.mp mem, id]
        exact ((placed run t (Nat.le_of_lt less) x hx).ran _ (by rw [ex]; exact List.mem_cons_self)).mono le
      | @tail a b A mode pending hk hK _ al hd _ =>
        have ex : framed x = a :: A.map (·.1) := by unfold framed; rw [hk]; rfl
        have eX : framed y = b :: A.map (·.1) := by rw [eq]; unfold framed; rw [hK]; rfl
        have hb : b ∈ framed y := by rw [eX]; exact List.mem_cons_self
        obtain ⟨f, e, begins⟩ := begins_head reach step live look mode pending hk al y hy hb
        refine ⟨fun d mem => ?_, fun d mem _ => ⟨b, hb, ?_⟩⟩
        · rw [eq, hd] at mem
          rw [List.mem_singleton.mp mem, id]
          exact ((placed run t (Nat.le_of_lt less) x hx).ran _ (by rw [ex]; exact List.mem_cons_self)).mono le
        · rw [eq, hd] at mem
          rw [List.mem_singleton.mp mem]
          exact .step (g := f) (e ▸ .self) begins (Nat.lt_succ_self t)
    · exact stays was
    · refine quiet ?_
      rw [(FrameReach.Struct.moved_born moved y born).pending]
      rfl

/-- The activation a strand's next step is made for ran on the strand. -/
theorem ran_actor (run : RunTo c env ms p) {t : Nat} (le : t ≤ p) {y : Strand P} (hy : y ∈ (ms t).strands) {a : ActId}
    (act : y.actor = some a) : Ran c env ms t y.id a := by
  rcases actor_cases act with owed | ⟨l, e⟩
  · exact (retiring run t le y hy).ran a owed
  · exact (placed run t le y hy).ran a (by rw [e]; exact List.mem_cons_self)

/-! ## What a strand with no frame still owes -/

/-- An owed step at no place that a control named. -/
def Spent (m : Machine P) (a : Option ActId) : Pending → Prop
  | .release d _ => EndedWhole m d ∨ ∃ b, a = some b ∧ d = discardedResultPlace b
  | .endOfLife _ r => r = none
  | .drop _ => True

theorem spent (run : RunTo c env ms p) : ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, y.frames = [] →
    ∀ o ∈ y.pending, Spent (ms t) y.actor o := by
  intro t
  induction t with
  | zero =>
    intro _ y hy _ o ho
    rw [run.1] at hy
    obtain rfl := List.mem_singleton.mp hy
    exact absurd ho List.not_mem_nil
  | succ t ih =>
    intro upto y hy nil o ho
    have less : t < p := upto
    have old := ih (Nat.le_of_lt less)
    have reach := run.started (Nat.le_of_lt less)
    obtain ⟨src, step⟩ := run.2 t less
    have next : ∀ {a : Option ActId} {o : Pending}, Spent (ms t) a o → Spent (ms (t + 1)) a o := by
      intro a o h
      cases o with
      | release d walk => exact h.imp (fun w => w.next reach step) id
      | endOfLife o r => exact h
      | drop b => trivial
    rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, _, _, _, turn, all⟩⟩
    · exact next (old y (keep y hy) nil o ho)
    · exact next (old y (keep y hy) nil o ho)
    have hx := List.mem_of_find?_eq_some look
    rcases all y hy with eq | ⟨was, _⟩ | ⟨_, _, none_, _⟩
    · subst eq
      rcases turn with ⟨f, fs, store, evs, ctl, _, turn⟩ | turn
      · have R := turn.frames
        have act := turn.actor (List.ne_nil_of_mem ho)
        generalize e : y.frames = L at R
        rw [nil] at e
        cases R with
        | goes => exact absurd e.symm (List.cons_ne_nil _ _)
        | called => exact absurd e.symm (List.cons_ne_nil _ _)
        | members gs pt each => exact absurd e.symm (by simp)
        | replaced => exact absurd e.symm (List.cons_ne_nil _ _)
        | returned none_ =>
          cases turn.owed o ho with
          | life o => rfl
          | given o q mem =>
            rw [none_] at mem
            cases mem
          | release q walk mem =>
            rw [none_] at mem
            cases mem
          | discarded walk => exact .inr ⟨_, act, rfl⟩
          | drop => trivial
      · have nil' : x.frames = [] := by
          rcases turn.frames with same | ⟨f, fs, pt, _, now⟩
          · rw [← same]
            exact nil
          · rw [nil] at now
            cases now
        have act := (turn.actor (kept run t (Nat.le_of_lt less) x hx).drops).resolve_left (List.ne_nil_of_mem ho)
        rcases turn.owed o ho with was | ⟨i, rfl⟩ | ⟨kind, i, walk, rfl, owed⟩
        · rw [act]
          exact next (old x hx nil' o was)
        · rfl
        · exact .inl ⟨kind, i, rfl, MemberStands.zeroStep reach step ((MemberObjects.inv reach).owes x hx _ owed)⟩
    · exact next (old y was nil o ho)
    · rw [none_] at ho
      cases ho

/-! ## The frames begun from an activation that has run -/

/-- Of a strand's frames and what it owes the end of, each above one with `T`
has `T`. -/
structure Sorted (T : ActId → Prop) (y : Strand P) : Prop where
  nest : (framed y).Pairwise fun above below => T below → T above
  drops : ∀ d ∈ FrameReach.drops y.pending, ∀ b ∈ framed y, T b → T d

omit [Code C P] in
theorem Sorted.top {T : ActId → Prop} {y : Strand P} (h : Sorted T y) {a : ActId} {l : List ActId}
    (e : framed y = a :: l) {b : ActId} (hb : b ∈ framed y) (t : T b) : T a := by
  have nest := h.nest
  rw [e] at hb nest
  rcases List.mem_cons.mp hb with rfl | below
  · exact t
  · exact (List.pairwise_cons.mp nest).1 b below t

omit [Code C P] in
theorem Sorted.actor {T : ActId → Prop} {y : Strand P} (h : Sorted T y) {a : ActId} (act : y.actor = some a) {b : ActId}
    (hb : b ∈ framed y) (t : T b) : T a := by
  rcases actor_cases act with owed | ⟨l, e⟩
  · exact h.drops a owed b hb t
  · exact h.top e hb t

omit [Code C P] in
theorem Sorted.keep {T : ActId → Prop} {x X : Strand P} (h : Sorted T x) (e : framed X = framed x)
    (sub : ∀ d ∈ FrameReach.drops X.pending, d ∈ FrameReach.drops x.pending) : Sorted T X :=
  ⟨by rw [e]; exact h.nest, fun d hd b hb => h.drops d (sub d hd) b (e ▸ hb)⟩

theorem all_nest {T : ActId → Prop} : ∀ {l : List ActId}, (∀ a ∈ l, ∀ b ∈ l, T b → T a) →
    l.Pairwise fun above below => T below → T above
  | [], _ => .nil
  | a :: _, h => List.pairwise_cons.mpr ⟨fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb),
      all_nest fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩

theorem sorted_step (run : RunTo c env ms p) {t : Nat} (lt : t < p) (al : FrameStep.Allocated (ms t) A)
    (old : ∀ y ∈ (ms t).strands, Sorted (BegunFrom c env ms p A) y) :
    ∀ y ∈ (ms (t + 1)).strands, Sorted (BegunFrom c env ms p A) y := by
  intro y hy
  have reach := run.started (Nat.le_of_lt lt)
  have w := FrameReach.struct_reaches reach
  obtain ⟨src, step⟩ := run.2 t lt
  by_cases live : src = .terminate
  · subst live
    rw [terminateStrands step] at hy
    exact old y hy
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨same, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · rw [same] at hy
    exact old y hy
  have O := old x (List.mem_of_find?_eq_some look)
  -- One the step begins is begun from the activation where the running one is.
  have up : ∀ {a b : ActId} {ks : List StrandId} {L : List FrameReach.Key}, x.mode = .run → x.pending = [] →
      FrameReach.keys x = (a, ks) :: L → ¬ FrameStep.Allocated (ms t) b → b ∈ framed y →
      (BegunFrom c env ms p A b ↔ BegunFrom c env ms p A a) := by
    intro a b ks L mode pending hk fresh hb
    obtain ⟨f, rfl, begins⟩ := begins_head reach step live look mode pending hk fresh y hy hb
    constructor
    · intro from_
      rcases begun_pred run from_ begins lt with rfl | before
      · exact absurd al fresh
      · exact before
    · exact fun from_ => .step from_ begins lt
  rcases moved.strands y hy with eq | ⟨was, _⟩ | born
  · have none_ : X.pending = [] → ∀ d ∈ FrameReach.drops y.pending, ∀ b ∈ framed y,
        BegunFrom c env ms p A b → BegunFrom c env ms p A d := by
      intro e d hd
      rw [eq, e] at hd
      exact absurd hd List.not_mem_nil
    have keep : framed X = framed x → (∀ d ∈ FrameReach.drops X.pending, d ∈ FrameReach.drops x.pending) →
        Sorted (BegunFrom c env ms p A) y := fun e sub => eq ▸ O.keep e sub
    cases moved.turn with
    | same hk hd _ => exact keep (by unfold framed; rw [hk]) fun d mem => hd ▸ mem
    | drop hk hd _ => exact keep (by unfold framed; rw [hk]) fun d mem => hd ▸ List.mem_cons_of_mem _ mem
    | joined _ hk hP _ _ _ =>
      exact keep (by unfold framed; rw [hk]) fun d mem => by rw [hP] at mem; exact absurd mem List.not_mem_nil
    | link _ _ hk hK hP _ _ _ _ _ =>
      exact keep (by unfold framed; rw [hk, hK]; rfl) fun d mem => by rw [hP] at mem; exact absurd mem List.not_mem_nil
    | @push a ks L N mode pending hk hK _ _ fresh hP _ =>
      have ex : framed x = a :: L.map (·.1) := by unfold framed; rw [hk]; rfl
      have eX : framed y = N.map (·.1) ++ a :: L.map (·.1) := by
        rw [eq]
        unfold framed
        rw [hK, List.map_append]
        rfl
      have each : ∀ b ∈ N.map (·.1), (BegunFrom c env ms p A b ↔ BegunFrom c env ms p A a) := by
        intro b hb
        obtain ⟨k, hk', e⟩ := List.mem_map.mp hb
        exact up mode pending hk (e ▸ (fresh k hk').1) (by rw [eX]; exact List.mem_append_left _ hb)
      refine ⟨?_, none_ hP⟩
      rw [eX]
      refine List.pairwise_append.mpr ⟨all_nest fun b hb d hd t => (each b hb).mpr ((each d hd).mp t), ex ▸ O.nest,
        fun b hb d hd t => (each b hb).mpr (O.top ex (ex ▸ hd) t)⟩
    | @pop a L _ mode pending hk hK _ hP _ =>
      have ex : framed x = a :: framed y := by rw [eq]; unfold framed; rw [hk, hK]; rfl
      have nest := O.nest
      rw [ex] at nest
      exact ⟨(List.pairwise_cons.mp nest).2, none_ hP⟩
    | discard _ _ _ hK _ _ =>
      have e : framed y = [] := by rw [eq]; unfold framed; rw [hK]; rfl
      refine ⟨by rw [e]; exact .nil, fun d _ b hb => ?_⟩
      rw [e] at hb
      cases hb
    | @tail a b L mode pending hk hK _ fresh hd _ =>
      have ex : framed x = a :: L.map (·.1) := by unfold framed; rw [hk]; rfl
      have eX : framed y = b :: L.map (·.1) := by rw [eq]; unfold framed; rw [hK]; rfl
      have both := up mode pending hk fresh (by rw [eX]; exact List.mem_cons_self)
      have below : ∀ d ∈ L.map (·.1), BegunFrom c env ms p A d → BegunFrom c env ms p A a := fun d mem =>
        O.top ex (by rw [ex]; exact List.mem_cons_of_mem _ mem)
      have nest := O.nest
      rw [ex] at nest
      refine ⟨?_, fun d mem d' hd' t => ?_⟩
      · rw [eX]
        exact List.pairwise_cons.mpr ⟨fun d mem t => both.mpr (below d mem t), (List.pairwise_cons.mp nest).2⟩
      · rw [eq, hd] at mem
        rw [List.mem_singleton.mp mem]
        rw [eX] at hd'
        rcases List.mem_cons.mp hd' with rfl | mem'
        · exact both.mp t
        · exact below d' mem' t
  · exact old y was
  · have bn := FrameReach.Struct.moved_born moved y born
    refine ⟨?_, fun d hd => ?_⟩
    · unfold framed
      rw [bn.keys]
      exact List.pairwise_singleton _ _
    · rw [bn.pending] at hd
      exact absurd hd List.not_mem_nil

/-- When an activation first runs a row, none was begun from it. -/
theorem only_first (run : RunTo c env ms p) {j e : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (le : e ≤ p) (first : FirstRuns c env ms j A e) {b : ActId}
    (al : FrameStep.Allocated (ms e) b) (from_ : BegunFrom c env ms p A b) : b = A := by
  have from' := begun_at run le from_ al
  have after := first.after
  clear al from_
  induction from' with
  | self => rfl
  | @step i s₁ st₁ g₁ next before begins₁ lt₁ ih =>
    refine (first.first i s₁ st₁ g₁ ?_ lt₁ begins₁.running ih).elim
    exact begun_later run begins (by omega) (ih ▸ .self) (by omega) (running_allocated begins₁.running)

theorem sorted_first (run : RunTo c env ms p) {j e : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (le : e ≤ p) (first : FirstRuns c env ms j A e) :
    ∀ y ∈ (ms e).strands, Sorted (BegunFrom c env ms p A) y := by
  intro y hy
  have reach := run.started le
  have w := FrameReach.struct_reaches reach
  have only : ∀ {b}, b ∈ framed y → BegunFrom c env ms p A b → b = A := fun hb =>
    only_first run begins le first (frame_allocated reach hy hb)
  by_cases has : A ∈ framed y
  · obtain ⟨s₁, z, fr, running, is⟩ := first.runs
    obtain ⟨_, _, look, owes, _, rest, frames⟩ := running
    have hz := List.mem_of_find?_eq_some look
    have ez := framed_cons frames
    rw [is] at ez
    have mine : A ∈ framed z := by rw [ez]; exact List.mem_cons_self
    have id := ((w.apart y hy z hz A (List.mem_append_left _ has)).1 A (List.mem_append_left _ mine)) rfl
    have found := strand?_of_nodup w.nd hy
    rw [id, foundId look] at found
    obtain rfl := Option.some.inj (found.symm.trans look)
    have once : (framed y).Nodup := (List.nodup_append.mp (w.once y hy)).1
    rw [ez] at once
    refine ⟨?_, fun d hd => ?_⟩
    · rw [ez]
      refine List.pairwise_cons.mpr ⟨fun _ _ _ => .self, all_nest fun _ _ b hb t => ?_⟩
      have eq := only (by rw [ez]; exact List.mem_cons_of_mem _ hb) t
      exact absurd (eq ▸ hb) (List.nodup_cons.mp once).1
    · rw [owes] at hd
      exact absurd hd List.not_mem_nil
  · have none_ : ∀ b ∈ framed y, ¬ BegunFrom c env ms p A b := fun b hb t => has (only hb t ▸ hb)
    exact ⟨all_nest fun _ _ b hb t => (none_ b hb t).elim, fun _ _ b hb t => (none_ b hb t).elim⟩

/-- From the turn an activation first runs a row, its strands are sorted. -/
theorem sorted (run : RunTo c env ms p) {j e : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (first : FirstRuns c env ms j A e) {t : Nat} (le : e ≤ t) :
    t ≤ p → ∀ y ∈ (ms t).strands, Sorted (BegunFrom c env ms p A) y := by
  induction le with
  | refl => exact fun upto => sorted_first run begins upto first
  | @step t le ih =>
    intro upto
    obtain ⟨_, _, _, running, is⟩ := first.runs
    have less : t < p := upto
    have le : e ≤ t := le
    exact sorted_step run less (allocated_along (run.started (by omega)) (run.reaches le (by omega))
      (is ▸ running_allocated running)) (ih (by omega))

/-! ## The strand of an activation in use -/

theorem used_down (run : RunTo c env ms p) {t' t : Nat} (le : t' ≤ t) (al : FrameStep.Allocated (ms t') A) :
    t ≤ p → InUse c env ms t A → InUse c env ms t' A := by
  induction le with
  | refl => exact fun _ used => used
  | @step t le ih =>
    intro upto used
    have less : t < p := upto
    have le : t' ≤ t := le
    exact ih (by omega) (used_back (run.before upto) used
      (allocated_along (run.started (by omega)) (run.reaches le (by omega)) al))

theorem context_on (run : RunTo c env ms p) {q q' : Nat} (le : q ≤ q') (upto : q' ≤ p) {z : StrandId}
    (h : IsContext (ms q) z) : IsContext (ms q') z := by
  obtain ⟨y, look, no⟩ := h
  obtain ⟨y', look', same⟩ := HandleOrder.member_kept (run.started (Nat.le_trans le upto)) (run.reaches le upto) z y look
  exact ⟨y', look', same.trans no⟩

/-- A strand with a frame has not completed. -/
theorem framed_active (reach : Reaches c env (Machine.start c) m) {y : Strand P} (hy : y ∈ m.strands)
    {b : ActId} (hb : b ∈ framed y) : y.completed = false := by
  cases done : y.completed with
  | false => rfl
  | true =>
    have none_ := (FrameReach.struct_reaches reach).done y hy done
    have mem : b ∈ FrameReach.owned y := List.mem_append_left _ hb
    rw [none_] at mem
    cases mem

/-- The access is an event of the step. -/
theorem made_event {t n : Nat} {s : StrandId} {x : ActId} {a : Access} (made : MadeAt ms t n s x a) :
    ∃ ev ∈ stepEvents (ms t) (ms (t + 1)), ev.kind = .access a ∧ ev.strand = s := by
  obtain ⟨ev, mem, eq⟩ := List.mem_filterMap.mp (List.mem_of_getElem? made.listed)
  refine ⟨ev, mem, ?_⟩
  cases kind : ev.kind with
  | access a' =>
    rw [kind] at eq
    cases eq
    exact ⟨rfl, rfl⟩
  | _ =>
    rw [kind] at eq
    cases eq

/-- A binding that a step accesses is on the side of each started context that
the strand is on [WAIT-3]. -/
theorem made_local (run : RunTo c env ms p) (values : StartArgsAreValues (P := P) c)
    (rows : RowsStayLocalIn c env (ms p)) {t' n : Nat} (less : t' < p) (going : (ms p).ended = none) {s : StrandId}
    {x : ActId} {a : Access} (made : MadeAt ms t' n s x a) {d : ActId} {i : String} (root : a.place.root = .binding d i)
    {z : StrandId} (context : IsContext (ms p) z) : z <+: s ↔ z <+: d.1 := by
  have reach := run.started (Nat.le_refl p)
  have adv := Ordinary.advancesLocal values rows going
  obtain ⟨ev, mem, kind, rfl⟩ := made_event made
  have there : ev ∈ (ms (t' + 1)).trace.toList := List.mem_of_mem_drop mem
  have kept := (Ordinary.keepsAlong adv (run.started less) (run.reaches less (Nat.le_refl p)) (.refl _)).events ev there
  exact Ordinary.logged adv reach ev kept a kind d i root z context

/-- The strand an activation ran on, where it has a frame begun from it, holds
the state of each object that a parameter of the activation refers to. -/
theorem holds_passed {T : Type} {r : Realization T P} (run : RunTo c env ms p) {q : Nat} (le : q ≤ p)
    (states : PassedStatesHeldAt c env r ms p) (has : (ms q).hasFrame A) {o : ObjId}
    (refers : RefersTo (ms q).store A (.state o)) {y : Strand P} (hy : y ∈ (ms p).strands) (ran : Ran c env ms p y.id A)
    {b : ActId} (hb : b ∈ framed y) (from_ : BegunFrom c env ms p A b) : o ∈ y.reach.holding := by
  obtain ⟨x, u, hu, roots⟩ := refers
  obtain ⟨h, hh, rfl⟩ := mem_framed.mp hb
  have look := strand?_of_nodup (FrameReach.struct_reaches (run.started (Nat.le_refl p))).nd hy
  have held := (states q A x u le has hu y hy h hh from_).1 fun z _ context pre =>
    (owner_context (ran.owner run ⟨y, look⟩) context).mp pre
  exact roots (fun R => ∀ o, R = .state o → o ∈ y.reach.holding) held o rfl

/-- Two strands that reach the state of one object through a statement are on
one side of each started context [SHARE-3]. -/
theorem holders_beside (reach : Reaches c env (Machine.start c) m) {x y : Strand P} {o : ObjId} (hx : x ∈ m.strands)
    (hy : y ∈ m.strands) (active : x.completed = false) (active' : y.completed = false) (holds : o ∈ x.reach.holding)
    (holds' : o ∈ y.reach.holding) {z : StrandId} (context : IsContext m z) : z <+: x.id ↔ z <+: y.id := by
  have log := StrandTrace.logged reach
  obtain ⟨h, hh, own, under⟩ := MemberStands.holderUnder reach _ x (Nat.lt_succ_self _) hx active o holds
  obtain ⟨h', hh', own', under'⟩ := MemberStands.holderUnder reach _ y (Nat.lt_succ_self _) hy active' o holds'
  have same : h.id = h'.id := by
    by_cases eq : h.id = h'.id
    · exact eq
    · exact absurd own' (heldApart reach h hh h' hh' eq o own)
  rw [← same] at under'
  exact ⟨fun pre => chain (under.above log context pre) (under'.pre log),
    fun pre => chain (under'.above log context pre) (under.pre log)⟩

end

/-! ## An access at a place the activation was passed -/

section
variable {T C P : Type} [Code C P] {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P} {p : Nat} {A : ActId}

/-- An activation is in use while an access is made for it, or for one begun
from it, at a place it was passed. -/
theorem used_here (run : RunTo c env ms p) {t n : Nat} (lt : t < p) {s : StrandId} {x : ActId} {a : Access}
    (made : MadeAt ms t n s x a) (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (no : ¬ OwnRelease (ms t) s a) : InUse c env ms t A := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨_, _, y, look, why⟩ := cause reach step made.listed
  obtain ⟨y', look', act⟩ := made.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy := List.mem_of_find?_eq_some look
  have from' := begun_at run le from_ (actor_allocated reach hy act)
  by_cases nil : y.frames = []
  · exfalso
    have S : ∀ {o : Pending} {rest : List Pending}, y.pending = o :: rest → Spent (ms t) y.actor o := fun owes =>
      spent run t le y hy nil _ (by rw [owes]; exact List.mem_cons_self)
    have quiet : y.pending = [] → False := fun owes => by
      obtain ⟨f, rest, frames, _⟩ := actor_frame owes act
      rw [nil] at frames
      cases frames
    cases why with
    | row ran _ => exact quiet ran.owes
    | control ran _ _ => exact quiet ran.owes
    | late made =>
      cases made with
      | release owes =>
        rcases S owes with ended | ⟨b, is, rfl⟩
        · exact no ⟨rfl, ended, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩
        · obtain rfl := Option.some.inj (act.symm.trans is)
          exact passed.not_own rfl from_
      | emptied owes _ => exact nomatch (S owes : some _ = none)
      | given owes => exact nomatch (S owes : some _ = none)
      | copied _ _ _ owes _ _ _ => exact quiet owes
      | reduced owes _ _ _ _ => exact quiet owes
      | joined owes _ _ _ _ _ => exact quiet owes
      | word owes _ _ => exact quiet owes
      | test owes _ _ _ _ => exact quiet owes
      | resumed owes _ _ => exact quiet owes
      | produced mode _ _ =>
        obtain ⟨f, rest, frames, _⟩ := (kept run t le y hy).hosts _ _ _ _ _ mode
        rw [nil] at frames
        cases frames
  · have here : ∀ {b}, b ∈ framed y → BegunFrom c env ms t A b → InUse c env ms t A := by
      intro b hb from_
      obtain ⟨h, hh, rfl⟩ := mem_framed.mp hb
      exact ⟨y, hy, h, hh, from_⟩
    rcases actor_cases act with owed | ⟨l, e⟩
    · obtain ⟨b, hb, below⟩ := (retiring run t le y hy).next x owed fun none_ => by
        cases frames : y.frames with
        | nil => exact nil frames
        | cons f rest =>
          rw [framed_cons frames] at none_
          cases none_
      exact here hb (from'.trans below)
    · exact here (by rw [e]; exact List.mem_cons_self) from'

/-- A program write reaching a passed place is either made for the
activation or comes from a sibling at a strictly earlier turn. Even in
the latter case the write is not an end-of-life release. -/
theorem touch_source (run : RunTo c env ms p) (values : StartArgsAreValues (P := P) c)
    (rows : RowsStayLocalIn c env (ms p)) (states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q)
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m) {j : Nat}
    {s₀ : StrandId} {st₀ : Strand P} {g : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A)
    {e t n t' n' : Nat} {s s' : StrandId} {x x' : ActId} {a a' : Access}
    (first : FirstRuns c env ms j A e) (lt : t < p) (made : MadeAt ms t n s x a)
    (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (refers : RefersTo (ms e).store A a.place.root) (no : ¬ OwnRelease (ms t) s a) (after : e ≤ t')
    (pre : Precedes t' n' t n) (made' : MadeAt ms t' n' s' x' a') (writes : a'.writes = true)
    (cov : a'.place.covers a.place = true) :
    ¬ OwnRelease (ms t') s' a' ∧
      (BegunFrom c env ms p A x' ∨
        t' < t ∧ ∃ v v', v ≠ v' ∧ Siblings (ms t') v v' ∧
          v <+: s' ∧ v' <+: s ∧ BegunFrom c env ms t' (firstAct (P := P) c v) x' ∧
          BegunFrom c env ms t' (firstAct (P := P) c v') A) := by
  have root : a.place.root = a'.place.root := HandleOrder.covers_root cov
  have le := Nat.le_of_lt lt
  have before : t' ≤ t := by
    rcases pre with h | ⟨h, _⟩ <;> omega
  have lt' : t' < p := by omega
  have le' := Nat.le_of_lt lt'
  have run' := run.before le'
  have reach' := run.started le'
  have w := FrameReach.struct_reaches reach'
  have has : (ms e).hasFrame A := by
    obtain ⟨_, _, _, running, rfl⟩ := first.runs
    exact running_has running
  have al : FrameStep.Allocated (ms t') A := by
    obtain ⟨_, _, _, running, rfl⟩ := first.runs
    exact allocated_along (run.started (by omega)) (run.reaches after le') (running_allocated running)
  have used := used_down run before al le (used_here run lt made from_ passed no)
  have through : ∀ m, PassesThrough c env (ms t') m → HandlesCountedIn m := fun m h =>
    counted m ⟨h.1, reaches_append h.2 (run.reaches le' (Nat.le_refl p))⟩
  have good : MemberStands.Good c env (ms t') :=
    ⟨reach', through _ ⟨reach', .refl _⟩, HeldLive.All.passed through ⟨reach', .refl _⟩⟩
  have sorted_ := sorted run begins first after le'
  obtain ⟨src, step⟩ := run.2 t' lt'
  obtain ⟨con, live, y, look, _⟩ := cause reach' step made'.listed
  obtain ⟨y', look', act⟩ := made'.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy := List.mem_of_find?_eq_some look
  -- What the strand of the activation holds, a handle or a statement keeps.
  have keeps : ∀ {o : ObjId} {z : Strand P} {b : ActId}, a.place.root = .state o → z ∈ (ms t').strands →
      Ran c env ms t' z.id A → b ∈ framed z → BegunFrom c env ms t' A b →
      o ∈ z.reach.holding ∧ HeldLive.Counted (ms t') o := by
    intro o z b is hz ran hb below
    have held := holds_passed run' after (states t' le') has (is ▸ refers) hz ran hb below
    exact ⟨held, good.reached (strand?_of_nodup w.nd hz) (framed_active reach' hz hb) held⟩
  constructor
  case right =>
    by_cases same : t' = t
    · subst same
      obtain ⟨con', _⟩ := cause reach' step made.listed
      obtain ⟨z, look₂, act₂⟩ := made.actor
      rw [← con', con, look] at look₂
      obtain rfl := Option.some.inj look₂
      obtain rfl := Option.some.inj (act.symm.trans act₂)
      exact .inl from_
    have less : t' < t := by omega
    have split := standing_of run' used
      (fun z hz f rest frames b hb below => begun_at run le' ((sorted_ z hz).top (framed_cons frames) hb (below.mono le'))
        (frame_allocated reach' hz (by rw [framed_cons frames]; exact List.mem_cons_self)))
      live step (con.symm ▸ look) (by have := ran_actor run le' hy act; rwa [foundId look, ← con] at this)
      (fun b hb below => begun_at run le' ((sorted_ y hy).actor act hb (below.mono le')) (actor_allocated reach' hy act))
    rcases split with below | ⟨t₀, z, h, found, active, hh, below, ran, apart⟩
    · exact .inl (below.mono le')
    rcases apart with ⟨v, v', ne, siblings, under, under', _, above⟩ | ⟨d, ne, context, sep⟩
    · have log := StrandTrace.logged reach'
      rw [con] at under
      obtain ⟨_, _, mv⟩ := StrandTrace.moves reach' step live
      have activeY := mv.adds.active _ _ con.symm look
      have writer := ran_actor run le' hy act
      rw [foundId look] at writer
      have outer := (under_first run' under y look activeY).trans writer.begun
      obtain ⟨z', present, _⟩ := under_active (Invariants.Tree.reached reach') under' z found active
      have there := (StrandTrace.growth reach' (run.reaches before le)).present v' ⟨z', present⟩
      obtain ⟨reader, readerLook, actor⟩ := made.actor
      have readerRan := ran_actor run le (List.mem_of_find?_eq_some readerLook) actor
      rw [foundId readerLook] at readerRan
      have owner := readerRan.owner (run.before le) ⟨reader, readerLook⟩
      have pre' := chain (under'.pre log) (ran.owner run' ⟨z, found⟩).under
      exact .inr ⟨less, v, v', ne, siblings, under.pre log,
        owner.longest v' there (chain pre' (begun_prefix from_)), outer, above⟩
    exfalso
    have hz := List.mem_of_find?_eq_some found
    rw [con] at sep
    have side : d <+: t₀ ↔ d <+: A.1 := owner_context (ran.owner run' ⟨z, found⟩) context
    rcases passed.kind with ⟨b, i, is⟩ | ⟨o, is⟩
    · have rows' := MemberRestriction.localRows (run.reaches le (Nat.le_refl p)) rows
      have context' := context_on run before le context
      have going : (ms t).ended = none := by
        obtain ⟨src, step⟩ := run.2 t lt
        exact LateSteps.goingBefore step
      have writer := made_local (run.before le) values rows' less going made' (root.symm.trans is) context'
      obtain ⟨i', u, hu, roots⟩ := refers
      obtain ⟨z', hz', h', hh', is'⟩ := has
      have passer := roots _ (referent_context (run.before le) values rows' (Nat.le_trans after before) ne context' hz'
        (mem_framed.mpr ⟨h', hh', is'⟩) hu) b i is
      exact sep (writer.trans (passer.symm.trans side.symm))
    · obtain ⟨held, count⟩ := keeps is hz (foundId found ▸ ran) (mem_framed.mpr ⟨h, hh, rfl⟩) below
      obtain ⟨ev, mem, kind, _⟩ := made_event made'
      have use := MemberObjects.stateUse reach' step (OwedReceivers.receives_reached reach') mem kind (root.symm.trans is)
      cases use with
      | made absent _ => exact MemberStands.counted_there count absent
      | held look₂ holds =>
        rw [con, look] at look₂
        obtain rfl := Option.some.inj look₂
        obtain ⟨_, _, mv⟩ := StrandTrace.moves reach' step live
        have beside := holders_beside reach' hy hz (mv.adds.active _ _ rfl (con.symm ▸ look)) active holds held context
        rw [foundId look, foundId found] at beside
        exact sep beside
      | test _ _ _ reads _ =>
        simp [Access.writes, reads] at writes
      | over owes _ =>
        obtain ⟨_, _, _, look₂, over⟩ := owes
        exact MemberObjects.not_zero count (over.zero reach' (List.mem_of_find?_eq_some look₂))
  rintro ⟨_, ⟨k, o, eq, zero⟩, _⟩
  have is : a.place.root = k.root o := by rw [root, eq]
  have is' : a.place.root = .state o := by
    rcases passed.kind with ⟨b, i, h⟩ | ⟨o', h⟩
    · rw [is] at h
      cases k <;> cases h
    · rw [is] at h ⊢
      cases k <;> cases h
      rfl
  obtain ⟨z, hz, h, hh, below⟩ := used
  have hb : h.act ∈ framed z := mem_framed.mpr ⟨h, hh, rfl⟩
  obtain ⟨z', hz', ran, b, hb', below'⟩ := home run' below z hz ((placed run' t' (Nat.le_refl _) z hz).ran _ hb)
    ⟨_, hb, below⟩
  exact MemberObjects.not_zero (keeps is' hz' ran hb' below').2 zero

/-- In an execution that took no permission, no write from outside an
activation reaches the storage its parameters refer to, from the turn it first
runs a row to the last access for it or for one begun from it. -/
theorem untouched (run : RunTo c env ms p) (values : StartArgsAreValues (P := P) c)
    (rows : RowsStayLocalIn c env (ms p)) (states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q)
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m) (none_ : ∀ w ∈ (ms p).members, w.2.taken = false) {j : Nat}
    {s₀ : StrandId} {st₀ : Strand P} {g : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) :
    RowUntouchedFromOutside c env r ms p j A := by
  intro e t n s x a t' n' s' x' a' first lt made from_ passed refers no after pre made' writes cov
  obtain ⟨named, mine | ⟨less, _, _, _, ⟨_, _, mem, _, taken, _⟩, _⟩⟩ :=
    touch_source run values rows states counted begins first lt made from_ passed refers no after pre made' writes cov
  · exact ⟨mine, named⟩
  · have lt' := Nat.lt_trans less lt
    have le' := Nat.le_of_lt lt'
    have no := none_ _ (members_of_reaches (run.started le') (run.reaches le' (Nat.le_refl p)) mem)
    exact absurd (no.symm.trans taken) Bool.false_ne_true

end
end CallProof
end Kernel
