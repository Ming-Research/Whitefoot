module

public import Whitefoot.CallProof.OtherAccesses
public import Whitefoot.ConcurrencyProof.PlacesAbove

/-! # What an activation reaches of the bindings outside it

An activation reaches a binding that neither it nor one begun from it has
through what its own bindings held as it began: under a place a reference
there names, or under one that such a place, holding a reference itself,
leads to (`Lent`, and `LentBy` with the binding that held the first). `holds`
keeps this of each reference held under the
activation, and `accesses` gives it of each access made there. A destination
of the activation's own results is the one other place.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the operands of installed members.
-/

@[expose] public section


namespace Kernel.CallProof.InputReach

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {j p t : Nat} {A : ActId}

/-! ## The steps an execution's endpoint gives the places of -/

/-- The rows on the way to an earlier machine name their places too. -/
theorem stay_before {m n : Machine P} (stay : RowsStayLocalIn c env n) (path : Reaches c env m n) :
    RowsStayLocalIn c env m := by
  have on : ∀ {a : Machine P} {s : StrandId}, StepTaken c env m a s → StepTaken c env n a s :=
    fun ⟨reach, b, step, rest⟩ => ⟨reach, b, step, reaches_append rest path⟩
  refine ⟨fun a x f fs t evs ctl taken => stay.1 a x f fs t evs ctl (on taken),
    fun a b x k d w nx reach step rest => stay.2.1 a b x k d w nx reach step (reaches_append rest path),
    fun a x f fs o h seen nx q taken => stay.2.2.1 a x f fs o h seen nx q (on taken),
    fun a x f fs o h seen nx b reads pass mem mode frames len tested => ?_⟩
  have both := stay.2.2.2 a x f fs o h seen nx b reads ⟨pass.1, reaches_append pass.2 path⟩ mem mode frames len tested
  exact ⟨fun taken => both.1 (on taken), both.2⟩

/-- What a step before the endpoint has of the values it writes. -/
theorem given_at (run : RunTo c env ms p) (stay : RowsStayLocalIn c env (ms p)) (lt : t < p) {src : StepSource}
    (step : stepAt c env (ms t) src = some (ms (t + 1))) {x : Strand P}
    (look : (ms t).strand? src.concerns = some x) : FrameReach.Given c env (ms t) x src := by
  have reach := run.started (Nat.le_of_lt lt)
  have rest : Reaches c env (ms (t + 1)) (ms p) := run.reaches lt (Nat.le_refl p)
  have refs := FrameReach.refs_reaches (stay_before stay (run.reaches (Nat.le_of_lt lt) (Nat.le_refl p))) reach
  have idx : x.id = src.concerns := Lineage.foundId look
  have mem : x ∈ (ms t).strands := List.mem_of_find?_eq_some look
  cases src with
  | terminate => trivial
  | host s =>
    intro k d w nx mode
    change x.id = s at idx
    subst idx
    exact stay.2.1 (ms t) (ms (t + 1)) x k d w nx reach step rest look mode
  | strand s =>
    change x.id = s at idx
    subst idx
    refine ⟨fun f fs u evs ctl frames mode owes ran => ?_, refs.plain, refs.result, refs.host x mem⟩
    exact stay.1 (ms t) x f fs u evs ctl ⟨reach, _, step, rest⟩ mem mode owes frames ran

theorem accesses_places {evs : List RowEvent} {a : Access} (h : a ∈ RowEvent.accesses evs) :
    a.place ∈ RowEvent.places evs := by
  obtain ⟨e, he, is⟩ := List.mem_filterMap.mp h
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  cases e with
  | access b o =>
    obtain rfl : b = a := Option.some.inj is
    exact List.mem_singleton.mpr rfl
  | refBind r ts b => cases is

theorem callWrites_places {ctl : Control P} {q : Place} (h : q ∈ ctl.callWrites) : q ∈ ctl.places := by
  cases ctl <;> first | exact h | exact absurd h List.not_mem_nil

theorem ownPlaces_places {ctl : Control P} {q : Place} (h : q ∈ ctl.ownPlaces) : q ∈ ctl.places := by
  cases ctl <;> first | exact h | exact absurd h List.not_mem_nil

/-- The row a step ran names its accesses and its control's places from the
bindings of its frame. -/
theorem row_local (run : RunTo c env ms p) (stay : RowsStayLocalIn c env (ms p)) (lt : t < p) {s : StrandId}
    {st : Strand P} {fr : Frame P} (running : RunningFrame c env (ms t) s st fr)
    (mine : stepBy c env (ms t) s = some (ms (t + 1))) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) (ms t).store [] = .ok store evs ctl) :
    ∀ q ∈ RowEvent.places evs ++ ctl.places, LocalTo [(ms t).store] fr.act st.redirect q := by
  intro q hq
  obtain ⟨reach, _, look, owes, mode, rest, frames⟩ := running
  have idx : st.id = s := Lineage.foundId look
  subst idx
  obtain ⟨_, _, _, _, all⟩ := stay.1 (ms t) st fr rest store evs ctl
    ⟨reach, _, mine, run.reaches lt (Nat.le_refl p)⟩ (List.mem_of_find?_eq_some look) mode owes frames ran
  have near := all q (List.mem_append_left _ hq)
  rwa [Lineage.reachRedirect] at near

/-! ## The places an activation's first bindings lead to -/

/-- Place `q` is one that activation `A` was lent as it began: one of its
bindings then held the reference that leads to it. -/
def Lent (ms : Nat → Machine P) (j p : Nat) (A : ActId) (q : Place) : Prop := ∃ key, LentBy ms j p A key q

/-- A root is a member's copy of a cell. The start's own activations are no
members', whatever names the entry's arguments have. -/
def MemberCopy (R : Root) : Prop := ∃ (a : ActId) (i : Nat), a.1 ≠ [] ∧ R = .binding a (copyName i)

theorem MemberCopy.root {R : Root} : MemberCopy R → CopyRoot R := fun ⟨a, i, _, eq⟩ => ⟨a, i, eq⟩

/-- Each cell a strand's member reaches it reaches as a member's copy. -/
theorem redirects_members {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ y ∈ m.strands, ∀ e ∈ y.redirect, ∃ a i, a.1 ≠ [] ∧ e.2 = copyPlace a i := by
  refine reaches_invariant
    (fun m : Machine P => ∀ y ∈ m.strands, ∀ e ∈ y.redirect, ∃ a i, a.1 ≠ [] ∧ e.2 = copyPlace a i) ?_ ?_ reach
  · intro y hy e he
    obtain rfl := List.mem_singleton.mp hy
    cases he
  · intro u u' src _ old step y hy e he
    rcases HeldLive.stepRecords step with ⟨x, X, look, _, _, follows, all⟩ | same
    · have over : ∀ e ∈ X.redirect, ∃ a i, a.1 ≠ [] ∧ e.2 = copyPlace a i := fun e he =>
        old x (List.mem_of_find?_eq_some look) e (follows.same.redirect ▸ he)
      rcases all y hy with was | rfl | new
      · exact old y was e he
      · exact over e he
      · rcases new.copies e he with above | ⟨i, eq⟩
        · rw [Lineage.reachRedirect] at above
          exact over e above
        · obtain ⟨n, child⟩ := new.child
          exact ⟨_, i, by rw [child]; simp, eq⟩
    · exact old y (same ▸ hy) e he

theorem reached_or_member {m : Machine P} (reach : Reaches c env (Machine.start c) m) {y : Strand P}
    (hy : y ∈ m.strands) (q : Place) : y.reached q = q ∨ MemberCopy (y.reached q).root := by
  unfold Strand.reached Place.redirectBy
  split
  · rename_i cell copy found
    have mem := List.mem_of_find?_eq_some found
    rw [Lineage.reachRedirect] at mem
    obtain ⟨a, i, member, eq⟩ := redirects_members reach y hy _ mem
    have eq : copy = copyPlace a i := eq
    right
    rw [eq]
    exact ⟨a, i, member, rfl⟩
  · exact .inl rfl

/-- No member's copy of a cell holds a reference at a turn before `p`: a cell
is accumulated by an operation on values [PAR-4]. -/
def CopiesHoldNone (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ t R h, t < p → MemberCopy R → (ms t).store.root? R = some h → h.places = []

theorem _root_.Kernel.CallProof.LentBy.less {key : String} {z q : Place} (h : LentBy ms j p A key z)
    (over : z.covers q = true) : LentBy ms j p A key q := by
  cases h with
  | given found mem cov => exact .given found mem (ov_covers_trans cov over)
  | through via root after before found mem cov => exact .through via root after before found mem (ov_covers_trans cov over)

theorem Lent.less {z q : Place} (h : Lent ms j p A z) (over : z.covers q = true) : Lent ms j p A q := by
  obtain ⟨key, lent⟩ := h
  exact ⟨key, lent.less over⟩

/-- Places closed under covering that hold what the reference `key` names as
`A` begins, and what each reference held at one of them later names, hold all
that `A` borrowed by `key`. -/
theorem _root_.Kernel.CallProof.LentBy.within {key : String} {ok : Place → Prop}
    (less : ∀ {z q : Place}, ok z → z.covers q = true → ok q)
    (first : ∀ h, (ms (j + 1)).store.root? (.binding A key) = some h → ∀ z ∈ h.places, ok z)
    (later : ∀ t z b name h, j < t → t < p → ok z → z.root = .binding b name →
      (ms t).store.root? (.binding b name) = some h → ∀ w ∈ h.places, ok w)
    {q : Place} (lent : LentBy ms j p A key q) : ok q := by
  induction lent with
  | given found mem over => exact less (first _ found _ mem) over
  | through _ root after before found mem over ih => exact less (later _ _ _ _ _ after before ih root found _ mem) over

/-- A binding that `A` or an activation begun from it reaches is one of theirs,
a member's copy, or under a lent place. -/
def Reached (c : C) (env : Env) (ms : Nat → Machine P) (j p : Nat) (A : ActId) (q : Place) : Prop :=
  ∀ d i, q.root = .binding d i → BegunFrom c env ms p A d ∨ MemberCopy q.root ∨ Lent ms j p A q

theorem Reached.less {z q : Place} (h : Reached c env ms j p A z) (over : z.covers q = true) :
    Reached c env ms j p A q := by
  intro d i root
  have same : q.root = z.root := (ov_covers_iff.mp over).1
  rcases h d i (same.symm.trans root) with mine | copy | lent
  · exact .inl mine
  · exact .inr (.inl (by rw [same]; exact copy))
  · exact .inr (.inr (lent.less over))

/-- Each place that a reference held under `A` at turn `t` names is reached. -/
def Holds (c : C) (env : Env) (ms : Nat → Machine P) (j p : Nat) (A : ActId) (t : Nat) : Prop :=
  ∀ b i h, BegunFrom c env ms p A b → (ms t).store.root? (.binding b i) = some h →
    ∀ q ∈ h.places, Reached c env ms j p A q

/-- What a frame under `A` may name is reached. -/
theorem Holds.near (H : Holds c env ms j p A t) {a : ActId} (below : BegunFrom c env ms p A a)
    {redirect : List (CellPlaces × Place)} (copies : ∀ e ∈ redirect, ∃ b i, b.1 ≠ [] ∧ e.2 = copyPlace b i) {q : Place}
    (near : LocalTo [(ms t).store] a redirect q) : Reached c env ms j p A q := by
  intro d i root
  rcases near d i root with own | ⟨e, he, over⟩ | ⟨s, hs, name, h, found, z, hz, over⟩
  · exact .inl (own ▸ below)
  · obtain ⟨b, k, member, eq⟩ := copies e he
    refine .inr (.inl ?_)
    rw [(ov_covers_iff.mp over).1, eq]
    exact ⟨b, k, member, rfl⟩
  · cases List.mem_singleton.mp hs
    exact (H a name h below found z hz).less over d i root

/-- So is it where the frame's strand reaches it. -/
theorem Holds.strand (H : Holds c env ms j p A t) (reach : Reaches c env (Machine.start c) (ms t)) {a : ActId}
    (below : BegunFrom c env ms p A a) {st : Strand P} (mem : st ∈ (ms t).strands) {q : Place}
    (near : LocalTo [(ms t).store] a st.redirect q) : Reached c env ms j p A (st.reached q) := by
  rcases reached_or_member reach mem q with e | copy
  · rw [e]
    exact H.near below (redirects_members reach st mem) near
  · exact fun _ _ _ => .inr (.inl copy)

/-- Right after the step that begins `A`, no activation begun from it holds
anything. -/
theorem first_holder (run : RunTo c env ms p) {z : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A) (jp : j < p) {b : ActId} {i : String} {h : Held}
    (below : BegunFrom c env ms p A b) (found : (ms (j + 1)).store.root? (.binding b i) = some h) : b = A := by
  have w := FrameReach.struct_reaches (run.started jp)
  have al : FrameStep.Allocated (ms (j + 1)) b := w.inv.acts b (w.inv.bound b i (by rw [found]; rfl))
  have early := begun_at run jp below al
  cases early with
  | self => rfl
  | step before begins' lt' =>
    have old := running_allocated begins'.running
    exact absurd (allocated_along begins'.running.1 (run.reaches (Nat.le_of_lt_succ lt') (Nat.le_of_lt jp)) old)
      (begun_after run begins jp (before.mono jp))

theorem holds_first (run : RunTo c env ms p) {z : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A) (jp : j < p) : Holds c env ms j p A (j + 1) := by
  intro b i h below found q hq
  obtain rfl := first_holder run begins jp below found
  exact fun _ _ _ => .inr (.inr ⟨i, .given found hq (ov_covers_refl q)⟩)

/-- The frame that puts a reference in an activation its step begins under `A`
is itself under `A`. -/
theorem begun_running (run : RunTo c env ms p) (lt : t < p) (al : FrameStep.Allocated (ms t) A) {src : StepSource}
    (step : stepAt c env (ms t) src = some (ms (t + 1))) {x X : Strand P} {new gone : List ActId}
    {B : List (Strand P)} (look : (ms t).strand? src.concerns = some x)
    (moved : FrameReach.Moved (ms t) (ms (t + 1)).strands (ms (t + 1)).store x X new gone B) {a b : ActId}
    {ks : List StrandId} {L : List FrameReach.Key} (top : FrameReach.keys x = (a, ks) :: L) (idle : x.pending = [])
    (fresh : ¬ FrameStep.Allocated (ms t) b) (here : b ∈ (ms (t + 1)).store.acts)
    (below : BegunFrom c env ms p A b) : BegunFrom c env ms p A a := by
  have reach := run.started (Nat.le_of_lt lt)
  have w := FrameReach.struct_reaches reach
  have stands : x.mode = .run ∧ ∃ y ∈ (ms (t + 1)).strands, b ∈ framed y := by
    have kinds := (moved.acts b).mp here
    have born := FrameReach.Struct.moved_born moved
    have has := moved.has
    have started := moved.started
    cases moved.turn with
    | push mode _ _ hK _ _ _ _ _ =>
      rcases kinds with mem | mem | old
      · refine ⟨mode, X, has, ?_⟩
        unfold framed
        rw [hK, List.map_append]
        exact List.mem_append_left _ mem
      · exact absurd mem (by simp)
      · exact absurd (w.inv.acts b old.1) fresh
    | tail mode _ _ hK _ _ _ _ =>
      rcases kinds with mem | mem | old
      · refine ⟨mode, X, has, ?_⟩
        unfold framed
        rw [hK, List.mem_singleton.mp mem]
        simp
      · exact absurd mem (by simp)
      · exact absurd (w.inv.acts b old.1) fresh
    | link mode _ _ _ _ _ _ _ _ _ =>
      rcases kinds with mem | mem | old
      · exact absurd mem (by simp)
      · obtain ⟨y, hy, is⟩ := List.mem_map.mp mem
        refine ⟨mode, y, started y hy, ?_⟩
        unfold framed
        have first : (y.id, 0) = b := is
        rw [(born y hy).keys, ← first]
        simp
      · exact absurd (w.inv.acts b old.1) fresh
    | _ =>
      rcases kinds with mem | mem | old
      · exact absurd mem (by simp)
      · exact absurd mem (by simp)
      · exact absurd (w.inv.acts b old.1) fresh
  obtain ⟨mode, y, hy, hb⟩ := stands
  have live : src ≠ .terminate := by
    intro e
    subst e
    rw [HeldLive.terminateStrands step] at hy
    exact fresh (frame_allocated reach hy hb)
  obtain ⟨f, is, begins⟩ := begins_head reach step live look mode idle top fresh y hy hb
  rcases begun_pred run below begins lt with same | before
  · exact absurd (same ▸ al) fresh
  · exact is ▸ before

theorem Holds.step (run : RunTo c env ms p) (stay : RowsStayLocalIn c env (ms p)) (copies : CopiesHoldNone ms p)
    (after : j < t) (lt : t < p) (al : FrameStep.Allocated (ms t) A) (H : Holds c env ms j p A t) :
    Holds c env ms j p A (t + 1) := by
  intro b i h below found q hq
  have reach := run.started (Nat.le_of_lt lt)
  have w := FrameReach.struct_reaches reach
  obtain ⟨src, step⟩ := run.2 t lt
  rcases FrameReach.taken w.inv w.nd w.org step with ⟨_, same⟩ | ⟨x, X, new, gone, B, look, moved, more⟩
  · rw [same] at found
    exact H b i h below found q hq
  have mem : x ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have redirects := redirects_members reach x mem
  obtain ⟨feeds, _⟩ := more (given_at run stay lt step look)
  rcases feeds _ _ found (fun e => by rw [e] at hq; cases hq) with
    was | ⟨a, ks, L, b', i', top, idle, eq, own, named⟩
  · exact H b i h below was q hq
  cases eq
  -- What the running frame passes on is reached where that frame is under `A`.
  have passes : BegunFrom c env ms p A a → Reached c env ms j p A q := by
    intro mine
    rcases named with all | ⟨z, d, k, near, root, held⟩
    · exact H.near mine redirects (all q hq)
    · rw [root] at held
      rcases H.near mine redirects near d k root with under | copy | lent
      · exact H d k h under held q hq
      · rw [root] at copy
        rw [copies t _ h lt copy held] at hq
        cases hq
      · obtain ⟨key, via⟩ := lent
        exact fun _ _ _ => .inr (.inr ⟨key, .through via root after lt held hq (ov_covers_refl q)⟩)
  rcases own with rfl | fresh | handed
  · exact passes below
  · have w' := FrameReach.struct_reaches (run.started lt)
    exact passes (begun_running run lt al step look moved top idle fresh
      (w'.inv.bound b i (by rw [found]; rfl)) below)
  · exact H.near below (fun _ none_ => by cases none_) (handed q hq)

/-- Each reference held under `A` names reached places, at every turn after
`A` began. -/
theorem holds (run : RunTo c env ms p) (stay : RowsStayLocalIn c env (ms p)) (copies : CopiesHoldNone ms p)
    {z : StrandId} {st : Strand P} {g : Frame P} (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A)
    (after : j < t) (upto : t ≤ p) : Holds c env ms j p A t := by
  have jp : j < p := Nat.lt_of_lt_of_le after upto
  have first : FrameStep.Allocated (ms (j + 1)) A := by
    obtain ⟨_, y, hy, mem, _⟩ := begun_fresh begins
    exact frame_allocated (run.started jp) hy mem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ t from after)
  induction k with
  | zero => exact holds_first run begins jp
  | succ k ih =>
    have less : j + 1 + k < p := upto
    have since : j < j + 1 + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right _ _)
    refine Holds.step run stay copies since less ?_ (ih since (Nat.le_of_lt less))
    exact allocated_along (run.started jp) (run.reaches (Nat.le_add_right _ _) (Nat.le_of_lt less)) first

/-! ## The places a later step still has to write or release -/

/-- A cell the strand of record `y` joins into was named by a row of its
running activation. -/
def CellsNamed (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (y : Strand P) : Prop :=
  ∀ ids cells k, y.mode = .joining ids cells k → ∃ f rest, y.frames = f :: rest ∧ ∀ cl ∈ cells,
    ∃ i s st fr ctl, i < t ∧ stepBy c env (ms i) s = some (ms (i + 1)) ∧ RowAt c env (ms i) s st fr ctl ∧
      fr.act = f.act ∧ cl.cell ∈ ctl.places ∧ y.redirect = st.redirect

theorem cells_named (run : RunTo c env ms p) : ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, CellsNamed c env ms t y := by
  intro t
  induction t with
  | zero =>
    intro _ y mem ids cells k mode
    rw [run.1] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases mode
  | succ t ih =>
    intro upto y mem
    have less : t < p := upto
    have reach := run.started (Nat.le_of_lt less)
    have old := ih (Nat.le_of_lt less)
    obtain ⟨src, step⟩ := run.2 t less
    have stays : y ∈ (ms t).strands → CellsNamed c env ms (t + 1) y := by
      intro was ids cells k mode
      obtain ⟨f, rest, frames, each⟩ := old y was ids cells k mode
      refine ⟨f, rest, frames, fun cl hcl => ?_⟩
      obtain ⟨i, s, st, fr, ctl, lt, named⟩ := each cl hcl
      exact ⟨i, s, st, fr, ctl, Nat.lt_succ_of_lt lt, named⟩
    by_cases live : src = .terminate
    · subst live
      rw [HeldLive.terminateStrands step] at mem
      exact stays mem
    rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, _, ered, _, turn, all⟩⟩
    · exact stays (keep y mem)
    · exact stays (keep y mem)
    rcases all y mem with rfl | ⟨was, _⟩ | ⟨_, mode₀, _⟩
    · intro ids cells k mode
      rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | turn
      · obtain ⟨⟨g, frames, act⟩, _⟩ := turn.joins ids cells k mode
        refine ⟨g, fs, frames, fun cl hcl => ?_⟩
        rcases turn.cells ids cells k mode with none_ | ⟨_, members, next, is⟩
        · rw [none_] at hcl
          cases hcl
        · have named : cl.cell ∈ ctl.places := by
            rw [is]
            show cl.cell ∈ cells.map (·.cell)
            exact List.mem_map.mpr ⟨cl, hcl, rfl⟩
          exact ⟨t, _, x, f, ctl, Nat.lt_succ_self t, ran_step step live look ran.mode, ran_row reach step look ran,
            act.symm, named, ered⟩
      · obtain ⟨mode', frames⟩ := turn.joins ids cells k mode
        obtain ⟨f, rest, was, each⟩ := old x (List.mem_of_find?_eq_some look) ids cells k mode'
        refine ⟨f, rest, frames.trans was, fun cl hcl => ?_⟩
        obtain ⟨i, s, st, fr, ctl, lt, mine, row, act, named, red⟩ := each cl hcl
        exact ⟨i, s, st, fr, ctl, Nat.lt_succ_of_lt lt, mine, row, act, named, ered.trans red⟩
    · exact stays was
    · intro ids cells k mode
      rw [mode₀] at mode
      cases mode

/-- A part that a join combines lies under the cell the site lists. -/
theorem part_covered {store : Store} {acts : List ActId} {cells : List Cell} {x : CellPart}
    (h : x ∈ joinedParts store acts 0 cells) : ∃ cl ∈ cells, cl.cell.covers x.cell = true := by
  obtain ⟨cl, at_, _, _, part⟩ := joinedParts_in h
  refine ⟨cl, List.mem_of_getElem? at_, ?_⟩
  unfold CellPlaces.Part at part
  split at part
  · rw [part.1]
    exact ov_covers_refl _
  · obtain ⟨n, _, eq, _⟩ := part
    rw [eq]
    exact ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩

theorem _root_.Kernel.LocalTo.less {stores : List Store} {a : ActId} {redirect : List (CellPlaces × Place)}
    {z q : Place} (h : LocalTo stores a redirect z) (over : z.covers q = true) : LocalTo stores a redirect q := by
  intro d i root
  rcases h d i ((ov_covers_iff.mp over).1.symm.trans root) with own | ⟨e, he, cov⟩ | ⟨s, hs, name, v, found, w, hw, cov⟩
  · exact .inl own
  · exact .inr (.inl ⟨e, he, ov_covers_trans cov over⟩)
  · exact .inr (.inr ⟨s, hs, name, v, found, w, hw, ov_covers_trans cov over⟩)

/-- Every activation begun from one that a step began was begun by a step. -/
theorem origin {z : StrandId} {st : Strand P} {g : Frame P} (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A)
    (jp : j < p) {b : ActId} (below : BegunFrom c env ms p A b) :
    ∃ i s st g, i < p ∧ BeginsAt c env (ms i) s st g (ms (i + 1)) b := by
  cases below with
  | self => exact ⟨j, z, st, g, jp, begins⟩
  | step _ begins' lt' => exact ⟨_, _, _, _, lt', begins'⟩

private theorem object_root {k : ObjKind} {o : ObjId} {d : ActId} {i : String} (root : k.root o = .binding d i) :
    False := by
  cases k <;> cases root

/-- A property that the bindings of the activations under `A` have, and each
place that a step of one of them names. -/
structure Names (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (A : ActId) (Q : Place → Prop) : Prop where
  mine : ∀ {d i} {q : Place}, BegunFrom c env ms p A d → q.root = .binding d i → Q q
  /-- A place of a control, whatever turn ran it. -/
  named : ∀ {i : Nat}, i < p → ∀ {s : StrandId} {st : Strand P} {fr : Frame P} {ctl : Control P},
    stepBy c env (ms i) s = some (ms (i + 1)) → RowAt c env (ms i) s st fr ctl → BegunFrom c env ms p A fr.act →
    ∀ {z q : Place}, z ∈ ctl.places → z.covers q = true → Q (st.reached q)
  /-- A place that a row accesses. -/
  used : ∀ {i : Nat}, i < p → ∀ {s : StrandId} {st : Strand P} {fr : Frame P} {store : Store} {evs : List RowEvent}
    {ctl : Control P}, stepBy c env (ms i) s = some (ms (i + 1)) → RunningFrame c env (ms i) s st fr →
    execRow st.reach (Code.rowAt c fr.point fr.act) (ms i).store [] = .ok store evs ctl → BegunFrom c env ms p A fr.act →
    ∀ a ∈ RowEvent.accesses evs, Q a.place
  /-- A place that the test of a guard reads. -/
  tested : ∀ {i : Nat}, i < p → ∀ {y : Strand P} {f : Frame P} {rest : List (Frame P)} {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} {reads : List Access}, stepBy c env (ms i) y.id = some (ms (i + 1)) →
    y ∈ (ms i).strands → y.pending = [] → y.mode = .atomic o h seen next → y.frames = f :: rest →
    seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) (ms i).store [] = .ok (true, reads) → BegunFrom c env ms p A f.act →
    ∀ a ∈ reads, Q a.place

/-- An access that the machine makes for an object itself: a guard's read of a
word, the release of an object with no handle left, or the first write of an
object that an activation under `A` creates. -/
abbrev ForObject (c : C) (env : Env) (ms : Nat → Machine P) (p t : Nat) (s : StrandId) (A : ActId) (a : Access) : Prop :=
  (∃ o, a.place.root = .word o) ∨ OwnRelease (ms t) s a ∨
    ∃ (k : ObjKind) (o : ObjId), a.place.root = k.root o ∧ CreatedUnder c env ms p A t o

/-- What the activations of a run may still do outside themselves at a turn. -/
structure Setting (c : C) (env : Env) (ms : Nat → Machine P) (j p : Nat) (A : ActId) : Prop where
  run : RunTo c env ms p
  stay : RowsStayLocalIn c env (ms p)
  begun : ∃ z st g, BeginsAt c env (ms j) z st g (ms (j + 1)) A
  before : j < p
  copies : CopiesHoldNone ms p

namespace Setting

variable (S : Setting c env ms j p A)
include S

theorem held (after : j < t) (upto : t ≤ p) : Holds c env ms j p A t := by
  obtain ⟨_, _, _, begins⟩ := S.begun
  exact holds S.run S.stay S.copies begins after upto

theorem later {b : ActId} (below : BegunFrom c env ms p A b) (upto : t ≤ p) (al : FrameStep.Allocated (ms t) b) :
    j < t := by
  obtain ⟨_, _, _, begins⟩ := S.begun
  exact begun_later S.run begins S.before below upto al

/-- Every place that a step under `A` names is reached. -/
theorem names : Names c env ms p A (Reached c env ms j p A) where
  mine := fun below root d i eq => by
    cases root.symm.trans eq
    exact .inl below
  named := by
    intro i lt s st fr ctl mine row below z q mem over
    obtain ⟨running, store, evs, ran⟩ := row
    have after := S.later below (Nat.le_of_lt lt) (running_allocated running)
    exact (S.held after (Nat.le_of_lt lt)).strand running.1 below (running_mem running).1
      ((row_local S.run S.stay lt running mine ran _ (List.mem_append_right _ mem)).less over)
  used := by
    intro i lt s st fr store evs ctl mine running ran below a mem
    have after := S.later below (Nat.le_of_lt lt) (running_allocated running)
    exact (S.held after (Nat.le_of_lt lt)).near below (redirects_members running.1 _ (running_mem running).1)
      (row_local S.run S.stay lt running mine ran a.place (List.mem_append_left _ (accesses_places mem)))
  tested := by
    intro i lt y f rest o h seen next reads mine hy owes mode frames len ran below a mem
    have le := Nat.le_of_lt lt
    have reach := S.run.started le
    have after := S.later below le (frame_allocated reach hy (head_framed frames))
    have before := stay_before S.stay (S.run.reaches le (Nat.le_refl p))
    have near := (before.2.2.2 _ _ _ _ _ _ _ _ true _ ⟨reach, .refl _⟩ hy mode frames len ran).2 a mem
    rw [Lineage.reachRedirect] at near
    exact (S.held after le).near below (redirects_members reach _ hy) near

section
variable {Q : Place → Prop} (N : Names c env ms p A Q)
include N

omit S in
theorem named_at {names : Control P → List Place} (sub : ∀ ctl : Control P, ∀ q ∈ names ctl, q ∈ ctl.places)
    (upto : t ≤ p) {a : ActId} (below : BegunFrom c env ms p A a) {d : Place} (h : NamedAt names c env ms t a d) :
    Q d := by
  obtain ⟨i, s, st, fr, ctl, lt, mine, row, act, q, mem, eq⟩ := h
  rw [eq]
  exact N.named (Nat.lt_of_lt_of_le lt upto) mine row (act ▸ below) (sub ctl q mem) (ov_covers_refl q)

/-- A destination of the results of an activation under `A` has the property,
or is one of `A`'s own. -/
theorem destination {b : ActId} (below : BegunFrom c env ms p A b) :
    ∀ {i : Nat} {s : StrandId} {st : Strand P} {g : Frame P}, BeginsAt c env (ms i) s st g (ms (i + 1)) b → i < p →
      ∀ {d : Place}, ResultOf (ms (i + 1)) b d → Q d ∨ ResultOf (ms (j + 1)) A d := by
  induction below with
  | self =>
    intro i s st g begins ip d res
    obtain ⟨_, _, _, first⟩ := S.begun
    obtain ⟨same, _, _⟩ := begins_once S.run begins ip first S.before
    rw [same] at res
    exact .inr res
  | @step i₀ s₀ st₀ g₀ b before begins₀ lt₀ ih =>
    intro i s st g begins ip d res
    obtain ⟨_, _, same⟩ := begins_once S.run begins₀ lt₀ begins ip
    have up : BegunFrom c env ms p A g.act := by rw [← same]; exact before
    rcases result_named S.run ip begins res with ⟨ctl, row, q, mem, eq⟩ | ⟨_, q, mem, eq⟩
    · rw [eq]
      exact .inl (N.named ip begins.step row up (callWrites_places mem) (ov_covers_refl q))
    · obtain ⟨_, _, _, first⟩ := S.begun
      obtain ⟨k, s₁, st₁, g₁, kp, begins₁⟩ := origin first S.before up
      obtain ⟨hst, hg⟩ := running_mem begins.running
      have ki := begun_before S.run (Nat.le_of_lt ip) (running_allocated begins.running) begins₁ kp
      have mine := (kept S.run i (Nat.le_of_lt ip) st hst).dests g hg q mem k s₁ st₁ g₁ ki begins₁
      rw [← eq] at mine
      rw [← same] at begins₁ mine
      exact ih begins₁ kp mine

/-- **An access made under `A` is at a place with the property, at a copy of a
cell, at a destination of `A`'s own results, or one for an object.** -/
theorem accessAt (lt : t < p) {n : Nat} {s : StrandId} {x : ActId} {a : Access} (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p A x) : Q a.place ∨
      CopyRoot a.place.root ∨ InResult (ms (j + 1)) A a.place ∨ ForObject c env ms p t s A a := by
  have le := Nat.le_of_lt lt
  have reach := S.run.started le
  obtain ⟨src, step⟩ := S.run.2 t lt
  obtain ⟨con, live, y, look, why⟩ := cause reach step made.listed
  obtain ⟨y', look', act⟩ := made.actor
  obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have K := kept S.run t le y hy
  have owned : ∀ {b : ActId} {d : Place}, y.actor = some b → NamedAt Control.ownPlaces c env ms t b d →
      Q d := by
    intro b d is h
    have under : BegunFrom c env ms p A b := Option.some.inj (act.symm.trans is) ▸ below
    exact named_at N (fun _ _ => ownPlaces_places) le under h
  have waited : ∀ {f : Frame P} {rest : List (Frame P)} {d : Place}, y.pending = [] → y.frames = f :: rest →
      NamedAt Control.callWrites c env ms t f.act d → Q d := by
    intro f rest d owes frames h
    have under : BegunFrom c env ms p A f.act := Option.some.inj (act.symm.trans (actor_head owes frames)) ▸ below
    exact named_at N (fun _ _ => callWrites_places) le under h
  cases why with
  | @row f fs store evs ctl ran here =>
    have same := Option.some.inj (act.symm.trans (actor_head ran.owes ran.frames))
    have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
    have running : RunningFrame c env (ms t) s y f :=
      ⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩
    have under : BegunFrom c env ms p A f.act := same ▸ below
    obtain ⟨physical, hit, rfl⟩ := Option.map_eq_some_iff.mp here
    exact .inl (N.used lt mine running ran.row under physical (List.mem_of_getElem? hit))
  | @control f fs store evs ctl ran by_ _ =>
    have same := Option.some.inj (act.symm.trans (actor_head ran.owes ran.frames))
    have mine := by_strand step con live look (by rw [ran.mode]; exact fun h => h)
    have running : RunningFrame c env (ms t) s y f :=
      ⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩
    have row : RowAt c env (ms t) s y f ctl := ⟨running, store, evs, ran.row⟩
    have under : BegunFrom c env ms p A f.act := same ▸ below
    cases by_ with
    | named q mem adm =>
      exact .inl (N.named lt mine row under (mem.elim callWrites_places ownPlaces_places) (ov_covers_refl q))
    | closed q mem adm => exact .inl (N.named lt mine row under (ownPlaces_places mem) (ov_covers_refl q))
    | returned q mem vs ret adm =>
      obtain ⟨_, _, _, first⟩ := S.begun
      obtain ⟨k, s₁, st₁, g₁, kp, begins₁⟩ := origin first S.before under
      have kt := begun_before S.run le (running_allocated running) begins₁ kp
      have res := K.dests f (running_mem running).2 q mem k s₁ st₁ g₁ kt begins₁
      exact (S.destination N under begins₁ kp res).imp id fun own => .inr (.inl ⟨_, own, ov_covers_refl _⟩)
    | discarded vs ret =>
      exact .inl (N.mine under rfl)
    | created kind walk v dest next is =>
      subst is
      exact .inr (.inr (.inr (.inr (.inr ⟨kind, _, rfl, t, s, y, x, Nat.le_refl t, mine,
        create_event reach mine look ran, look, act, below⟩))))
  | late by_ =>
    cases by_ with
    | release owes =>
      rcases K.owed _ (by rw [owes]; exact List.mem_cons_self) with whole | ⟨b, is, h | eq⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, whole, y, look, by rw [owes]; exact List.cons_ne_nil _ _⟩))))
      · exact .inl (owned is h)
      · have under : BegunFrom c env ms p A b := Option.some.inj (act.symm.trans is) ▸ below
        exact .inl (N.mine under (congrArg Place.root eq))
    | emptied owes found =>
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, ⟨_, _, rfl, ended_soon reach hy owes⟩, y, look,
        by rw [owes]; exact List.cons_ne_nil _ _⟩))))
    | given owes =>
      obtain ⟨b, is, h⟩ := K.owed _ (by rw [owes]; exact List.mem_cons_self)
      exact .inl (owned is h)
    | copied b i _ owes mode _ _ => exact .inr (.inl ⟨b, i, rfl⟩)
    | @reduced ids cells next cl _ owes mode mem here allowed =>
      obtain ⟨f, rest, frames, each⟩ := cells_named S.run t le y hy ids cells next mode
      obtain ⟨cell, hc, over⟩ := part_covered mem
      obtain ⟨i, s₁, st, fr, ctl, it, mine, row, same, named, red⟩ := each cell hc
      have under : BegunFrom c env ms p A fr.act := by
        rw [same, ← Option.some.inj (act.symm.trans (actor_head owes frames))]
        exact below
      have got := N.named (Nat.lt_trans it lt) mine row under named over
      rw [here, reached_same red]
      exact .inl got
    | @joined ids cells next i z d owes mode mem there to allowed =>
      obtain ⟨f, rest, frames, each⟩ := K.joins ids cells next mode
      exact .inl (waited owes frames (each i mem z (List.mem_of_find?_eq_some there) (Lineage.foundId there) d to))
    | word owes mode root => exact .inr (.inr (.inr (.inl ⟨_, root⟩)))
    | @test o h seen next reads _ owes mode all tested mem =>
      obtain ⟨f, rest, frames, same⟩ := actor_frame owes act
      have fits := ((PlacesAbove.along (stay_before S.stay (S.run.reaches le (Nat.le_refl p))) reach
        (.refl _)).1.1.strands s y look).mode
      rw [mode] at fits
      have len : seen.length = h.words.length := Nat.le_antisymm fits.2 (List.getElem?_eq_none_iff.mp all)
      have under : BegunFrom c env ms p A f.act := same.symm ▸ below
      have mine := by_strand step con live look (by rw [mode]; exact fun h => h)
      have id : y.id = s := Lineage.foundId look
      exact .inl (N.tested lt (id.symm ▸ mine) hy owes mode frames len tested under a mem)
    | @resumed k dest targets next v owes mode allowed =>
      obtain ⟨f, rest, frames, each⟩ := K.hosts k dest targets next (some v) mode
      exact .inl (waited owes frames (each dest List.mem_cons_self))
    | @produced k dest q targets next mode mem allowed =>
      obtain ⟨f, rest, frames, each⟩ := K.hosts k dest targets next none mode
      have owes : y.pending = [] := HostWaits.waits_reaches reach y hy (by rw [mode]; trivial)
      exact .inl (waited owes frames (each q (List.mem_cons_of_mem _ mem)))

end

/-- **An access made under `A` is at a reached place, at a copy of a cell, or
at a destination of `A`'s own results.** -/
theorem access (lt : t < p) {n : Nat} {s : StrandId} {x : ActId} {a : Access} (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p A x) : Reached c env ms j p A a.place ∨
      CopyRoot a.place.root ∨ InResult (ms (j + 1)) A a.place := by
  rcases S.accessAt S.names lt made below with reached | copy | result | ⟨o, root⟩ | ⟨_, ⟨k, o, eq, _⟩, _⟩ | ⟨k, o, root, _⟩
  · exact .inl reached
  · exact .inr (.inl copy)
  · exact .inr (.inr result)
  · exact .inl fun _ _ eq => by cases root.symm.trans eq
  · exact .inl fun _ _ root => (object_root ((congrArg Place.root eq).symm.trans root)).elim
  · exact .inl fun _ _ eq => (object_root (root.symm.trans eq)).elim

end Setting

#print axioms holds
#print axioms cells_named
#print axioms Setting.access

end Kernel.CallProof.InputReach
