import Whitefoot.DescribeProof.Others.Holds
import Whitefoot.OwnProofs.EntryKeySets

/-!
# Where a reference parameter pointed as its activation began (part L8, #2021)

An activation's record keeps the store it began in, and a root that stands for a
reference parameter's referent is placed where the parameter pointed there. In
each running execution, for each frame of each strand, that place is one the
activation reaches and no binding of the activation; where it is in an object's
state, the strand holds the object and an atomic statement is open in a frame
below (`given`). The call that began the activation passed the reference, from the
statement open in the caller or from a parameter of the caller (`row_leaves`), and
a frame below stays where it is, so its statement stays open and the strand holds
the object until the activation has ended.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Parameters

open CallProof Home Others

/-! ## The frames a step leaves -/

section Frames

variable {P : Type}

/-- Each frame of `gs`, with the frames below it, is one of `fs` but for the
frame's own point and children. -/
def Kept (fs gs : List (Frame P)) : Prop :=
  ∀ g rest, (g :: rest) <:+ gs → ∃ k, (k :: rest) <:+ fs ∧ k.act = g.act

theorem Kept.refl (fs : List (Frame P)) : Kept fs fs := fun g _ sub => ⟨g, sub, rfl⟩

theorem Kept.head {f f' : Frame P} {fs : List (Frame P)} (same : f'.act = f.act) : Kept (f :: fs) (f' :: fs) := by
  intro g rest sub
  rcases List.suffix_cons_iff.1 sub with eq | below
  · cases eq
    exact ⟨f, List.suffix_refl _, same.symm⟩
  · exact ⟨g, below.trans (List.suffix_cons _ _), rfl⟩

theorem Kept.below (f : Frame P) (fs : List (Frame P)) : Kept (f :: fs) fs :=
  fun g _ sub => ⟨g, sub.trans (List.suffix_cons _ _), rfl⟩

theorem Kept.none_ (fs : List (Frame P)) : Kept fs [] := fun _ _ sub => by
  have := sub.length_le
  simp at this

/-- A move that begins no activation keeps the frames. -/
theorem move_kept {C : Type} [Code C P] {c : C} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
    (move : Move c new fs md gs md') (none_ : ∀ a, ¬ new a) : Kept fs gs := by
  cases move with
  | still => exact .refl _
  | leave => exact .head rfl
  | leaveNone => exact .refl _
  | next => exact .head rfl
  | enter => exact .head rfl
  | call _ opened => exact absurd opened (none_ _)
  | @inOrder f fs members cells n gs _ all =>
    cases gs with
    | nil => exact .head rfl
    | cons g gs => exact absurd (all g List.mem_cons_self).2.2 (none_ _)
  | ret => exact .below _ _
  | tail _ opened => exact absurd opened (none_ _)

/-- What a row's control leaves of its strand, or the strand it begins. -/
inductive After (m : Machine P) (st : Strand P) (f : Frame P) (fs : List (Frame P)) (ctl : Control P)
    (y : Strand P) : Prop where
  | kept : Kept st.frames y.frames → After m st f fs ctl y
  | call {entry q : P} {args : List (String × Held)} {dests : List Place} : ctl = .call entry args dests q →
      y = { st with frames := { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } ::
        { f with point := q } :: fs } → After m st f fs ctl y
  | start {entry q : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)} :
      ctl = .start entry args dest q walk →
      y = { id := f.origin ++ [(m.counts f.origin).started]
            frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0)
                         origin := f.origin ++ [(m.counts f.origin).started] }]
            resultTo := dest, resultRelease := walk } → After m st f fs ctl y

theorem row_after {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff es : List Effect} (frames : st.frames = f :: fs)
    (plain : (ctl.realizable || ctl.concurrent) = true)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∀ y ∈ n.strands, y ∈ m.strands ∨ After m st f fs ctl y := by
  have one : ∀ {X : Strand P}, n.strands = Strands.setL m.strands X → After m st f fs ctl X →
      ∀ y ∈ n.strands, y ∈ m.strands ∨ After m st f fs ctl y := by
    intro X e h y hy
    rw [e] at hy
    rcases out_set hy with rfl | old
    · exact .inr h
    · exact .inl old
  have goes : ∀ {X : Strand P} {k : Frame P}, X.frames = k :: fs → k.act = f.act → After m st f fs ctl X := by
    intro X k hf same
    refine .kept ?_
    rw [frames, hf]
    exact .head same
  cases ctl with
  | goto q => exact one (Strands.goto_strands ok) (goes rfl rfl)
  | call entry args dests resume => exact one (Strands.call_strands ok) (.call rfl rfl)
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro y hy
      rw [same] at hy
      exact .inl hy
    · exact one e (.kept (Kept.none_ _))
    · exact one e (.kept (Kept.none_ _))
    · refine one e (.kept ?_)
      rw [frames]
      exact .below _ _
  | start entry args dest q walk =>
    simp only [applyControl] at ok
    cases ok
    intro y hy
    rcases CleanupReached.mem_set hy with rfl | ⟨old, _⟩
    · exact .inr (goes rfl rfl)
    · rw [Machine.emit_strands, Strands.setCounts_strands] at old
      rcases List.mem_append.mp old with old | new
      · exact .inl old
      · exact .inr (.start rfl (List.mem_singleton.mp new))
  | join q => exact one (Strands.join_strands ok) (goes rfl rfl)
  | joinOne dest q =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (goes rfl rfl)
  | create kind walk value dest q => exact one (Strands.ctlCreate_strands ok) (goes rfl rfl)
  | share o dest q => exact one (Strands.ctlShare_strands ok) (goes rfl rfl)
  | scopeExit ends rel q =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes rfl rfl)
  | atomicBegin target header q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicBegin_strands ok
    exact one e (goes frames rfl)
  | atomicEnd q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    exact one e (goes rfl rfl)
  | host fn args waits dest writes q =>
    obtain ⟨_, e, _⟩ := Strands.ctlHost_strands ok
    exact one e (goes rfl rfl)
  | input dest q => exact one (Strands.ctlInput_strands ok) (goes rfl rfl)
  | endExecution fn args status dest =>
    intro y hy
    rw [Strands.ctlEnd_strands ok] at hy
    exact .inl hy
  | _ => simp [Control.realizable, Control.concurrent] at plain

end Frames

/-! ## What a call passes -/

section Rows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {u : Store} {evs : List RowEvent} {ctl : Control P}

/-- What a row of a realized run passes lies outside the activation it begins. -/
theorem row_passes (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u evs ctl) :
    StackOrder.Passed m.counts f.origin ctl ∧ (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  have admitted : (ctl.realizable || ctl.concurrent) = true := by
    have checked := acts
    simp only [stepActs, Bool.and_eq_true] at checked
    exact controlMatches_realizable checked.2
  refine ⟨?_, admitted⟩
  cases tr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    let d : RowWhole C P Ty := StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store := u, events := evs, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
    exact StackOrder.arguments d
  | true =>
    obtain ⟨_, ⟨n, rfl⟩, _⟩ := Suspended.transfer_row reach run res point body hn tr
    exact True.intro

/-- The place a reference points to is one it selects or the base of its range. -/
theorem referred_target {t : Store} {act : ActId} {x : String} {p : Place} (h : referredPlace t act x = some p) :
    ∃ v ts, t.root? (.binding act x) = some v ∧ v.targets = some ts ∧ (p ∈ ts ∨ p ∈ v.support.places) ∧
      ∀ o, p.root = .state o → ExitFacts.UsesState ts v.support o := by
  unfold referredPlace at h
  split at h
  · rename_i q ks found
    cases h
    exact ⟨_, _, found, rfl, .inl List.mem_cons_self, fun o root => .inl (.inl ⟨_, List.mem_cons_self, root⟩)⟩
  · rename_i b es ks found
    cases h
    exact ⟨_, _, found, rfl, .inr (List.mem_append_left _ (List.mem_map.2 ⟨b, Option.mem_toList.2 rfl, rfl⟩)),
      fun o root => .inl (.inr ⟨b, rfl, root⟩)⟩
  · cases h

/-- Where a reference that a call passes to a parameter points: where the callee
reaches, at no binding of the callee, and in an object's state only where the
caller's strand holds the object and a frame from the caller down has an open
statement. -/
theorem called_given (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: fs)
    {entry q : P} {args : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok u evs (.call entry args dests q)) {n : Machine P} (after : R.Reached n)
    (store : n.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) {x : String} {p : Place}
    (h : referredPlace n.store (f.origin, (m.counts f.origin).acts) x = some p) :
    ExitFacts.accessible (f.origin, (m.counts f.origin).acts) p.root ∧
      (∀ y, p.root ≠ .binding (f.origin, (m.counts f.origin).acts) y) ∧
      ∀ o, p.root = .state o → o ∈ st.holding ∧ ∃ k ∈ { f with point := q } :: fs, StateHeld.Opened R k := by
  obtain ⟨v, ts, bound, targets, place, uses⟩ := referred_target h
  have reaches := StackOrder.targetsAt after bound targets
  have unbegun : (f.origin, (m.counts f.origin).acts) ∉ m.store.acts := fun inside =>
    Nat.lt_irrefl _ ((PlaceFrame.reached reach.2.2.1).2.2.number _ inside)
  rw [store] at bound
  have mem : (x, v) ∈ args := EntryKeys.bound_value (StatementBindings.fresh_root reach res unbegun x) bound
  have outside : outsideAct (f.origin, (m.counts f.origin).acts) p = true := by
    have passes : StackOrder.ArgumentsOutside (f.origin, (m.counts f.origin).acts) args :=
      (row_passes reach run res).1
    have passed := passes (x, v) mem ts targets
    rcases place with here | here
    · exact List.all_eq_true.mp passed.1 p here
    · exact List.all_eq_true.mp passed.2 p here
  refine ⟨?_, fun y same => ?_, fun o root => ?_⟩
  · rcases place with here | here
    · exact reaches.1 p here
    · exact reaches.2 p here
  · simp [outsideAct, same] at outside
  · rcases (StateHeld.row_leaves atomicStackHolds reach run stack res).calls entry args dests q rfl o
      (.inl ⟨x, v, ts, mem, targets, uses o root⟩) with ⟨held, opened⟩ | named
    · exact ⟨held, _, List.mem_cons_self, opened⟩
    · have ready := FrameSteps.ready (StateHeld.heldTracking atomicStackHolds R) reach run.2.1
        (List.mem_of_find?_eq_some run.2.2.1)
      have frames := ready.running run.2.2.2.2.1
      rw [stack] at frames
      simp only [FrameSteps.Stack] at frames
      obtain ⟨held, k, below, opened⟩ := (show StateHeld.NamesHeld R _ _ _ _ from frames.1.2.2) o named
      exact ⟨held, k, List.mem_cons_of_mem _ below, opened⟩

/-- A strand's holding is as it was after a step, or was empty, or is. -/
theorem step_holding (reach : R.Reached m) {n : Machine P} (after : R.Reached n) {src : StepSource}
    (step : stepAt R.code R.env m src = some n) {x y : Strand P} (hx : x ∈ m.strands) (hy : y ∈ n.strands)
    (same : y.id = x.id) : y.holding = x.holding ∨ x.holding = [] ∨ y.holding = [] := by
  have listed : ∀ {k : Machine P} {z : Strand P}, R.Reached k → z ∈ k.strands → k.strand? z.id = some z :=
    fun reach mem => strand?_of_nodup (strandIds_nodup reach.2.2.1) mem
  have lx := listed reach hx
  have ly := listed after hy
  rw [same] at ly
  cases src with
  | strand t =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨z, hz, _⟩, _⟩ := stepStrand_next_shape raw
    obtain ⟨⟨z', hz', change⟩, others, _⟩ := holdingChangePoints _ _ _ R m n t z reach hz step
    by_cases own : x.id = t
    · rw [own] at lx ly
      obtain rfl := Option.some.inj (hz.symm.trans lx)
      obtain rfl := Option.some.inj (hz'.symm.trans ly)
      rcases change with same | ⟨_, _, _, _, _, _, _, _, empty, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩
      · exact .inl same
      · exact .inr (.inl empty)
      · exact .inr (.inr empty)
    · obtain ⟨y', hy', same⟩ := others x.id x own lx
      obtain rfl := Option.some.inj (hy'.symm.trans ly)
      exact .inl same
  | host t =>
    obtain ⟨z, k, dest, writes, next, _, hz, _, _, _, _, strands⟩ := HostCalls.produced_strands step
    rw [strands] at hy
    rcases HostCalls.mem_setL hy with rfl | ⟨hy, _⟩
    · have eq : z.id = x.id := same
      rw [← eq, (HoldingChanges.strand_id hz), hz] at lx
      obtain rfl := Option.some.inj lx
      exact .inl rfl
    · have eq := listed reach hy
      rw [same, lx] at eq
      obtain rfl := Option.some.inj eq
      exact .inl rfl
  | terminate =>
    rw [HeldLive.terminateStrands step] at hy
    have eq := listed reach hy
    rw [same, lx] at eq
    obtain rfl := Option.some.inj eq
    exact .inl rfl

end Rows

/-! ## The entry store of a record -/

section Entries

variable {P : Type} [BEq P] [PointReading P] {joinOf : P → Option String} {preds : P → List P}
  {opens : P → List (String × String)} {m : Machine P} {s : StrandId} {act : ActId}

private theorem into_entry : ∀ (as : List (StepArrival P)) (w : ArrivalState P) {r : ArrivalRecord P},
    w.get (s, act) = some r →
      ∃ r', (arrivalsInto joinOf preds opens w as m).get (s, act) = some r' ∧ r'.entry = r.entry
  | [], _, r, h => ⟨r, h, rfl⟩
  | a :: as, w, r, h => by
    obtain ⟨r1, h1, e1⟩ : ∃ r', (arrivalStep joinOf preds opens w a m).get (s, act) = some r' ∧
        r'.entry = r.entry := by
      by_cases same : (s, act) = (a.strand, a.frame.readAct)
      · rw [same] at h ⊢
        rw [step_get_self, h]
        exact ⟨_, rfl, rfl⟩
      · rw [step_get_other w a m same]
        exact ⟨r, h, rfl⟩
    obtain ⟨r2, h2, e2⟩ := into_entry as (arrivalStep joinOf preds opens w a m) h1
    exact ⟨r2, h2, e2.trans e1⟩

private theorem into_first : ∀ (as : List (StepArrival P)) (w : ArrivalState P),
    (∀ r, w.get (s, act) = some r → r.entry = m.store) →
      ∀ r, (arrivalsInto joinOf preds opens w as m).get (s, act) = some r → r.entry = m.store
  | [], _, h => h
  | a :: as, w, h => by
    refine into_first as (arrivalStep joinOf preds opens w a m) fun r hr => ?_
    by_cases same : (s, act) = (a.strand, a.frame.readAct)
    · rw [same] at h hr
      rw [step_get_self] at hr
      obtain rfl := Option.some.inj hr
      cases found : w.get (a.strand, a.frame.readAct) with
      | none => rfl
      | some r0 => exact h r0 found
    · rw [step_get_other w a m same] at hr
      exact h r hr

end Entries

/-! ## An execution -/

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- A record keeps its entry store. -/
theorem record_kept (m m0 : Machine SourcePt) (before : List (Machine SourcePt)) {s : StrandId} {act : ActId}
    {r : ArrivalRecord SourcePt} (h : recordOf R src (m0 :: before) s act = some r) :
    ∃ r', recordOf R src (m :: m0 :: before) s act = some r' ∧ r'.entry = r.entry := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) before m0
  have old : R.recordsOf src (m0 :: before) = some w := hw
  have new : R.recordsOf src (m :: m0 :: before) = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
      (R.symbolic src).opens w (stepArrivals m0 m) m) := recordsAt_cons hw
  unfold recordOf at h ⊢
  rw [old, Option.bind_some] at h
  rw [new, Option.bind_some]
  exact into_entry _ _ h

/-- A record made at the newest machine has that machine's store as its entry. -/
theorem record_first (m : Machine SourcePt) (prior : List (Machine SourcePt)) {s : StrandId} {act : ActId}
    (none_ : ∀ m0 before, prior = m0 :: before → recordOf R src prior s act = none) {r : ArrivalRecord SourcePt}
    (h : recordOf R src (m :: prior) s act = some r) : r.entry = m.store := by
  cases prior with
  | nil =>
    have new : R.recordsOf src [m] = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens [] (startArrivals m) m) := recordsAt_one m
    unfold recordOf at h
    rw [new, Option.bind_some] at h
    exact into_first _ _ (fun _ h => by simp [ArrivalState.get] at h) r h
  | cons m0 before =>
    have none_ := none_ m0 before rfl
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0
    have old : R.recordsOf src (m0 :: before) = some w := hw
    have new : R.recordsOf src (m :: m0 :: before) = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens w (stepArrivals m0 m) m) := recordsAt_cons hw
    unfold recordOf at h none_
    rw [old, Option.bind_some] at none_
    rw [new, Option.bind_some] at h
    exact into_first _ _ (fun r hr => by rw [none_] at hr; cases hr) r h

/-- An activation no machine up to the newest had numbered was in none before. -/
theorem unallocated {c : SiteCode} {a : ActId} : ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
    Execution c env (m :: prior) → ¬ FrameStep.Allocated m a →
      ∀ n later, (n :: later) <:+ (m :: prior) → ¬ FrameStep.Allocated n a := by
  intro prior
  induction prior with
  | nil =>
    intro m _ no n later sub
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact no
    · have := shorter.length_le
      simp at this
  | cons m0 before ih =>
    intro m ex no n later sub
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact no
    · obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
      exact ih m0 earlier (fun al => no (allocated_along (newest_reached earlier) (.step _ _ _ _ step (.refl _)) al))
        n later shorter

/-- What the record of the activation of the frame `g`, above the frames `rest` of a
strand that holds `held`, says of the references the activation was given. -/
def Given (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (opened : Frame SourcePt → Prop)
    (held : List ObjId) (g : Frame SourcePt) (rest : List (Frame SourcePt)) : Prop :=
  ∃ r, recordOf R src ms g.act.1 g.act = some r ∧ ∀ x p, referredPlace r.entry g.act x = some p →
    ExitFacts.accessible g.act p.root ∧ (∀ y, p.root ≠ .binding g.act y) ∧
      ∀ o, p.root = .state o → o ∈ held ∧ ∃ k ∈ rest, opened k

variable {w : Witness R} {permits : HostPermits}

/-- An activation the newest step began has that machine's store as its entry. -/
theorem born_given (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (ex : Execution (R.code src) env (m :: prior))
    {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (fresh : ∀ m0 before, prior = m0 :: before → ¬ FrameStep.Allocated m0 g.act) {opened : Frame SourcePt → Prop}
    {held : List ObjId} {rest : List (Frame SourcePt)}
    (facts : ∀ x p, referredPlace m.store g.act x = some p →
      ExitFacts.accessible g.act p.root ∧ (∀ y, p.root ≠ .binding g.act y) ∧
        ∀ o, p.root = .state o → o ∈ held ∧ ∃ k ∈ rest, opened k) :
    Given R src (m :: prior) opened held g rest := by
  have reach := newest_reached ex
  have own := Began.ready_id h free reach ready
  have some_ := ready_recorded ex ready
  rw [(ready_home h free reach ready).1] at some_
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.1 some_
  refine ⟨r, by rw [own]; exact record, fun x p at_ => facts x p ?_⟩
  rw [← record_first m prior (fun m0 before eq => ?_) record]
  · exact at_
  · subst eq
    obtain ⟨_, earlier⟩ := execution_tail ex
    cases found : recordOf R src (m0 :: before) s g.act with
    | none => rfl
    | some r0 =>
      obtain ⟨made, later, f', left, _⟩ := left_from (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 earlier s g.act r0 found
      have reachMade : Reaches (R.code src) env (Machine.start (R.code src)) made :=
        newest_reached (execution_suffix _ _ _ earlier left.1)
      have act : f'.act = g.act := by rw [← (ready_home h free reachMade left.2.1).1, left.2.2.1]
      refine absurd ?_ (unallocated before m0 earlier (fresh m0 before rfl) made later left.1)
      obtain ⟨_, z, hz, _, _, _, rest', frames⟩ := left.2.1
      exact frame_allocated reachMade (List.mem_of_find?_eq_some hz)
        (mem_framed.2 ⟨f', by rw [frames]; exact List.mem_cons_self, act⟩)

/-- In a running execution, each activation of a strand was given references only to
places it reaches outside itself, and to an object's state only where the strand holds
the object and an atomic statement is open in a frame below. -/
theorem given (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env) :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), Execution (R.code src) env (m :: prior) →
      m.ended = none → ∀ y ∈ m.strands, ∀ g rest, (g :: rest) <:+ y.frames →
        Given R src (m :: prior) (StateHeld.Opened (w.realized src env)) y.holding g rest := by
  intro prior
  induction prior with
  | nil =>
    intro m ex live y mem g rest sub
    have start : m = Machine.start (R.code src) := ex
    have reach := (owned_reached h free (newest_reached ex)).1
    subst start
    obtain rfl := List.mem_singleton.1 mem
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    rotate_left
    · have := shorter.length_le
      simp at this
    cases eq
    refine born_given h free ex (s := []) ⟨rfl, _, rfl, rfl, rfl, rfl, [], rfl⟩ (fun _ _ eq => nomatch eq) ?_
    intro x p at_
    obtain ⟨v, ts, bound, targets, _⟩ := referred_target at_
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts bound targets
    rw [FrameSteps.start_unrecorded] at last
    cases last
  | cons m0 before ih =>
    intro m ex live y mem g rest sub
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    have reach0 := (owned_reached h free (newest_reached earlier)).1
    have reach := (owned_reached h free (newest_reached ex)).1
    have step' : stepAt (w.realized src env).code (w.realized src env).env m0 from_ = some m := step
    -- The frames a strand had keep what they were given.
    have stays : ∀ x ∈ m0.strands, (∃ k, (k :: rest) <:+ x.frames ∧ k.act = g.act) →
        Given R src (m :: m0 :: before) (StateHeld.Opened (w.realized src env)) y.holding g rest := by
      rintro x hx ⟨k, below, act⟩
      obtain ⟨r, record, facts⟩ := ih m0 earlier live0 x hx k rest below
      rw [act] at record facts
      obtain ⟨r', record', entry⟩ := record_kept m m0 before record
      refine ⟨r', record', fun z p at_ => ?_⟩
      rw [entry] at at_
      obtain ⟨reaches, apart, states⟩ := facts z p at_
      refine ⟨reaches, apart, fun o root => ?_⟩
      obtain ⟨held, q, qmem, opened⟩ := states o root
      refine ⟨?_, q, qmem, opened⟩
      have idy := ExitHistory.frame_ids reach live mem g (sub.subset List.mem_cons_self)
      have idx := ExitHistory.frame_ids reach0 live0 hx k (below.subset List.mem_cons_self)
      rcases step_holding reach0 reach step' hx mem (by rw [← idy, ← idx, act]) with same | none_ | none_
      · rw [same]
        exact held
      · rw [none_] at held
        cases held
      · have stack := (atomicStackHolds _ _ _ (w.realized src env) m y.id y reach live
          (strand_listed (R := w.realized src env) reach.2.2.1 mem rfl)).1
        rw [none_] at stack
        exact absurd opened (StateHeld.closed_opened
          (StateRuns.closed_stack _ stack q (sub.subset (List.mem_cons_of_mem _ qmem))))
    have kept : ∀ x ∈ m0.strands, Kept x.frames y.frames →
        Given R src (m :: m0 :: before) (StateHeld.Opened (w.realized src env)) y.holding g rest :=
      fun x hx same => stays x hx (same g rest sub)
    by_cases row : ∃ t z, from_ = .strand t ∧ m0.strand? t = some z ∧ z.pending = [] ∧ z.mode = .run
    rotate_left
    · -- No row runs, so no activation begins.
      rcases step_moves step y mem with old | ⟨x, hx, ⟨move, _⟩ | ⟨_, _, _, _, _, _, _, opened, _⟩⟩
      · exact kept y old (.refl _)
      · refine kept x hx (move_kept move ?_)
        rintro a ⟨_, _, owes, mode, t, rfl, hz⟩
        exact row ⟨t, x, rfl, hz, owes, mode⟩
      · obtain ⟨_, _, owes, mode, t, rfl, hz⟩ := opened
        exact absurd ⟨t, x, rfl, hz, owes, mode⟩ row
    obtain ⟨t, z, rfl, hz, owes, mode⟩ := row
    obtain ⟨u, es, raw⟩ := stepBy_next step
    have eq : m = commit u es := ReplaySteps.commitOf step raw
    have zmem := List.mem_of_find?_eq_some hz
    have hy : y ∈ u.strands := by
      rw [eq] at mem
      exact mem
    cases frames : z.frames with
    | nil =>
      obtain ⟨going, ⟨z', here, live_⟩, room⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (hz.symm.trans here)
      unfold stepStrand at raw
      simp only [going, hz, room, live_, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
      unfold rowStep at raw
      simp only [frames] at raw
      cases raw
    | cons f fs =>
      obtain ⟨store, evs, ctl, exec, control⟩ := ReplaySteps.rowRaw raw hz owes mode frames
      have running : RunningFrame (w.realized src env).code (w.realized src env).env m0 t z f :=
        ⟨reach0.2.2.1, live0, hz, owes, mode, fs, frames⟩
      have res : (w.realized src env).result m0 z f = .ok store evs ctl := exec
      have counts : ∀ o, (ReplaySteps.rowMachine m0 z.id store evs).counts o = m0.counts o :=
        ReplaySteps.rowMachine_counts _ _ _ _
      have stores : m.store = u.store := by
        rw [eq]
        rfl
      obtain ⟨_, ⟨z', here, going⟩, _⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (hz.symm.trans here)
      have look := strand_listed (R := w.realized src env) reach.2.2.1 mem rfl
      rcases row_after (st := { z with steps := z.steps + 1 }) frames (row_passes reach0 running res).2 control y hy with
        old | after
      · rw [ReplaySteps.rowMachine_strands] at old
        exact kept y old (.refl _)
      cases after with
      | kept same => exact kept z zmem same
      | @call entry q args dests eqc eqy =>
        subst eqc
        rw [counts] at eqy
        have bound : m.store = bindArgs store (f.origin, (m0.counts f.origin).acts) args := by
          rw [stores, call_store control, counts, ReplaySteps.rowMachine_store]
        have hold : y.holding = z.holding := by rw [eqy]
        have framed_ : y.frames = { point := entry, act := (f.origin, (m0.counts f.origin).acts), dests, origin := f.origin } ::
            { f with point := q } :: fs := by rw [eqy]
        have within := sub
        rw [framed_] at within
        rcases List.suffix_cons_iff.1 within with eqs | shorter
        · cases eqs
          refine born_given h free ex (s := y.id) ⟨live, y, look, by rw [eqy]; exact going, by rw [eqy]; exact owes,
            by rw [eqy]; exact mode, _, framed_⟩ (fun m1 before' e => ?_) fun x p at_ => ?_
          · cases e
            exact fun al => Nat.lt_irrefl _ al.1
          · rw [hold]
            exact called_given reach0 running frames res reach bound at_
        · -- The frames from the caller down were there.
          refine stays z zmem ?_
          rw [frames]
          exact Kept.head (f := f) (f' := { f with point := q }) rfl g rest shorter
      | @start entry q args dest walk eqc eqy =>
        subst eqc
        rw [counts] at eqy
        have framed_ : y.frames = [{ point := entry, act := (f.origin ++ [(m0.counts f.origin).started], 0)
                                     origin := f.origin ++ [(m0.counts f.origin).started] }] := by rw [eqy]
        rw [framed_] at sub
        rcases List.suffix_cons_iff.1 sub with eqs | shorter
        rotate_left
        · have := shorter.length_le
          simp at this
        cases eqs
        have fresh : ¬ FrameStep.Allocated m0 (f.origin ++ [(m0.counts f.origin).started], 0) := fun al =>
          FrameReach.notReserved m0 f.origin al.2
        refine born_given h free ex (s := y.id) ⟨live, y, look, by rw [eqy], by rw [eqy], by rw [eqy], [], framed_⟩
          (fun m1 before' e => ?_) fun x p at_ => ?_
        · cases e
          exact fresh
        · obtain ⟨v, ts, there, targets, _⟩ := referred_target at_
          have bound : m.store = bindArgs store (f.origin ++ [(m0.counts f.origin).started], 0) args := by
            rw [stores, start_store control, counts, ReplaySteps.rowMachine_store]
          have unbegun : (f.origin ++ [(m0.counts f.origin).started], 0) ∉ m0.store.acts := fun inside =>
            Nat.lt_irrefl _ ((PlaceFrame.reached reach0.2.2.1).2.2.child _ _ inside)
          have passes : ∀ z ∈ args, z.2.targets = none := (row_passes reach0 running res).1
          have there' : (bindArgs store (f.origin ++ [(m0.counts f.origin).started], 0) args).root?
              (.binding (f.origin ++ [(m0.counts f.origin).started], 0) x) = some v := by
            rw [← bound]
            exact there
          have none_ := passes (x, v)
            (EntryKeys.bound_value (StatementBindings.fresh_root reach0 res unbegun x) there')
          rw [show v.targets = none from none_] at targets
          cases targets

end Execution

end DescribeProof.Parameters

end Kernel
