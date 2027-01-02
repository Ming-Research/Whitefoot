module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Forms.Entering
public import Whitefoot.DescribeProof.Forms.OpeningFollows
public import Whitefoot.DescribeProof.Forms.SharingCases
public import Whitefoot.DescribeProof.Forms.WaitingBinder
public import Whitefoot.DescribeProof.Forms.WaitingRead
public import Whitefoot.DescribeProof.GuardedStates
public import Whitefoot.DescribeProof.WritesFollow
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.DescribeProof.Forms.AtomicOpening

/-!
# The arrival before a waiting statement's guard (part L8, #2123)

Where a strand waits and no other strand holds an object its statement names, the
acts of the opening edge up to the guard are taken from the reading of the machine
that tests it: the walks of the handles, then for each name the entry of the
object's state and the binding (`waiting_opened`). They lead to one arrival with the machine's store and
validity, from which both the test that stops and the test that lets the strand in
go on. What the object's type says of its state is read in `opened_state` alone.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.Extend

/-- The guard's acts read and form values and place no root. -/
theorem guard_rootless {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat}
    {name site : String} {gs : List (Act σ)}
    (made : guardActs prm sp source fn pt tree rd fuel name site = some gs) : Formed.Rootless gs := by
  unfold guardActs at made
  split at made
  · obtain ⟨⟨acts, x⟩, found, eq⟩ := Option.map_eq_some_iff.1 made
    cases eq
    exact Formed.rootless_append (Formed.expr_rootless found) (Formed.rootless_cons rfl Formed.rootless_nil)
  · cases made
    exact Formed.rootless_nil

theorem rootless_stated {σ : StateSetting} {acts : List (Act σ)} (h : Formed.Rootless acts) :
    ∀ act ∈ acts, Formed.writesEffect act = false := fun act mem => by
  have one := h act mem
  cases act <;> first | rfl | exact one

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st : Strand SourcePt}
  {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic} {next : SourcePt}

/-- What the entry of a waiting statement's block says of an object's state holds
at the machine that tests its guard, of the object the store has at the binding
whose state the act opens. -/
theorem opened_state (guarded : GuardedStates R src m) {seen : List (Held × Nat)} (look : m.strand? s = some st)
    (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (alone : TargetsAvailable m s (hd.held o)) {state : State (R.setting src)}
    {acts : List (Act (R.setting src))} {binder ver site : String} {ty : (R.setting src).Ty}
    (transfer : (SPt.of f.point, some state, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (mem : Act.atomic (referentName binder) ver ty site ∈ acts) :
    ∃ i, m.store.root? (.binding f.act binder) = some (.ref ⟨.state i, []⟩) ∧
      ∃ w, m.store.get? ⟨.state i, []⟩ = some (.owned w) ∧ typedHeld (R.setting src) (.owned w) ty = true ∧
      ∀ k ∈ (R.setting src).carries ty, Holds (R.setting src).toRelSetting
        (binderFrame (R.setting src) m.store (R.history src m.trace) ((R.setting src).carriedClause k).1 (.state i) w ty)
        ((R.setting src).carriedClause k).2 := by
  obtain ⟨i, _, bound, rest⟩ :=
    guarded s f st callers o hd seen next look owes mode frames alone state acts _ ver ty site transfer mem
  unfold Reader.BoundObject at bound
  rw [referentBinding_referentName] at bound
  exact ⟨i, bound, rest⟩

variable (R src m prior s f o hd next) in
/-- The strand's frame `f` waits at an atomic statement for the objects of its header
`hd` with the target `o`. The acts `pre` of the edge into its block, all but the
guard's acts `gs`, are taken to the arrival `b`, whose store and validity are the
machine's. -/
structure Opened (fn : SourceFn) (tree : Tree) (entry : Arrival) (state : State (R.setting src))
    (pre gs : List (Act (R.setting src))) (b : ArrivalAt (R.setting src)) (inputs out : SValuation → Prop) : Prop where
  mem : fn ∈ (R.source src).fns
  fn_ : (R.source src).fn? f.point.fn = some fn
  caller : f.point.caller = none
  own : f.readAct = f.act
  here : f.point.pos ∈ fnPositions fn
  stands : stmtAt fn.body f.point.pos = some tree
  kind : tree.stmt.prod = "atomic_stmt"
  first : f.point.phase = 0
  targets : atomicTargets tree.stmt ≠ []
  entered : enterWith fn.body f.point.pos 0 = some entry
  dst : next = { fn := f.point.fn, pos := entry.1.1, phase := entry.1.2 }
  wellFormed : state.WellFormed = true
  formed : ∀ acts, (SPt.of f.point, some state, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    state.actsFormed acts = true
  atRow : R.RunAtRow src prior s f inputs
  started : R.StartedHold src (m :: prior) s f inputs
  edge : OnEdge R src f state (pre ++ gs)
  only : ∃ owns, symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
    mkEdge fn f.point [] 0 (some entry) (pre ++ gs) none owns
  guard_ : ∃ name site, guardActs (R.params src) (R.stateParams src) (R.source src) fn f.point tree.stmt
    (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (tree.stmt.tokens.length * 4 + 8)
    name site = some gs
  quiet : Formed.Rootless gs
  stays : ∀ root, .leave root ∉ pre ++ gs
  starts : ∀ reach t t' events entry args dest nxt rel,
    execRow reach (Code.rowAt (R.code src) f.point f.act) t [] ≠ .ok t' events (.start entry args dest nxt rel)
  along : Along R src m prior s f state inputs pre b out
  same : Alike m.store b.store
  valid : ∀ r ∈ (state.applyAll pre).roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
    Kernel.refValid m.trace (.binding f.readAct r.1)
  places : ∀ r, (∀ z ∈ atomicTargets tree.stmt, r ≠ referentName (binderName z.1 (f.point.pos ++ [0]))) →
    b.place r = (R.reading src m prior s f).place r
  named : ∀ z ∈ atomicTargets tree.stmt, ∃ i ∈ hd.held o,
    b.place (referentName (binderName z.1 (f.point.pos ++ [0]))) = some ⟨.state i, []⟩ ∧
      m.store.root? (.binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) = some (.ref ⟨.state i, []⟩)
  change : ∀ act : Act (R.setting src), act.changesStore = true → FollowsAfter R src m prior s f act
  follows : ∀ v, out v → CoversUnder (R.setting src) (state.applyAll pre) b v →
    versionsFollow (R.setting src) (state.applyAll pre) v b = true

set_option maxHeartbeats 1000000 in
/-- A waiting strand whose objects no other strand holds is at such an arrival. -/
theorem waiting_opened (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (codeFormed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (guarded : GuardedStates R src m) (live : m.ended = none)
    {seen : List (Held × Nat)} (look : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (alone : TargetsAvailable m s (hd.held o)) :
    ∃ fn tree entry state pre gs b inputs out,
      Opened R src m prior s f o hd next fn tree entry state pre gs b inputs out := by
  obtain ⟨made, earlier, strand, fn, tree, state, original, inputs, H, kind, first, atRow,
    along0, follows0, started, ⟨entry, entered, dst⟩, names⟩ :=
    waiting_start h covered free so others live look owes mode frames
  have opened := waiting_edge H h.accepts h.reads first kind entered
  dsimp only at opened
  obtain ⟨tag, done, ops, gs, owns, targets, read_, opsNames, ⟨name, site, guard_⟩, edge, only⟩ := opened
  let opens : List (Act (R.setting src)) := ops.flatMap ObjectOpening.acts
  have edge : OnEdge R src f state ((done ++ opens) ++ gs) := edge
  have edgeDone : OnEdge R src f state done := edge.before.before
  have name_of : ∀ op ∈ ops, ∃ z ∈ atomicTargets tree.stmt, op.binder = binderName z.1 (f.point.pos ++ [0]) := by
    intro op mem
    have mem : op.binder ∈ ops.map (·.binder) := List.mem_map_of_mem mem
    rw [opsNames] at mem
    obtain ⟨z, hz, eq⟩ := List.mem_map.1 mem
    exact ⟨z, hz, eq.symm⟩
  have op_of : ∀ z ∈ atomicTargets tree.stmt, ∃ op ∈ ops, op.binder = binderName z.1 (f.point.pos ++ [0]) := by
    intro z hz
    have mem : binderName z.1 (f.point.pos ++ [0]) ∈ ops.map (·.binder) := by
      rw [opsNames]
      exact List.mem_map.2 ⟨z, hz, rfl⟩
    obtain ⟨op, inside, eq⟩ := List.mem_map.1 mem
    exact ⟨op, inside, eq⟩
  -- the walks of the handles
  obtain ⟨eaten, a, mid, alongA, storeA, rootedA, validA⟩ := waiting_read h expressions H live look owes mode frames
    kind (fun z hz => (names z hz).2) read_ along0 edgeDone
  -- the state there
  obtain ⟨after, transfer⟩ := id edge
  have all := H.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at all
  obtain ⟨⟨⟨formedDone, formedOpens⟩, _⟩, _⟩ := all
  have initial := wellFormed_iff.1 H.wellFormed
  have well := RootTypes.applyAll_wf h.laws initial formedDone
  have rootless : Formed.Rootless done := eaten.rootless
  obtain ⟨entryA, tookA, placesA⟩ := acts_keep h.laws alongA.taken H.wellFormed formedDone along0.admits
  have placeA : a.place = (R.reading src m prior s f).place := funext fun r => placesA r (unplaced rootless r)
  -- the objects' states
  have empty : st.holding = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, empty, _⟩ := GuardReads.waiting_frame
      (h.runsAt free (newest_reached so.execution)).source
      (h.runsAt free (newest_reached so.execution)).owned.2 live look owes mode frames
    exact empty
  have away : ∀ i, ReferentsApart (state.applyAll done) a (.state i) := fun i =>
    referents_along h.laws initial formedDone
      (referents_of (others.apart s f st callers i look frames (by rw [empty]; exact List.not_mem_nil) state H.state))
      fun r _ => congrFun placeA r
  obtain ⟨_, folds, _⟩ := transfer_covers (post := opens ++ gs ++ after) covered R src h.accepts h.reads h.laws h.sound
    (by simpa only [List.append_assoc] using transfer) H.state (standing_run along0.stands) alongA.taken
  have stored : ∀ z ∈ atomicTargets tree.stmt, ∃ i : ObjId,
      m.store.get? (Place.binding f.act (binderName z.1 (f.point.pos ++ [0]))) = some (.ref ⟨.state i, []⟩) := by
    intro z hz
    obtain ⟨⟨i, _, at_⟩, _⟩ := names z hz
    rw [H.own] at at_
    exact ⟨i, at_⟩
  have binders := (waiting_binder h covered free so others look owes mode frames H.fn_ H.stands stored).1
  have named := waiting_named h covered free so others live look owes mode frames H.fn_ H.stands stored H.state
  have inside : ∀ op ∈ ops, Act.atomic (referentName op.binder) (op.tag "state") op.sty (op.tag "atomic") ∈
        ((done ++ opens) ++ gs) ++ after :=
      fun op mem => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨op, mem, List.mem_cons_self⟩)))
  have actual : ∀ op ∈ ops, ∀ i, Opens (R.setting src) m.store (R.history src m.trace) m.trace f.readAct
      op.binder op.sty i → ∃ n rest own, (n :: rest) <:+ (m :: prior) ∧
        GuardedStates.OneType w src env start received n i own ∧ R.ownType src op.sty = some own ∧
        ∃ handle, (R.cells src).state handle = some own := by
    intro op mem i opening
    obtain ⟨j, n, rest, own, _, bound, sub, one, mapped⟩ :=
      GuardedStates.begun_type (h.runsAt free (newest_reached so.execution)).toLandsAt covered so
        look mode frames transfer (inside op mem)
    have stored : Reader.BoundObject m.store f.act i (referentName op.binder) := by
      unfold Reader.BoundObject
      rw [referentBinding_referentName, ← H.own]
      exact opening.stored
    obtain rfl := GuardedStates.bound_unique bound stored
    exact ⟨n, rest, own, sub.trans (List.suffix_cons _ _), one, mapped⟩
  have ready : ∀ op ∈ ops, ∃ i, Opens (R.setting src) m.store (R.history src m.trace) m.trace f.readAct op.binder
      op.sty i := by
    intro op mem
    obtain ⟨i, at_, state_⟩ := opened_state guarded look owes mode frames alone transfer (inside op mem)
    obtain ⟨z, hz, eq⟩ := name_of op mem
    obtain ⟨bound, spared⟩ := binders z hz
    rw [← eq, ← H.own] at bound spared
    rw [← H.own] at at_
    exact ⟨i, state_, by rw [eq]; exact binder_own _ _, at_, bound, spared⟩
  have trace : (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace = m.trace := by
    unfold Machine.emit
    split
    · simp
    · rfl
  have alikeA : Alike m.store a.store := by
    rw [storeA]
    exact .refl _
  obtain ⟨b, out, taken, same, _, _, placeB, validB⟩ := openings_taken h.laws h.validity ops well formedOpens
    rootedA (act := f.readAct) (t := m.trace) (old := R.history src m.trace) away alikeA
    (by
      have kept : ConstantsKept (R.setting src).toRelSetting a.entry a.store := fun x ty k hx => (folds x ty k hx).1
      rw [storeA] at kept
      exact kept)
    ready
    (fun x hx y hy i first second => by
      obtain ⟨_, _, _, sub, one, tx, handle, stateTy⟩ := actual x hx i first
      obtain ⟨_, _, _, sub', two, ty, _⟩ := actual y hy i second
      obtain rfl := GuardedStates.OneType.same so.execution sub sub' one two
      exact h.types.state_injective handle _ _ _ stateTy tx ty)
    (fun _ _ i _ rv mem placed => by
      obtain ⟨r, before, eq⟩ := rootless_roots rootless state rv mem
      have off := others.apart s f st callers i look frames (by rw [empty]; exact List.not_mem_nil) state H.state
      have check := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 off r before)).1
      rw [eq, ← congrFun placeA rv.1, placed, Option.all_some] at check
      simp at check)
    (fun op mem => by
      obtain ⟨z, _, eq⟩ := name_of op mem
      rw [eq]
      exact (congrFun placeA _).trans (reading_place (binder_own _ _)))
    (fun r mem => by rw [validA r mem, trace])
    (fun r mem q at_ => by
      obtain ⟨r', before, eq⟩ := rootless_roots rootless state r mem
      rw [← eq] at at_ ⊢
      rcases named r' before q ((congrFun placeA _).symm.trans at_) with own | outside
      · cases constant : constantOfRoot r'.1 with
        | none => exact .inl (own.trans (rootPlace_binding _ constant))
        | some c =>
          rw [rootPlace_of _ constant] at own
          subst own
          exact .inr ⟨fun _ => nofun, fun v got =>
            constant_owned (DescribeProof.ClauseReads.reaches_of_mem so.execution List.mem_cons_self) got⟩
      · exact .inr outside) mid
  -- the versions
  have frame : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have outside := waiting_outside h free so.execution live look frame owes H.own
  have change : ∀ act : Act (R.setting src), act.changesStore = true → FollowsAfter R src m prior s f act :=
    fun _ changes => writes_follow covered codeFormed h.static outside changes
  have followsA : ∀ v, mid v → CoversUnder (R.setting src) (state.applyAll done) a v →
      versionsFollow (R.setting src) (state.applyAll done) v a = true :=
    more_follow h.laws change (.point _ _ H.state along0.stands) H.wellFormed H.formed
      done [] (.nil _ _ _) (follows0 state H.state)
      alongA.taken edgeDone (rootless_stated rootless)
      (fun act mem crossed => nomatch (rootless.within act mem).symm.trans crossed)
      (fun pre root post eq => nomatch (show true = false from rootless (.leave root) (by rw [eq]; simp)))
  have followsB := kept_follows h.laws well.wellFormed formedOpens taken (openings_formals h.laws ops well formedOpens)
    (by rw [storeA]; exact same) followsA
  have gsRootless := guard_rootless guard_
  -- the statement's row starts no context
  have starts : ∀ reach t t' events entry args dest nxt rel,
      execRow reach (Code.rowAt (R.code src) f.point f.act) t [] ≠ .ok t' events (.start entry args dest nxt rel) := by
    intro reach t t' events entry args dest nxt rel ran
    rcases H.shape with row | ⟨_, prep⟩ | ⟨header, _⟩
    · rw [row] at ran
      have only_begins : RowFinishes (fun ctl => ∃ o hd n, ctl = .atomicBegin o hd n)
          (sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) := by
        refine begins_only (Began.atomicRow_binds H.fn_ H.caller H.stands kind first) ?_
        rintro ws ctl ⟨o, hd, n, eq, _⟩
        exact ⟨o, hd, n, eq⟩
      obtain ⟨_, _, _, no⟩ := own_execRow_finishes reach only_begins ran
      cases no
    · obtain ⟨_, no⟩ := (prep reach t).1 _ _ _ ran
      cases no
    · omega
  refine ⟨fn, tree, entry, state, done ++ opens, gs, b, inputs, out, {
    mem := H.mem, fn_ := H.fn_, caller := H.caller, own := H.own
    here := (H.listed h.accepts h.reads).2.2
    stands := H.stands, kind, first, targets, entered, dst, wellFormed := H.wellFormed, formed := H.formed, atRow
    started, edge, only := ⟨_, only⟩, guard_ := ⟨name, site, guard_⟩
    quiet := gsRootless, starts
    stays := fun root mem => ?_
    along := ⟨alongA.basis, alongA.taken.append taken, fun _ _ _ r => ?_⟩
    same
    valid := by rw [State.applyAll_append]; exact validB
    places := fun r away => ?_
    named := fun z hz => ?_
    change
    follows := by rw [State.applyAll_append]; exact followsB }⟩
  · rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact nomatch (show true = false from rootless _ mem)
      · obtain ⟨op, _, mem⟩ := List.mem_flatMap.1 mem
        simp [ObjectOpening.acts, openingActs] at mem
    · exact nomatch (show true = false from gsRootless _ mem)
  · rcases placeB r with ⟨op, _, i, _, eq, at_⟩ | ⟨_, still⟩
    · refine .inr ⟨?_, ?_, i, at_⟩
      · rw [eq, referentBinding_referentName]
        exact fun no => by cases no
      · rw [eq]
        exact constantOfRoot_referentName _
    · exact .inl (still.trans (congrFun placeA r))
  · rcases placeB r with ⟨op, mem, _, _, eq, _⟩ | ⟨_, still⟩
    · obtain ⟨z, hz, name⟩ := name_of op mem
      exact absurd (eq.trans (congrArg referentName name)) (away z hz)
    · exact still.trans (congrFun placeA r)
  · obtain ⟨op, mem, name⟩ := op_of z hz
    rcases placeB (referentName (binderName z.1 (f.point.pos ++ [0]))) with
      ⟨op', _, i, facts, eq, at_⟩ | ⟨off, _⟩
    · have same_ : binderName z.1 (f.point.pos ++ [0]) = op'.binder := by
        have both := congrArg referentBinding eq
        rw [referentBinding_referentName, referentBinding_referentName] at both
        exact Option.some.inj both
      have there := facts.stored
      rw [← same_] at there
      obtain ⟨⟨i', inside, held⟩, _⟩ := names z hz
      have held : m.store.root? (.binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) =
        some (.ref ⟨.state i', []⟩) := held
      have eq : i' = i := by
        have both := held.symm.trans there
        simpa using both
      exact ⟨i, eq ▸ inside, at_, there⟩
    · exact absurd (congrArg referentName name.symm) (off op mem)

end Kernel.FormsProof
