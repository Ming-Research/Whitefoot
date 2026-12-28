import Whitefoot.DescribeProof.Expressions.GuardSite
import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.Forms.ObjectGoes
import Whitefoot.DescribeProof.Forms.StartScope
import Whitefoot.DescribeProof.Forms.WaitingOpened
import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax

/-!
# The step into an atomic statement's block (part L8, #2123)

A strand that waits tests its guard once no other strand holds an object the
statement names. A test
that stops for an operation's domain reached the operation's site
(`waiting_guards`). A test that holds lets the strand into the block: the machine's
store and validity stay as they were (`statement_enters`, `valid_emit_quiet`), so
the arrival before the guard (`Opened`) is also the one the edge ends at
(`waiting_enters`).
-/

namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StrandLocal

/-! ## What the machine does -/

section Machines

/-- An event of this kind puts no reference and ends none. -/
def QuietKind : EvKind → Prop
  | .access a => a.kind = .read
  | .refBind .. | .scopeEnd _ | .atomicEnd _ => False
  | _ => True

theorem valid_after_all {r : Root} : ∀ (new : List Event) (t : History), (∀ e ∈ new, QuietKind e.kind) →
    Kernel.refValid (t ++ new.toArray) r = Kernel.refValid t r
  | [], t, _ => by simp
  | e :: new, t, quiet => by
    have one := quiet e List.mem_cons_self
    rw [ConsumeKeeps.append_cons_toArray, valid_after_all new _ fun x mem => quiet x (List.mem_cons_of_mem _ mem)]
    refine valid_after_quiet (fun q ts b kind => ?_) ?_ fun o kind => ?_
    · rw [kind] at one
      exact one
    · unfold invEvOf
      split
      · next a kind =>
        rw [kind] at one
        simp only [show a.kind = .read from one]
      · next rs kind =>
        rw [kind] at one
        exact one.elim
      · rfl
    · rw [kind] at one
      exact one

theorem valid_emit_quiet {P : Type} (m : Machine P) (s : StrandId) {ks : List EvKind} (quiet : ∀ k ∈ ks, QuietKind k)
    (r : Root) : Kernel.refValid (m.emit s ks).trace r = Kernel.refValid m.trace r := by
  obtain ⟨new, eq, kinds⟩ := OtherSteps.emit_appends m s ks
  rw [eq]
  exact valid_after_all new _ fun e mem => quiet _ (kinds e mem)

/-- A step of a strand that waits at an atomic statement keeps it waiting, or the
guard's test held and the strand goes on in the block, holding the objects the
statement names, with the events of its effects and of the test's reads. -/
theorem statement_enters {C P : Type} [Code C P] {c : C} {env : Env} {m N : Machine P} {s : StrandId} {st : Strand P}
    {es : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {f : Frame P}
    {callers : List (Frame P)} (live : m.ended = none) (look : m.strand? s = some st) (going : st.completed = false)
    (room : m.exhausted env = false) (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers) (raw : stepStrand c env m s = .next N es) :
    (∃ X, N.strand? s = some X ∧ X.goesOn = none) ∨
      ∃ reads X, (hd.held o).any (fun i => m.strands.any fun y => y.id != st.id && y.holding.contains i) = false ∧
        evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .ok (true, reads) ∧
        N.store = m.store ∧ N.trace = (m.emit st.id (hd.effects o ++ reads.map EvKind.access)).trace ∧
        N.strand? s = some X ∧ X.mode = .run ∧ X.pending = [] ∧ X.holding = hd.held o ∧
        X.frames = { f with point := next } :: callers := by
  have put : ∀ (M : Machine P) (X : Strand P), M.strands = m.strands → X.id = st.id →
      (M.setStrand X).strand? s = some X := fun M X same id => by
    show Strands.strandAt (Strands.setL M.strands X) s = some X
    rw [same]
    exact Strands.strandAt_setL_self look id.symm
  simp only [stepStrand, live, look, going, room, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
  simp only [atomicStep] at raw
  split at raw
  · split at raw
    · cases raw
      exact .inl ⟨_, put _ _ (Machine.emit_strands _ _ _) (by rfl), rfl⟩
    · cases raw
  · split at raw
    · cases raw
    · next free =>
      split at raw
      · cases raw
      · next reads tested =>
        cases raw
        refine .inr ⟨reads, _, Bool.eq_false_iff.mpr free, tested, Machine.emit_store _ _ _, rfl,
          put _ _ (Machine.emit_strands _ _ _) ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Strand.goto, frames]
      · split at raw
        · cases raw
          exact .inl ⟨_, put _ _ (by rfl) (by rfl), rfl⟩
        · cases raw

end Machines

/-! ## The edge into the block -/

section Edge

/-- The edge of a statement without an object to make is the only one, where it
leaves no atomic statement and no scope. -/
theorem entering_edge {σ : StateSetting} {fn : SourceFn} {pt : SourcePt} {q : Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} (stays : throughCompletion fn.body pt.pos pt.phase q = q)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase q.1.1 q.1.2 [] = []) :
    mkEdge fn pt [] 0 (some q) acts none owns = [handleEdge pt q acts owns none] := by
  obtain ⟨⟨pos, phase⟩, passed⟩ := q
  dsimp only at quiet
  unfold mkEdge handleEdge
  simp only [Option.map_some, stays, Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

/-- An atomic statement propagates no outcome. -/
theorem atomic_propagates {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {fn : SourceFn} (hf : fn ∈ src.fns)
    {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "atomic_stmt") :
    propagated? s0.stmt = none := by
  obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
  obtain ⟨pr, hp, shape⟩ := shapes_kids (grown_at reads hf stands _ _ eq)
  rw [DeliveryProof.rhs_of DeliveryProof.chk_atomic hp] at shape
  have none_ : ks.find? (·.prod == "propagate_let_rhs") = none := List.find?_eq_none.2 fun k mem named => by
    obtain ⟨l, rfl⟩ := node_of_prod (by decide) (beq_iff_eq.1 named)
    exact absurd (DeliveryProof.kid_ref shape mem) (by decide)
  rw [eq]
  simp only [propagated?, Tree.kids, none_, Option.bind_none]

end Edge

section Waiting

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {st : Strand SourcePt}
  {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic} {next : SourcePt} {seen : List (Held × Nat)}

/-- The header a waiting strand's statement has in the source. -/
theorem opened_header {fn : SourceFn} {tree : Tree} {entry : Arrival} {state : State (R.setting src)}
    {pre gs : List (Act (R.setting src))} {b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (O : Opened R src m prior s f o hd next fn tree entry state pre gs b inputs out)
    (site : HeaderSite (R.params src) (R.source src) f.point)
    (same : hd = { atomicHeaderAt (R.params src) (R.source src) f.point f.readAct with beside := hd.beside }) :
    ∃ (pi : PosInfo) (ro : Bool), pi.stmt = tree.stmt ∧ pi.scope = scopeAt fn f.point.pos ∧
      pi.fuel = tree.stmt.tokens.length * 4 + 8 ∧
      hd.test = (atomicHeader (R.params src) (R.source src) f.point f.readAct pi ro).test := by
  obtain ⟨fn', pi, k, ro, found, info, _, choice⟩ := site
  have eq : fn' = fn := Option.some.inj (found.symm.trans O.fn_)
  rw [eq] at info
  obtain ⟨pi', info', stmt, scope, fuel, _⟩ := position_info (pt := f.point) O.stands
  have eq : pi' = pi := Option.some.inj (info'.symm.trans info)
  rw [eq] at stmt scope fuel
  refine ⟨pi, ro, stmt, scope, fuel, ?_⟩
  have tests : hd.test = (atomicHeaderAt (R.params src) (R.source src) f.point f.readAct).test := by
    have both := congrArg Atomic.test same
    exact both
  rw [tests]
  simp only [atomicHeaderAt, atomicHeaderBy, O.fn_, info, choice]

/-- What the test of the guard tells at the arrival before it. -/
theorem opened_test (h : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior)
    {fn : SourceFn} {tree : Tree} {entry : Arrival} {state : State (R.setting src)}
    {pre gs : List (Act (R.setting src))} {b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (O : Opened R src m prior s f o hd next fn tree entry state pre gs b inputs out)
    (site : HeaderSite (R.params src) (R.source src) f.point) (live : m.ended = none)
    (look : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers)
    (clear : (hd.held o).any (fun i => m.strands.any fun y => y.id != st.id && y.holding.contains i) = false)
    (same : hd = { atomicHeaderAt (R.params src) (R.source src) f.point f.readAct with beside := hd.beside }) :
    (∀ reads, evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .ok (true, reads) →
      ∃ out', Along R src m prior s f state inputs (pre ++ gs) b out' ∧
        ActsTaken (R.setting src) (state.applyAll pre) gs b b out out') ∧
    ∀ why, evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .error why →
      stuckOwner why = some .operations → R.SiteReached src := by
  obtain ⟨pi, ro, stmt, scope, fuel, source⟩ := opened_header O site same
  obtain ⟨name, place, guard⟩ := O.guard_
  have valid : ValidAs m s f.readAct [] (state.applyAll pre) b := fun r mem =>
    (O.valid r mem).trans (valid_emit_quiet m s (ks := []) (fun _ no => absurd no List.not_mem_nil) _).symm
  have both := header_takes expressions h.reads live look owes mode frames clear O.fn_ O.mem O.here O.stands O.first O.kind
    (List.isEmpty_eq_false_iff.2 O.targets) stmt scope fuel source (by rw [fuel]; exact guard) O.along O.edge
    valid.validWith O.same
  refine ⟨fun reads ok => ?_, both.2⟩
  obtain ⟨b', out', along, taken, eq⟩ := both.1 reads ok
  rw [eq] at along taken
  exact ⟨out', along, taken⟩

/-- A guard's test that stops for an operation's domain reached the operation's
site. -/
theorem waiting_guards (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (codeFormed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (guarded : GuardedStates R src m) (live : m.ended = none) (look : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (alone : TargetsAvailable m s (hd.held o)) {why : String}
    (test : evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .error why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨f, callers, frames, clear, same⟩ := waiting_test h free so live look owes mode alone
  obtain ⟨fn, tree, entry, state, pre, gs, b, inputs, out, O⟩ :=
    waiting_opened h covered codeFormed free so others expressions guarded live look owes mode frames alone
  exact (opened_test h expressions O (waiting_site h free (newest_reached so.execution) look mode frames) live look owes
    mode frames clear same).2 why test owner

set_option maxHeartbeats 1000000 in
/-- A strand whose guard holds took the edge into the block, from the reading of
the machine that tested it, by a run at the row that began the statement. -/
theorem waiting_enters (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (codeFormed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env start m prior)
    (guarded : GuardedStates R src m) (look : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    {m1 : Machine SourcePt} {st1 : Strand SourcePt} {g : Frame SourcePt}
    (step : stepBy (R.code src) env m s = some m1) (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    ∃ inputs, R.RunAtRow src prior s f inputs ∧ R.EdgeTakenBy src m prior s f g m1 st1 m1.view [] inputs := by
  obtain ⟨N, es, raw, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', look', going⟩, room⟩ := stepStrand_next_shape raw
  have same := Option.some.inj (look'.symm.trans look)
  rw [same] at going
  have reach := newest_reached so.execution
  have found : N.strand? s = some st1 := by
    rw [eq] at found
    exact found
  rcases statement_enters live look going room owes mode frames raw with
    ⟨X, at_, no⟩ | ⟨reads, X, clear, tested, store, trace, at_, run, idle, holds, stack⟩
  · rw [Option.some.inj (at_.symm.trans found), on] at no
    cases no
  have is : X = st1 := Option.some.inj (at_.symm.trans found)
  rw [is] at run idle holds stack
  have alone : TargetsAvailable m s (hd.held o) := fun y mem other i inside held => by
    refine List.any_eq_false.mp clear i inside (List.any_eq_true.mpr ⟨y, mem, ?_⟩)
    rw [Bool.and_eq_true]
    exact ⟨bne_iff_ne.2 (by rw [ExitOthers.strand_id look]; exact other), List.contains_iff_mem.2 held⟩
  obtain ⟨f', callers', frames', _, same⟩ := waiting_test h free so live look owes mode alone
  have eq' : f' = f := (List.cons.inj (frames'.symm.trans frames)).1
  rw [eq'] at same
  obtain ⟨fn, tree, entry, state, pre, gs, b, inputs, out, O⟩ :=
    waiting_opened h covered codeFormed free so others expressions guarded live look owes mode frames alone
  obtain ⟨out', along, takenGs⟩ := (opened_test h expressions O (waiting_site h free reach look mode frames) live look
    owes mode frames clear same).1 reads tested
  have goes : g = { f with point := next } := by
    unfold Strand.goesOn at on
    rw [run, stack] at on
    exact (Option.some.inj on).symm
  subst goes
  have near : ({ f with point := next } : Frame SourcePt).readAct = f.readAct :=
    ((SourcePt.reading_plain (pt := next) (by rw [O.dst])).1 f.act).trans O.own.symm
  -- the edge
  obtain ⟨owns, only⟩ := O.only
  rw [entering_edge (Formed.stays O.stands (.inr ⟨0, O.entered⟩))
    (by rw [O.first]; exact entering_quiet h.reads O.mem O.stands O.kind O.entered)] at only
  have edge_ : handleEdge f.point entry (pre ++ gs) owns none ∈
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
    rw [only]
    exact List.mem_singleton.2 rfl
  have opens : (handleEdge f.point entry (pre ++ gs) owns none).opens =
      (atomicTargets tree.stmt).map fun z => DescribeProof.Opening.openedAt f.point.pos z.1 :=
    (DescribeProof.Opening.atomic_opens O.stands O.first O.kind _ edge_).1
  have slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) next f.act) next f.readAct = [] := by
    have listed := plain_slots h.reads O.mem O.fn_ O.stands
      (fun _ => ⟨by rw [O.kind]; decide, atomic_propagates h.reads O.mem O.stands O.kind,
        DescribeProof.Opening.whole_atomic O.kind⟩)
      (e := handleEdge f.point entry (pre ++ gs) owns none) ⟨rfl, rfl, .inl (enter_came O.entered)⟩ f.act
    rw [O.own, O.dst]
    exact listed
  -- the machine after the step
  have quiet : ∀ k ∈ hd.effects o ++ reads.map EvKind.access, QuietKind k := fun k mem => by
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of mem
      exact trivial
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.1 mem
      exact StepWalk.evalTest_reads tested (fun _ no => absurd no List.not_mem_nil) a inside
  have store : m1.store = m.store := by
    rw [eq]
    exact store
  have trace : m1.trace = (m.emit st.id (hd.effects o ++ reads.map EvKind.access)).trace := by
    rw [eq]
    exact trace
  have emptied : m1.store.emptied st1.owedPlaces = m.store := by
    rw [owes_none idle]
    exact store
  have kept : SameOn (fun _ => True) b.store m.store :=
    ⟨fun r all => (O.same.root r all).symm, fun a n all => (O.same.act a n all).symm⟩
  have valid : ∀ r ∈ (state.applyAll (pre ++ gs)).roots,
      (R.setting src).refValid b.history (.binding f.readAct r.1) =
        Kernel.refValid m1.trace (.binding f.readAct r.1) := fun r mem => by
    rw [State.applyAll_append] at mem
    obtain ⟨r', before, eq⟩ := rootless_roots O.quiet _ r mem
    rw [← eq, O.valid r' before, trace]
    exact (valid_emit_quiet m st.id quiet _).symm
  have follows : ∀ v, out' v → CoversUnder (R.setting src) (state.applyAll (pre ++ gs)) b v →
      versionsFollow (R.setting src) (state.applyAll (pre ++ gs)) v b = true :=
    acts_follow h.laws O.change along.state O.wellFormed O.formed along.stands gs pre O.along.taken O.follows takenGs
      O.edge (rootless_stated O.quiet) (fun act mem crossed => nomatch (O.quiet.within act mem).symm.trans crossed)
      (fun pre root post eq => nomatch (show true = false from O.quiet (.leave root) (by rw [eq]; simp)))
  refine ⟨inputs, O.atRow, ?_⟩
  unfold Reader.EdgeTakenBy
  rw [near]
  refine ⟨fn, handleEdge f.point entry (pre ++ gs) owns none, state, pre ++ gs, [], b, out', O.fn_, edge_, O.dst.symm,
    rfl, rfl, along.state, along.stands, O.started, fun strand store events entry args dest nxt rel _ ran => ?_,
    (List.append_nil _).symm, along.taken, fun root mem => absurd mem (O.stays root),
    fun root mem => absurd mem List.not_mem_nil, ?_, fun gone' perm => ?_,
    fun _ _ _ _ mem => absurd mem List.not_mem_nil, fun r away => ?_, fun r mem => ?_, ?_, ?_⟩
  · exact absurd ran (O.starts _ _ _ _ _ _ _ _ _)
  · have here : SameOn (fun _ => True) b.store m1.store := by
      rw [store]
      exact kept
    exact made_holds here (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  · obtain rfl := List.perm_nil.1 perm
    exact ⟨b, .nil _ _ (leaves_first valid fun x mem => absurd (mem_ended.1 mem).1 List.not_mem_nil)⟩
  · refine O.places r fun z hz eq => ?_
    rw [opens] at away
    refine absurd (beq_iff_eq.2 eq.symm) (List.any_eq_false.1 away (DescribeProof.Opening.openedAt f.point.pos z.1)
      (List.mem_map.2 ⟨z, hz, rfl⟩))
  · rw [opens] at mem
    obtain ⟨z, hz, eq⟩ := List.mem_map.1 mem
    obtain ⟨i, inside, at_, there⟩ := O.named z hz
    subst eq
    refine ⟨i, by rw [holds]; exact inside, at_, ?_⟩
    have there : m.store.get? (Place.binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) =
      some (.ref ⟨.state i, []⟩) := there
    refine Eq.trans ?_ at_.symm
    show referredPlace m1.store f.readAct (binderName z.1 (f.point.pos ++ [0])) = _
    unfold referredPlace
    rw [store, there]
  · rw [emptied]
    exact sameOn_fewer kept fun _ _ => trivial
  · intro v admitted covers
    dsimp only
    rw [emptied]
    exact ⟨(made_reads covers kept (fun _ => trivial) fun _ _ _ _ => trivial).2.trans (follows v admitted covers),
      (congrArg (slotsAgree _ _ v _ f.readAct) slots).trans rfl⟩

end Waiting

end Kernel.FormsProof
