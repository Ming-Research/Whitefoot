import Whitefoot.SourceRowsRealize
import Whitefoot.ChapterSetting
import Fixtures.ChapterSetting
import Fixtures.Lowering
import Whitefoot.DescribeProof.TakenFrom
import Whitefoot.EntryReturnStatements

/-!
# An unused declaration at the name of a source function (#2162)

In a source-only program, the table of supplied declarations can give a
second signature to a source function. No target uses that table, and the
machine executes no supplied or host row. The probe changes only this table.
It is conditional on a reader of the source program meeting the premises.
-/

namespace PassedSignatures
open Kernel

def shadow (R : Reader) (fn x : String) : Reader :=
  { R with declaration := fun src name =>
      if name = fn then
        ((R.stateParams src).declared fn).map fun d =>
          ({ d.sig fn with ranges := [(x, .contiguous)] }, d.resultTy, [])
      else R.declaration src name }

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

def copied (w : Witness R) (fn x : String) : Witness (shadow R fn x) :=
  ⟨w.nodeOf, w.views, w.inMember, w.memberEnd, w.keyOrigins, w.ownVal, w.callVal, w.targets, w.variantOf, w.okTag,
    w.errTag, w.types, w.atLaunch⟩

structure SourceOnly (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop where
  empty : ∀ name, R.declaration src name = none
  targets : ∀ caller offset, (R.params src).target caller offset = none
  points : ∀ p, (R.layout src).supplied p = none
  host : ∀ m s st f store events fn args waits dest writes next,
    RunningFrom (R.code src) env (R.startOf src start) m s st f →
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] ≠
      .ok store events (.host fn args waits dest writes next)

/-- The arguments a row evaluates do not depend on the changed table. -/
theorem phase_of {fn x : String} {g : SourceFn} {pt : SourcePt} {tree : Tree} {entry u : Store} {args : List Tree}
    {acc : List RowEvent} (h : ArgumentPhase (shadow R fn x) src g pt tree entry args u acc) :
    ArgumentPhase R src g pt tree entry args u acc := by
  have same : ArgumentSource (shadow R fn x) src g pt.fn tree entry args u acc →
      ArgumentSource R src g pt.fn tree entry args u acc := by
    intro source
    cases source with
    | call site called => exact .call site called
    | start site started => exact .start site started
    | startTarget site started => exact .startTarget site started
    | tail site kind called => exact .tail site kind called
    | update kind updated => exact .update kind updated
    | targetUpdate kind updated => exact .targetUpdate kind updated
  obtain ⟨pi, info, rest⟩ := h
  refine ⟨pi, info, ?_⟩
  split at rest
  · next none_ =>
    have stage : listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase = none := none_
    rw [stage]
    exact ⟨rest.1, same rest.2⟩
  · next es i second some_ =>
    have stage : listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase = some (es, i, second) := some_
    rw [stage]
    exact rest

theorem borrows_of {fn x : String} {D : Realized (Started SiteCode) SourcePt R.BodyTy}
    (h : BorrowsFollowTheirNode (R := R) src D) : BorrowsFollowTheirNode (R := shadow R fn x) src D := by
  intro m s st f i j c a node run own point body
  obtain ⟨arguments, held⟩ := h m s st f i j c a node run own point body
  refine ⟨fun names fuel args k u acc source => ?_, held⟩
  obtain ⟨g, tree, found, read, phase⟩ := source
  exact arguments names fuel args k u acc ⟨g, tree, found, read, phase_of phase⟩

theorem stepWay_of {fn x : String} {passes : SPt → ArrivalAt ((shadow R fn x).setting src) → Prop} {p q : SPt}
    {a b : ArrivalAt ((shadow R fn x).setting src)} {before after : SValuation → Prop}
    (h : (shadow R fn x).StepWay src passes p a before q b after) : R.StepWay src passes p a before q b after := by
  induction h with
  | here p a inputs tag ok => exact .here (R := R) p a inputs tag ok
  | last p q a b before after step ok => exact .last (R := R) p q a b before after step ok
  | more p q r a b d before here after step ok tag _ ih =>
    exact .more (R := R) p q r a b d before here after step ok tag ih

/-- The probe changes no field but those given here: `h` gives each of the
others, whose statement reads nothing of the changed table. -/
theorem premises (h : DescribePremises w permits src env start received) (only : SourceOnly R src env start)
    (fn x : String) : DescribePremises (copied w fn x) permits src env start received :=
  { h with
    accepts := { h.accepts with }
    creationSites := {
      source := h.creationSites.source
      supplied := by
        intro m s st f store es walk v d next run no row own lookup
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mark, _⟩ :=
          h.creationSites.supplied m s st f store es walk v d next run no row own lookup
        cases (only.points f.point).symm.trans mark }
    base := { h.base with
      host := { h.base.host with
        outcomes := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run row =>
          (only.host _ _ _ _ _ _ _ _ _ _ _ _ run row).elim }
      definitions := by
        intro _ _ _ _ _ _ f _ _ _ _ _ _ _ first
        cases (only.points f.point).symm.trans first }
    ownership := { h.ownership with
      origins := fun m xs ex limit =>
        let origin := h.ownership.origins m xs ex limit
        ⟨origin.row, origin.header⟩
      borrows := fun free => borrows_of (h.ownership.borrows free) }
    frozenArguments := fun free m prior s act p sig a ex into arrival begins frozen => by
      obtain ⟨n, before, f, last, to_, sub, ready, arrives, first, own, eq, way⟩ := begins
      exact h.frozenArguments free m prior s act p sig a ex into arrival
        ⟨n, before, f, last, to_, sub, ready, arrives, first, own, eq, stepWay_of way⟩ frozen
    calls := { h.calls with }
    contexts := { h.contexts with }
    rows := { h.rows with }
    callees := { h.callees with }
    suppliedRead := by
      obtain ⟨tyOf, reading⟩ := h.callsRead
      refine ⟨tyOf, reading, ?_⟩
      intro p offset path t _ target
      cases (only.targets p.fn offset).symm.trans target
    hostRead := {
      declared := by
        intro caller offset t target
        cases (only.targets caller offset).symm.trans target
      interpreted := fun _ _ _ _ _ _ run _ _ _ _ _ _ _ _ row =>
        (only.host _ _ _ _ _ _ _ _ _ _ _ _ ⟨reaches_started.1 run.1, run.2⟩ row).elim }
    placed := { h.placed with }
    declarations := by
      intro caller offset t target
      cases (only.targets caller offset).symm.trans target
    hostArguments := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run row =>
      (only.host _ _ _ _ _ _ _ _ _ _ _ _ run row).elim
    tableRows := by
      intro _ _ _ f _ _ _ _ _ _ _ _ run
      cases (only.points f.point).symm.trans run.first
    suppliedTables :=
      { h.suppliedTables with
        writes :=
          { h.suppliedTables.writes with
            contexts := by
              intro caller offset _ _ _ _ _ _ target
              cases (only.targets caller offset).symm.trans target
            modes := by
              intro caller offset _ _ target
              cases (only.targets caller offset).symm.trans target
            rows := by
              intro p _ marked
              cases (only.points p).symm.trans marked }
        operations := by
          intro p _ _ _ _ _ marked
          cases (only.points p).symm.trans marked
        evaluated := by
          intro _ _ _ f _ _ _ _ _ _ _ _ run
          cases (only.points f.point).symm.trans run.first }
    keeps := by
      intro _ _ _ f _ _ _ _ run
      cases (only.points f.point).symm.trans run.first
    closes := by
      intro _ _ _ f _ _ _ _ _ _ _ _ _ run
      cases (only.points f.point).symm.trans run.first
    closeTypes := by
      intro _ _ _ f _ _ _ _ _ _ _ _ _ run
      cases (only.points f.point).symm.trans run.first }

-- The former public statement, retained for the conditional counterexample.
def OldSignatureOf (R : Reader) (src : SourceProgram) (fn : String) (sig : EntrySig (R.setting src)) : Prop :=
  (∃ g ∈ (R.source src).fns, g.name = fn ∧ (R.stateParams src).entry g = some sig) ∨
    ∃ ty written, R.declaration src fn = some (sig, ty, written)

structure OldArgumentsPassed (R : Reader) (src : SourceProgram) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (store : Store) (args : List (String × Held)) (a1 : ArrivalAt (R.setting src))
    (values : SValuation → Prop) : Prop where
  names : ∀ b ∈ args, ∃ x ∈ info.contract.params, b.1 = x ∨ b.1 = entryName x
  references : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ x r h ty rty, info.refs.lookup x = some r →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some h →
      (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty → (R.setting src).referent ty = some rty →
      LiveReference st a inputs before a1 values v r ∧
      (∀ sig, OldSignatureOf R src info.callee sig →
        ∃ q, captureTyped (R.setting src) rty (sig.ranges.lookup x) store q h = true) ∧
      ∀ q ∈ heldPlaces h, a1.store.get? q = store.get? q

/-- Each row that enters a function passes it what `OldArgumentsPassed` says. -/
def OldRowPassesArguments (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ st before info inputs, R.stateAt src (SPt.of f.point) = some st →
      (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls →
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events c args,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
      c.passed = some args →
    ∀ a1 values, ArgumentsGiven R src m s f st before info (R.reading src m prior s f) inputs store events c a1 values →
      OldArgumentsPassed R src st before info (R.reading src m prior s f) inputs store args a1 values

def OldRowsPassArguments : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed OldRowPassesArguments

/-- At an ordinary place argument the second signature makes the conclusion
false, independently of what the store holds. -/
theorem fails {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {args : List (String × Held)} {x r : String} {ty rty : (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {v : SValuation} {p : Place} {ks : List Place}
    (declared : (R.stateParams src).declared info.callee = some d)
    (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (lookup : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) =
      some (.ref p ks))
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty) :
    ¬ OldArgumentsPassed (shadow R info.callee x) src st before info a inputs store args a1 values := by
  intro passed
  let sig := { d.sig info.callee with ranges := [(x, .contiguous)] }
  have other : OldSignatureOf (shadow R info.callee x) src info.callee sig := by
    right
    exact ⟨d.resultTy, [], by simp [shadow, declared, sig]⟩
  obtain ⟨q, capture⟩ := (passed.references v hv cover x r _ ty rty lookup content type referent).2.1 sig other
  simp [sig, captureTyped] at capture


variable {fn x : String} {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)}
  {p q : SPt} {a b : ArrivalAt (R.setting src)} {inputs outputs : SValuation → Prop}

private theorem way {passes : SPt → ArrivalAt (R.setting src) → Prop} (h : R.StepWay src passes p a inputs q b outputs) :
    (shadow R fn x).StepWay src passes p a inputs q b outputs := by
  induction h with
  | here _ _ _ tag ok => exact .here _ _ _ tag ok
  | last _ _ _ _ _ _ step ok => exact .last _ _ _ _ _ _ step ok
  | more _ _ _ _ _ _ _ _ _ step ok tag _ ih => exact .more _ _ _ _ _ _ _ _ _ step ok tag ih

private theorem shadowEnds (only : SourceOnly R src env start)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {store : Store} {events : List RowEvent} {params : List (RootEntry (R.setting src).toRelSetting)}
    {c : Control SourcePt} (ends : CallEnds R src ms s made earlier g store events params atEnd c) :
    CallEnds (shadow R fn x) src ms s made earlier g store events params atEnd c := by
    cases ends with
    | body _ _ _ _ f rs returned bound =>
      obtain ⟨under, n, later, below, callers, fr, rest⟩ := returned.returns
      exact .body _ _ _ _ f rs ⟨under, n, later, below, callers,
        ⟨fr.before, fr.ready, fr.last, fr.running, fr.row⟩, rest⟩ bound
    | joined _ _ _ under n later f rs child fr frames dest bound =>
      exact .joined _ _ _ under n later f rs child
        ⟨fr.before, fr.ready, fr.last, fr.running, fr.row⟩ frames dest bound
    | host name _ _ _ _ _ _ _ _ _ gave _ =>
      obtain ⟨_, _, _, _, declared, _⟩ := gave
      cases (only.empty name).symm.trans declared
    | inPlace _ name ts called own r noCall noJoin ran pre after vals =>
      exact .inPlace _ name ts called own r noCall noJoin ran pre after vals

private theorem traced (only : SourceOnly R src env start) (h : R.Traced src s act ms p a inputs) :
    (shadow R fn x).Traced src s act ms p a inputs := by
  induction h with
  | entry _ _ _ _ into arrival at_ begins =>
    obtain ⟨m, prior, f, last, to_, suf, ready, arrives, first, own, read, steps⟩ := begins
    exact .entry _ _ _ _ into arrival at_
      ⟨m, prior, f, last, to_, suf, ready, arrives, first, own, read, way steps⟩
  | along _ _ _ _ _ _ _ _ step run ih => exact .along _ _ _ _ _ _ _ ih step run
  | later _ _ _ _ _ _ ih => exact .later _ _ _ _ _ ih
  | settles _ _ f _ _ _ ready own settled valid same ih =>
    exact .settles _ _ f _ _ ih ready own settled valid same
  | returned _ _ _ _ _ _ _ _ _ _ _ ret ended ih =>
    refine .returned _ _ _ _ _ _ _ _ _ _ ih ret ?_
    obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, suf, row, point,
      read, ends, args, leaves, body, host⟩ := ended
    refine ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, suf,
      ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩, point, read, shadowEnds only ends, args, leaves,
      fun entry passed dests resume eq => ⟨(body entry passed dests resume eq).1, ?_⟩, host⟩
    obtain ⟨top, rs, callee, same⟩ := (body entry passed dests resume eq).2
    obtain ⟨under, n, later, below, callers, fr, rest⟩ := callee.returns
    exact ⟨top, rs, ⟨under, n, later, below, callers,
      ⟨fr.before, fr.ready, fr.last, fr.running, fr.row⟩, rest⟩, same⟩

private theorem walked (only : SourceOnly R src env start) (h : R.Walked src s act ms p a inputs) :
    (shadow R fn x).Walked src s act ms p a inputs := by
  induction h with
  | entry _ _ _ _ into arrival at_ begins =>
    obtain ⟨m, prior, f, last, to_, suf, ready, arrives, first, own, read, steps⟩ := begins
    exact .entry _ _ _ _ into arrival at_
      ⟨m, prior, f, last, to_, suf, ready, arrives, first, own, read, way steps⟩
  | edge _ _ _ _ _ _ _ _ _ _ ready arrived own step via run ih =>
    refine .edge _ _ _ _ _ _ _ _ _ ih ready arrived own step ?_ run
    obtain ⟨trace, t, ends, moment, ⟨first, a0, from0, begins, chain⟩, valid, last, to_, rest, settled⟩ := via
    refine ⟨traced only trace, t, ends, ?_, ⟨first, a0, from0, ?_, chain⟩, valid, last, to_, ?_, settled⟩
    · rcases moment with new | ⟨n, earlier, g, strand, store, events, c, row, view⟩
      · exact .inl new
      · exact .inr ⟨n, earlier, g, strand, store, events, c,
          ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩, by cases c <;> exact view⟩
    · cases begins with
      | entry _ _ _ last into => exact .entry _ _ _ last into
      | row _ _ _ _ _ _ _ _ row =>
        exact .row _ _ _ _ _ _ _ _ ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩
      | guarded _ _ _ _ _ _ _ _ _ _ row eq wait =>
        exact .guarded _ _ _ _ _ _ _ _ _ _ ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩ eq wait
      | returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row end_ before ret left =>
        obtain ⟨params, h⟩ := end_
        exact .returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩
          ⟨params, shadowEnds only h⟩ (traced only before) ret left
    · rcases rest with same | ⟨tag, path⟩
      · exact .inl same
      · exact .inr ⟨tag, way path⟩
  | later _ _ _ _ _ _ ih => exact .later _ _ _ _ _ ih
  | settles _ _ f _ _ _ ready own settled valid same ih =>
    exact .settles _ _ f _ _ ih ready own settled valid same
  | returned _ _ _ _ _ _ _ _ _ _ _ ret ended ih =>
    refine .returned _ _ _ _ _ _ _ _ _ _ ih ret ?_
    obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, suf, row, point,
      read, ends, args, leaves, body, host⟩ := ended
    refine ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, suf,
      ⟨row.before, row.ready, row.own, row.last, row.running, row.row⟩, point, read, shadowEnds only ends, args, leaves,
      fun entry passed dests resume eq => ⟨(body entry passed dests resume eq).1, ?_⟩, host⟩
    obtain ⟨top, rs, callee, same⟩ := (body entry passed dests resume eq).2
    obtain ⟨under, n, later, below, callers, fr, rest⟩ := callee.returns
    exact ⟨top, rs, ⟨under, n, later, below, callers,
      ⟨fr.before, fr.ready, fr.last, fr.running, fr.row⟩, rest⟩, same⟩

private theorem described (only : SourceOnly R src env start) (h : R.Described src env start ms) :
    (shadow R fn x).Described src env start ms := by
  cases ms with
  | nil => trivial
  | cons m prior =>
    refine ⟨?_, ⟨h.2.made, h.2.brought, ?_⟩⟩
    · intro t f ready source
      obtain ⟨vals, trace, versions, slots, kept⟩ := h.1 t f ready source
      refine ⟨vals, walked only trace, versions, slots, ?_⟩
      intro n later g args acts info row reach
      exact kept n later g args acts info ⟨row.before, row.ready, row.own, row.row, row.given⟩ reach
    · rintro _ _ _ _ _ ⟨_, _, _, _, f, _, _, _, _, _, created⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mark, _⟩ := created
      cases (only.points f.point).symm.trans mark

theorem history (only : SourceOnly R src env start) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) :
    DescribedSoFar (R := shadow R fn x) src env start received m prior :=
  ⟨so.execution, so.inOrder, so.calls, fun ms suffix => described only (so.before ms suffix)⟩

/-- The same described execution and the same calling row witness failure
of OldRowsPassArguments after changing the unused table. This needs a source
reader satisfying the program premises and a covered single-place argument,
as well as the five general statements that OldRowsPassArguments assumes. -/
theorem counterexample (only : SourceOnly R src env start) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (desc : R.Described src env start (m :: prior))
    {f : Frame SourcePt} {strand : Strand SourcePt} (ready : Ready m s f) (found : m.strand? s = some strand)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls)
    (trace : R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs)
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {args : List (String × Held)}
    {dests : List Place} (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store events (.call entry args dests resume))
    {a1 : ArrivalAt (R.setting src)} {values : SValuation → Prop}
    (given : ArgumentsGiven R src m s f st before info (R.reading src m prior s f) inputs store events
      (.call entry args dests resume) a1 values)
    {r : String} {ty rty : (R.setting src).Ty} {d : DeclaredFn (R.setting src)} {v : SValuation}
    {place : Place} {ks : List Place} (declared : (R.stateParams src).declared info.callee = some d)
    (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (lookup : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) =
      some (.ref place ks))
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (roots : SourceRootsTyped)
    (others : OthersAndAtomic) (acts : RowTakesActs) : ¬ OldRowsPassArguments := by
  intro rows
  have all := rows covered formed roots others acts (shadow R info.callee x) (copied w info.callee x)
    permits src env start received (premises h only info.callee x) free m prior
    (history (fn := info.callee) (x := x) only so)
  exact fails (R := R) (src := src) declared hv cover lookup content type referent
    (all (described only desc) s f strand ready found st before info inputs state listed (traced only trace)
      store events _ args row rfl a1 values given)

#print axioms counterexample


/-- Only the source mode survives at a source entry. The declaration
table is unrestricted, including a declaration for another entry. -/
theorem source_mode (reads : R.Reads src) {g : SourceFn} (mem : g ∈ (R.source src).fns)
    (point : (R.layout src).supplied (entryOf g) ≠ some g.name ∨
      (R.layout src).entry g.name ≠ some (entryOf g))
    {sig : EntrySig (R.setting src)} (lookup : (R.stateParams src).entry g = some sig)
    (other : EntrySig (R.setting src)) :
    R.SignatureOf src (entryOf g) g.name other ↔ other = sig := by
  constructor
  · rintro (⟨f, hf, _, name, entry⟩ | ⟨_, _, at_, marker, _⟩)
    · obtain rfl := DescribeProof.Formed.function_same reads hf mem name
      exact Option.some.inj (entry.symm.trans lookup)
    · exact (point.elim (fun no => no marker) (fun no => no at_)).elim
  · rintro rfl
    exact .inl ⟨g, mem, rfl, rfl, lookup⟩

theorem unused_mode (only : SourceOnly R src env start) (reads : R.Reads src)
    {g : SourceFn} (mem : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (lookup : (R.stateParams src).entry g = some sig) (ordinary : sig.ranges.lookup x = none)
    {d : DeclaredFn (R.setting src)} (declared : (R.stateParams src).declared g.name = some d) :
    let extra := { d.sig g.name with ranges := [(x, .contiguous)] }
    OldSignatureOf (shadow R g.name x) src g.name extra ∧
      ¬ (shadow R g.name x).SignatureOf src (entryOf g) g.name extra := by
  intro extra
  refine ⟨.inr ⟨d.resultTy, [], by simp [shadow, declared, extra]⟩, ?_⟩
  intro wrong
  have eq := (source_mode (R := shadow R g.name x) (src := src) reads mem
    (.inl (by rw [show ((shadow R g.name x).layout src).supplied (entryOf g) = none from
      only.points (entryOf g)]; simp)) lookup extra).mp wrong
  rw [← eq] at ordinary
  simp [extra] at ordinary

/-- At a point outside the source, neither a declaration attached to
another entry nor a marker for a different function suffices. -/
theorem different_target {pt : SourcePt} (outside : ∀ g ∈ (R.source src).fns, pt ≠ entryOf g)
    (different : (R.layout src).entry fn ≠ some pt ∨ (R.layout src).supplied pt ≠ some fn)
    (sig : EntrySig (R.setting src)) : ¬ R.SignatureOf src pt fn sig := by
  rintro (⟨g, mem, point, _⟩ | ⟨_, _, point, marker, _⟩)
  · exact outside g mem point
  · exact different.elim (fun no => no point) (fun no => no marker)

/-- The selected declaration classifies each passed reference by the
same ordinal as the construct row. This includes updates with an old
value at ordinal zero and needs no reachable supplied frame. -/
theorem supplied_pass (agree : DeclarationsAgree R src) {caller : String} {call : Tree}
    {t : CallTarget} {pt : SourcePt} (found : instanceAt (R.params src) caller call = some t)
    (kind : t.kind = .supplied pt) {vs : List Held} {args : List (String × Held)}
    (pass : passArgs t.params vs = .ok args) {k : Nat} {m : PassMode} {v : Held}
    (param : t.params[k]? = some (x, m)) (actual : vs[k]? = some v) (ref : v.targets.isSome = true) :
    ∃ sig, R.SignatureOf src pt t.name sig ∧ v.base.isSome = (sig.ranges.lookup x).isSome := by
  obtain ⟨sig, _, _, decl, picked⟩ := Reader.signatureOf_instance agree found kind rfl
  obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨sig2, _, _, _, other, _, agrees⟩ := agree caller tok.start t target
  have eq : sig2 = sig := (Prod.mk.inj (Option.some.inj (other.symm.trans decl))).1
  subst sig2
  exact ⟨sig, picked, (passArgs_mode pass param actual ref).trans
    (agrees.ranges (x, m) (List.mem_of_getElem? param)).symm⟩

private def slot : Place := ⟨.constant "cells", []⟩

private def acceptsMode (m : PassMode) (v : Held) (update : Bool) : Bool :=
  let ps := [("slot", m)]
  let result := if update then passArgs (("old", .owned) :: ps) [.owned .unit, v]
    else passArgs ps [v]
  match result with
  | .ok _ => true
  | .error _ => false

#guard [true, false].all fun update =>
  acceptsMode .ref (.ref slot []) update &&
  !acceptsMode .rangeRef (.ref slot []) update &&
  !acceptsMode .ref (.range slot.run [] []) update &&
  acceptsMode .rangeRef (.range slot.run [] []) update &&
  acceptsMode .rangeRef (.range slot.run [slot] []) update

/- Component observations only. Selector dependencies are independent of
the selected shape. The empty selection still has a keyed base. -/
private def selected (v : Held) := v.sel?.bind Sel.run?
#guard selected (.ref (slot.entry [1]) []) == none
#guard selected (.ref (slot.entry [1]) [slot]) == none
#guard selected (.range slot.keyedBase [slot.entry [1]] [slot]) == some true
#guard selected (.range slot.keyedBase [] [slot]) == some true
#guard selected (.range slot.run [] []) == some false
#guard OwnFixture.cells.entryView "Entries<u8>" == some "Option<u8>"
#guard OwnFixture.cells.rangeElem? "Entries<u8>" == some "Option<u8>"

/- The chapters' own setting and cells agree on selected entries: both
give them elements, as `TypesMatch.ranges` asks (#2206). A capture tells
them from an ordinary run by the base alone, so also where no entry is
selected, and is no single place. -/
private def entries : MT := .owned (Ty.prelude "Entries" [Ty.u8])
private def ordinary : MT := .owned (.run false (Ty.option Ty.u8))
private def captured (ty : MT) (mode : Option RangeMode) (h : Held) : Bool :=
  captureTyped ChapterSettingCases.input.chapterSetting ty mode { acts := [], roots := [] } slot h
#guard (ChapterSettingCases.input.cells.rangeElem? (Ty.prelude "Entries" [Ty.u8])).isSome &&
  (ChapterSettingCases.input.chapterSetting.element entries).isSome
#guard captured entries (some .run) (.range slot.keyedBase [] [slot])
#guard !captured entries (some .run) (.range slot.run [] [slot])
#guard !captured entries none (.range slot.keyedBase [] [slot])
#guard captured ordinary (some .run) (.range slot.run [] [])
#guard !captured ordinary (some .run) (.range slot.keyedBase [] [])

/-- Even without an execution of the supplied body, its resolved entry
requires a range where the target lists a range parameter, of a map's
entries exactly where its type is one of selected entries. -/
theorem supplied_mode (agree : DeclarationsAgree R src) {caller : String} {call : Tree}
    {t : CallTarget} {pt : SourcePt} (found : instanceAt (R.params src) caller call = some t)
    (kind : t.kind = .supplied pt) (param : (x, .rangeRef) ∈ t.params)
    {ty el : (R.setting src).Ty} (element : (R.setting src).element ty = some el)
    (store : Store) (base : RunBase) (keyed : ((R.setting src).entryElement ty).isSome = base.keyed) :
    ∃ sig, R.SignatureOf src pt t.name sig ∧
      (∀ q, captureTyped (R.setting src) ty (sig.ranges.lookup x) store q (.ref base.toPlace []) = false) ∧
      captureTyped (R.setting src) ty (sig.ranges.lookup x) store base.toPlace (.range base [] []) = true := by
  obtain ⟨sig, result, written, decl, actual⟩ := Reader.signatureOf_instance agree found kind rfl
  obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨sig2, _, _, _, other, _, agrees⟩ := agree caller tok.start t target
  have eq : sig2 = sig := (Prod.mk.inj (Option.some.inj (other.symm.trans decl))).1
  subst sig2
  have mode : (sig.ranges.lookup x).isSome = true := agrees.ranges _ param
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 mode
  exact ⟨sig, actual, by simp [captureTyped, hm], by simp [captureTyped, hm, element, placesApart, keyed]⟩

/-- Even with the correct entry, an ordinary formal cannot receive a
range. This implication does not assert the probe meets DescribePremises. -/
theorem range_at_ordinary {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {args : List (String × Held)} {r : String} {ty rty : (R.setting src).Ty}
    {v : SValuation} {b : RunBase} {es ks : List Place} {pt : SourcePt} {sig : EntrySig (R.setting src)}
    (actual : R.SignatureOf src pt info.callee sig) (ordinary : sig.ranges.lookup x = none)
    (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (lookup : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) =
      some (.range b es ks))
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty) :
    ¬ ArgumentsPassed R src st before info a inputs store pt args a1 values := by
  intro passed
  obtain ⟨q, capture⟩ := (passed.references v hv cover x r _ ty rty lookup content type referent).2.1 sig actual
  simp [captureTyped, ordinary] at capture

end PassedSignatures
