module

public import Whitefoot.ConcurrencyProof.GuardPoints
public import Whitefoot.SourceRowsProof
public import Whitefoot.DescribeProof.EndedStates
public import Whitefoot.DescribeProof.Forms.Waiting
public import Whitefoot.DescribeProof.ListedActs
public import Whitefoot.DescribeProof.ObjectSites
public import Whitefoot.DescribeProof.Others.Begun
public import Whitefoot.DescribeProof.UnheldStates
public import Whitefoot.OwnProofs.AtomicBegins
public import Whitefoot.OwnProofs.WordsThere
public import Whitefoot.DescribeProof.ObjectPrefix
public import Whitefoot.DescribeProof.ObjectsMade

/-!
# The state a waiting atomic statement will read is of its type (#2011)

A strand that waits at an atomic statement began it at a row whose binding chapter
7's body declares a reference to the one type every creation of the object gave it
(`row_type`), and the statement's act gives the state a type the reader's map gives
that type (`begun_type`). Where no other strand holds the object, the machine before
was described, and one of these holds there:

- no strand held the object: the state met its type since the object was made or
  brought (`ObjectStatesHold`), and the step left it so (`step_left`);
- a strand let go of it in the step: the statement that ended left it as its own
  type asks (`handed_back`), which the map gives the same type.

So the state is a value of the statement's type and meets what that type carries
(`guardedStatesTyped`) [SHARE-2, SHARE-3, INV-2].
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof
namespace GuardedStates

open Others Began FormsProof ObjectRoots AtomicPoints AtomicWaits EndedStates ObjectsMade ObjectPrefix

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

theorem typed_along {w : Witness R} {m n : Machine SourcePt} {o : ObjId} {t : R.BodyTy}
    (path : Reaches (R.started src start received) env m n) (h : Typed w src env start received m o t) :
    Typed w src env start received n o t := by
  induction path with
  | refl => exact h
  | step _ _ _ _ first _ ih => exact ih (CreatedAs.later h first)

/-- Two machines of one execution give an object one type. -/
theorem OneType.same {w : Witness R} {m n n' : Machine SourcePt} {prior later later' : List (Machine SourcePt)} {o : ObjId}
    {own own' : R.BodyTy} (ex : Execution (R.started src start received) env (m :: prior))
    (sub : (n :: later) <:+ (m :: prior)) (sub' : (n' :: later') <:+ (m :: prior))
    (h : OneType w src env start received n o own) (h' : OneType w src env start received n' o own') : own = own' := by
  rcases Nat.le_total later.length later'.length with le | le
  · exact h'.one own (typed_along (reaches_between later' n' (execution_suffix _ n' later' ex sub')
      (List.suffix_of_suffix_length_le sub sub' (by simpa using le))) h.typed)
  · exact (h.one own' (typed_along (reaches_between later n (execution_suffix _ n later ex sub)
      (List.suffix_of_suffix_length_le sub' sub (by simpa using le))) h'.typed)).symm

/-- A row that begins an atomic statement on an object is the first of the statement,
and the map gives the statement's state type the object's one type. -/
theorem row_type {w : Witness R} {permits : HostPermits} {n : Machine SourcePt} (h : RunsAt w permits src env start received n)
    (covered : StepStaysCovered) {later : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received n later)
    (described : R.Described src env start (n :: later)) {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    {x : Strand SourcePt} (look : n.strand? s = some x) {store : Store} {evs : List RowEvent} {o : ObjId} {hd : Atomic}
    {next : SourcePt} (row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) n.store [] =
      .ok store evs (.atomicBegin o hd next))
    {st0 : State (R.setting src)} {acts : List (Act (R.setting src))}
    {root ver site : String} {ty : (R.setting src).Ty}
    (transfer : (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (act : Act.atomic root ver ty site ∈ acts) :
    ∃ i own, i ∈ hd.held o ∧ Reader.BoundObject store f.act i root ∧
      OneType w src env start received n i own ∧ R.ownType src ty = some own ∧
      (∃ handle, (R.cells src).state handle = some own) := by
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := here_of h covered described ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain h ready) row)
  have reach := newest_reached so.execution
  obtain ⟨owned, agreed⟩ := h.owned
  obtain ⟨live, y, found, going, owes, run, callers, stack⟩ := id ready
  obtain rfl := Option.some.inj (look.symm.trans found)
  have staged : AtomicPoints.Staged (R.source src) f.point := by
    have tops := (keeps covered later n h.toLandsAt so x (List.mem_of_find?_eq_some look)).tops
    rw [run, stack, targets_run] at tops
    exact tops.staged _ List.mem_cons_self
  obtain ⟨phase, atomic⟩ := (ready_turns h covered described ready staged _ ⟨x.reach, n.store, store, evs, row⟩).first
    o hd next rfl
  have atomic := atomic fn H.fn_
  have kind : s0.stmt.prod = "atomic_stmt" := by
    unfold AtomicAt Formed.prodAt at atomic
    rw [H.stands] at atomic
    exact Option.some.inj atomic
  have plain : x.reach.redirect = [] := by
    have none_ : x.redirect = [] :=
      ((reached_strands owned.1 owned.2.2.1).2.2 x (List.mem_of_find?_eq_some look)).redirect
    unfold Strand.reach
    split <;> exact none_
  obtain ⟨z, target, targets, rfl⟩ :=
    ListedActs.atomic_act h.accepts h.reads h.laws H.mem H.named H.caller H.stands kind phase transfer act
  have source := row
  rw [H.source_of_non_goto row (by rintro _ eq; cases eq)] at source
  obtain ⟨ws, ⟨_, _, _, _, writes, _⟩, recorded, _⟩ :=
    binds_written plain (atomicRow_binds H.fn_ H.caller H.stands kind phase) source
  obtain ⟨v, member⟩ := writes _ targets
  obtain ⟨a, mem, write, atPlace⟩ := recorded _ member
  obtain ⟨k, j, b, y, i, point, body, place, held, bound, ⟨walk, walked⟩, ⟨own, typed, stateType⟩, one⟩ :=
    AtomicBegins.declared (R := w.realized src env start received) owned agreed
      ⟨reach, live, look, owes, run, callers, stack⟩ stack row
      (p := Place.binding f.act (binderName z (f.point.pos ++ [0]))) ⟨a, mem, by rw [write]; decide, atPlace⟩
  obtain rfl : binderName z (f.point.pos ++ [0]) = y := (Root.binding.inj (congrArg Place.root place)).2
  have there : n.obj? i ≠ none := by
    have some_ := (counted h.toLandsAt live).registry.registered i walk walked
    exact fun none_ => by
      rw [none_] at some_
      cases some_
  have own_ := one own typed
  refine ⟨i, own, held, ?_, ⟨there, typed, fun t created => ?_⟩, ?_, stateType⟩
  · unfold Reader.BoundObject
    rw [show referentBinding (rootOf f.point.pos z) = some (binderName z (f.point.pos ++ [0])) from
      referentBinding_referentName _]
    exact bound
  · have other := (one t created).symm.trans own_
    exact (Prod.mk.inj (Option.some.inj other)).1
  · obtain ⟨rootTy, pageTy, pages, given, matches_⟩ := h.bindings fn H.mem f.point k j b H.named point body
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem act
    have is := act_typed h.accepts h.reads h.laws H.mem (mem_bodyPositions H.stands) H.stands kind targets H.named transfer
    obtain ⟨t, root, refers⟩ := Option.bind_eq_some_iff.1 (is rootTy pageTy ⟨pages, given⟩)
    have m := matches_ _ t own .ref root own_
    dsimp only at m
    rw [refers] at m
    exact m

/-- The type of the waiting statement's opening act maps to the object's
unique creation type. -/
theorem begun_type {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} {st : Strand SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt} (look : m.strand? s = some st) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers) {st0 : State (R.setting src)} {acts : List (Act (R.setting src))}
    {root ver site : String} {ty : (R.setting src).Ty}
    (transfer : (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (act : Act.atomic root ver ty site ∈ acts) :
    ∃ i made earlier own, i ∈ hd.held o ∧ Reader.BoundObject m.store f.act i root ∧
      (made :: earlier) <:+ prior ∧ OneType w src env start received made i own ∧
      R.ownType src ty = some own ∧ (∃ handle, (R.cells src).state handle = some own) := by
  obtain ⟨made, earlier, x, f', callers', store, evs, sub, ready, found, ran, eq, ⟨after, sub1, step⟩, idle⟩ :=
    waited prior m so.execution st seen look mode
  rw [frames] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  have before := soFar_before so sub
  have ran_ := h.earlier so.execution sub
  obtain ⟨i, own, held, bound, one, mapped⟩ :=
    row_type ran_ covered before (so.before _ sub) ready found ran.row transfer act
  refine ⟨i, made, earlier, own, held, ?_, sub, one, mapped⟩
  obtain ⟨stored, st1, callers1, look1, going1, pend1, mode1, frames1⟩ := begins_after ready found ran.row step
  have since := (waiting_since (R := w.realized src env start received) look1 going1 pend1 mode1 frames1 prior m so.execution h.landed sub1 fun n rest sub' longer k =>
      idle n rest (sub'.trans (List.suffix_cons _ _)) (by simp only [List.length_cons] at longer; omega) k).2.1
  have sid := ready_id ran_.toLandsAt ready
  unfold Reader.BoundObject at bound ⊢
  cases key : referentBinding root with
  | none => rw [key] at bound; cases bound
  | some name =>
    rw [key] at bound
    have kept := since.root (.binding f.act name) sid
    rw [stored] at kept
    change m.store.root? (.binding f.act name) = _
    exact kept.trans bound

theorem bound_unique {store : Store} {act : ActId} {root : String} {i j : ObjId}
    (a : Reader.BoundObject store act i root) (b : Reader.BoundObject store act j root) : i = j := by
  unfold Reader.BoundObject at a b
  cases a.symm.trans b
  rfl

/-- Every wait of an execution on an object opens it at the object's one type. -/
theorem waits_as {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {o : ObjId} {own : R.BodyTy}
    (sub : (made :: earlier) <:+ (m :: prior)) (one : OneType w src env start received made o own) :
    WaitsAs R src (m :: prior) o own := by
  rintro n rest t g st0 acts root ver u site within ⟨_, _, _, _, _, _, look, _, mode, frames, _⟩ bound edge atomic
  have so1 : DescribedSoFar (R := R) src env start received n rest := by
    rcases List.suffix_cons_iff.1 within with same | shorter
    · cases same
      exact so
    · exact soFar_before so shorter
  obtain ⟨i, _, _, _, _, named, sub', one', mapped, _⟩ := begun_type (h.suffix so.execution within) covered so1 look mode frames edge atomic
  obtain rfl := bound_unique named bound
  obtain rfl := OneType.same so.execution sub (sub'.trans ((List.suffix_cons _ _).trans within)) one one'
  exact mapped

/-- A shared object recorded at `m` was brought or made at a type mapped to its
creation type. Earlier descriptions alone say so. -/
theorem recorded {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {o : ObjId} {own : R.BodyTy} (sub : (made :: earlier) <:+ (m :: prior))
    (one : OneType w src env start received made o own) {ty : (R.setting src).Ty} (type : R.ownType src ty = some own)
    (shared : HandleMoves.Shared m o) :
    Recorded R src env start (m :: prior) o ty := by
  have inv : ∀ n later, (n :: later) <:+ (m :: prior) → OtherStep.Inv n := fun n later sub =>
    OtherStep.Inv.path (newest_reached (execution_suffix _ n later so.execution sub)) (OtherStep.Inv.start _)
  have there : m.obj? o ≠ none := stays (reaches_between prior m so.execution sub) (inv made earlier sub) one.there
  rcases born (R := w.realized src env start received) prior m so.execution h.landed there with began |
      ⟨n, n', later, s, within, absent, here, step, st, f, store, es, k, walk, v, d, next, run, row, key⟩
  · -- One of the start.
    obtain ⟨ob, found⟩ := Option.ne_none_iff_exists'.1 began
    obtain ⟨y, read, kind⟩ := shared
    have shared : ob.kind = .shared :=
      (kind_along (newest_reached so.execution) (OtherStep.Inv.start _) found read).symm.trans kind
    obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_obj?_some found
    have get : start.objects[i]? = some x := get
    obtain ⟨objectTy, gives, meets⟩ := h.started
    refine .brought objectTy i x rfl get shared (fun m1 mem s1 g i1 brought waits => ?_) meets ?_
    · obtain ⟨st1, callers, primary, hd, seen, next, look, _, mode, frames, _⟩ := waits
      obtain ⟨before, after, eq⟩ := List.append_of_mem mem
      have at1 : (m1 :: after) <:+ (m :: prior) := ⟨before, eq.symm⟩
      have so1 : DescribedSoFar (R := R) src env start received m1 after := by
        rcases List.suffix_cons_iff.1 at1 with same | shorter
        · cases same
          exact so
        · exact soFar_before so shorter
      intro st0 acts transfer root ver ty1 site act bound
      obtain ⟨j, _, _, own1, _, named, _, one1, type1, _⟩ := begun_type (h.suffix so.execution at1) covered so1 look mode frames transfer act
      obtain rfl := bound_unique named bound
      obtain ⟨x1, get1⟩ := Option.isSome_iff_exists.1 brought
      rw [type1, ← one1.one (objectTy i1) (.inl ⟨i1, x1, rfl, get1, gives i1 x1 get1⟩)]
    · rw [type, ← one.one (objectTy i) (.inl ⟨i, x, rfl, get, gives i x get⟩)]
  · -- One a row of the execution made.
    have step : stepBy (R.started src start received) env n s = some n' := step
    obtain ⟨obj, found, kind⟩ := shared
    obtain ⟨initial, madeAt, createdKind⟩ :=
      HandleTypes.created_kind (R := (w.realized src env start received).run) (m' := n')
        (Realized.run_running.mpr run) row step
    have key' : o = (f.origin, (n.counts f.origin).creations) := key
    rw [← key'] at madeAt
    have isShared : k = .shared :=
      createdKind.symm.trans ((kind_along (reaches_between prior m so.execution within)
        (inv n' _ within) madeAt found).symm.trans kind)
    rw [isShared] at row
    have before : (n :: later) <:+ prior := by
      have sub' := (List.suffix_cons n' (n :: later)).trans within
      rcases List.suffix_cons_iff.1 sub' with same | shorter
      · have sizes := within.length_le
        rw [← same] at sizes
        simp only [List.length_cons] at sizes
        omega
      · exact shorter
    obtain ⟨_, live, look, owes, mode, callers, frames⟩ := id run
    have ready : Ready n s f := by
      obtain ⟨_, _, took⟩ := stepBy_next step
      obtain ⟨_, ⟨st', look', going⟩, _⟩ := stepStrand_next_shape took
      obtain rfl := Option.some.inj (look.symm.trans look')
      exact ⟨live, st, look, going, owes, mode, callers, frames⟩
    have ran := h.earlier so.execution before
    have path : Reaches (R.started src start received) env n' made := by
      rcases Nat.lt_or_ge later.length earlier.length with lt | le
      · exact reaches_between earlier made (execution_suffix _ made earlier so.execution sub)
          (List.suffix_of_suffix_length_le within sub (by simp only [List.length_cons]; omega))
      · have sub' := before.trans (List.suffix_cons m prior)
        exact absurd absent (stays (reaches_between later n (execution_suffix _ n later so.execution sub')
          (List.suffix_of_suffix_length_le sub sub' (by simp only [List.length_cons]; omega))) (inv made earlier sub)
            one.there)
    have eq : o = (f.origin, (n.counts f.origin).creations) := by assumption
    by_cases source : w.nodeOf.node f.point = none
    · obtain ⟨t, lookup, _⟩ := creates_at ran.source s st f store es .shared walk v d next
        (Realized.run_running.mpr run) row
      obtain ⟨first, created⟩ := h.creationSites.supplied n s st f store es walk v d next run source row t lookup
      rw [← eq] at created
      obtain rfl := one.one t (.inr ⟨n, n', s, st, f, store, es, .shared, walk, v, d, next,
        run, row, lookup, eq, step, path⟩)
      exact .supplied first _ ⟨n, n', later, s, f, within,
        (stepBy_started (R.started src start received) env n s).symm.trans step, ready, absent, here, created⟩
        (waits_as h covered so sub one) type
    obtain ⟨strand, fn, s0, st0, inputs, H⟩ := here_of ran covered (so.before _ before) ready
      (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain ran ready) row)
    obtain ⟨acts, x, ty1, listed, typed⟩ := ObjectRows.created_listed H h.accepts h.reads h.laws row
    have creates := source_creation_at ran.source
    obtain ⟨g, j, b, node, y, from_, t, point, body, at_, last, _⟩
      := creates s st f store es .shared walk v d next run row source
    have type1 := h.created f.point acts x st0 g j b node listed H.state point body at_ ty1 y from_ t typed last
    obtain rfl := one.one t (.inr ⟨n, n', s, st, f, store, es, .shared, walk, v, d, next, run, row,
      NodeMap.creationType_of_share point body at_ last .shared, eq, step, path⟩)
    refine .made f.point acts x st0 ty1 t
      ⟨later.length, n, n', s, f, place_of ((List.suffix_cons _ _).trans within), place_of within, absent,
        Option.isSome_iff_ne_none.2 here, ?_, ready, rfl⟩ listed H.state typed type1 type
    exact (stepBy_started (R.started src start received) env n s).symm.trans step

/-- A shared object recorded at `m` meets every type mapped to its creation type,
where the unheld states meet their types there. -/
theorem recorded_meets {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (objects : R.ObjectStatesHold src env start (m :: prior)) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {o : ObjId} {own : R.BodyTy} (sub : (made :: earlier) <:+ (m :: prior))
    (one : OneType w src env start received made o own) {ty : (R.setting src).Ty} (type : R.ownType src ty = some own)
    (shared : HandleMoves.Shared m o) :
    R.StateMeets src m o ty :=
  (recorded h covered so sub one type shared).meets objects

/-- A step that lets go of an object is the completion of a statement that
waited for it earlier in the execution. -/
theorem handed_back {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt}
    (h : LandsAt w permits src env start received m') (covered : StepStaysCovered)
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior)) {from_ : StepSource}
    (step : stepAt (R.started src start received) env m from_ = some m') {o : ObjId} {y : Strand SourcePt}
    (mem : y ∈ m.strands) (held : o ∈ y.holding) (unheld : ∀ y ∈ m'.strands, o ∉ y.holding) :
    HandsBack R src (m :: prior) m' o := by
  obtain ⟨s, _, _, _, _, _, _, ty, ready, E⟩ := ended_state h covered so described step mem held unheld
  obtain ⟨n, rest, g, st0, acts, ver, site, sub, wait, bound, edge, atomic⟩ := E.waited (h.from_ (newest_reached so.execution) step) covered so ready
  exact ⟨n, rest, s, g, st0, acts, _, ver, ty, site, sub, wait, bound, edge, atomic, E.met⟩

/-- Every object a strand of a reached machine holds or waits for lives. -/
theorem all_live {w : Witness R} {permits : HostPermits} :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), LandsAt w permits src env start received m →
      Execution (R.started src start received) env (m :: prior) → HeldLive.All m
  | [], m, _, ex => by
    have start_ : m = Machine.start (R.started src start received) := ex
    rw [start_]
    exact .initial _
  | m0 :: before, m, h, ex => by
    obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
    have reach := newest_reached earlier
    have ran := (h.from_ reach step).toLandsAt
    exact (all_live before m0 ran earlier).step (OtherStep.Inv.path reach (OtherStep.Inv.start _))
      (counted ran (running_of_stepAt step)).counted step

/-- Each object a statement names is a shared one at the row that began the
statement. Chapter 7's evidence of that row gives a declared type for each object
(`ContentsFit.beginType`) and not its kind, which it asks only where a guard is
evaluated (`guardStateFit`). So this is an input here, of rows already executed:
#1225 owes it, with the kinds of the handles the rows keep (`RowsKeepHandleTypes`). -/
def BeginsShared (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ made earlier, (made :: earlier) <:+ prior → ∀ x g callers store evs o hd next,
    StepUses.Ran (R.started src start received) made x g callers store evs (.atomicBegin o hd next) →
      ∀ i ∈ hd.held o, HandleMoves.Shared made i

/-- What a guard's wait knows of the objects it names, from the executed prefix.
Neither the guard's fit nor its answer is among the inputs. -/
theorem guard_opens {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (kinds : BeginsShared (R := R) src start received prior) {s : StrandId} {f : Frame SourcePt} {st : Strand SourcePt}
    {callers : List (Frame SourcePt)} {primary : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (look : m.strand? s = some st) (mode : st.mode = .atomic primary header seen next) (frames : st.frames = f :: callers) :
    GuardOpens R src env start m prior f st (header.held primary) where
  holds := by
    have shapes := (reached_inv1 h.landed.arrived.1 h.landed.arrived.2.2.1).1
    rcases (shapes.2.2 st (List.mem_of_find?_eq_some look)).mode with run | ⟨_, _, _, _, _, other, _⟩ |
        ⟨_, _, _, _, _, _, _, _, none_, _⟩ | ⟨_, _, _, _, _, _, _, other⟩
    · rw [mode] at run
      cases run
    · rw [mode] at other
      cases other
    · exact none_
    · rw [mode] at other
      cases other
  opens := by
    intro st0 acts root ver ty site transfer act
    obtain ⟨o, made, earlier, own, held, bound, sub, one, type, _⟩ := begun_type h covered so look mode frames transfer act
    obtain ⟨n, rest, x, g, callers', store, evs, within, _, _, ran, _⟩ := waited prior m so.execution st seen look mode
    have shared := kinds n rest within x g callers' store evs primary header next ran o held
    have here := within.trans (List.suffix_cons m prior)
    obtain ⟨ob, found, kind⟩ := shared
    have path := reaches_between prior m so.execution here
    have inv := OtherStep.Inv.path (newest_reached (execution_suffix _ n rest so.execution here)) (OtherStep.Inv.start _)
    obtain ⟨now, present⟩ := Option.ne_none_iff_exists'.1 (stays (o := o) path inv (by rw [found]; simp))
    have current : HandleMoves.Shared m o := ⟨now, present, (kind_along path inv found present).trans kind⟩
    exact ⟨o, held, bound, recorded h covered so (sub.trans (List.suffix_cons _ _)) one type current,
      n, rest, here, ob, found, kind⟩

/-- A machine an execution stepped from counts its handles. -/
theorem counts_before {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior)) :
    ∀ n ∈ prior, HandlesCountedIn n := by
  intro n mem
  obtain ⟨before, later, eq⟩ := List.append_of_mem mem
  have sub : (n :: later) <:+ prior := ⟨before, eq.symm⟩
  have longer : later.length + 1 < (m :: prior).length := by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  obtain ⟨_, _, _, step⟩ := next_machine (m :: prior) n later ex (sub.trans (List.suffix_cons _ _)) longer
  exact (counted (h.earlier ex sub).toLandsAt (running_of_stepAt step)).counted

/-- **The guards' reads at a landed machine**, from the object states there. The
machine may have ended. -/
theorem guarded_landed {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (objects : R.ObjectStatesHold src env start (m :: prior)) (kinds : BeginsShared (R := R) src start received prior) :
    GuardedStates R src m :=
  guarded_at so.execution objects (counts_before h so.execution)
    fun _ _ _ _ _ _ _ _ look _ mode frames => guard_opens h covered so kinds look mode frames

end GuardedStates
end DescribeProof

open DescribeProof DescribeProof.GuardedStates DescribeProof.Others DescribeProof.Began FormsProof DescribeProof.EndedStates
  DescribeProof.ObjectsMade DescribeProof.ObjectPrefix in
/-- #2011: the state a waiting atomic statement will read, no other strand holding the
object, is of the statement's type and meets what the type carries. -/
theorem guardedStatesTyped : GuardedStatesTyped := by
  intro covered _ _ R w permits src env start received h free m prior so s f st callers primary header seen next look owes mode
    frames alone st0 acts root ver ty site transfer act
  have reach := newest_reached so.execution
  have runs := h.runsAt free reach
  have lands := runs.toLandsAt
  obtain ⟨owned, _⟩ := runs.owned
  have mem := List.mem_of_find?_eq_some look
  have shapes := (reached_inv1 owned.1 owned.2.2.1).1
  -- A strand that waits holds nothing, so no strand holds the object.
  have holds : st.holding = [] := by
    rcases (shapes.2.2 st mem).mode with run | ⟨_, _, _, _, _, other, _⟩ | ⟨_, _, _, _, _, _, _, _, none_, _⟩ |
        ⟨_, _, _, _, _, _, _, other⟩
    · rw [mode] at run
      cases run
    · rw [mode] at other
      cases other
    · exact none_
    · rw [mode] at other
      cases other
  obtain ⟨o, made, earlier, own, held, bound, sub, one, type, _⟩ := begun_type lands covered so look mode frames transfer act
  refine ⟨o, held, bound, ?_⟩
  have unheld : ∀ y ∈ m.strands, o ∉ y.holding := by
    intro y hy
    by_cases same : y.id = s
    · have found := strand?_of_nodup shapes.1 hy
      rw [same, look] at found
      obtain rfl := Option.some.inj found
      rw [holds]
      exact List.not_mem_nil
    · exact alone y hy same o held
  cases prior with
  | nil => exact absurd (List.suffix_nil.1 sub) (List.cons_ne_nil _ _)
  | cons m0 before =>
    obtain ⟨⟨from_, step⟩, earlier_⟩ := execution_tail so.execution
    have reach0 := newest_reached earlier_
    have so0 := soFar_before so (List.suffix_refl _)
    have described0 := so.before _ (List.suffix_refl _)
    have inv0 : OtherStep.Inv m0 := OtherStep.Inv.path reach0 (OtherStep.Inv.start _)
    have there0 : m0.obj? o ≠ none := stays (reaches_between before m0 earlier_ sub)
      (OtherStep.Inv.path (newest_reached (execution_suffix _ made earlier earlier_ sub)) (OtherStep.Inv.start _)) one.there
    have live := all_live _ m lands so.execution st mem o (.inr (by rw [mode]; simp [Mode.begun, held]))
    -- Source guards have no word to read first. The guard fit therefore
    -- witnesses a state root, which the registry assigns only to shared objects.
    have words := (GuardPoints.noWords (c := R.started src start received)
      (siteCode_guardsNameNoWord (R.code src)) reach look mode).1
    have atGuard : ∀ {n}, Reaches (R.started src start received) env
        (Machine.start (R.started src start received)) n → n.ended = none → n.strands = m.strands →
        HandleMoves.Shared n o := by
      intro n path running strands
      have fit := (h.runsAt free path).source.known.contents.guardFit running Realized.run_calm st (strands.symm ▸ mem)
      have no : ((header.held primary).any fun i =>
          n.strands.any fun x => x.id != st.id && x.holding.contains i) = false := by
        rw [strands, List.any_eq_false]
        intro i hi busy
        obtain ⟨y, hy, hit⟩ := List.any_eq_true.mp busy
        rw [ExitOthers.strand_id look] at hit
        obtain ⟨other, holds⟩ := Bool.and_eq_true_iff.mp hit
        exact alone y hy (by simpa using other) i hi (by simpa using holds)
      unfold guardStateFit at fit
      simp only [owes, mode, words, List.getElem?_nil, Option.isSome_none, no, Bool.false_or] at fit
      split at fit
      · obtain ⟨⟨x, p⟩, _, hits⟩ := List.any_eq_true.mp (List.all_eq_true.mp fit o held)
        have hit := (Bool.and_eq_true_iff.mp hits).2
        split at hit
        · obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp (CountControls.state_there hit)
          exact (counted (h.runsAt free path).toLandsAt running).registry.state .shared o v root
        · cases hit
      · cases fit
    have shared : HandleMoves.Shared m o := by
      by_cases running : m.ended = none
      · exact atGuard reach running rfl
      have previous := running_of_stepAt step
      obtain ⟨ob0, found0, shared0⟩ := atGuard reach0 previous (AtomicPoints.ending_strands step previous running).symm
      obtain ⟨ob, found, _⟩ := live
      exact ⟨ob, found, (kind_along (.step _ _ _ _ step (.refl _)) inv0 found0 found).trans shared0⟩
    have sharedBefore : HandleMoves.Shared m0 o := by
      obtain ⟨ob0, found0⟩ := Option.ne_none_iff_exists'.1 there0
      obtain ⟨ob, found, kind⟩ := shared
      exact ⟨ob0, found0, (kind_along (.step _ _ _ _ step (.refl _)) inv0 found0 found).symm.trans kind⟩
    have met : R.StateMeets src m o ty :=
      preserved_at h.types reach0 step there0
        (fun unheld0 => Kernel.UnheldStates.step_left (R := w.realized src env start received)
          (h.runsAt free reach0).source step unheld0 there0)
        (fun _ hy held unheld => handed_back lands covered so0 described0 step hy held unheld)
        type (waits_as (h.runsAt free reach0).toLandsAt covered so0 sub one) (recorded_meets (h.runsAt free reach0).toLandsAt covered so0 described0.2 sub one type sharedBefore)
    exact held_value met unheld live shared

end Kernel
