module

public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.OwnProofs.AtomicBegins
public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Forms.Inside
public import Whitefoot.DescribeProof.ObjectRoots
public import Whitefoot.DescribeProof.Others.Holds
public import Whitefoot.DescribeProof.UnheldStates
public import Whitefoot.OwnProofs.AtomicEnds
public import Whitefoot.OwnProofs.HoldingEnds
public import Whitefoot.OwnProofs.SharesKept

/-!
# An atomic statement leaves its object's state as its type asks (#2011)

A strand lets go of an object at the row that completes its atomic statement
(`HoldingEnds.ends_at`), and that row leaves the store as it was
(`AtomicEnds.completed`). At the point of the row the root of the statement's
object is placed at the object's state (`AtomicPoints.open_held`), and acceptance
judged the invariants of the root's type of what it holds there
(`LeftStates.left_judged`). So the state meets them once the strand holds the
object no more (`ended_state`), at the type the statement's first act gave the root
(`began_type`) [SHARE-2, SHARE-3, INV-2].
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof
namespace EndedStates

open Others Began AtomicPoints FormsProof ObjectRoots

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The place supplied for the new root of an atomic act is a whole
store root (the last conjunct of `ActTaken` for that act). This holds at
the first point of the block and throughout it, even if its reference
binding has since changed. -/
theorem atomic_whole {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) {fn : SourceFn} {b : SPos} {t target : Tree} {x : String}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body b = some t)
    (kind : t.stmt.prod = "atomic_stmt") (mem : (x, target) ∈ atomicTargets t.stmt)
    (inside : AtomicInside.Inside b (f.point.pos, f.point.phase)) {p : Place}
    (placed : (R.reading src m prior s f).place (rootOf b x) = some p) : p.path = [] := by
  obtain ⟨o, place, _⟩ := placed_inside h covered so ready found stands kind mem inside
  have eq : p = ⟨.state o, []⟩ := Option.some.inj (placed.symm.trans place)
  cases eq
  rfl

/-- Every machine reached that has not ended keeps the count of its handles. -/
theorem counted {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) (live : m.ended = none) :
    StrandCount.Count (w.realized src env start received).run (fun _ => 0) m :=
  h.count m (.inr ⟨trivial, rfl⟩) live

/-- Where the statement at `b` began on an object, the edge of its first row gave
the state the root of the object at the statement's one state type. -/
theorem began_type {w : Witness R} {permits : HostPermits} {n : Machine SourcePt} (h : RunsAt w permits src env start received n)
    (covered : StepStaysCovered) {later : List (Machine SourcePt)}
    (described : R.Described src env start (n :: later)) {s : StrandId} {g : Frame SourcePt} (ready : Ready n s g)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (named : g.point.fn = fn.name) {t target : Tree} {x : String}
    (stands : stmtAt fn.body g.point.pos = some t) (kind : t.stmt.prod = "atomic_stmt")
    (targets : (x, target) ∈ atomicTargets t.stmt) (zero : g.point.phase = 0) :
    ∃ st0 acts v ty site, (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
      Act.atomic (rootOf g.point.pos x) v ty site ∈ acts ∧ StateTy R src fn g.point.pos x ty := by
  obtain ⟨_, fn', _, st0, _, H⟩ := here_of h covered described ready (by
    show ((R.source src).fn? g.point.fn).isSome = true
    rw [named, Formed.found_fn h.reads hf]
    rfl)
  obtain rfl : fn' = fn := Formed.same_of_nodup_map h.reads.functionKeys fn' H.mem fn hf (H.named.symm.trans named)
  obtain ⟨some_, all, here⟩ := H.listed h.accepts h.reads
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨xs, v, ty, site, ys, plain, acts⟩ := symEdges_opens stands zero kind targets e he
  obtain ⟨taken, begins, _, transfer⟩ := all e he
  obtain ⟨after, eq⟩ := begins.1 (xs ++ [.atomic (rootOf g.point.pos x) v ty site]) ys
    (by rw [acts]; simp only [List.append_assoc, List.cons_append, List.nil_append])
    (Formed.plain_append plain (Formed.plain_cons rfl Formed.plain_nil))
  have eq : taken = xs ++ .atomic (rootOf g.point.pos x) v ty site :: after := by
    rw [eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  subst eq
  exact ⟨st0, _, v, ty, site, transfer, List.mem_append_right _ List.mem_cons_self,
    act_typed h.accepts h.reads h.laws hf here stands kind targets named transfer⟩

/-- Acceptance refused no value for an invariant of its type. -/
theorem types_judged (accepts : R.Accepts src) : typeInvariantRejections (R.symbolic src) (R.derives src) = [] := by
  have h := accepts.states
  unfold stateRejections at h
  exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1).2

/-- An activation executes the rows of one function. -/
theorem one_function {w : Witness R} {permits : HostPermits} (covered : StepStaysCovered) :
    ∀ (N : Nat) (prior : List (Machine SourcePt)) (m : Machine SourcePt), prior.length ≤ N →
      RunsAt w permits src env start received m →
      DescribedSoFar (R := R) src env start received m prior → ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f →
      ∀ (n : Machine SourcePt) (later : List (Machine SourcePt)) (k : Frame SourcePt), (n :: later) <:+ (m :: prior) →
        Ready n s k → k.act = f.act → k.point.fn = f.point.fn := by
  intro N
  induction N with
  | zero =>
    intro prior m size _ _ s f ready n later k sub there _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 size)
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      rw [ready_frame ready there]
    · exact absurd (List.suffix_nil.1 shorter) (List.cons_ne_nil _ _)
  | succ N ih =>
    intro prior m size h so s f ready n later k sub there same
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      rw [ready_frame ready there]
    cases prior with
    | nil => exact absurd (List.suffix_nil.1 shorter) (List.cons_ne_nil _ _)
    | cons m0 before =>
      have size : before.length ≤ N := by simpa using size
      have homeF := Home.ready_home h ready
      have homeK := Home.ready_home (h.suffix so.execution sub) there
      have own : k.readAct = f.readAct := homeK.1.trans (same.trans homeF.1.symm)
      rcases same_or_arrives so.execution ready with ⟨m0', before', eq, ready0, _⟩ | launches | ⟨_, _, _, _, there⟩ | arrives
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        exact ih before m0 size (h.earlier so.execution (List.suffix_refl _)) (soFar_before so (List.suffix_refl _)) s f ready0 n later k shorter there same
      · obtain ⟨_, _, _, _, _, launch⟩ := launches
        rw [SourcePt.callAct?, homeF.2] at launch
        cases launch
      · -- No row executed next launches.
        rw [homeF.2] at there
        cases there
      · obtain ⟨r, record⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
          (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2 n later s k shorter there
        obtain ⟨made, earlier, g, left, _, _⟩ := left_from (joinOf := (R.symbolic src).joinOf)
          (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2
          s k.readAct r record
        rw [own] at left
        have soMade := soFar_before so left.1
        have ranMade := h.earlier so.execution left.1
        have describedMade := so.before _ left.1
        obtain ⟨_, strand1, store, events, ctl, _, _, _, running, row, mem⟩ :=
          next_point h.toLandsAt so.execution ready arrives left
        have cameG : Came (R.source src) earlier (g.act, g.point) := by
          obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id left.2.1
          refine came covered earlier made ranMade.toLandsAt soMade live z (List.mem_of_find?_eq_some hz) _ ?_
          rw [mode, frames]
          exact mem_targets List.mem_cons_self
        have source := SiteCode.has_of_ran h.contexts.sites
          (Others.ready_plain ranMade left.2.1) row
        obtain ⟨_, _, _, _, follows⟩ := ready_leads ranMade covered describedMade left.2.1 source cameG.1
        have named : f.point.fn = g.point.fn := ((follows ctl ⟨strand1.reach, made.store, store, events, row⟩).1 f.point
          mem).1
        have ownG : g.act = f.act := by
          rw [← (Home.ready_home ranMade left.2.1).1, left.2.2.1, homeF.1]
        have within : later.length ≤ earlier.length := Nat.le_of_not_lt fun longer =>
          left.2.2.2 n later shorter longer k own there
        have short : earlier.length ≤ N := by
          have := left.1.length_le
          simp only [List.length_cons] at this
          omega
        rw [named]
        exact ih earlier made short ranMade soMade s g left.2.1 n later k
          (List.suffix_of_suffix_length_le shorter left.1 (by simpa using within)) there (same.trans ownG.symm)

/-- Where an activation last began a statement of its function, the code gives the
state the root of the statement's object there, by an act with the statement's one
state type. -/
theorem began_act {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) {b : SPos} {os : List ObjId} (began : LastBegan (R.code src) prior f.act b os)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (named : f.point.fn = fn.name) {t target : Tree} {x : String}
    (stands : stmtAt fn.body b = some t) (kind : t.stmt.prod = "atomic_stmt")
    (targets : (x, target) ∈ atomicTargets t.stmt) :
    ∃ n later g st0 acts v ty site, (n :: later) <:+ prior ∧ Began.Begins (R.code src) n f.act b os ∧ Ready n s g ∧
      g.point.fn = fn.name ∧ g.point.pos = b ∧ g.point.phase = 0 ∧
      (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
      Act.atomic (rootOf b x) v ty site ∈ acts ∧ StateTy R src fn b x ty := by
  obtain ⟨store, n, later, sub, begins, _⟩ := began
  obtain ⟨g, there, own, rfl, zero⟩ := begins.at_
  rw [ready_id h.toLandsAt ready] at there
  have fn1 := (one_function covered prior.length prior m (Nat.le_refl _) h so s f ready n later g
    (sub.trans (List.suffix_cons _ _)) there own).trans named
  obtain ⟨st0, acts, v, ty, site, transfer, mem, typed⟩ := began_type (h.earlier so.execution sub) covered
    (so.before _ sub) there hf fn1 stands kind targets zero
  exact ⟨n, later, g, st0, acts, v, ty, site, sub, ⟨store, begins⟩, there, fn1, rfl, zero, transfer, mem, typed⟩

/-- Recover a source binding for this particular member of the holding
list. Its row wrote the binding, even if another binding names it too. -/
theorem target_for {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) {b : SPos} {os : List ObjId} (began : LastBegan (R.code src) prior f.act b os)
    {i : ObjId} (held : i ∈ os) {fn : SourceFn} (hf : fn ∈ (R.source src).fns) (named : f.point.fn = fn.name) {t : Tree}
    (stands : stmtAt fn.body b = some t) (kind : t.stmt.prod = "atomic_stmt") :
    ∃ x target store, (x, target) ∈ atomicTargets t.stmt ∧ LastBeganWith (R.code src) prior f.act b os store ∧
      store.get? (Place.binding f.act (binderName x (b ++ [0]))) = some (.ref ⟨.state i, []⟩) := by
  obtain ⟨store, latest⟩ := began
  obtain ⟨n, later, sub, ⟨g, z, evs, primary, hd, next, there, act, rfl, zero, found, row, rfl⟩, _⟩ := id latest
  rw [ready_id h.toLandsAt ready] at there found
  have fn1 := (one_function covered prior.length prior m (Nat.le_refl _) h so s f ready n later g
    (sub.trans (List.suffix_cons _ _)) there act).trans named
  have so0 := soFar_before so sub
  have ran := h.earlier so.execution sub
  obtain ⟨strand, fn', s0, st0, inputs, H⟩ := here_of ran covered (so.before _ sub) there (by
    show ((R.source src).fn? g.point.fn).isSome = true
    rw [fn1, Formed.found_fn h.reads hf]
    rfl)
  obtain rfl : fn' = fn := Formed.same_of_nodup_map h.reads.functionKeys fn' H.mem fn hf (H.named.symm.trans fn1)
  obtain rfl := Option.some.inj (H.stands.symm.trans stands)
  have reach := newest_reached so0.execution
  obtain ⟨live, y, look, _, owes, run, callers, stack⟩ := id there
  obtain rfl := Option.some.inj (found.symm.trans look)
  obtain ⟨reached, agreed⟩ := ran.owned
  obtain ⟨a, mem, write, bound⟩ := AtomicBegins.written_for (R := w.realized src env start received)
    reached agreed (s := s) (f := g) (st := z) ⟨reach, live, found, owes, run, callers, stack⟩ stack row held
  obtain rfl := Option.some.inj (found.symm.trans H.at_)
  have code := H.source_of_non_goto row (by rintro _ eq; cases eq)
  rw [code] at row
  obtain ⟨ws, ⟨_, _, _, _, _, all⟩, writes, _⟩ :=
    binds_ran H.reach_plain (atomicRow_binds H.fn_ H.caller H.stands kind zero) row
  obtain ⟨v, hv⟩ := (writes a mem write).resolve_left (by simp [RowEvent.accesses])
  obtain ⟨⟨x, target⟩, targets, eq⟩ := (all _ hv).1
  change a.place = Place.binding g.act (binderName x (g.point.pos ++ [0])) at eq
  rw [eq, act] at bound
  exact ⟨x, target, store, targets, latest, bound⟩

private theorem leaves_own {σ : StateSetting} {r : String} : ∀ (xs : List String) {st : State σ},
    st.formal? r = none → (st.applyAll (RootTypes.leaving xs)).formal? r = none
  | [], _, h => h
  | x :: xs, _, h => leaves_own xs (leave_own (root := x) h)

/-- What is known where a step makes an object held by no strand: the atomic
statement at `b` of the function `fn` completes, which the activation of the frame
`f` last began on the object, and the object's state meets the type `ty`, the one
the statement gives it. -/
structure Ended (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (m' : Machine SourcePt)
    (o : ObjId) (f : Frame SourcePt) (fn : SourceFn) (b : SPos) (t : Tree) (x : String) (target : Tree)
    (ty : (R.setting src).Ty) : Prop where
  mem : fn ∈ (R.source src).fns
  named : f.point.fn = fn.name
  here : b ∈ fnPositions fn
  stands : stmtAt fn.body b = some t
  kind : t.stmt.prod = "atomic_stmt"
  targets : (x, target) ∈ atomicTargets t.stmt
  later : f.point.phase ≠ 0
  began : Began.Bound (R.code src) prior f.act b x o
  type : StateTy R src fn b x ty
  met : R.StateMeets src m' o ty

/-- A step that lets go of an object completes an atomic statement, and leaves the
object's state as the statement's type asks. -/
theorem ended_state {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt}
    (h : LandsAt w permits src env start received m') (covered : StepStaysCovered)
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior)) {from_ : StepSource}
    (step : stepAt (R.started src start received) env m from_ = some m') {o : ObjId} {y : Strand SourcePt}
    (mem : y ∈ m.strands) (held : o ∈ y.holding) (unheld : ∀ y ∈ m'.strands, o ∉ y.holding) :
    ∃ s f fn b t x target ty, Ready m s f ∧ Ended R src prior m' o f fn b t x target ty := by
  have reach := newest_reached so.execution
  have ran := h.from_ reach step
  obtain ⟨reached, _⟩ := ran.owned
  obtain ⟨s, st, f, store, evs, next, rfl, holds, running, row, stores⟩ :=
    HoldingEnds.ends_at (R := w.realized src env start received) reached step mem held unheld
  obtain ⟨_, live, look, owes, mode, callers, frames⟩ := running
  have ready : Ready m s f := by
    have taken : stepBy (R.started src start received) env m s = some m' := step
    obtain ⟨_, _, took⟩ := stepBy_next taken
    obtain ⟨_, ⟨st', look', going⟩, _⟩ := stepStrand_next_shape took
    obtain rfl := Option.some.inj (look.symm.trans look')
    exact ⟨live, st, look, going, owes, mode, callers, frames⟩
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := here_of ran covered described ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain ran ready) row)
  -- The row is the completion of an atomic statement, and changes no store.
  have ends : (f.point.phase = 7 ∨ f.point.phase = 12) ∧ store = m.store := by
    have ran : execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
        .ok store evs (.atomicEnd next) := row
    rw [H.source_of_non_goto ran (by rintro _ eq; cases eq)] at ran
    exact AtomicEnds.completed ran
  obtain ⟨phase, rfl⟩ := ends
  -- The statement, and the edge that lets the root of its object leave.
  obtain ⟨some_, all, _⟩ := H.listed h.accepts h.reads
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ some_
  have flat := not_nested h.accepts.contexts H.mem
  have tops := (keeps covered prior m ran.toLandsAt so st (List.mem_of_find?_eq_some look)).tops
  rw [frames, mode, targets_run] at tops
  have staged : Stage fn.body f.point.pos f.point.phase := tops.staged _ List.mem_cons_self fn H.fn_
  obtain ⟨b, t, opened, stands, first⟩ : ∃ b t,
      Open fn.body b f.point.pos f.point.phase ∧ stmtAt fn.body b = some t ∧
        ∀ x target, (x, target) ∈ atomicTargets t.stmt → LetsRoot (rootOf b x) e := by
    rcases phase with seven | twelve
    · have at_ := staged.ends seven
      have kind : s0.stmt.prod = "atomic_stmt" := by
        have at' := at_
        unfold AtomicAt Formed.prodAt at at'
        rw [H.stands, Option.map_some] at at'
        exact Option.some.inj at'
      exact ⟨_, s0, ⟨by rw [seven]; rfl, .inr ⟨rfl, seven, at_⟩⟩, H.stands,
        symEdges_seven_root H.stands seven kind e he⟩
    · obtain ⟨b, t, around, stands, first⟩ := symEdges_twelve_root twelve e he
      exact ⟨b, t, ⟨by rw [twelve]; rfl, .inl (around_of around)⟩, stands, first⟩
  have kind : t.stmt.prod = "atomic_stmt" := by
    have at' : AtomicAt fn.body b := by
      rcases opened.2 with around | ⟨_, _, at'⟩
      · exact around.1
      · exact at'
    unfold AtomicAt Formed.prodAt at at'
    rw [stands, Option.map_some] at at'
    exact Option.some.inj at'
  have began0 : LastBegan (R.code src) prior f.act b st.holding :=
    (tops.held _ List.mem_cons_self b ⟨fn, H.fn_, opened⟩).1
  obtain ⟨x, target, store0, targets, latest, bound⟩ :=
    target_for ran covered so ready began0 holds H.mem H.named stands kind
  have first := first x target targets
  have inside : AtomicInside.Inside b (f.point.pos, f.point.phase) := by
    rcases opened.2 with around | ⟨eq, seven, _⟩
    · exact .inl ((around.inBlock H.stands).trans (List.dropLast_prefix _))
    · exact .inr ⟨eq.symm, .inl seven⟩
  obtain ⟨o', place, began⟩ := placed_inside ran.toLandsAt covered so ready H.fn_ stands kind targets inside
  have place : (R.reading src m prior s f).place (rootOf b x) = some ⟨.state o', []⟩ := place
  obtain rfl : o = o' := by
    obtain ⟨_, other, last, _, get⟩ := began
    obtain rfl := (latest.one last).1
    cases bound.symm.trans get
    rfl
  have here : b ∈ fnPositions fn := mem_bodyPositions stands
  -- The state the edge leaves from, and the type of its root.
  obtain ⟨taken, begins, _, transfer⟩ := all e he
  obtain ⟨pre, left, acts⟩ := first.acts
  obtain ⟨after, prefixEq⟩ := begins.2 first.passed
  rw [prefixEq, acts, List.append_assoc, List.cons_append] at transfer
  have formed := H.formed _ transfer
  let cut := st0.applyAll (RootTypes.leaving pre)
  have split := RootTypes.formed_append formed
  have rooted : (cut.rootVer (rootOf b x)).isSome = true := (Bool.and_eq_true_iff.1 split.2).1
  obtain ⟨ver, at_⟩ := Option.isSome_iff_exists.1 rooted
  have wf : StateProof.Extend.WF cut :=
    RootTypes.applyAll_wf h.laws (StateProof.Extend.wellFormed_iff.1 H.wellFormed) split.1
  obtain ⟨ty, type⟩ := StateProof.Writes.version_typed wf at_
  have typed : StateTy R src fn b x ty :=
    root_typed h.accepts h.reads h.laws H.mem here stands kind targets (p := SPt.of f.point) H.named (pre := RootTypes.leaving pre)
      transfer at_ type
  refine ⟨s, f, fn, b, t, x, target, ty, ready, H.mem, H.named, here, stands, kind, targets,
    by omega, began, typed, fun _ => ?_⟩
  -- What acceptance judged of the root there.
  have own := leaves_own pre (own_state h.accepts h.reads h.laws H.state b x)
  have judged : ((R.setting src).carries ty ≠ [] →
      judgeCarried (R.derives src) (cut.perform (.read (LeftStates.stateName cut) (rootOf b x) [])) ty
        (LeftStates.stateName cut) = []) := fun carries =>
    LeftStates.left_judged (pre := RootTypes.leaving pre) (types_judged h.accepts) transfer
      (by
        obtain ⟨n, later, g, st1, acts1, v1, ty1, site1, _, _, _, fn1, _, _, opens, act, _⟩ :=
          began_act ran covered so ready began0 H.mem H.named stands kind targets
        have listed := LeftStates.atomic_root opens act
        rw [show (SPt.of g.point).fn = (SPt.of f.point).fn from fn1.trans H.named.symm] at listed
        exact listed) at_ type carries
  obtain ⟨_, folds, v, admits, covers⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound (acts := [])
    rfl H.state (traced_run H.walked.traced) (.nil st0 _ _)
  have covers := leaves_cover pre covers
  have same : m'.store = m.store := stores
  have constants : ∀ c, ((R.setting src).constant c).isSome = true →
      (m.store.get? ⟨.constant c, []⟩).isSome = true := by
    intro c hc
    obtain ⟨⟨u, k⟩, hk⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨z, hz, _⟩ := (h.reads.constants c u k hk).2
    rw [ClauseReads.constants_stand reach hz]
    rfl
  have meets : ∀ z : Owned, m.store.get? ⟨.state o, []⟩ = some (.owned z) →
      typedHeld (R.setting src) (.owned z) ty = true ∧
        ∀ (history : (R.setting src).History), InvariantsMet (R.setting src) history m.store (.state o) z ty := by
    intro z there
    have value : typedHeld (R.setting src) (.owned z) ty = true := by
      obtain ⟨q, atq, agrees⟩ := covers.2.2.2.1 (rootOf b x, ver) (StateProof.mem_of_lookup _ at_)
      have atq : (R.reading src m prior s f).place (rootOf b x) = some q := atq
      obtain rfl := Option.some.inj (place.symm.trans atq)
      have agrees : RootAgreement cut _ _ _ (rootOf b x) ver _ := agrees
      unfold RootAgreement at agrees
      rw [show cut.formal? (rootOf b x) = none from own] at agrees
      exact agrees.2.1 _ _ there type
    refine ⟨value, fun history => ?_⟩
    refine LeftStates.left_met h.laws h.sound (fun c u k hk => (h.reads.constants c u k hk).1) (StateProof.Extend.wellFormed_iff.2 wf) covers folds
      constants (fun c u k hk => (folds c u k hk).1)
      (h.constantsSeen (SPt.of f.point) st0 _ (RootTypes.leaving pre) _ transfer rfl) own at_ place there type (fun carries => ?_) judged history
      (.state o)
    obtain ⟨none_, parts⟩ := h.reads.carriers ty carries
    refine ⟨none_, fun bits signed n eq => ?_⟩
    obtain ⟨_, _, _, shape⟩ := parts z (Bool.and_eq_true_iff.1 value).2
    rw [eq] at shape
    cases shape
  refine ⟨fun ob found shared alive => ?_, fun z there => ?_⟩
  · -- An object that lives keeps its state while no strand holds it.
    have unended : m'.ended = none := Classical.byContradiction fun ended =>
      unheld st (by
        rw [ending_strands step live ended]
        exact List.mem_of_find?_eq_some look) holds
    have count := counted h unended
    have life : HandleCount.life m' o = some true := by
      unfold HandleCount.life
      rw [found, Option.map_some, alive]
    obtain ⟨k, some_⟩ := count.live o life unheld
    obtain ⟨v, root⟩ := Option.isSome_iff_exists.1 some_
    obtain rfl := count.registry.shared (o := o) (k := k) ⟨ob, found, shared⟩ root
    have get : m'.store.get? ⟨.state o, []⟩ = some v := root
    have bare := StackOrder.object_owned (R := (w.realized src env start received).run)
      h.landed.arrived (k := .shared) (o := o) get
    cases v with
    | owned z => exact ⟨z, get⟩
    | ref _ _ => exact absurd bare (by simp [Held.targets])
    | range _ _ _ => exact absurd bare (by simp [Held.targets])
  · rw [same] at there ⊢
    obtain ⟨value, invariants⟩ := meets z there
    exact ⟨value, invariants _⟩

/-- The last beginning before completion actually stepped into a wait. If a
different strand had stepped, the same beginning would still be ready. -/
theorem Ended.waited {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env start received m)
    (covered : StepStaysCovered) {m' : Machine SourcePt} {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) {o : ObjId} {fn : SourceFn} {b : SPos} {t target : Tree}
    {x : String} {ty : (R.setting src).Ty} (E : Ended R src prior m' o f fn b t x target ty) :
    ∃ n rest g st0 acts ver site, (n :: rest) <:+ (m :: prior) ∧ Reader.WaitsOn n s g o ∧
      Reader.BoundObject n.store g.act o (rootOf b x) ∧
      (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
      Act.atomic (rootOf b x) ver ty site ∈ acts := by
  obtain ⟨os, store, lastBegin, held, bound⟩ := E.began
  obtain ⟨a, earlier, sub, ⟨g, strand, evs, primary, hd, next, first, act, pos, zero, found, row, rfl⟩, last⟩ := lastBegin
  have sid := ready_id h.toLandsAt ready
  rw [sid] at first found
  have within := sub.trans (List.suffix_cons m prior)
  obtain ⟨n, sub', from_, step⟩ := next_machine _ a earlier so.execution within (by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega)
  have live : n.ended = none := by
    rcases List.suffix_cons_iff.1 sub' with eq | shorter
    · exact (List.cons.inj eq).1.symm ▸ ready.1
    · obtain ⟨_, _, _, step'⟩ := next_machine _ n _ so.execution sub' (by
        have := shorter.length_le
        simp only [List.length_cons] at this ⊢
        omega)
      exact running_of_stepAt step'
  have so0 := soFar_before so sub
  have mine : from_ = .strand s := by
    apply Classical.byContradiction
    intro other
    have away := not_supplied (R := (w.realized src env start received).run) found (ready_away first found) step
    have same := record_kept (R := (w.realized src env start received).run)
      (h.earlier so.execution sub).source found other away step live
    have again := ready_of_same live first same.symm
    rcases List.suffix_cons_iff.1 sub' with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      obtain ⟨_, _, look, _, _, _, _, frames⟩ := ready
      obtain ⟨_, _, look', _, _, _, _, frames'⟩ := again
      obtain rfl := Option.some.inj (look.symm.trans look')
      obtain rfl := (List.cons.inj (frames.symm.trans frames')).1
      exact E.later zero
    · exact last n _ shorter (Nat.lt_succ_self _) ⟨g, by rw [sid]; exact again, act, pos, zero⟩
  subst from_
  obtain ⟨stored, st, callers, look, _, pending, mode, frames⟩ :=
    begins_after (c := R.started src start received) first found row step
  have named := (one_function covered prior.length prior m (Nat.le_refl _) h so s f ready a earlier g
    within first act).trans E.named
  subst b
  obtain ⟨st0, acts, ver, u, site, transfer, atomic, type⟩ := began_type (h.earlier so.execution sub) covered (so.before _ sub)
    first E.mem named E.stands E.kind E.targets zero
  obtain rfl := StateTy.one h.reads E.mem E.type type
  refine ⟨n, _, g, st0, acts, ver, site, sub', ⟨st, callers, primary, hd, [], next, look, pending, mode, frames, held⟩,
    ?_, transfer, atomic⟩
  unfold Reader.BoundObject
  rw [show referentBinding (rootOf g.point.pos x) = some (binderName x (g.point.pos ++ [0])) from
    referentBinding_referentName _, stored, act]
  exact bound

end EndedStates
end DescribeProof
end Kernel
