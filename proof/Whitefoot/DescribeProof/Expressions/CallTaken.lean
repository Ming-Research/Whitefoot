import Whitefoot.DescribeProof.Expressions.CallPoints
import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.DescribeProof.Expressions.CallRows
import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.CallSteps
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.OwnProofs.SharesKept

/-!
# What the row of a call takes (part L8, #2154)

The row at a point that makes or starts a call of a function of the source
evaluates the arguments, and what it passes the function is what the call's
names stand for after the acts of its edge (`entered_given`, `started_given`).
A row that stops on the way, for a reason of an operation's, reached an
undefined site of the edge: `arguments_row` says both.
-/

namespace Kernel.DescribeProof.CallTaken

open StateProof CallEdges EntryCalls Arguments CallPoints
open RootTypes (among letParts param_char)

/-! ## Names and trees -/

section Trees

variable {prm : RowParams} {src : Source} {e : Tree} {g : SourceFn} {as : List (String × Tree)}

/-- The arguments passed are among those written, and the callee is a function of
the source. -/
theorem callOf_args (h : callOf prm src e = some (g, as)) :
    g ∈ src.fns ∧ ∃ ck, e.kids = [.node "call" ck] ∧ ∀ n ∈ as.map (·.2), n ∈ (callArgs ck).map (·.2) := by
  unfold callOf at h
  split at h
  · next ck kids =>
    split at h
    · cases h
    · split at h
      · obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        refine ⟨List.mem_of_find?_eq_some found, ck, kids, fun n mem => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        obtain ⟨⟨⟨y, a⟩, p⟩, hy, rfl⟩ := List.mem_map.1 hx
        exact List.mem_map.2 ⟨(y, a), (List.of_mem_zip hy).1, rfl⟩
      · cases h
  · cases h

theorem spawnOf_args (h : spawnOf prm src e = some (g, as)) :
    g ∈ src.fns ∧ ∃ ck, e.kids = [.node "call" ck] ∧ ∀ n ∈ as.map (·.2), n ∈ (callArgs ck).map (·.2) := by
  unfold spawnOf at h
  split at h
  · next ck spawn =>
    split at h
    · obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      refine ⟨List.mem_of_find?_eq_some found, ck, (SourceStarts.spawnCall_shape spawn).1, fun n mem => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      obtain ⟨⟨⟨y, a⟩, p⟩, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨(y, a), (List.of_mem_zip hy).1, rfl⟩
    · cases h
  · cases h

/-- What a start is given is what the call of its function is, and it passes no
reference. -/
theorem start_read {σ : StateSetting} {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src rd fuel e launch result site = some (acts, info)) :
    ∃ g as decl, spawnOf prm src e = some (g, as) ∧ sp.declared g.name = some decl ∧ info.refs = [] ∧
      callInfoOf rd fuel { callee := g.name, decl, args := as } launch result site = some (acts, info) := by
  unfold startCall at h
  obtain ⟨⟨g, as⟩, spawn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨decl, declared, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, read, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, none_, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨g, as, decl, spawn, declared, ?_, read⟩
  cases refs : info.refs with
  | nil => rfl
  | cons _ _ =>
    rw [refs] at none_
    cases none_

/-- A parameter's name is none the machine gives. -/
theorem param_plain {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)} {f : SourceFn}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {x : String} (hx : x ∈ f.params) :
    machineName x = false := by
  have start : ∀ (c : Char), isLowerCont c.toNat = false → ∀ w : String, w.toList = [c] → x.startsWith w = false := by
    intro c no w is
    cases h : x.startsWith w with
    | false => rfl
    | true =>
      obtain ⟨rest, eq⟩ := String.startsWith_string_iff.1 h
      refine absurd ?_ (param_char reads hf hx no)
      rw [← eq, is]
      exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  unfold machineName
  rw [start '$' (by decide) "$" rfl, start '%' (by decide) "%" rfl]
  rfl

theorem ownedAll_plain : ∀ {hs : List Held}, (ownedAll hs).isSome = true → ∀ h ∈ hs, h.targets.isSome = false
  | [], _, _, mem => by cases mem
  | .owned v :: hs, some_, h, mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · rfl
    · refine ownedAll_plain (hs := hs) ?_ h mem
      simpa [ownedAll] using some_
  | .ref _ _ :: _, some_, _, _ => by cases some_
  | .range _ _ _ :: _, some_, _, _ => by cases some_

end Trees

/-! ## Rows that evaluate no arguments -/

section Quiet

variable {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId} {f : SourceFn} {pi : PosInfo}

/-- A row that evaluates no arguments, however it ends. -/
def Unevaluated (row : Row SourcePt) : Prop :=
  RowFinishes (fun c : Control SourcePt => c.evaluatesArguments = false) row

set_option maxHeartbeats 1000000 in
theorem stmtRow_join (five : pt.phase = 5) :
    Unevaluated (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  have low : ¬ leavePhase 0 ≤ pt.phase := by
    rw [five]
    decide
  unfold Unevaluated stmtRow
  extract_lets
  rw [ite_eq_right low]
  clear_value *
  split
  all_goals first
    | (exfalso; omega)
    | (exfalso; contradiction)
    | exact .finish _ rfl
    | exact .outside _
    | (split <;> first
       | exact .finish _ rfl
       | exact .outside _)

theorem listStage_join {who : String} {s : Tree} : listStage? prm src who s 5 = none := by
  unfold listStage?
  split
  · dsimp only
    split
    · rfl
    · rfl
  · rfl

/-- At a point that joins a started call the row evaluates no argument: the start
did. -/
theorem sourceRow_join (five : pt.phase = 5) : Unevaluated (sourceRowOf prm src posInfo pt act) := by
  unfold Unevaluated sourceRowOf sourceRowWith
  split
  · exact .outside _
  · exact .outside _
  · split
    · exact .outside _
    · rw [five, listStage_join]
      dsimp only
      split
      · exact stmtRow_join five
      · split
        · next no => exact absurd no (by decide)
        · refine stmtRow_join ?_
          show (if 5 = afterPartMove then 0 else 5) = 5
          decide

/-- Neither reading the outer references nor launching the members
evaluates the arguments of a member call. -/
theorem siteRow_quiet {code : SiteCode} {z : SourceSite} (site : code.siteAt pt = some z) (act : ActId) :
    Unevaluated (siteRow code.base.params code.base.source z pt act) := by
  refine (RowReasons.siteRow_controls site act).mono ?_
  rintro _ (⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩) <;> rfl

end Quiet

/-! ## What the proofs of a machine's rows take -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- What is known of a machine whose rows take their acts, and of the machines
before it. -/
structure Known (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  base : DescribePremises w permits src env start received
  free : RaceFreeRuns (R.started src start received) env
  so : DescribedSoFar (R := R) src env start received m prior
  covered : StepStaysCovered
  formed : AcceptedCodeFormed
  typed : SourceRootsTyped
  others : OthersAndAtomic
  ways : KeepsWays R src env start m prior
  selects : SelectsReferences R src env start m prior
  referents : TypesReferents R src env start m prior
  led : LeadsAlike R src env start m prior
  keys : KeepsRootKeys R src env start m prior
  writes : WritesTake R src env start m prior
  places : PlacesStep
  forms : ReferencesForm

variable {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}

namespace Known

/-- The premises common to completed calls and argument stops in each row
group. Neither the expression theorem nor a successor machine is needed. -/
theorem of_walks (places : PlacesStep) (forms : ReferencesForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) (referents : ReferentsTyped)
    (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) :
    Known w permits src env start received m prior :=
    ⟨h, free, so, covered, formed, typed, others,
      ways R w permits src env start received h free m prior so,
      references covered formed ways R w permits src env start received h free m prior so,
      referents covered formed typed ways references R w permits src env start received h free m prior so,
      led covered formed typed ways references R w permits src env start received h free m prior so,
      keys R w permits src env start received h free m prior so,
      writes R w permits src env start received h free m prior so, places, forms⟩

/-- Coverage at the calling point supplies a valuation before any argument act. -/
theorem begin_walk (H : Known w permits src env start received m prior)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs) :
    FormsProof.Along R src m prior s f st inputs [] (R.reading src m prior s f) inputs := by
  obtain ⟨st', v, at_, holds, covers, _⟩ := H.covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs H.base.laws H.base.sound H.base.accepts.headers (H.formed R src H.base.accepts H.base.reads)
    (FormsProof.standing_run stands)
  have same : st' = st := Option.some.inj (at_.symm.trans state)
  subst st'
  exact FormsProof.Along.start state stands ⟨v, holds, covers⟩

theorem reach (H : Known w permits src env start received m prior) :
    Reaches (R.started src start received) env (Machine.start (R.started src start received)) m :=
  newest_reached H.so.execution

/-- A strand reaches each place its code names. -/
theorem straight (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) : strand.reach.redirect = [] :=
  Hold.reach_redirect_nil _ (exitStackOrigins _ _ _ (w.realized src env start received) m s strand
    (Others.owned_reached H.base H.free H.reach).1 ready.1 found).1

theorem own (H : Known w permits src env start received m prior) (ready : Ready m s f) (found : m.strand? s = some strand) :
    f.readAct = f.act := by
  obtain ⟨_, st, found', _, _, _, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  exact Others.read_own H.base H.free H.reach found (by rw [frames]; exact List.mem_cons_self)

/-- The first read of an update and the walk after a take use the same
premises as the ordinary arguments. -/
theorem for_walk (H : Known w permits src env start received m prior)
    (at_ : At R src f.point fn tree rd fuel written) {E : Prop}
    (K : Walking (R.setting src) SourcePt f.readAct E)
    (ready : Ready m s f)
    (edge : ∀ {acts st a held}, K.Edge acts st a held → EdgeOf R src m prior s f acts st a held)
    (valid : ∀ {row acc st a}, K.Stands row acc st a → ValidWith m s f.readAct acc st a) :
    OperandPremises env start received m prior s f K fn rd f.point.pos written where
  premises := ⟨w, permits, H.base⟩
  free := H.free
  so := H.so
  covered := H.covered
  formed := H.formed
  typed := H.typed
  others := H.others
  ways := H.ways
  selects := H.selects
  referents := H.referents
  led := H.led
  keys := H.keys
  fn_ := at_.found
  reads := ⟨tree, fuel, at_.listed⟩
  active := .inl ready
  inRow := fun e stands => ⟨_, (edge e).on, valid stands, (edge e).placed⟩
  edge := fun e => (edge e).on

/-- The premises of the operands' walk along the strand's own row. -/
theorem operands (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written) :
    OperandPremises env start received m prior s f
      (rowWalking H.base H.free H.reach ready found (H.straight ready found) H.writes True) fn rd f.point.pos written :=
  H.for_walk at_ _ ready (fun e => e) (fun stands => RowAt.valid stands)

end Known

/-! ## The row evaluates the arguments first -/

theorem stores_same (t : Store) (events : List RowEvent) (c : Control SourcePt) :
    ArgumentStoresAgree t t events c := by
  cases c <;> first
    | rfl
    | exact fun _ _ => rfl
    | exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- Reading an update's old value leaves it in the symbolic store, while
a move empties the row's destination. -/
theorem agrees_of_take {q : Place} {t store : Store} (same : SameOff q t store) {events : List RowEvent}
    {entry resume : SourcePt} {args : List (String × Held)} :
    ArgumentStoresAgree t store events (.call entry args [q] resume) :=
  ⟨fun z off => same.holds z (off q List.mem_cons_self same.empty), same.acts,
    fun z off => same.shape z (off q List.mem_cons_self same.empty)⟩

/-- How a row that evaluates the arguments `as` first ends: each had a value, the
acts before the call are taken to an arrival with a store agreeing where required, and
what it ended with and the values are `Q`'s. -/
def Ends (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (st : State (R.setting src)) (inputs : SValuation → Prop)
    (rd : ActReads (R.setting src)) (before : List (Act (R.setting src))) (info : CallInfo (R.setting src))
    (as : List (String × Tree)) (Q : List (String × Held) → Control SourcePt → Prop) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ (value : String → Tree → Option (List (Act (R.setting src)) × String)) (nm : String → String)
    (ps : List (Part (R.setting src))) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (args : List (String × Held)),
    Made value nm info.ctx.params as ps ∧ before = ps.flatMap (·.2.1) ∧
      info.values = (ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1)) ∧
      info.refs = (ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none) ∧
      Captured R src m prior s f st inputs rd as ps b out args ∧ ArgumentStoresAgree b.store store events c ∧ Q args c

/-- The row evaluates the arguments `as`, then ends as `Q` says or stops for a
reason of the source's. -/
def Evaluates (R : Reader) (src : SourceProgram) (r : StrandReach) (rd : ActReads (R.setting src)) (act : ActId)
    (as : List (String × Tree)) (Q : List (String × Held) → Control SourcePt → Prop) (row : Row SourcePt) : Prop :=
  ∃ (fuel : Nat) (fin : List (String × Held) → Row SourcePt),
    row = withArgs (R.params src) (R.source src) act rd.names fuel as fin ∧
      ∀ args t acc, FormsProof.Does r (fun t' events c => t' = t ∧ events = acc ∧ Q args c) (R.SiteReached src) (fin args)
        t acc

/-- Only a borrow of a single place requires evidence of the target's existence.
A range has its own forming act. -/
def Present (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (rd : ActReads (R.setting src))
    (as : List (String × Tree)) (Q : List (String × Held) → Control SourcePt → Prop) : Prop :=
  ∀ fuel fin, Code.rowAt (R.code src) f.point f.act =
      withArgs (R.params src) (R.source src) f.readAct rd.names fuel as fin →
    (∀ args t acc, FormsProof.Does strand.reach (fun t' events c => t' = t ∧ events = acc ∧ Q args c)
      (R.SiteReached src) (fin args) t acc) →
    OperandsPresent (rowWalking H.base H.free H.reach ready found (H.straight ready found) H.writes True)
      (R.params src) (R.source src) rd.names fuel (as.map (·.2)) m.store

theorem present_of_end (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {as : List (String × Tree)}
    {Q : List (String × Held) → Control SourcePt → Prop}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (passed : ∀ args, Q args c → ∀ x p keys, (x, Held.ref p keys) ∈ args → store.placeExists p = true) :
    Present H ready found rd as Q := by
  intro fuel fin row rest
  rw [row] at ran
  refine arguments_present (fun walk => walk) as ran ?_
  intro args t acc run
  obtain ⟨rfl, _, q⟩ := (rest args t acc).ok run
  exact passed args q

/-- A row that evaluates a call's arguments first ends with their values, or
stops: for a reason of an operation's only where the edge has an undefined site
among the acts of an argument. -/
theorem arguments_row (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    {dc : DeclaredCall (R.setting src)} (sub : ∀ n ∈ dc.args.map (·.2), n ∈ (callArgs ck).map (·.2))
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {Q : List (String × Held) → Control SourcePt → Prop}
    (leads : CallShape.Leads (Evaluates R src strand.reach rd f.readAct dc.args Q)
      (Code.rowAt (R.code src) f.point f.act))
    (present : Present H ready found rd dc.args Q) :
    FormsProof.Does strand.reach (Ends R src m prior s f st inputs rd before info dc.args Q)
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  rcases leads with ⟨fuel', fin, row, rest⟩ | ⟨why, row, owner⟩
  · obtain ⟨ps, made, rfl, values, refs⟩ := info_made read
    have edge : FormsProof.OnEdge R src f st (ps.flatMap (·.2.1)) :=
      ⟨[], by simpa using EntryRows.listed_transfer H.base.reads listed state⟩
    have given := H.operands ready found at_
    have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside e ck call kids)
    refine arguments_done rfl given (fun n => (operands_taken H.places H.forms given n).2)
      (made.parts fun _ _ _ h => h) (fun n hn => typed n (sub n hn)) (H.begin_walk state stands) edge row
      (present fuel' fin row rest) fun b out own args done => ?_
    obtain ⟨ok, stops⟩ := rest args b.store own
    refine ⟨fun t' events c eq => ?_, stops⟩
    obtain ⟨rfl, rfl, q⟩ := ok t' events c eq
    refine ⟨_, _, ps, b, out, args, made, rfl, values, refs,
      ⟨done.along, done.entry, done.took, done.place, ?_⟩, stores_same _ _ _, q⟩
    intro v holds covers
    obtain ⟨hs, eq, says⟩ := done.stands v holds covers
    exact ⟨hs, eq, _, says⟩
  · rw [row]
    exact FormsProof.does_outside fun is => absurd is owner

/-! ## The values are what the call's names stand for -/

/-- The row of a call or a start whose arguments each had a value, of the kind
its parameter asks, gives the call these arguments. -/
theorem arguments_given (H : Known w permits src env start received m prior)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (given : CallEdges.Given (R.stateParams src) before info)
    (callee : info.callee = g.name) {as : List (String × Tree)} {store : Store} {events : List RowEvent}
    {c : Control SourcePt} {Q : List (String × Held) → Control SourcePt → Prop}
    (ends : Ends R src m prior s f st inputs rd before info as Q store events c)
    (enters : ∀ args, Q args c →
      ((∃ entry dests resume, c = .call entry (boundArgs g.refParams args) dests resume) ∨
        ∃ entry dest next walk, c = .start entry args dest next walk) ∧
      ((∀ b ∈ args, machineName b.1 = false) →
      (∀ b ∈ args, b.2.targets.isSome = true → g.refParams.contains b.1 = true) ∧
        ∀ b ∈ args, b.2.targets.isSome = false → (b.1 ∈ info.refs.map (·.1)) → g.refParams.contains b.1 = false)) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨value, nm, ps, b, out, args, made, rfl, values, refs, done, agrees, q⟩ := ends
  obtain ⟨sig, entry, _, params, flag⟩ := H.base.reads.entry g hg
  have entered := EntryRows.entered_signature H.base.accepts H.base.reads hg entry given callee
  have inParams : ∀ p ∈ ps, ∃ x ∈ sig.params, x.1 = p.1 ∧ p.2.2.2 = g.refParams.contains p.1 := by
    intro p hp
    obtain ⟨ty, mem, is⟩ := made.kind p hp
    rw [← entered.params] at mem
    obtain ⟨x, hx, eq⟩ := List.mem_map.1 mem
    have one : x.1 = p.1 := congrArg Prod.fst eq
    have two : x.2.1 = ty := congrArg Prod.snd eq
    refine ⟨x, hx, one, ?_⟩
    rw [is, ← two, ((params_apart entered.formed).2.2 x hx).2, flag x hx, one]
  have flags : ∀ p ∈ ps, p.2.2.2 = g.refParams.contains p.1 := fun p hp => (inParams p hp).choose_spec.2.2
  have plain : ∀ x ∈ as.map (·.1), machineName x = false := by
    intro x hx
    rw [← made.names] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, is, _⟩ := inParams p hp
    refine param_plain H.base.reads hg ?_
    rw [← params, ← is]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  refine ⟨b, out, done.along.taken, done.entry, done.place, done.took, agrees, ?_⟩
  obtain ⟨shape, kindsOf⟩ := enters args q
  have pass : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll (ps.flatMap (·.2.1))) b v →
      ∃ params, ReturnArgs (R.setting src) (st.applyAll (ps.flatMap (·.2.1))) info v params ∧
        ∀ e ∈ params, (e.name, e.held) ∈ args := by
    intro v holds covers
    obtain ⟨hs, eq, _⟩ := done.stands v holds covers
    have inside : ∀ x ∈ args, x.1 ∈ as.map (·.1) := by
      intro x hx
      rw [eq] at hx
      exact (List.of_mem_zip hx).1
    obtain ⟨some_, none_⟩ := kindsOf fun x hx => plain _ (inside x hx)
    have kinds : ∀ x ∈ args, x.2.targets.isSome = g.refParams.contains x.1 := by
      intro x hx
      cases ref : x.2.targets.isSome with
      | true => exact (some_ x hx ref).symm
      | false =>
        cases listed : g.refParams.contains x.1 with
        | false => rfl
        | true =>
          have name := inside x hx
          rw [← made.names] at name
          obtain ⟨p, hp, is⟩ := List.mem_map.1 name
          have yes := flags p hp
          rw [is, listed] at yes
          have mem : x.1 ∈ info.refs.map (·.1) := by
            rw [refs]
            exact List.mem_map.2 ⟨(p.1, p.2.2.1), List.mem_filterMap.2 ⟨p, hp, by rw [yes]; rfl⟩, is⟩
          rw [none_ x hx ref mem] at listed
          cases listed
    obtain ⟨params', ret, all⟩ := done.passes H.base.laws made values refs
      (EntryRows.listed_formed H.base.accepts listed state) flags kinds v holds covers
    exact ⟨params', ret, all⟩
  rcases shape with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · intro v holds covers
    obtain ⟨params', ret, all⟩ := pass v holds covers
    exact ⟨params', ret, fun e he => List.mem_append_left _ (all e he)⟩
  · exact pass

/-! ## Calls and starts of the source's functions -/

/-- How the row of a call of `g` ends once the arguments have values. -/
def Entered (g : SourceFn) (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  ∃ entry dests resume, c = .call entry (boundArgs g.refParams args) dests resume

/-- How the row of a start ends once the arguments have values. -/
def Started (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  (ownedAll (args.map (·.2))).isSome = true ∧ ∃ entry dest next walk, c = .start entry args dest next walk

theorem callRow_evaluates {r : StrandReach} {act : ActId} {fuel' : Nat} {g : SourceFn} {as : List (String × Tree)}
    {dests : List Place} {resume : Option SourcePt} :
    Evaluates R src r rd act as (Entered g)
      (callRow (fun q _ => q) (R.params src) (R.source src) act rd.names fuel' g as dests resume) := by
  refine ⟨fuel', _, rfl, fun args t acc => ?_⟩
  cases resume with
  | none => exact FormsProof.does_outside fun is => absurd is FormsProof.normalExit_apart
  | some q => exact FormsProof.does_finish ⟨rfl, rfl, _, _, _, rfl⟩

theorem startRow_evaluates {r : StrandReach} {act : ActId} {fuel' : Nat} {g : SourceFn} {as : List (String × Tree)}
    {pt : SourcePt} {dest : Option Place} {resume : Option SourcePt} :
    Evaluates R src r rd act as Started
      (CallShape.startRow (fun q _ => q) (R.params src) (R.source src) pt act rd.names fuel' g as dest resume) := by
  refine ⟨fuel', _, rfl, fun args t acc => ?_⟩
  dsimp only
  cases owned : ownedAll (args.map (·.2)) with
  | none => exact FormsProof.does_outside fun is => absurd is (by decide +kernel)
  | some vs =>
    cases resume with
    | none => exact FormsProof.does_outside fun is => absurd is FormsProof.normalExit_apart
    | some q => exact FormsProof.does_finish ⟨rfl, rfl, by rw [owned]; rfl, _, _, _, _, rfl⟩

/-- The row of a point with no overlap site is that of the statement there. -/
theorem row_stmt (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) :
    ∃ pi : PosInfo, pi.stmt = tree ∧ pi.scope = rd.names ∧
      statementRead fn f.point = some (tree, rd.names, pi.fuel) ∧ Code.rowAt (R.code src) f.point f.act =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi := by
  obtain ⟨pi, st, sc, read, row⟩ := at_.row
  refine ⟨pi, st, sc, read, ?_⟩
  rw [H.own ready found]
  refine Eq.trans ?_ (row f.act)
  show (R.code src).rowAt f.point f.act = sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
  simp only [SiteCode.rowAt, site, Others.ready_plain H.base H.free H.reach ready]
  unfold SiteCode.plainRow
  split
  · rfl
  · rcases at_.phase with phase | phase <;> simp [phase, afterPartMove, runLeavePhase]

/-- A row that evaluates a call's arguments is at a point with no overlap site. -/
theorem siteless {r : StrandReach}
    {t store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (Code.rowAt (R.code src) f.point f.act) t [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) : (R.code src).siteAt f.point = none := by
  cases site : (R.code src).siteAt f.point with
  | none => rfl
  | some z =>
    have row : Code.rowAt (R.code src) f.point f.act =
        siteRow (R.params src) (R.source src) z f.point f.act := by
      show (R.code src).rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
      rfl
    rw [row] at ran
    have quiet := own_execRow_finishes r (siteRow_quiet site f.act) ran
    exact absurd (evaluates.symm.trans quiet) (by decide)

/-- The row of a point that makes a call does what a call's row does, where it
evaluates the arguments of a function of the source and updates no place. -/
theorem call_leads (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) {e : Tree} (call : RowCall tree e) {g : SourceFn}
    {as : List (String × Tree)} (is : callOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "set_stmt" → updateOf (R.params src) (R.source src) tree = none) :
    CallShape.Leads (Evaluates R src strand.reach rd f.readAct as (Entered g))
      (Code.rowAt (R.code src) f.point f.act) := by
  obtain ⟨pi, st, sc, _, row⟩ := row_stmt H ready found at_ site
  subst st
  rw [row]
  rcases CallShape.stmtRow_calls (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call is plain with ⟨dests, resume, eq⟩ | stops
  · rw [eq, sc]
    exact .inl callRow_evaluates
  · exact .inr stops

theorem start_leads (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) {e : Tree} (call : RowStart tree e) {g : SourceFn}
    {as : List (String × Tree)} (is : spawnOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "let_stmt" → (formOf tree).any (·.2 == "tuple") = false) :
    CallShape.Leads (Evaluates R src strand.reach rd f.readAct as Started)
      (Code.rowAt (R.code src) f.point f.act) := by
  obtain ⟨pi, st, sc, _, row⟩ := row_stmt H ready found at_ site
  subst st
  rw [row]
  rcases CallShape.stmtRow_starts (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call is plain with ⟨dest, resume, eq⟩ | stops
  · rw [eq, sc]
    exact .inl startRow_evaluates
  · exact .inr stops

/-- The caller can evaluate a row even where exhaustion would prevent the
machine from pushing the new frame. Use the completed row itself. -/
theorem call_targets {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : Realized C P Ty}
    {m : Machine P} {s : StrandId} {strand : Strand P} {f : Frame P}
    (reach : A.Reached m) (history : A.AgreedRun m) (run : RunningFrame A.code A.env m s strand f)
    {store : Store} {events : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (res : A.result m strand f = .ok store events (.call entry args dests resume)) :
    ∀ x p keys, (x, Held.ref p keys) ∈ args → store.placeExists p = true := by
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
  obtain ⟨_, fa, e, ws, _, _, enter, last, calls, _⟩ :=
    callEdge (R := A) (m := m) (f := f) here.atNode here.control
  obtain ⟨_, stack⟩ := run.2.2.2.2.2
  let d := SharesKept.contextOf reach history run stack res here
  obtain ⟨callee, cb, body, at_, _⟩ := call_entries reach.1 run res
  have same : callee = fa := (Prod.mk.inj (Option.some.inj (at_.symm.trans enter))).1
  rw [same] at body
  exact d.callTargets rowEventsAgreeShared rowBoundarySelected (entry := entry) (resume := resume)
    (args := args) (dests := dests) rfl last calls body

/-- The row's actual parameters have the modes required by the function,
whether the first argument was an update target or an ordinary atom. -/
theorem entered_arguments (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) (given : CallEdges.Given (R.stateParams src) before info)
    (callee : info.callee = g.name) {as : List (String × Tree)} {store : Store} {events : List RowEvent}
    {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (ends : Ends R src m prior s f st inputs rd before info as (Entered g) store events c) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  refine arguments_given H state listed hg given callee ends fun args q => ?_
  obtain ⟨entry, dests, resume, rfl⟩ := q
  refine ⟨.inl ⟨_, _, _, rfl⟩, fun names => ?_⟩
  obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have kinds := call_kinds (R := w.realized src env start received) (Others.owned_reached H.base H.free H.reach).1
    ⟨H.reach, live, found, owes, mode, callers, frames⟩ ran names
  exact ⟨fun b hb ref => (kinds b hb).symm.trans ref,
    fun b hb none_ _ => (kinds b hb).symm.trans none_⟩

/-- What the row of a call into a function of the source takes of the arguments. -/
theorem entered_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc) {g : SourceFn}
    {as : List (String × Tree)} (is : callOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "set_stmt" → updateOf (R.params src) (R.source src) tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨hg, ck, kids, sub⟩ := callOf_args is
  have made := given_of (declared_of declared) read
  have same : dc.callee = g.name ∧ dc.args = as := by
    unfold declaredCall? at declared
    rw [is] at declared
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 declared
    exact ⟨rfl, rfl⟩
  have leads := call_leads H ready found at_ (siteless ran evaluates) call is plain
  rw [← same.2] at leads sub
  have present : Present H ready found rd dc.args (Entered g) := by
    refine present_of_end H ready found ran ?_
    rintro args ⟨entry, dests, resume, rfl⟩ x p keys mem
    obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
    obtain rfl := Option.some.inj (found'.symm.trans found)
    obtain ⟨reach, history⟩ := Others.owned_reached H.base H.free H.reach
    exact call_targets (A := w.realized src env start received) reach history
      ⟨H.reach, live, found, owes, mode, callers, frames⟩ ran x p keys (List.mem_append_left _ mem)
  have ends := (arguments_row H ready found at_ state stands listed call kids sub read leads present).ok ran
  exact entered_arguments H ready found state listed hg ⟨dc, made⟩ (made.callee.trans same.1) ran ends

/-- What the row of a start takes of the arguments. -/
theorem started_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).starts)
    {e : Tree} (call : RowStart tree e) (plain : tree.prod = "let_stmt" → (formOf tree).any (·.2 == "tuple") = false)
    {launch : String → String} {result site : String}
    (read : startCall (R.params src) (R.stateParams src) (R.source src) rd fuel e launch result site = some (before, info))
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨g, as, decl, is, declared, none_, read⟩ := start_read read
  obtain ⟨hg, ck, kids, sub⟩ := spawnOf_args is
  have made := given_of (sp := R.stateParams src) declared read
  have leads := start_leads H ready found at_ (siteless ran evaluates) call is plain
  have listed := List.mem_append_right (R.symbolic src).continuations listed
  have present : Present H ready found rd as Started := by
    refine present_of_end H ready found ran ?_
    intro args started x p keys mem
    have no := ownedAll_plain started.1 (.ref p keys) (List.mem_map.2 ⟨_, mem, rfl⟩)
    cases no
  have ends := (arguments_row H ready found at_ state stands listed call.call kids sub read leads present).ok ran
  refine arguments_given H state listed hg ⟨_, made⟩ made.callee ends fun args q => ?_
  obtain ⟨owned, entry, dest, next, walk, rfl⟩ := q
  have plain := ownedAll_plain owned
  refine ⟨.inr ⟨_, _, _, _, rfl⟩, fun _ => ⟨fun b hb ref => ?_, fun b _ _ mem => ?_⟩⟩
  · rw [plain b.2 (List.mem_map.2 ⟨b, hb, rfl⟩)] at ref
    cases ref
  · rw [none_] at mem
    cases mem

/-! ## The statements -/

theorem statement_plain (H : Known w permits src env start received m prior) (ready : Ready m s f) :
    PointReading.statement f.point = f.point :=
  (SourcePt.reading_plain (Others.ready_plain H.base H.free H.reach ready)).2.1

theorem call_opens (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (at_ : At R src f.point fn tree rd fuel written) {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc) :
    (R.symbolic src).opens (PointReading.statement f.point) = [] := by
  rw [statement_plain H ready]
  exact at_.opens fun _ _ _ zero => CallCloses.call_shut at_.one call (by rw [declared]; exact Option.some_ne_none _) zero

/-- A row that starts a call takes the acts of its arguments, and opens no atomic
state. -/
theorem starts_take (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).starts)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (traced : R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs)
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
      ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨fn, tree, rd, fuel, written, at_, plain, e, launch, result, site, call, read⟩ :=
    start_at H.base.reads (Others.ready_plain H.base H.free H.reach ready) listed
  refine ⟨?_, started_given H ready found at_ state ⟨_, traced, .inl rfl⟩ listed call plain read ran evaluates⟩
  rw [statement_plain H ready]
  exact at_.opens fun _ _ _ zero => CallCloses.start_shut at_.one call zero

end Kernel.DescribeProof.CallTaken
