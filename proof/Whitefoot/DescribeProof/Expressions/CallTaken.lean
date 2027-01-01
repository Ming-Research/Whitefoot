module

public import Whitefoot.DescribeProof.Expressions.CallWalk
public import Whitefoot.DescribeProof.Expressions.CallPoints
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.Expressions.CallRows
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.CallSteps
public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.RowAgrees
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.FormedRows.Plain

/-!
# What the row of a call takes (part L8, #2154)

The row at a point that makes or starts a call of a function of the source
evaluates the arguments, and what it passes the function is what the call's
names stand for after the acts of its edge (`entered_given`, `started_given`).
A row that stops on the way, for a reason of an operation's, reached an
undefined site of the edge: `arguments_row` says both.
-/

@[expose] public section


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
theorem start_read {caller : String} {σ : StateSetting} {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) :
    ∃ g as decl, startedCall? prm src caller e = some (g, as) ∧ sp.declared g = some decl ∧ info.refs = [] ∧
      callInfoOf rd fuel { callee := g, decl, args := as, way := .body } launch result site = some (acts, info) := by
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

/-! ## The walk at a statement point -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

variable {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}

namespace Known

/-- `for_reading` at the reading of a statement point (`At`). -/
theorem for_walk (H : Known w permits src env start received m prior)
    (at_ : At R src f.point fn tree rd fuel written) {E : Prop}
    (K : Walking (R.setting src) SourcePt f.readAct E)
    (ready : Ready m s f)
    (edge : ∀ {acts st a held}, K.Edge acts st a held → EdgeOf R src m prior s f acts st a held)
    (valid : ∀ {row acc st a}, K.Stands row acc st a → ValidWith m s f.readAct acc st a)
    (sets : ¬ E → ∀ {acc st a}, ¬ K.Stands (.outside "the selecting key set is malformed") acc st a) :
    OperandPremises env start received m prior s f K fn rd (evalPos f.point) written :=
  H.for_reading at_.found at_.listed K ready edge valid sets

/-- The premises of the operands' walk along the strand's own row. -/
theorem operands (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written) :
    OperandPremises env start received m prior s f
      (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True) fn rd (evalPos f.point) written :=
  H.for_walk at_ _ ready (fun e => e) (fun stands => RowAt.valid stands) (fun no => absurd trivial no)

end Known

/-! ## The row evaluates the arguments first -/

theorem stores_same (t : Store) (events : List RowEvent) (c : Control SourcePt) :
    ArgumentStoresAgree t t events c := by
  cases c <;> first
    | rfl
    | exact fun _ _ => rfl
    | exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem single_destination {q : Place} {t store : Store} (same : SameOff q t store) :
    BodyStoresAgree t store [q] :=
  ⟨fun z off => same.holds z (off q List.mem_cons_self same.empty), same.acts,
    fun z off => same.shape z (off q List.mem_cons_self same.empty)⟩

/-- Reading an update's old value leaves it in the symbolic store, while
a move empties the row's destination. -/
theorem agrees_of_take {q : Place} {t store : Store} (same : SameOff q t store) {events : List RowEvent}
    {entry resume : SourcePt} {args : List (String × Held)} :
    ArgumentStoresAgree t store events (.call entry args [q] resume) :=
  single_destination same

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
    OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
      (R.params src) (R.source src) rd.names fuel (as.map (·.2)) m.store

theorem present_of_end (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {as : List (String × Tree)}
    {Q : List (String × Held) → Control SourcePt → Prop}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (passed : ∀ args, Q args c → ∀ x p keys, (x, Held.ref p keys) ∈ args → store.borrowedThere p = true) :
    Present H ready found rd as Q := by
  intro fuel fin row rest
  rw [row] at ran
  refine arguments_present (fun walk => walk) as ran ?_
  intro args t acc run
  obtain ⟨rfl, _, q⟩ := (rest args t acc).ok run
  exact passed args q

/-- A row that starts with the argument walk ends with their values, or stops
at an undefined site of the edge. The reading may be the statement's own or
the one of a stage of a result list. -/
theorem arguments_read {q : SPos} (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (ordinary : (R.code src).preparationNames f.point = none)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {dc : DeclaredCall (R.setting src)}
    (typed : ∀ n ∈ dc.args.map (·.2), n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ dc.args.map (·.2), RowOrigin R src f fn rd q written n)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {Q : List (String × Held) → Control SourcePt → Prop} {fuel' : Nat} {fin : List (String × Held) → Row SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args fin)
    (rest : ∀ args t acc, FormsProof.Does strand.reach (fun t' events c => t' = t ∧ events = acc ∧ Q args c)
      (R.SiteReached src) (fin args) t acc)
    (present : OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
      (R.params src) (R.source src) rd.names fuel' (dc.args.map (·.2)) m.store) :
    FormsProof.Does strand.reach (Ends R src m prior s f st inputs rd before info dc.args Q)
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨ps, made, rfl, values, refs⟩ := info_made read
  have edge : FormsProof.OnEdge R src f st (ps.flatMap (·.2.1)) :=
    ⟨[], by simpa using EntryRows.listed_transfer H.base.reads listed state⟩
  have given := H.for_reading (s := s) fn_ reading
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
    ready (fun e => e) (fun stands => RowAt.valid stands) (fun no => absurd trivial no)
  refine arguments_done ordinary rfl given (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2)
    (made.parts fun _ _ _ h => h) typed origins (H.begin_walk state stands) edge row
    present fun b out own args done => ?_
  obtain ⟨ok, stops⟩ := rest args b.store own
  refine ⟨fun t' events c eq => ?_, stops⟩
  obtain ⟨rfl, rfl, q⟩ := ok t' events c eq
  refine ⟨_, _, ps, b, out, args, made, rfl, values, refs,
    ⟨done.along, done.entry, done.took, done.place, ?_⟩, stores_same _ _ _, q⟩
  intro v holds covers
  obtain ⟨hs, eq, says⟩ := done.stands v holds covers
  exact ⟨hs, eq, _, says⟩

/-- A row that evaluates a call's arguments first ends with their values, or
stops: for a reason of an operation's only where the edge has an undefined site
among the acts of an argument. -/
theorem arguments_row (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (ordinary : (R.code src).preparationNames f.point = none)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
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
  · have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside e ck call kids)
    exact arguments_read H ready ordinary found at_.found at_.listed state stands listed (fun n hn => typed n (sub n hn))
      (fun n hn => call_origins (at_.rowOrigin e ck call kids) kids n (sub n hn))
      read row rest (present fuel' fin row rest)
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
        (∃ entry dest next walk, c = .start entry args dest next walk) ∨
        ∃ entry rel extra, c = .tail entry (args ++ extra) rel) ∧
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
  rcases shape with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · intro v holds covers
    obtain ⟨params', ret, all⟩ := pass v holds covers
    exact ⟨params', ret, fun e he => List.mem_append_left _ (all e he)⟩
  · exact pass
  · intro v holds covers
    obtain ⟨params', ret, all⟩ := pass v holds covers
    exact ⟨params', ret, fun e he => List.mem_append_left _ (all e he)⟩

/-! ## Calls and starts of the source's functions -/

/-- How the row of a call of `g` ends once the arguments have values. -/
def Entered (g : SourceFn) (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  ∃ entry dests resume, c = .call entry (boundArgs g.refParams args) dests resume

/-- How the row of a start ends once the arguments have values. -/
def Started (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  (ownedAll (args.map (·.2))).isSome = true ∧ ∃ entry dest next walk extra, c = .start entry (args ++ extra) dest next walk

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
    | some q => exact FormsProof.does_finish ⟨rfl, rfl, by rw [owned]; rfl, _, _, _, _, [], by rw [List.append_nil]⟩

/-- The row of a point with no overlap site that makes a call is the source's. -/
theorem row_source (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.readAct := by
  rw [H.own ready found]
  show (R.code src).rowAt f.point f.act = sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
  simp only [SiteCode.rowAt, site, Others.ready_plain H.runs ready]
  have here : (R.code src).base.source.fn? f.point.fn = some fn := at_.found
  have loop : (f.point.phase == 2 && (R.code src).isLoop f.point.fn f.point.pos) = false := by
    refine Bool.eq_false_iff.2 fun header => ?_
    obtain ⟨two, loop⟩ := Bool.and_eq_true_iff.1 header
    obtain ⟨_, ⟨s0, stands, kind⟩, _⟩ := at_.guard (eq_of_beq two)
    rw [at_.name] at loop here
    have is := FormedRows.loop_kind (c := R.code src) H.base.static.contexts.sites here loop
    simp [_root_.Kernel.DescribeProof.Formed.prodAt, stands, kind] at is
  have launch : (f.point.phase == loopLaunchPhase) = false := by
    rcases at_.phase with phase | phase | phase <;> rw [phase] <;> decide
  have leave : (f.point.phase == runLeavePhase) = false := by
    rcases at_.phase with phase | phase | phase <;> rw [phase] <;> decide
  simp only [SiteCode.plainRow, here, loop, launch, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The row of a point with no overlap site is that of the statement there,
where the point makes no call of a guard. -/
theorem row_stmt (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) (other : f.point.phase ≠ guardCallPhase) :
    ∃ pi : PosInfo, pi.stmt = tree ∧ pi.scope = rd.names ∧
      statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, pi.fuel) ∧ Code.rowAt (R.code src) f.point f.act =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, f.point.pos, 0, none⟩ f.readAct fn pi := by
  obtain ⟨pi, st, sc, read, row⟩ := at_.row other
  exact ⟨pi, st, sc, read, (row_source H ready found at_ site).trans (row f.readAct)⟩

/-- The row of a point that calls the function `g` of the source is the row of
that call, or stops for no operation. -/
theorem row_calls (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) {e : Tree} (call : RowCall tree e) {g : SourceFn}
    {as : List (String × Tree)} (is : callOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "set_stmt" → updateOf (R.params src) (R.source src) tree = none) :
    ∃ n, statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, n) ∧
      ((∃ dests resume, Code.rowAt (R.code src) f.point f.act =
        callRow (fun q _ => q) (R.params src) (R.source src) f.readAct rd.names n g as dests resume) ∨
      ∃ why, Code.rowAt (R.code src) f.point f.act = .outside why ∧ stuckOwner why ≠ some .operations) := by
  by_cases phase : f.point.phase = guardCallPhase
  · obtain ⟨_, _, g', n, rfl, _, _, read, row⟩ := at_.guard phase
    obtain ⟨rfl, _⟩ := guardTest_only call
    refine ⟨n, read, .inl ⟨_, _, (row_source H ready found at_ site).trans ((row f.readAct).trans ?_)⟩⟩
    unfold CallPoints.guardRow
    rw [is]
  · obtain ⟨pi, st, sc, read, row⟩ := row_stmt H ready found at_ site phase
    subst st
    refine ⟨pi.fuel, read, ?_⟩
    rw [row]
    rcases CallShape.stmtRow_calls (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
      (caller := none) (act := f.readAct) (f := fn) at_.one call is plain with ⟨dests, resume, eq⟩ | stops
    · exact .inl ⟨dests, resume, eq.trans (by rw [sc])⟩
    · exact .inr stops

/-- The row of a point that calls the instance `t` is the row of that call, or
stops for no operation. -/
theorem row_instance (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) {e : Tree} (call : RowCall tree e) {t : CallTarget} {ts : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none e = some (t, ts))
    (plain : tree.prod = "set_stmt" → targetUpdateOf? (R.params src) (R.source src) fn.name tree = none) :
    ∃ n, statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, n) ∧
      ((∃ dest resume, Code.rowAt (R.code src) f.point f.act =
        targetRow (fun q _ => q) (R.params src) (R.source src) f.readAct rd.names n t ts dest resume) ∨
      ∃ why, Code.rowAt (R.code src) f.point f.act = .outside why ∧ stuckOwner why ≠ some .operations) := by
  by_cases phase : f.point.phase = guardCallPhase
  · obtain ⟨_, _, g', n, rfl, _, _, read, row⟩ := at_.guard phase
    obtain ⟨rfl, _⟩ := guardTest_only call
    have own := CallShape.instance_call inst
    refine ⟨n, read, .inl ⟨_, _, (row_source H ready found at_ site).trans ((row f.readAct).trans ?_)⟩⟩
    unfold CallPoints.guardRow
    rw [own, inst]
  · obtain ⟨pi, st, sc, read, row⟩ := row_stmt H ready found at_ site phase
    subst st
    refine ⟨pi.fuel, read, ?_⟩
    rw [row]
    rcases CallShape.stmtRow_calls_target (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
      (caller := none) (act := f.readAct) (f := fn) at_.one call inst plain with ⟨dest, resume, eq⟩ | stops
    · exact .inl ⟨dest, resume, eq.trans (by rw [sc])⟩
    · exact .inr stops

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
  obtain ⟨_, _, ⟨dests, resume, eq⟩ | stops⟩ := row_calls H ready found at_ site call is plain
  · rw [eq]
    exact .inl callRow_evaluates
  · exact .inr stops

theorem start_leads (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (site : (R.code src).siteAt f.point = none) {e : Tree} (call : RowStart tree e) {g : SourceFn}
    {as : List (String × Tree)} (is : spawnOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "let_stmt" → (formOf tree).any (·.2 == "tuple") = false) :
    CallShape.Leads (Evaluates R src strand.reach rd f.readAct as Started)
      (Code.rowAt (R.code src) f.point f.act) := by
  obtain ⟨pi, st, sc, _, row⟩ := row_stmt H ready found at_ site (at_.unguarded (by
    cases call with
    | bound kind | alone kind => rw [kind]; decide))
  subst st
  rw [row]
  rcases CallShape.stmtRow_starts (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call is plain with ⟨dest, resume, eq⟩ | stops
  · rw [eq, sc]
    exact .inl startRow_evaluates
  · exact .inr stops

private theorem fits_borrowed {Ty : Type} {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (there : s.placeExists q = true) (fit : holdsFitExcept tc s t q [] = true) : s.borrowedThere q = true := by
  obtain ⟨u, held, _⟩ := ClauseReads.fits_value fit
  exact (PlaceFrame.borrowed_iff s q).mpr ⟨there, fun _ => by simp [Store.ownsValue, held]⟩

/-- A direct borrow passed by a call or a transfer selects existing storage. -/
theorem bound_targets {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {store : Store} {rt : Root → Option Ty}
    {cb : Body Ty} {a : ActId} {args : List (String × Held)}
    (bind : EntryBindings cb store a args) (values : ArgumentValues tc store rt cb args) :
    ∀ x p keys, (x, Held.ref p keys) ∈ args → store.borrowedThere p = true := by
  intro x p keys mem
  have named : x ∈ cb.boundNames := by rw [← bind.names]; exact List.mem_map.2 ⟨_, mem, rfl⟩
  rcases bound_name_cases named with ⟨t, param⟩ | ⟨y, t, param, name⟩
  · obtain ⟨_, owned, _⟩ := values.owned x t param
    cases Option.some.inj ((bind.lookup mem).symm.trans (bind.lookup owned))
  · obtain ⟨v, one, two, _⟩ := entry_pair bind.names bind.copies param
    have same : (x, v) ∈ args := name.elim (fun eq => eq.symm ▸ one) (fun eq => eq.symm ▸ two)
    obtain rfl := Option.some.inj ((bind.lookup mem).symm.trans (bind.lookup same))
    rcases (values.reference y t param _ one).1 with part | word
    · exact fits_borrowed part.present part.fits
    · exact fits_borrowed word.present word.fits

/-- The caller can evaluate a row even where exhaustion would prevent the
machine from pushing the new frame. Use the completed row itself. -/
theorem call_targets {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {strand : Strand P} {f : Frame P}
    (reach : A.Reached m) (history : A.AgreedRun m) (run : A.Running m s strand f)
    {store : Store} {events : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (res : A.result m strand f = .ok store events (.call entry args dests resume)) :
    ∀ x p keys, (x, Held.ref p keys) ∈ args → store.borrowedThere p = true := by
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of_outside reach run res
  obtain ⟨_, fa, e, ws, _, _, enter, last, calls, _⟩ :=
    callEdge (R := A) (m := m) (f := f) here.atNode here.control
  obtain ⟨_, stack⟩ := run.2.2.2.2.2
  let d := SharesKept.contextOf reach history run stack res here
  obtain ⟨callee, cb, body, at_, _⟩ := call_entries reach.1 run res
  have same : callee = fa := (Prod.mk.inj (Option.some.inj (at_.symm.trans enter))).1
  rw [same] at body
  obtain ⟨⟨_, bind⟩, _⟩ := d.checkedCall (entry := entry) (resume := resume) (bindings := args)
    (dests := dests) rfl last calls body
  have values := d.callValues rowEventsAgreeShared rowBoundarySelected history.agree (entry := entry)
    (resume := resume) (args := args) (dests := dests) rfl enter body
  exact bound_targets bind values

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
  have kinds := call_kinds (R := (w.realized src env start received).run) H.runs.owned.1
    (Realized.run_running.mpr ⟨H.reach, live, found, owes, mode, callers, frames⟩) ran names
  exact ⟨fun b hb ref => (kinds b hb).symm.trans ref,
    fun b hb none_ _ => (kinds b hb).symm.trans none_⟩

/-- A call that entered its function found the target of each borrow. -/
theorem entered_present (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {as : List (String × Tree)} {g : SourceFn}
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c) :
    Present H ready found rd as (Entered g) := by
  refine present_of_end H ready found ran ?_
  rintro args ⟨entry, dests, resume, rfl⟩ x p keys mem
  obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  obtain ⟨reach, history⟩ := H.runs.owned
  exact call_targets (A := (w.realized src env start received).run) reach history
    (Realized.run_running.mpr ⟨H.reach, live, found, owes, mode, callers, frames⟩) ran x p keys (List.mem_append_left _ mem)

/-- What the row of a call into a function of the source takes of the arguments. -/
theorem entered_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc) {g : SourceFn}
    {as : List (String × Tree)} (is : callOf (R.params src) (R.source src) e = some (g, as))
    (plain : tree.prod = "set_stmt" → updateOf (R.params src) (R.source src) tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨hg, ck, kids, sub⟩ := callOf_args is
  have made := given_of (rowReads_measure at_.listed) (declared_of declared) read
  have same : dc.callee = g.name ∧ dc.args = as := by
    unfold declaredCall? at declared
    rw [is] at declared
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 declared
    exact ⟨rfl, rfl⟩
  have leads := call_leads H ready found at_ (siteless ran evaluates) call is plain
  rw [← same.2] at leads sub
  have present : Present H ready found rd dc.args (Entered g) := entered_present H ready found ran
  have ends := (arguments_row H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found at_ state stands listed call kids sub read leads present).ok ran
  exact entered_arguments H ready found state listed hg ⟨_, _, _, _, dc, made⟩ (made.callee.trans same.1) ran ends

/-! ## The statements -/

theorem statement_plain (H : Known w permits src env start received m prior) (ready : Ready m s f) :
    PointReading.statement f.point = f.point :=
  (SourcePt.reading_plain (Others.ready_plain H.runs ready)).2.1

theorem call_opens (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (at_ : At R src f.point fn tree rd fuel written) {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc) :
    (R.symbolic src).opens (PointReading.statement f.point) = [] := by
  rw [statement_plain H ready]
  exact at_.opens fun _ _ _ zero => CallCloses.call_shut at_.one call (by rw [declared]; exact Option.some_ne_none _) zero

end Kernel.DescribeProof.CallTaken
