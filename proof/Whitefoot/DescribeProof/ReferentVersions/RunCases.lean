module

public import Whitefoot.DescribeProof.EntryFrame
public import Whitefoot.DescribeProof.MeasureCallInputs
public import Whitefoot.DescribeProof.ReferentVersions.RunSupport

/-!
# The cases of the version induction in a run (#2199)

The row of an activation, checked at the function's entry, supplies the
separation of the parameters, the writes of every list of acts and what of the
parameters stays valid along them. What is left of a run are the two transfers
that change several places at once: which cuts take in the places a call wrote
(`ReturnWrites`), and the header of a loop (`HeaderCuts`). With them each
version of a parameter's referent has a content of its type while the parameter
lasts (`versions_from_cuts`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites DescribeProof DescribeProof.FormalsApart

/-- The places a call wrote under a parameter, beside the separation of the
other parameters, which the row gives. Where the content of the version of a
parameter followed is a new one, the store the call returned has what the reference
names. Each written place has a caller entry. Its old part agrees with the
returned capture or lies under a typed cut. A table operation's window is
under a cut whole. -/
structure ReturnWrites {σ : StateSetting} (row : List RowEntry) (alive : String → Prop) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) : Prop where
  changed : ∀ r d h old new ty, st.formal? r = some d → Tracked row alive r d → a.capture d = some h →
    st.rootVer r = some old → st.tyOf old = some ty → (callWritten σ st info).rootVer r = some new →
    contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old → ReferentThere σ b.store ty h ∧
    ∀ w, contentValue (evalAll σ v st) old = some w → ∀ p, PathAt st info v a.store r p →
      ReturnedPath row st info v a b r d ty h w p
  window : WindowCuts row st info v a

section Return

variable {σ : StateSetting} {α : Type} {known : List (String × FormalReads)} {body : Body α} {act : ActId}
  {st : State σ} {a b : ArrivalAt σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {alive : String → Prop}

/-- The row keeps what a call writes under one parameter off the cuts of the
others. -/
theorem RowStart.returned (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store)) (writes : ReturnWrites body.row alive st info v a b) :
    ReturnCuts body.row alive st info v a b where
  apart := by
    intro r d h formal cap e mem _ param cut z path p other
    exact other_at_apart laws S.wf.wellFormed formed cover returned before S.separate
      (fun r d formal => S.saved r d (S.formal formal)) (S.rows laws selected cover (call_rooted formed)).2 S.apart
      formal cap (fun _ _ _ _ => mem) param path other
  changed := writes.changed
  window := writes.window

end Return

/-- A run that takes a loop's back edge passed the arrival that entered the loop:
the values that arrival had are still its own, and no parameter the function
uses became valid since. -/
def LoopEntryPassed (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop :=
  ∀ L ms p a prior, ms <:+ history → TracedOver R src s id L ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
    (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → ∀ u, out u →
      CoversUnder (R.setting src) (st.applyAll acts) mid u → PassedEntry known used L e est eacts mid u

/-- At each edge into a loop header, the places the header lists of a parameter's
referent are under typed cuts of the row, for the parameters that last until
there. Nothing is asked of any other. A back edge has the arrival that entered
the loop, among those the run passed. -/
def HeadersUnderCuts (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop :=
  ∀ L ms p a prior, ms <:+ history → TracedOver R src s id L ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    R.stateAt src e = some est → ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
    ∀ alive, Lasting known used alive mid → ValuesUnder row alive (st.applyAll acts) mid out →
    ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
      ((p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → EnteredWith row alive known used L e est eacts mid u) →
      HeaderCuts row alive (est.applyAll eacts) (st.applyAll acts) h
        (nextStates (R.symbolic src) (R.derives src) q) mid u

/-- A call brings back no reference of a parameter the caller uses that had ended
before it. -/
def CallsBringNoneBack (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop :=
  ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    (∃ v, args v ∧ CoversUnder (R.setting src) (st.applyAll pre) a1 v) →
    a2.place = a1.place → Back known used a1 a2

/-- The places a call wrote under each parameter are under typed cuts of the row
(`ReturnWrites`), for the parameters that last until the call returns. -/
def CallsUnderCuts (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop :=
  ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    ∀ alive, Lasting known used alive a2 → ValuesUnder row alive (st.applyAll pre) a1 args →
    ∀ params result view, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (st.applyAll pre) info v params) →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ReturnWrites row alive (st.applyAll pre) info v a1 { a2 with history := view }

/-- What is left to show of a run of one activation: the entry a loop's back edge
goes back to, the headers the run passed, the parameters that end in a call, and
the places each call wrote. The values are those the induction has at the same
arrival. -/
structure RunCuts (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop where
  entered : LoopEntryPassed R src s id fn known used history
  header : HeadersUnderCuts R src s id fn row known used history
  kept : CallsBringNoneBack R src s id fn known used history
  returned : CallsUnderCuts R src s id fn row known used history

section Cases

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} {g : SourceFn}

/-- What a call of the run gives of the places it wrote, for the parameters that
last until it returns. -/
theorem call_cuts_on (know : RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    {body : Body R.BodyTy} (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (startRow : RowStart (knownOf R src g) body act st a) {history : List (Machine SourcePt)}
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) history)
    {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs) (within : ms <:+ history)
    (name : p.fn = g.name) {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (ret : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params) {alive : String → Prop}
    (lasts : Lasting (knownOf R src g) (UsedIn R src g.name) alive a2)
    (before : ValuesUnder body.row alive (st.applyAll pre) a1 args) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params ∧
      ReturnCuts body.row alive (st.applyAll pre) info v a1 { a2 with history := view } := by
  intro v given cover
  obtain ⟨edge, formed, call⟩ := call_transfer accepts know.reads into state
  have whole : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  have S := startRow.acts know.laws formed
    (known_along_source accepts know.reads know.laws hg whole name).2 taken ⟨v, given⟩
  obtain ⟨back, args_⟩ := ret v given cover
  exact ⟨back, args_, S.returned know.laws
    (row.selected_of_regions accepts know.reads know.laws ends entries hg whole name) call cover back
    (before v given cover)
    (cuts.returned _ _ _ _ within trace name q a1 args a2 ended pre post info st into state taken
      alive lasts before params result view ret v given cover)⟩

/-- Keep the three backward comparisons separate. A caller can then
follow the parameters live at the return, before the post-call acts. -/
theorem return_transfers (know : RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (fills : ThroughWritesFilled R src env start n later)
    {body : Body R.BodyTy} (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (startRow : RowStart (knownOf R src g) body act st a)
    (keeps : CallsBringNoneBack R src s act g.name (knownOf R src g) (UsedIn R src g.name) (m :: prior))
    (trace : R.Traced src s act (n :: later) p a inputs) (within : (n :: later) <:+ m :: prior)
    (name : p.fn = g.name) {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act (n :: later) p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (ret : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (entry : ResultEntry (R.setting src) info result)
    (posts : PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store view))
    (invs : InvariantsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store view))
    {b : ArrivalAt (R.setting src)} {after : SValuation → Prop}
    (rest : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
      (FromCall (st.applyAll pre) info a1 a2 result.held args) after) (some_ : ∃ v, after v) :
    ActsSupport body.row act st pre a inputs ∧
    ActsSupport body.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args) ∧
    Back (knownOf R src g) (UsedIn R src g.name) a a1 ∧
    Back (knownOf R src g) (UsedIn R src g.name) a1 a2 ∧
    Back (knownOf R src g) (UsedIn R src g.name) a2 b ∧
    RowStart (knownOf R src g) body act (st.applyAll pre) a1 ∧
    RowsSelected (R.setting src) (st.applyAll pre) body.row := by
  obtain ⟨edge, formed, call⟩ := call_transfer accepts know.reads into state
  obtain ⟨_, ⟨first, holds, cover, _⟩, _⟩ := (unplaced_kept rest some_).1
  obtain ⟨support, earlier⟩ := supported_transfer know accepts ends entries fills row hg name startRow
    (.standing s act state ⟨a, trace, .inl rfl⟩) edge taken ⟨first, holds⟩
  have whole : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by simpa using edge
  have known := (known_along_source accepts know.reads know.laws hg whole name).2
  have argsRow := startRow.acts know.laws formed known taken ⟨first, holds⟩
  obtain ⟨kept, place, _⟩ : a1.sameBut a2 := (ret first holds cover).1.1
  obtain ⟨postSupport, since⟩ := supported_transfer know accepts ends entries fills row hg name
    (argsRow.called know.laws call kept place)
    (.returned s act state trace ended into taken ret entry posts invs ⟨b, after, rest⟩)
    (post_listed into state) rest some_
  have across := keeps _ _ _ _ within trace name q a1 args a2 ended pre post info st into state taken
    ⟨first, holds, cover⟩ place
  exact ⟨support, postSupport, earlier, across, since, argsRow,
    row.selected_of_regions accepts know.reads know.laws ends entries hg whole name⟩

/-- The cases for a single history. Every trace starts with the
chosen function row. Writes are required only at nonempty suffixes,
including the actual continuation of each compatible return. -/
theorem trace_cases_on (know : RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (filled : ∀ n later, n :: later <:+ m :: prior → ThroughWritesFilled R src env start n later)
    {body : Body R.BodyTy} (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (begins : ∀ ms p a inputs, ms <:+ m :: prior → R.Traced src s act ms p a inputs → p.fn = g.name →
      ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    TraceCases R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) where
  params := fun _ _ _ _ _ _ _ _ state => parameter_roots accepts know.reads know.laws state
  acts := by
    intro ms p a inputs within trace name st state acts mid out taken some_ q b after goes
    obtain ⟨n, later, rfl⟩ := traced_some trace
    have listed := goes_listed know.reads state goes
    exact ⟨transfers_formed R src accepts know.reads _ _ _ listed,
      supported_transfer know accepts ends entries (filled n later within) row hg name
        (begins _ _ _ _ within trace name st state) (.standing s act state ⟨a, trace, .inl rfl⟩) listed taken some_⟩
  settled := fun _ _ _ _ _ within trace name place valid =>
    settled_back_on know accepts ex trace within hg name place valid
  header := by
    intro L ms p a inputs within over name st state acts mid out taken q e eacts hd est into enter edge
    exact ⟨cuts.entered L ms p a inputs within over name st state acts mid out taken q e eacts hd est into enter,
      cuts.header L ms p a inputs within over name st state acts mid out taken q e eacts hd est into enter edge⟩
  returned := by
    intro ms p a inputs within trace name q a1 args a2 ended pre post info st into state taken params result view ret
      entry posts invs b after rest some_
    obtain ⟨n, later, rfl⟩ := traced_some trace
    have startRow := begins _ _ _ _ within trace name st state
    obtain ⟨support, postSupport, earlier, across, since, argsRow, selected⟩ :=
      return_transfers know accepts ends entries (filled n later within) row hg startRow cuts.kept
        trace within name ended into state taken ret entry posts invs rest some_
    have call := (call_transfer accepts know.reads into state).2.2
    refine ⟨⟨support, postSupport⟩, (earlier.trans across).trans since, fun alive lasts before => ?_⟩
    intro u hu cu
    have valid := (Extend.callContinuation_wf know.laws argsRow.wf call).2
    refine call_from_inputs (b := { a2 with history := view }) (params := params) (result := result)
      know.laws argsRow.wf.wellFormed call before ?_ u hu (ExitProof.covers_history valid.wellFormed cu view)
    intro v given cov
    obtain ⟨back, actual⟩ := ret v given cov
    exact ⟨back, actual, argsRow.returned know.laws selected call cov back (before v given cov)
      (cuts.returned _ _ _ _ within trace name q a1 args a2 ended pre post info st into state taken
        alive (lasts.back since) before params result view ret v given cov)⟩

#print axioms trace_cases_on

theorem trace_cases (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) {body : Body R.BodyTy} (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    TraceCases R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
  refine trace_cases_on (runsKnown covered acceptedCodeFormed h.static) h.accepts so.execution h.ends h.entries
    (fun n later sub => filled n later (so_at so sub)) row hg ?_ cuts
  intro ms p a inputs within trace name
  obtain ⟨_, other, begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique other
  exact begins

/-- A transfer's origin is a point of an activation of one function, whose row
its entry's check gives. -/
theorem origin_row (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (origin : Origin R src m prior s act p st a inputs) :
    ∃ g ∈ (R.source src).fns, p.fn = g.name ∧ ∃ body, FnRow R w src g body := by
  have stands : ∃ st0 b held, R.stateAt src p = some st0 ∧ R.Standing src m prior s act p b held := by
    rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
    · exact ⟨_, _, _, state, stands⟩
    · cases edge with
      | point _ _ state stands => exact ⟨_, _, _, state, stands⟩
      | called _ _ _ _ _ _ _ _ _ _ _ _ state stands => exact ⟨_, _, _, state, stands⟩
  obtain ⟨st0, b, held, state, stands⟩ := stands
  obtain ⟨i, mem⟩ := Formed.stated_entry h.reads state
  rw [Formed.symbolic_table] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  have name : p.fn = g.name := Formed.part_named R src h.reads hg _ mem
  obtain ⟨body, row, _⟩ := standing_start h covered free so stands hg name
  exact ⟨g, hg, name, body, row⟩

/-- Keep the caller's choice of function row when obtaining version
evidence for a particular transfer prefix. -/
theorem cases_for_row (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (hg : g ∈ (R.source src).fns)
    {body : Body R.BodyTy} (row : FnRow R w src g body)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    OriginCases R src m prior s act g.name body.row (knownOf R src g) (UsedIn R src g.name) := by
  exact {
    trace := trace_cases h covered free so filled row hg cuts
    knows := fun p st pre post name listed r => by
      obtain ⟨wf, known⟩ := known_along h hg listed name
      rw [KnownReferents.formal_known wf, known]
    edits := fun p st a inputs origin name some_ acts listed =>
      origin_support h covered free so filled row origin some_ hg name listed
    backs := fun p st a inputs origin name pre post listed b out taken some_ =>
      origin_back h covered free so filled origin hg name listed taken some_
    called := fun f st a inputs own name edge some_ => by
      subst own
      exact called_back h covered free so filled hg name edge some_ }

/-- The cases of the induction at every origin, from what is left of the runs. -/
theorem origin_cases (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row known, OriginCases R src m prior s id p.fn row known (UsedIn R src p.fn) := by
  intro s id p st a inputs origin
  obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free so origin
  refine ⟨body.row, knownOf R src g, ?_⟩
  rw [name]
  exact cases_for_row h covered free so filled hg row (cuts s id g hg body row)

/-- The versions of the referents, at every cut of a transfer from either
origin, from what is left of the runs. -/
theorem versions_from_cuts (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior := by
  have each := origin_cases h covered free so filled cuts
  have know := runsKnown covered acceptedCodeFormed h.static
  exact ⟨versions_from_origins know h.accepts each env start, contents_from_origins know h.accepts each env start⟩

end Cases

end Kernel.ReferentVersions
