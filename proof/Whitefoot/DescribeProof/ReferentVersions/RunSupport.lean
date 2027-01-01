module

public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.DescribeProof.ReferentVersions.Ended
public import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots

/-!
# The writes of an activation at every point of a run (#2199)

The row checked at a function's entry serves each list of acts an activation
takes: at a point its run passes, after a call that returned there, and at the
two origins of a row's acts. What is left beside the row is that a write
through a reference puts a value where one is (`ThroughWritesFilled`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} {g : SourceFn}

theorem traced_some {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs) :
    ∃ n later, ms = n :: later := by
  induction trace with
  | entry ms p sig a into arrival _ begins =>
    obtain ⟨m, prior, _, _, _, ⟨before, rfl⟩, _⟩ := begins
    cases before with
    | nil => exact ⟨_, _, rfl⟩
    | cons n rest => exact ⟨n, rest ++ m :: prior, rfl⟩
  | along _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later m ms _ _ _ _ _ => exact ⟨m, ms, rfl⟩
  | settles m prior _ _ _ _ _ _ _ _ _ _ => exact ⟨m, prior, rfl⟩

theorem so_at (so : DescribedSoFar (R := R) src env start received m prior) {n : Machine SourcePt}
    {later : List (Machine SourcePt)} (sub : n :: later <:+ m :: prior) :
    DescribedSoFar (R := R) src env start received n later := by
  rcases List.suffix_cons_iff.1 sub with eq | sub
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact so
  · exact soFar_before so sub

/-- The acts after a call are a transfer of the point the call was made at. -/
theorem post_listed {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some st) :
    (p, some (callContinuation (R.setting src) (st.applyAll pre) info), post) ∈
      (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem into (by intro is; cases is)
  have one : (p, (stateAt (R.symbolic src) (R.derives src) p).map fun t =>
      callContinuation (R.setting src) (t.applyAll pre) info, post) ∈ (R.symbolic src).transfers (R.derives src) := by
    unfold SrcCode.transfers
    dsimp only
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, mem, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)⟩))
  rw [show stateAt (R.symbolic src) (R.derives src) p = some st from state] at one
  exact one

/-- Occupancy at each described machine of the same source execution. -/
abbrev FilledAtSource (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  ∀ n later, DescribedSoFar (R := R) src env start received n later → ThroughWritesFilled R src env start n later

section Supports

variable (h : DescribePremises w permits src env start received) (covered : RunsCovered)
  (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
  (filled : FilledAtSource R src env start received) {body : Body R.BodyTy} (row : FnRow R w src g body)

include h covered free so filled row

/-- The acts taken from a point the run passed. -/
theorem traced_support {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (state : R.stateAt src p = some st) {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ActsSupport body.row act st acts a inputs := by
  obtain ⟨other, row', begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique row'
  obtain ⟨n, later, rfl⟩ := traced_some trace
  have fills := filled n later (so_at so within)
  exact listed_support h row (begins st state) hg name listed
    (fills_at fills h.accepts h.reads h.laws hg name (.standing s act state ⟨a, trace, .inl rfl⟩) listed)

/-- The acts taken after a call the run made returned. -/
theorem returned_support {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (state : R.stateAt src p = some st) {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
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
      (FromCall (st.applyAll pre) info a1 a2 result.held args) after)
    (some_ : ∃ v, FromCall (st.applyAll pre) info a1 a2 result.held args v) :
    ActsSupport body.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args) := by
  obtain ⟨other, row', begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique row'
  obtain ⟨n, later, rfl⟩ := traced_some trace
  have fills := filled n later (so_at so within)
  have listed := post_listed into state
  obtain ⟨_, ⟨v, given, cover, _⟩, _⟩ := some_
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have known := (known_along (post := []) h hg (by rw [List.append_nil]; exact edge) name).2
  obtain ⟨kept, place, _⟩ : a1.sameBut a2 := (ret v given cover).1.1
  exact listed_support h row (((begins st state).acts h.laws formed known taken ⟨v, given⟩).called h.laws call kept place)
    hg name listed (fills_at fills h.accepts h.reads h.laws hg name
      (.returned s act state trace ended into taken ret entry posts invs ⟨b, after, rest⟩) listed)

/-- The acts of a transfer from either origin of a row's acts. -/
theorem origin_support (origin : Origin R src m prior s act p st a inputs) (some_ : ∃ v, inputs v)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ActsSupport body.row act st acts a inputs := by
  obtain ⟨other, row', begins⟩ := origin_start h covered free so origin some_ hg name
  obtain rfl := row.unique row'
  have from_ : TransferStart R src m prior p st a inputs := by
    rcases origin with ⟨state, stands⟩ | ⟨f, _, point, edge⟩
    · exact .standing s act state stands
    · subst point
      exact .inPlace s f edge
  exact listed_support h row begins hg name listed
    (fills_at (filled m prior so) h.accepts h.reads h.laws hg name from_ listed)

end Supports

/-! ## What was valid before -/

/-- Along the acts of a transfer no parameter the function uses becomes valid. -/
theorem listed_back (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {body : Body R.BodyTy}
    (S : RowStart (knownOf R src g) body act st a) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (fills : FillsAt st (pre ++ post) a inputs) {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st pre a b inputs out) (some_ : ∃ v, out v) :
    Back (knownOf R src g) (UsedIn R src g.name) a b := by
  intro r d uses found live
  have know := runsKnown covered acceptedCodeFormed h.static
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have formal : ∀ before after, pre = before ++ after → (st.applyAll before).formal? r = some d := by
    intro before after eq
    rw [eq, List.append_assoc] at listed
    obtain ⟨wf, known⟩ := known_along h hg listed name
    rw [KnownReferents.formal_known wf, known]
    exact found
  have use : FixedUse (R := R) (src := src) st pre r d :=
    SourceUse.fixed (p := p) (by unfold SourceUse; rw [name]; exact uses) know h.accepts listed
      (formal pre [] (List.append_nil _).symm)
  refine use.back h.laws formed.1 (fun before after eq => ?_) (fun before after eq => ?_) ?_ taken some_ live
  · have grown := formed.1
    rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at grown
    exact (S.entries.kept (RootTypes.keeps_acts h.laws S.wf grown.1).nodes) (r, d) (StateProof.mem_of_lookup _ found)
  · have at_ := formal before after eq
    rw [eq, List.append_assoc] at listed
    exact transfer_versions h.accepts h.reads h.laws listed at_
  · intro before action after eq writes
    exact fills before action (after ++ post) (by rw [eq, List.append_assoc]; rfl) writes

section Backs

variable (h : DescribePremises w permits src env start received) (covered : RunsCovered)
  (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
  (filled : FilledAtSource R src env start received)

include h covered free so

omit free in
/-- The binding of a parameter is the activation's own. -/
theorem unended_iff {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {b : ArrivalAt (R.setting src)}
    (place : b.place = a.place) {r : String} {d : FormalReads} (found : (knownOf R src g).lookup r = some d) :
    Unended b d ↔ (R.setting src).refValid b.history (.binding act d.parameter) = true := by
  have at_ := (traced_places (runsKnown covered acceptedCodeFormed h.static) h.accepts so.execution trace within).2 g hg name
    (r, d) (StateProof.mem_of_lookup _ found)
  unfold Unended
  rw [place, at_]
  exact Iff.rfl

omit free in
/-- Another reading of a point a run stands at shows no parameter valid that was
not. -/
theorem settled_back {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {b : ArrivalAt (R.setting src)}
    (place : b.place = a.place) (valid : R.ValidFrom src act p a b) :
    Back (knownOf R src g) (UsedIn R src g.name) a b := by
  intro r d _ found live
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨st, _, state, _⟩ := know.covered _ _ _ (traced_run trace)
  obtain ⟨wf, known⟩ := known_state h.accepts h.reads h.laws state hg name
  obtain ⟨⟨ver, root⟩, _⟩ := parameter_roots h.accepts h.reads h.laws state r d (by
    rw [KnownReferents.formal_known wf, known]
    exact found)
  rw [unended_iff h covered so trace within hg name place found] at live
  rw [unended_iff h covered so trace within hg name rfl found]
  exact valid st state _ root live

include filled

theorem traced_back {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) (state : R.stateAt src p = some st)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st pre a b inputs out) (some_ : ∃ v, out v) :
    Back (knownOf R src g) (UsedIn R src g.name) a b := by
  obtain ⟨_, _, begins⟩ := traced_start h covered free so trace within hg name
  obtain ⟨n, later, rfl⟩ := traced_some trace
  have fills := filled n later (so_at so within)
  exact listed_back h covered hg name (begins st state) listed
    (fills_at fills h.accepts h.reads h.laws hg name (.standing s act state ⟨a, trace, .inl rfl⟩) listed) taken some_

/-- The same after a call the run made returned. -/
theorem returned_back {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ m :: prior) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (state : R.stateAt src p = some st) {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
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
    Back (knownOf R src g) (UsedIn R src g.name) a2 b := by
  obtain ⟨_, _, begins⟩ := traced_start h covered free so trace within hg name
  obtain ⟨n, later, rfl⟩ := traced_some trace
  have fills := filled n later (so_at so within)
  have listed := post_listed into state
  obtain ⟨_, ⟨v, given, cover, _⟩, _⟩ := (unplaced_kept rest some_).1
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have known := (known_along (post := []) h hg (by rw [List.append_nil]; exact edge) name).2
  obtain ⟨kept, place, _⟩ : a1.sameBut a2 := (ret v given cover).1.1
  have S := ((begins st state).acts h.laws formed known taken ⟨v, given⟩).called h.laws call kept place
  exact listed_back (post := []) h covered hg name S (by rw [List.append_nil]; exact listed) (by
    rw [List.append_nil]
    exact fills_at fills h.accepts h.reads h.laws hg name
      (.returned s act state trace ended into taken ret entry posts invs ⟨b, after, rest⟩) listed) rest some_

theorem origin_back (origin : Origin R src m prior s act p st a inputs)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st pre a b inputs out) (some_ : ∃ v, out v) :
    Back (knownOf R src g) (UsedIn R src g.name) a b := by
  obtain ⟨_, _, begins⟩ := origin_start h covered free so origin (unplaced_kept taken some_).1 hg name
  have from_ : TransferStart R src m prior p st a inputs := by
    rcases origin with ⟨state, stands⟩ | ⟨f, _, point, edge⟩
    · exact .standing s act state stands
    · subst point
      exact .inPlace s f edge
  exact listed_back h covered hg name begins listed
    (fills_at (filled m prior so) h.accepts h.reads h.laws hg name from_ listed)
    taken some_

/-- A call a row evaluates in place ends no reference that a later part of the
row could count as valid again: the arrival after it reads the same records. -/
theorem called_back {f : Frame SourcePt} (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (edge : EdgeFrom R src m prior s f st a inputs) (some_ : ∃ v, inputs v) :
    Back (knownOf R src g) (UsedIn R src g.name) (R.reading src m prior s f) a := by
  cases edge with
  | point => exact fun _ _ _ _ live => live
  | called q before after info S held args a1 targs own result into state stands taken _ valid _ =>
    obtain ⟨_, ⟨v, given, _⟩, _⟩ := some_
    obtain ⟨edge, _, _⟩ := call_transfer h.accepts h.reads into state
    have listed : (SPt.of f.point, some S, before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
      rw [List.append_nil]
      exact edge
    refine (origin_back h covered free so filled (.inl ⟨state, stands⟩) hg name listed taken ⟨v, given⟩).trans ?_
    intro r d _ found live
    obtain ⟨a0, trace, moved⟩ := stands
    have place : (R.reading src m prior s f).place = a0.place := by
      rcases moved with same | ⟨_, _, _, _, _, settles, _⟩
      · rw [same]
      · exact settles.2.1
    have here := (traced_places (runsKnown covered acceptedCodeFormed h.static) h.accepts so.execution trace
      (List.suffix_refl _)).2 g hg name (r, d) (StateProof.mem_of_lookup _ found)
    obtain ⟨S0, _, begins⟩ := standing_start h covered free so ⟨a0, trace, moved⟩ hg name
    have RS := begins S state
    have formed := transfers_formed R src h.accepts h.reads _ _ _ edge
    have still : a1.place d.parameter = some (Place.binding f.readAct d.parameter) :=
      ((unplaced_kept taken ⟨v, given⟩).2.2 _ (unplaced_entries h.laws RS.wf formed RS.entries _
        (StateProof.mem_of_lookup _ found))).trans ((congrFun place _).trans here)
    obtain ⟨wf, known⟩ := known_along h hg listed name
    obtain ⟨⟨ver, root⟩, _⟩ := transfer_params h.accepts h.reads h.laws listed r d (by
      rw [KnownReferents.formal_known wf, known]
      exact found)
    unfold Unended at live ⊢
    dsimp only at live
    rw [still] at live ⊢
    replace live : (R.setting src).refValid (R.history src (m.afterRow s a1.store own).trace)
      (.binding f.readAct d.parameter) = true := live
    rw [FormsProof.afterRow_events, (h.validity _ _).1] at live
    exact (valid _ root).trans live

end Backs

/-- The version induction asks no more of the places parameters are kept at: the
binding of a parameter has a root at every cut. -/
theorem versions_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row known, OriginCases R src m prior s id p.fn row known (UsedIn R src p.fn))
    (env : Env) (start : EntryStart) : ReferentVersionsHeld R src env start m prior := by
  rintro p st a inputs from_ _ pre post listed rfl b out taken v given cover
  obtain ⟨s, id, origin⟩ := origin_of_start from_
  obtain ⟨row, _, cases_⟩ := localCases _ _ _ _ _ _ origin
  have values := cases_.values know accepts origin listed taken (cases_.lasts listed b) v given cover
  exact values_at_cut values know.laws cover post (fun _ use valid => ⟨use, valid⟩) fun _ _ r _ _ d formal =>
    transfer_params accepts know.reads know.laws listed r d formal

end Kernel.ReferentVersions
