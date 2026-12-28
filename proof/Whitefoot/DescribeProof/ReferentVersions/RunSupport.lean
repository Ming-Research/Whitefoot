import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots

/-!
# The writes of an activation at every point of a run (#2199)

The row checked at a function's entry serves each list of acts an activation
takes: at a point its run passes, after a call that returned there, and at the
two origins of a row's acts. What is left beside the row is that a write
through a reference puts a value where one is (`ThroughWritesFilled`).
-/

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

section Supports

variable (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
  (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
  (filled : EveryDescribed ThroughWritesFilled) {body : Body R.BodyTy} (row : FnRow R w src g body)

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
  have fills := filled R w permits src env start received h free n later (so_at so within)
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
    (ret : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (entry : ResultEntry (R.setting src) info result)
    (posts : PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (some_ : ∃ v, FromCall (st.applyAll pre) info a1 a2 result.held args v) :
    ActsSupport body.row act (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args) := by
  obtain ⟨other, row', begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique row'
  obtain ⟨n, later, rfl⟩ := traced_some trace
  have fills := filled R w permits src env start received h free n later (so_at so within)
  have listed := post_listed into state
  obtain ⟨_, ⟨v, given, cover, _⟩, _⟩ := some_
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have known := (known_along (post := []) h hg (by rw [List.append_nil]; exact edge) name).2
  obtain ⟨kept, place, _⟩ := (ret v given cover).1.1
  exact listed_support h row (((begins st state).acts h.laws formed known taken ⟨v, given⟩).called h.laws call kept place)
    hg name listed (fills_at fills h.accepts h.reads h.laws hg name
      (.returned s act state trace ended into taken ret entry posts invs) listed)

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
    (fills_at (filled R w permits src env start received h free m prior so) h.accepts h.reads h.laws hg name from_ listed)

end Supports

/-- The version induction asks no more of the places parameters are kept at: the
binding of a parameter has a root at every cut. -/
theorem versions_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row, OriginCases R src m prior s id p.fn row)
    (env : Env) (start : EntryStart) : ReferentVersionsHeld R src env start m prior := by
  rintro p st a inputs from_ _ pre post listed rfl b out taken v given cover
  obtain ⟨s, id, origin⟩ := origin_of_start from_
  obtain ⟨row, cases_⟩ := localCases _ _ _ _ _ _ origin
  have values := cases_.values know accepts origin listed taken v given cover
  exact values_at_cut values know.laws cover post fun _ _ r _ _ d formal =>
    transfer_params accepts know.reads know.laws listed r d formal

end Kernel.ReferentVersions
