import Whitefoot.DescribeProof.MeasureCallInputs
import Whitefoot.DescribeProof.ReferentVersions.RunSupport

/-!
# The cases of the version induction in a run (#2199)

The row of an activation, checked at the function's entry, supplies the
separation of the parameters and the writes of every list of acts. What is
left of a run are the two transfers that change several places at once: which
cuts take in the places a call wrote (`ReturnWrites`), and the header of a loop
(`HeaderSupport`). With them each version of a parameter's referent keeps its
content and its type (`versions_from_cuts`).
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites DescribeProof DescribeProof.FormalsApart

/-- The places a call wrote under a parameter, beside the separation of the
other parameters, which the row gives. Where the version of the parameter is a
new one, the store the call returned has what the reference names, and each
written place is under a typed cut. A window an operation of the table updates
is under a cut whole. -/
structure ReturnWrites {σ : StateSetting} (row : List RowEntry) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a b : ArrivalAt σ) : Prop where
  changed : ∀ r d h old ty, st.formal? r = some d → a.capture d = some h →
    st.rootVer r = some old → st.tyOf old = some ty →
    (callWritten σ st info).rootVer r ≠ some old → ReferentThere σ b.store ty h ∧
    ∀ w, contentValue (evalAll σ v st) old = some w → ∀ p, PathAt st info v a.store r p →
      ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p
  window : ∀ op, σ.rowOp info.callee = some op → ∀ t ∈ (tableCall st info op).targets,
    ∀ d h, st.formal? t.src.root = some d → a.capture d = some h →
      ∀ p q, t.place v (evalAll σ v st) = some (p, q) → BelowCut row d h p q

section Return

variable {σ : StateSetting} {α : Type} {known : List (String × FormalReads)} {body : Body α} {act : ActId}
  {st : State σ} {a b : ArrivalAt σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- The row keeps what a call writes under one parameter off the cuts of the
others. -/
theorem RowStart.returned (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row a.store)) (writes : ReturnWrites body.row st info v a b) :
    ReturnCuts body.row st info v a b where
  apart := by
    intro r d h formal cap e mem _ param cut z path p other
    exact other_at_apart laws S.wf.wellFormed formed cover returned before S.separate
      (fun r d formal => S.saved r d (S.formal formal)) (S.rows laws selected cover (call_rooted formed)).2 S.apart
      formal cap mem param path other
  changed := writes.changed
  window := writes.window

end Return

/-- What is left to show of a run of one activation: the places each call wrote
and the headers it passed. -/
structure RunCuts (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (history : List (Machine SourcePt)) : Prop where
  header : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ValuesUnder row (st.applyAll acts) mid out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    R.stateAt src e = some est → ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
    HeaderSupport row (est.applyAll eacts) (st.applyAll acts) h
      (nextStates (R.symbolic src) (R.derives src) q) mid out
  returned : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    ValuesUnder row (st.applyAll pre) a1 args →
    ∀ params result v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
    ReturnArgs (R.setting src) (st.applyAll pre) info v params →
    ReturnWrites row (st.applyAll pre) info v a1 a2

section Cases

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} {g : SourceFn}

theorem trace_cases (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : EveryDescribed ThroughWritesFilled) {body : Body R.BodyTy} (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) (cuts : RunCuts R src s act g.name body.row (m :: prior)) :
    TraceCases R src s act g.name body.row (m :: prior) where
  params := fun _ _ _ _ _ _ _ _ state => parameter_roots h.accepts h.reads h.laws state
  acts := by
    intro ms p a inputs within trace name st state _ acts mid out _ q b after goes
    have listed := goes_listed h.reads state goes
    exact ⟨transfers_formed R src h.accepts h.reads _ _ _ listed,
      traced_support h covered free so filled row trace within hg name state listed⟩
  header := cuts.header
  returned := by
    intro ms p a inputs within trace name q a1 args a2 ended pre post info st into state _ taken params result ret
      entry posts invs b after rest some_
    obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
    have some_ := (unplaced_kept rest some_).1
    have support := traced_support h covered free so filled row trace within hg name state edge
    refine ⟨support, fun before => ?_,
      returned_support h covered free so filled row trace within hg name state ended into taken ret entry posts invs some_⟩
    obtain ⟨other, row', begins⟩ := traced_start h covered free so trace within hg name
    obtain rfl := row.unique row'
    have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
      rw [List.append_nil]
      exact edge
    have wf := FormsProof.acts_wellFormed h.laws (Formed.accepted_wellFormed R src h.accepts h.reads h.laws p st state) formed
    refine call_from_inputs (params := params) h.laws wf call before fun v given cover => ?_
    have S := (begins st state).acts h.laws formed (known_along h hg listed name).2 taken ⟨v, given⟩
    obtain ⟨back, args_⟩ := ret v given cover
    exact ⟨back, args_, S.returned h.laws (row.selected h hg listed name) call cover back (before v given cover)
      (cuts.returned _ _ _ _ within trace name q a1 args a2 ended pre post info st into state taken before params result v
        given cover back args_)⟩

/-- A transfer's origin is a point of an activation of one function, whose row
its entry's check gives. -/
theorem origin_row (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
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

/-- The versions of the referents, at every cut of a transfer from either
origin, from what is left of the runs. -/
theorem versions_from_cuts (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : EveryDescribed ThroughWritesFilled)
    (cuts : ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s id g.name body.row (m :: prior)) :
    ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior := by
  have each : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row, OriginCases R src m prior s id p.fn row := by
    intro s id p st a inputs origin
    obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free so origin
    refine ⟨body.row, ?_⟩
    rw [name]
    exact ⟨trace_cases h covered free so filled row hg (cuts s id g hg body row),
      fun p st a inputs origin name some_ acts listed =>
        origin_support h covered free so filled row origin some_ hg name listed⟩
  have know := runsKnown covered acceptedCodeFormed h
  exact ⟨versions_from_origins know h.accepts each env start, contents_from_origins know h.accepts each env start⟩

end Cases

end Kernel.ReferentVersions
