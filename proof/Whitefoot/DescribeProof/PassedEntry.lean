import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.DescribeProof.PassedCapture
import Whitefoot.DescribeProof.TakenFrom
import Whitefoot.ViewsProof.ReadApart

/-!
# The signature at a completed entering row (part L8)

The caller already identifies the entry node. In the present linkage that
node has a site, so a supplied point cannot be entered. This argument needs
neither a step to a new frame nor the invariant of such a frame.
-/

namespace Kernel.DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}

private theorem contract_params {σ : StateSetting} {sig : EntrySig σ} (formed : sig.formed = true) :
    sig.params.map Prod.fst = sig.contract.params := by
  simp only [EntrySig.formed, Bool.and_eq_true] at formed
  exact beq_iff_eq.1 formed.1.1.1.1.1.2

/-- The same parameter names in the ownership body, boundary and contract. -/
theorem body_names (h : DescribePremises w permits src env start received)
    {i : Nat} {b : Body R.BodyTy} (body : (R.bodies src)[i]? = some b)
    {g : SourceFn} (mem : g ∈ (R.source src).fns) (name : g.name = w.views.name i)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {info : CallInfo (R.setting src)} (entered : EntryFrame.Entered sig info) :
    b.params.map Prod.fst = info.contract.params := by
  letI := R.bodyTypes src
  obtain ⟨boundary, of_name, params, _⟩ := ViewsProof.body_view h.ownership.views.agree body
  have atName : boundaryOf (R.functions src) g.name = some boundary := by rw [name]; exact of_name
  obtain ⟨_, reading⟩ := h.callsRead
  obtain ⟨_, same, agree, _⟩ := stateCallsAgree h.reads reading mem atName
  cases Option.some.inj (same.symm.trans entry)
  rw [params, entered.contract, ← contract_params entered.formed, agree.params]
  rw [Boundary.bodyParams, List.map_map]
  rfl

theorem passed_entry (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {pt : SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (enters : Entering c pt args) :
    (∀ a ∈ args, ∃ x ∈ info.contract.params, a.1 = x ∨ a.1 = entryName x) ∧
    CallEdges.Given (R.stateParams src) before info ∧
    ∃ i g sig, w.nodeOf pt = some (i, 0) ∧ g ∈ (R.source src).fns ∧ pt = entryOf g ∧
      g.name = info.callee ∧ g.name = w.views.name i ∧ (R.stateParams src).entry g = some sig ∧
      EntryFrame.Entered sig info ∧ ∀ other, R.SignatureOf src pt info.callee other ↔ other = sig := by
  have reach := newest_reached so.execution
  have plain := Others.ready_plain h free reach ready
  obtain ⟨pt', enters', at_, given, _⟩ := owed_row h.accepts h.reads plain state listed ran enters.passes
  have eq := enters'.unique enters
  subst pt'
  obtain ⟨-, _, there, -, -, -, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (there.symm.trans found)
  have row : RanRow (R.started src start received) m s _ f callers store events c :=
    ⟨ready, there, frames, ran⟩
  obtain ⟨_, _, _, real⟩ := row.realized h free reach
  obtain ⟨i, node, names⟩ := entering_names enters real
  have source : ∀ fn, (R.layout src).supplied pt ≠ some fn := by
    intro fn supplied
    have none := h.base.supplied.1 pt (by simp [supplied])
    cases none.symm.trans (h.runs.1 pt i 0 node)
  obtain ⟨g, mem, point, name⟩ : ∃ g ∈ (R.source src).fns, pt = entryOf g ∧ g.name = info.callee := by
    rcases at_ with own | ⟨offset, t, target, kind, _⟩
    · exact own
    · obtain ⟨_, _, _, _, _, _, agree⟩ := h.declarations _ offset t target
      exact (source t.name (agree.entered pt kind).2.1).elim
  obtain ⟨_, _, view, same⟩ := h.callees.functions pt i 0 node
  have key : g.name = w.views.name i := by
    rw [point, (Formed.entry_point g).1] at same
    exact same.trans view
  obtain ⟨sig, lookup, _⟩ := h.reads.entry g mem
  have entered := entered_signature h.accepts h.reads mem lookup given name.symm
  refine ⟨?_, given, i, g, sig, node, mem, point, name, key, lookup, entered, ?_⟩
  · cases body : (R.bodies src)[i]? with
    | none =>
      rw [body] at names
      have empty : args = [] := List.map_eq_nil_iff.mp names
      simp [empty]
    | some b =>
      rw [body] at names
      exact passed_names names (body_names h body mem key lookup entered)
  · intro other
    constructor
    · rintro (⟨g', mem', _, name', lookup'⟩ | ⟨_, _, _, marker, _⟩)
      · have same := Formed.function_same h.reads mem' mem (name'.trans name.symm)
        subst g'
        exact Option.some.inj (lookup'.symm.trans lookup)
      · exact (source _ marker).elim
    · rintro rfl
      exact .inl ⟨g, mem, point, name, lookup⟩

end Kernel.DescribeProof.EntryRows
