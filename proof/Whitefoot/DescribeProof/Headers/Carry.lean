module

public import Whitefoot.DescribeProof.Headers.Body
public import Whitefoot.DescribeProof.Runs
public import Whitefoot.HeaderStatements

/-!
# Valuations carried around a loop (part L8, #2183)

A run comes back to a loop's header by a stretch since its last visit
(`Reader.Since`), and every point of the stretch is in the loop's body
(`since_inside`). An edge there keeps the values of the state entering the loop
from a valuation before it to the one after it (`StepKeeps`), as the state at
each point of the body has what that state has.

A proof along a run that keeps one chosen valuation at each arrival, with what
it knows of it, keeps `Visits`: for each loop the point is in, the last visit of
the header with the valuation and the evidence it had there, and the stretch
since. An edge carries it on (`visits_edge`, `visits_return`), and at a further
iteration it gives the evidence of the visit and that the valuation chosen now
has that visit's values of what is outside the loop (`visits_next`), with what
`IterationKeeps` says of that visit (`iteration_visited`). The valuation need
not be the only one the run admits.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed RootsLive

variable {R : Reader} {src : SourceProgram} {s : StrandId} {act : ActId}

/-! ## What one edge keeps -/

/-- The valuation `w` at `r` has the values `u` had at `p` before the edge from
`p` to `r`, for every state whose values the edge does not lose: they are of the
state at `p`, and, where the edge comes to a loop's header, of the state
entering that loop. -/
def StepKeeps (R : Reader) (src : SourceProgram) (p r : SPt) (u w : SValuation) : Prop :=
  ∀ E : State (R.setting src), E.WellFormed = true →
    (∀ st, R.stateAt src p = some st → ∀ n ∈ E.nodes, n ∈ st.nodes) →
    (∀ e eacts h est, SymCode.into (R.symbolic src) r = .header e eacts h → R.stateAt src e = some est →
      ∀ n ∈ E.nodes, n ∈ (est.applyAll eacts).nodes) →
    KeepsInputs E u w

/-- An edge that keeps the values of the state it leaves. -/
theorem keeps_step {p r : SPt} {st : State (R.setting src)} (state : R.stateAt src p = some st)
    (wf : st.WellFormed = true) {u w : SValuation} (keep : KeepsInputs st u w) : StepKeeps R src p r u w :=
  fun _ wfE nodes _ => Identities.keeps_down wfE wf (nodes st state) keep

/-- An edge to a loop's header keeps the values its acts leave, `y`, of the
state entering the loop. -/
theorem keeps_header {p r e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    {st est : State (R.setting src)} (state : R.stateAt src p = some st) (wf : st.WellFormed = true)
    (into : SymCode.into (R.symbolic src) r = .header e eacts h) (stateE : R.stateAt src e = some est)
    (wfE : (est.applyAll eacts).WellFormed = true) {u y w : SValuation} (acts : KeepsInputs st u y)
    (header : KeepsInputs (est.applyAll eacts) y w) : StepKeeps R src p r u w :=
  fun _ wf0 nodes entering => Identities.keeps_trans (Identities.keeps_down wf0 wf (nodes st state) acts)
    (Identities.keeps_down wf0 wfE (entering e eacts h est into stateE) header)

/-- What an edge into a loop's body keeps has the values of the state entering
the loop. -/
theorem body_keeps (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) (stateE : R.stateAt src e = some est) {p r : SPt}
    (from_ : p = q ∨ InBody R src q p) (to_ : r = q ∨ InBody R src q r) (wfE : (est.applyAll eacts).WellFormed = true)
    {u w : SValuation} (keeps : StepKeeps R src p r u w) : KeepsInputs (est.applyAll eacts) u w := by
  refine keeps _ wfE (fun st state => (body_grows accepts reads laws into stateE state from_).nodes)
    fun e' eacts' h' est' into' stateE' => ?_
  rcases to_ with rfl | within
  · rw [into] at into'
    cases into'
    obtain rfl := Option.some.inj (stateE.symm.trans stateE')
    exact fun _ mem => mem
  · exact (body_entering accepts reads laws into stateE into' stateE' within).nodes

/-! ## The points of a stretch -/

theorem since_inside (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) {visited ms : List (Machine SourcePt)} {p : SPt}
    {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) (within : p = q ∨ InBody R src q p) :
    R.Since src s act (InBody R src q) q visited previous earlier ms p a inputs := by
  induction since with
  | visit traced => exact .visit traced
  | along ms p r a b before after _ step run ne ih =>
    have within := within.resolve_left ne
    exact .along ms p r a b before after (ih (body_edge reads into (edge_of_step step) within)) step run within
  | returned ms p r a b before after a1 args a2 _ back ended ne ih =>
    have within := within.resolve_left ne
    obtain ⟨pre, info, post, at_⟩ := return_into back
    exact .returned ms p r a b before after a1 args a2
      (ih (body_edge reads into (.inl (by rw [at_]; exact List.mem_singleton.2 rfl)) within)) back ended within
  | later m ms p a inputs _ ih => exact .later m ms p a inputs (ih within)
  | settles m prior f a inputs _ ready same settled valid took ih =>
    exact .settles m prior f a inputs (ih within) ready same settled valid took

/-- A run that stands in a loop's body came by a visit of its header. -/
theorem since_exists (reads : R.Reads src) {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (traced : R.Traced src s act ms p a inputs)
    (within : InBody R src q p) :
    ∃ visited previous earlier, R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs := by
  induction traced with
  | entry ms p sig a enters => exact absurd within (entry_outside reads into enters)
  | along ms p r a b before after traced step run ih =>
    rcases body_edge reads into (edge_of_step step) within with rfl | inside
    · exact ⟨ms, a, before, .along ms p r a b before after (.visit traced) step run within.ne⟩
    · obtain ⟨visited, previous, earlier, since⟩ := ih inside
      exact ⟨visited, previous, earlier, .along ms p r a b before after since step run within.ne⟩
  | returned ms p r a b before after a1 args a2 traced back ended ih =>
    obtain ⟨pre, info, post, at_⟩ := return_into back
    rcases body_edge reads into (.inl (by rw [at_]; exact List.mem_singleton.2 rfl)) within with rfl | inside
    · exact ⟨ms, a, before, .returned ms p r a b before after a1 args a2 (.visit traced) back ended within.ne⟩
    · obtain ⟨visited, previous, earlier, since⟩ := ih inside
      exact ⟨visited, previous, earlier, .returned ms p r a b before after a1 args a2 since back ended within.ne⟩
  | later m ms p a inputs _ ih =>
    obtain ⟨visited, previous, earlier, since⟩ := ih within
    exact ⟨visited, previous, earlier, .later m ms p a inputs since⟩
  | settles m prior f a inputs _ ready same settled valid took ih =>
    obtain ⟨visited, previous, earlier, since⟩ := ih within
    exact ⟨visited, previous, earlier, .settles m prior f a inputs since ready same settled valid took⟩

/-! ## A chosen valuation, carried forward -/

/-- For each loop the point `p` is in: the last visit of its header, with the
valuation `u` chosen there and the evidence `E` of it, the stretch of the run
since, and that `v`, chosen now, has the values of `u` in the state entering
the loop. -/
def Visits (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId)
    (E : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → SValuation → Prop) (ms : List (Machine SourcePt))
    (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (v : SValuation) : Prop :=
  ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est → InBody R src q p →
    ∃ visited previous earlier u, R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs ∧
      E q previous earlier u ∧ KeepsInputs (est.applyAll eacts) u v

section Carry

variable {E : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → SValuation → Prop}
  {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
  {v : SValuation}

/-- An activation's entry is in no loop. -/
theorem visits_entry (reads : R.Reads src) {sig : EntrySig (R.setting src)}
    (enters : SymCode.into (R.symbolic src) p = .entry sig) : Visits R src s act E ms p a inputs v :=
  fun _ _ _ _ _ into _ within => absurd within (entry_outside reads into enters)

/-- An edge carries the visits on, and one that leaves a header begins the
stretch since this visit of it. -/
private theorem carried_on (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (traced : R.Traced src s act ms p a inputs) (visits : Visits R src s act E ms p a inputs v)
    (evidence : ∀ e eacts h, SymCode.into (R.symbolic src) p = .header e eacts h → E p a inputs v) {r : SPt}
    (edge : R.EdgeTo src p r) {b : ArrivalAt (R.setting src)} {after : SValuation → Prop} {w : SValuation}
    (on : ∀ q visited previous earlier, r ≠ q → R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs →
      R.Since src s act (· ≠ q) q visited previous earlier ms r b after)
    (keeps : StepKeeps R src p r v w) : Visits R src s act E ms r b after w := by
  intro q e eacts h est into stateE within
  have from_ := body_edge reads into edge within
  have wfE := body_wf accepts reads laws into stateE
  have kept := body_keeps accepts reads laws into stateE from_ (.inr within) wfE keeps
  rcases from_ with rfl | inside
  · exact ⟨ms, a, inputs, v, on _ _ _ _ within.ne (.visit traced), evidence e eacts h into, kept⟩
  · obtain ⟨visited, previous, earlier, u, since, known, past⟩ := visits q e eacts h est into stateE inside
    exact ⟨visited, previous, earlier, u, on _ _ _ _ within.ne since, known, Identities.keeps_trans past kept⟩

theorem visits_edge (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (traced : R.Traced src s act ms p a inputs) (visits : Visits R src s act E ms p a inputs v)
    (evidence : ∀ e eacts h, SymCode.into (R.symbolic src) p = .header e eacts h → E p a inputs v) {r : SPt}
    {b : ArrivalAt (R.setting src)} {after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a inputs r b after) (run : R.Run src r b after)
    {w : SValuation} (keeps : StepKeeps R src p r v w) : Visits R src s act E ms r b after w :=
  carried_on accepts reads laws traced visits evidence (edge_of_step step)
    (fun _ _ _ _ ne since => .along _ _ _ _ _ _ _ since step run ne) keeps

theorem visits_return (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (traced : R.Traced src s act ms p a inputs) (visits : Visits R src s act E ms p a inputs v)
    (evidence : ∀ e eacts h, SymCode.into (R.symbolic src) p = .header e eacts h → E p a inputs v) {r : SPt}
    {a1 a2 b : ArrivalAt (R.setting src)} {args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 r b after)
    (ended : R.CallEnded src s act ms p r a a1 args a2) {w : SValuation} (keeps : StepKeeps R src p r v w) :
    Visits R src s act E ms r b after w := by
  obtain ⟨pre, info, post, at_⟩ := return_into back
  exact carried_on accepts reads laws traced visits evidence (.inl (by rw [at_]; exact List.mem_singleton.2 rfl))
    (fun _ _ _ _ ne since => .returned _ _ _ _ _ _ _ _ _ _ since back ended ne) keeps

/-- Another source's step leaves the visits. -/
theorem visits_later (visits : Visits R src s act E ms p a inputs v) (m : Machine SourcePt) :
    Visits R src s act E (m :: ms) p a inputs v := fun q e eacts h est into stateE within =>
  have ⟨visited, previous, earlier, u, since, known⟩ := visits q e eacts h est into stateE within
  ⟨visited, previous, earlier, u, .later m ms p a inputs since, known⟩

/-- What an arrival settles into has its visits. -/
theorem visits_settles {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}
    (visits : Visits R src s act E (m :: prior) (SPt.of f.point) a inputs v) (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (same : f.readAct = act)
    (settled : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f))
    (valid : R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f))
    (took : (R.reading src m prior s f).took = a.took) :
    Visits R src s act E (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs v :=
  fun q e eacts h est into stateE within =>
    have ⟨visited, previous, earlier, u, since, known⟩ := visits q e eacts h est into stateE within
    ⟨visited, previous, earlier, u, .settles m prior f a inputs since ready same settled valid took, known⟩

/-- At a further iteration, the last visit of the header with its evidence, and
the valuation chosen now has the values of the one chosen there in the state
entering the loop. -/
theorem visits_next (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (visits : Visits R src s act E ms p a inputs v) {q e : SPt} {acts eacts : List (Act (R.setting src))}
    {h : HeaderInfo} {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (stateE : R.stateAt src e = some est)
    {w : SValuation} (keeps : StepKeeps R src p q v w) :
    ∃ visited previous earlier u, R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs ∧
      E q previous earlier u ∧ KeepsInputs (est.applyAll eacts) u w := by
  have within := next_edge reads into next
  obtain ⟨visited, previous, earlier, u, since, known, past⟩ := visits q e eacts h est into stateE within
  exact ⟨visited, previous, earlier, u, since, known, Identities.keeps_trans past
    (body_keeps accepts reads laws into stateE (.inr within) (.inl rfl) (body_wf accepts reads laws into stateE) keeps)⟩

end Carry

/-- What `IterationKeeps` says of the visit whose evidence a proof kept, and the
values the valuation chosen now shares with the one chosen there. -/
theorem iteration_visited (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (iterates : IterationKeeps R src m prior)
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {q p e : SPt}
    {acts eacts : List (Act (R.setting src))} {h : HeaderInfo} {st est : State (R.setting src)}
    {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (stateE : R.stateAt src e = some est)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out))
    {E : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → SValuation → Prop} {v w : SValuation}
    (visits : Visits R src s f.readAct E (m :: prior) p a inputs v) (keeps : StepKeeps R src p q v w) :
    ∃ previous earlier u, R.Run src q previous earlier ∧ E q previous earlier u ∧
      KeepsInputs (est.applyAll eacts) u w ∧ UnwrittenKept (R.setting src) (est.applyAll eacts) h previous a' ∧
      BinderHolds (R.setting src) h (est.applyAll eacts) a' true ∧ NextBinder (est.applyAll eacts) h previous a' ∧
      TookKept (est.applyAll eacts) previous a' := by
  obtain ⟨visited, previous, earlier, u, since, known, kept⟩ :=
    visits_next accepts reads laws visits into next stateE keeps
  obtain ⟨unwritten, binder, counts, took, _⟩ :=
    (iterates s f ready arrives q p e acts eacts h st est a a' inputs out into next stateE state taken way).2
      visited previous earlier since
  exact ⟨previous, earlier, u, traced_run (since_visit since), known, kept, unwritten, binder, counts, took⟩

end Kernel.DescribeProof.Headers
