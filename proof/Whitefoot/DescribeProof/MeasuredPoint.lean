module

public import Whitefoot.DescribeProof.MeasuredJoin
public import Whitefoot.DescribeProof.MeasurePrefixes
public import Whitefoot.StateProof.MeasuredHeader

/-! # Measured symbolic points of a single activation

A machine turn can visit several symbolic points. They share one history,
including the last machine, even when that machine can launch the first
overlapping iteration. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

structure MeasureHistory (R : Reader) (src : SourceProgram) where
  start : EntryStart
  received : start.Formed
  env : Env
  ms : Nat → Machine SourcePt
  n : Nat
  run : RunTo (R.started src start received) env ms n
  noneTaken : NoneTaken (ms n)
  strand : StrandId
  act : ActId

variable {R : Reader} {src : SourceProgram}

def MeasureHistory.turns (x : MeasureHistory R src) :=
  x.ms x.n :: (List.range x.n).reverse.map x.ms

structure MeasureRules (R : Reader) (src : SourceProgram) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  laws : StateLaws (R.setting src)
  cells : SourceCells (R.setting src)
  sources : MeasureSources (R.setting src)
  theory : (R.setting src).theorySup = ObligationProblem.sup (R.setting src).toRelSetting

structure MeasuredPoint (x : MeasureHistory R src) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) (s : State (R.setting src)) (v : SValuation) : Prop where
  trace : R.Traced src x.strand x.act x.turns p a prior
  lookup : stateAt (R.symbolic src) (R.derives src) p = some s
  measured : Measured s a prior v

/-- Acts keep the value of every node there before them. -/
theorem ActInputs.keeps {σ : StateSetting} (laws : StateLaws σ) {s : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {v w : SValuation} (trace : ActInputs σ s acts a b v w) :
    s.WellFormed = true → s.actsFormed acts = true → KeepsInputs s v w := by
  induction trace with
  | nil => exact fun _ _ _ _ => rfl
  | cons fresh _ output _ _ ih =>
    intro wf ok
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf ok.1
    intro n hn
    have eq := output.1 n hn
    rw [evalAll_supply _ _ _ fresh] at eq
    exact eq.trans (Identities.keeps_down wf next sub (ih next ok.2) n hn)

/-- What an edge keeps of the state after its acts, it keeps of the state
it left. -/
theorem ActInputs.keeps_after {σ : StateSetting} (laws : StateLaws σ) {s : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {v w z : SValuation} (trace : ActInputs σ s acts a b v w) (wf : s.WellFormed = true)
    (ok : s.actsFormed acts = true) (after : KeepsInputs (s.applyAll acts) w z) : KeepsInputs s v z := by
  obtain ⟨sub, next⟩ := Identities.acts_ok laws acts s wf ok
  exact Identities.keeps_trans (trace.keeps laws wf ok) (Identities.keeps_down wf next sub after)

namespace MeasuredPoint

variable {x : MeasureHistory R src} {p q : SPt} {a b : ArrivalAt (R.setting src)}
  {prior out : SValuation → Prop} {s : State (R.setting src)} {v : SValuation}
  {acts : List (Act (R.setting src))}

theorem history (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src) :
    Execution (R.started src x.start x.received) x.env x.turns ∧
      ∀ i ≤ x.n, NoneTaken (x.ms i) := by
  obtain ⟨ex,past,_⟩ := measure_prefix rules.accepts rules.reads rules.laws x.run x.noneTaken h.trace
  exact ⟨ex,past⟩

theorem later (h : MeasuredPoint x p a prior s v)
    (run : RunTo (R.started src x.start x.received) x.env x.ms (x.n + 1))
    (none_ : NoneTaken (x.ms (x.n + 1))) :
    MeasuredPoint { x with n := x.n + 1, run := run, noneTaken := none_ } p a prior s v := by
  refine ⟨?_,h.lookup,h.measured⟩
  simp only [MeasureHistory.turns, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  exact .later _ _ _ _ _ h.trace

/-- Identify the computed state by formation, before using raw coverage. -/
theorem finish (rules : MeasureRules R src) (trace : R.Traced src x.strand x.act x.turns p a prior)
    (made : transferRule (R.setting src) (R.derives src) (stateAt (R.symbolic src) (R.derives src))
      (SymCode.into (R.symbolic src) p) = some s)
    (raw : Measured s a prior v) : MeasuredPoint x p a prior s.readMeasures v := by
  obtain ⟨t,here,_⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).state
    p a prior (traced_run trace)
  have eq := FormsProof.state_made (acceptedCodeFormed R src rules.accepts rules.reads).1 here
  rw [transfer,made,Option.map_some] at eq
  exact ⟨trace,here.trans eq.symm,raw.close rules.laws rules.sources⟩

theorem entry (rules : MeasureRules R src) {sig : EntrySig (R.setting src)}
    (edge : SymCode.into (R.symbolic src) p = .entry sig)
    (arr : EntryArrival (R.setting src) sig a)
    (atMachine : R.AtMachine src x.turns x.act a)
    (begins : R.BeginsAt src x.strand x.act x.turns p a) :
    let st := entryRoots (R.setting src) sig
    let pair := st.valuesFor (entryNames (R.setting src) sig) st.rootVer (some (entryUses (R.setting src) sig))
    let initial := entryValuation (R.setting src) sig a
    let u := initial.supply (pair.2.batch (R.setting src) (pointFrame (R.setting src) st initial a))
    let raw := stateAtEntry (R.setting src) sig
    Measured raw a (fun _ => True) u ∧ MeasuredPoint x p a (fun _ => True) raw.readMeasures u ∧
      ∀ row alive, AtFormals raw.readMeasures u (ValueAt (R.setting src) row alive a.store) := by
  have m := Measured.entry rules.laws arr
  exact ⟨m,finish rules (.entry _ _ _ _ edge arr atMachine begins) (by rw [edge]; rfl) m,
    fun _ _ => (values_entry rules.laws arr (raw_entry_state rules.laws arr.1) m.covered).measures
      rules.laws m.wf.wellFormed⟩

theorem step (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src)
    (edge : SymCode.into (R.symbolic src) q = .step p acts)
    (taken : ActsTaken (R.setting src) s acts a b prior out) :
    ∃ w, ActInputs (R.setting src) s acts a b v w ∧ Measured (s.applyAll acts) b out w ∧
      MeasuredPoint x q b out (s.applyAll acts).readMeasures w ∧ KeepsInputs s v w ∧
      ∀ row alive, AtFormals s v (ValueAt (R.setting src) row alive a.store) → ActsSupport row x.act s acts a prior →
        AtFormals (s.applyAll acts).readMeasures w (ValueAt (R.setting src) row alive b.store) := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  have shape := source_transfer_shape R src rules.reads q
  rw [edge] at shape
  obtain ⟨w,m,trace,values⟩ := h.measured.afterActs rules.laws rules.cells taken
    (forms.step _ _ _ _ edge h.lookup) shape
  refine ⟨w,trace,m,finish rules (.along _ _ _ _ _ _ _ h.trace
    (.step _ _ _ _ _ _ _ _ edge h.lookup taken)
    (.step _ _ _ _ _ _ _ _ edge h.lookup (traced_run h.trace) taken)) ?_ m,
    trace.keeps rules.laws h.measured.wf.wellFormed (forms.step _ _ _ _ edge h.lookup),
    fun _ _ start support => (values start support).measures rules.laws m.wf.wellFormed⟩
  simp only [edge,transferRule,h.lookup,Option.map_some]

theorem joinEdge (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src)
    {j : String} {fork : SPt} {inputs : List (SPt × List (Act (R.setting src)))} {i : Nat}
    (edge : SymCode.into (R.symbolic src) q = .join j fork inputs)
    (selected : inputs[i]? = some (p,acts))
    (taken : ActsTaken (R.setting src) s acts a b prior out) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder (R.setting src) st b y ∧ z = y.atJoin st b j i
    ∃ w raw, ActInputs (R.setting src) s acts a b v w ∧ Measured st b out w ∧
      Measured raw (joinArrival b j i) done (w.atJoin st b j i) ∧
      MeasuredPoint x q (joinArrival b j i) done raw.readMeasures (w.atJoin st b j i) ∧
      KeepsInputs s v (w.atJoin st b j i) ∧
      FormsProof.JoinedContents st raw.readMeasures w (w.atJoin st b j i) ∧
      (∀ r, VersionTyped st w r → VersionTyped raw.readMeasures (w.atJoin st b j i) r) ∧
      ∀ row alive, AtFormals s v (ValueAt (R.setting src) row alive a.store) → ActsSupport row x.act s acts a prior →
        AtFormals raw.readMeasures (w.atJoin st b j i) (ValueAt (R.setting src) row alive b.store) := by
  have run := traced_run h.trace
  obtain ⟨ok,fresh⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).join
    _ _ _ _ _ _ _ edge (List.mem_of_getElem? selected) h.lookup
  obtain ⟨w,raw,trace,post,values,_,lookup,m,closed,contents,versions⟩ :=
    h.measured.sourceJoin rules.accepts rules.reads rules.laws rules.cells rules.sources rules.theory
      edge selected h.lookup run taken
  exact ⟨w,raw,trace,post,m,⟨.along _ _ _ _ _ _ _ h.trace
    (.join q j fork inputs i p acts s a b prior out edge selected h.lookup taken)
    (.join q j fork inputs i p acts s a b prior out edge selected h.lookup run taken),lookup,closed⟩,
    trace.keeps_after rules.laws h.measured.wf.wellFormed ok (Identities.keeps_atJoin fresh w b i),contents,versions,
    fun _ _ start support => (values start support).joined contents⟩

/-- Project only when the next consumer has no further valuation obligation. -/
theorem covered (h : MeasuredPoint x p a prior s v) :
    ∃ st u, stateAt (R.symbolic src) (R.derives src) p = some st ∧ prior u ∧
      CoversUnder (R.setting src) st a u ∧ MeasuresTyped (R.setting src) st u :=
  ⟨s,v,h.lookup,h.measured.input,h.measured.covered,h.measured.typed⟩

end MeasuredPoint
end Kernel.StateProof
