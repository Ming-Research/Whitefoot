import Whitefoot.QuerySites
import Whitefoot.OwnProofs.Common

/-! # Header comparisons at the shared arrival valuation -/

namespace Kernel.ArrivalValues

variable {T : Type} [DecidableEq T] {σ : StateSetting}
variable {tc : TypeCells T} {prog : OwnProgram T} {heads : Nat → Nat → Option String}
variable {pr : Nat → Nat → Query T → Bool} {fn j : Nat} {st : State σ} {a : ArrivalAt σ}
variable {u : SValuation} {act : ActId} {val : Valuation}

omit [DecidableEq T] in
private theorem plain_value {b : Body T} {i : Sym} {x : String}
    (read : symValue (heads fn) b j st i = some x) : i.keyed = false := by
  cases i with
  | «at» _ => rfl
  | header l g root path e =>
    cases h : (Sym.header l g root path e).keyed with
    | false => rfl
    | true => simp [symValue, identityIn, h] at read

omit [DecidableEq T] in
/-- The captured integers and the range's selection need only be related
to the state at the shared valuation. A key-set valuation can change no
symbol used by these reads. -/
theorem header_inputs_of_readings
    (indices : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
      q.toValues (heads fn) b j st = some clause → ∀ i ∈ q.compared.1, ∀ x,
      symValue (heads fn) b j st i = some x →
      ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ val i = z.toNat)
    (extents : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
      q.toValues (heads fn) b j st = some clause → ∀ p, q.compared.2 = some p → ∀ x,
      rangeLength (heads fn) st p = some x →
      (∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false) ∧
      ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ lenOf tc val a.store act p = some z.toNat) :
    HeaderInputs tc prog heads pr fn j st a u act val := by
  intro b q clause body yes ordinary translated v keys
  constructor
  · intro i compared x source
    obtain ⟨z, value, nonneg, capture⟩ := indices b q clause body yes ordinary translated i compared x source
    exact ⟨z, value, nonneg, (keys i (plain_value source)).trans capture⟩
  · intro p compared x source
    obtain ⟨plain, z, value, nonneg, capture⟩ := extents b q clause body yes ordinary translated p compared x source
    have same := concretize_congr (tc := tc) (st := a.store) (act := act) p (fun i mem => keys i (plain i mem))
    exact ⟨z, value, nonneg, by simpa only [lenOf, same] using capture⟩

/-- A single covered valuation and the readings at that valuation suffice
for every header question of an aligned arrival. -/
theorem headersAgree_of_inputs {C P : Type} [Code C P] [BEq P] [PointReading P]
    {reading : ArrivalReading σ P} {code : C} {env : Env}
    {nodeOf : P → Option (Nat × Nat)} {stAt : Nat → Nat → Option (State σ)}
    {values : Machine P → Frame P → Valuation}
    (arrivals : AtRunningArrivals reading code env nodeOf stAt fun m f fn j st a =>
      ∃ u, CoversUnder σ st a u ∧ st.WellFormed = true ∧ a.store = m.store ∧
        HeaderInputs tc prog heads pr fn j st a u f.act (values m f)) :
    HeadersAgree reading code env nodeOf stAt heads prog pr tc values := by
  intro m strandId strand f running prior run fn j st a aligned b q clause body yes ordinary translated
  obtain ⟨u, covers, wf, store, inputs⟩ := arrivals m strandId strand f running prior run fn j st a aligned
  refine ⟨u, covers, ?_⟩
  intro holds v keys
  obtain ⟨syms, lengths⟩ := inputs b q clause body yes ordinary translated v keys
  rw [← store]
  exact StateProof.Identities.headAnswersAgree σ T tc (heads fn) b j st u a.entry a.store a.history
    v f.act q clause wf translated syms lengths holds

end Kernel.ArrivalValues
