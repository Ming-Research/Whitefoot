module

public import Whitefoot.QuerySites
public import Whitefoot.OwnProofs.Common
public import Whitefoot.StateProof.Header.SavedPaths
public import Whitefoot.StateProof.Header.Correspondence

/-! # Header comparisons at the shared arrival valuation -/

@[expose] public section


namespace Kernel.ArrivalValues

variable {T : Type} [DecidableEq T] {σ : StateSetting}
variable {tc : TypeCells T} {prog : OwnProgram T} {heads : Nat → Nat → Option String}
variable {pr : Nat → Nat → Query T → Bool} {fn j : Nat} {st : State σ} {a : ArrivalAt σ}
variable {u : SValuation} {act : ActId} {val : Valuation}

open StateProof.SavedPaths

private theorem same_subscript {here incoming : String → Option Int} {p q : SPath}
    (path : SamePath here incoming p q) :
    ∀ {i : Nat} {x y : String}, p.subscripts[i]? = some x → q.subscripts[i]? = some y → here x = incoming y := by
  induction path with
  | nil => simp [SPath.subscripts]
  | field _ _ ih => exact ih
  | payload _ _ _ ih => exact ih
  | @index x y p q same _ ih =>
    intro i name other left right
    cases i with
    | zero =>
      have eqLeft : x = name := Option.some.inj left
      have eqRight : y = other := Option.some.inj right
      simpa only [eqLeft, eqRight] using same
    | succ i => exact ih (i := i) left right

/-- Read a published subscript from the corresponding incoming position.
The path correspondence checks the fields and variants on the prefix
as well as the equality of its recorded integer indices. -/
theorem recorded_index_reading {I : State σ} {entry : SValuation} {p q : SPath}
    (path : SamePath (contentIndex (evalAll σ u st)) (contentIndex (evalAll σ entry I)) p q)
    {i : Nat} {sym : Sym} {published original : String} {z : Int}
    (atHeader : p.subscripts[i]? = some published) (atEntry : q.subscripts[i]? = some original)
    (recorded : contentIndex (evalAll σ entry I) original = some z) (nonneg : 0 ≤ z)
    (captured : val sym = z.toNat) :
    ∃ k, contentIndex (evalAll σ u st) published = some k ∧ 0 ≤ k ∧ val sym = k.toNat :=
  ⟨z, (same_subscript path atHeader atEntry).trans recorded, nonneg, captured⟩

/-- A positional pair from the selected input and published paths reads
the incoming operand at the cover chosen by the header correspondence. -/
theorem recorded_capture_reading {I : State σ} {entry : SValuation} {t p : RefTarget}
    (records : HeaderPaths.Recorded I st entry u t p)
    {sym : Sym} {published original : String} {z : Int}
    (pair : (published, original) ∈ p.path.subscripts.zip t.path.subscripts)
    (operand : contentIndex (evalAll σ entry I) original = some z)
    (nonneg : 0 ≤ z) (capture : val sym = z.toNat) :
    ∃ k, contentIndex (evalAll σ u st) published = some k ∧ 0 ≤ k ∧ val sym = k.toNat := by
  obtain ⟨k, incoming, _, atHead⟩ := records published original pair
  have same : k = z := Option.some.inj (by simpa [contentIndex, contentValue, incoming] using operand)
  exact ⟨z, by simp [contentIndex, contentValue, atHead, same], nonneg, capture⟩

/-- The value node reading a saved range's length counts the elements of
the selected range, even when its two formation endpoints are absent
from the state. -/
theorem saved_extent_reading {n : SNode σ} {ref : String} {base : RunBase} {es keys : List Place}
    (wf : st.WellFormed = true) (node : n ∈ st.nodes) (extent : n.kind = .val (.extent ref))
    (held : contentIn (evalAll σ u st) ref = some (.range base es keys))
    (read : (contentIn (evalAll σ u st) n.name).isSome = true) :
    contentIndex (evalAll σ u st) n.name = some (Int.ofNat es.length) := by
  obtain ⟨x, actual⟩ := Option.isSome_iff_exists.mp read
  have eval := StateProof.Growing.val_content wf node extent actual
  have computed : some (.owned (.int 64 false (Int.ofNat es.length))) = some x := by
    simpa [nodeContent, extent, held, derefStep] using eval
  rw [← Option.some.inj computed] at actual
  simp [contentIndex, contentValue, actual]

/-- The guarded extent of the chosen target has the direct extent's
integer at this arrival. -/
theorem guarded_extent_reading {n : SNode σ} {ts : List RefTarget} {extent : String} {z : Int}
    (wf : st.WellFormed = true) (node : n ∈ st.nodes) (guarded : n.kind = .val (.guarded ts (some extent)))
    (selected : activeChoice u (evalAll σ u st) ts = true)
    (present : (contentIn (evalAll σ u st) n.name).isSome = true)
    (size : contentIndex (evalAll σ u st) extent = some z) :
    contentIndex (evalAll σ u st) n.name = some z := by
  obtain ⟨x, actual⟩ := Option.isSome_iff_exists.mp present
  have eval := StateProof.Growing.val_content wf node guarded actual
  have same : contentIn (evalAll σ u st) extent = some x := by
    simpa [nodeContent, guarded, selected] using eval
  unfold contentIndex contentValue at size ⊢
  rwa [actual, ← same]

omit [DecidableEq T] in
/-- The code's selected elements and the state's extent give the same
length when both describe that very range. -/
theorem selected_range_length {p : RPlace T} {x : String} {base : RunBase} {es : List Place}
    (selected : concretize tc val a.store act p = some (.elems base es))
    (read : contentIndex (evalAll σ u st) x = some (Int.ofNat es.length)) :
    ∃ z, contentIndex (evalAll σ u st) x = some z ∧ 0 ≤ z ∧ lenOf tc val a.store act p = some z.toNat :=
  ⟨Int.ofNat es.length, read, Int.natCast_nonneg _, by simp [lenOf, selected]⟩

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
        HeaderInputs tc prog heads pr fn j st a u f.readAct (values m f)) :
    HeadersAgree reading code env nodeOf stAt heads prog pr tc values := by
  intro m strandId strand f running prior run fn j st a aligned b q clause body yes ordinary translated
  obtain ⟨u, covers, wf, store, inputs⟩ := arrivals m strandId strand f running prior run fn j st a aligned
  refine ⟨u, covers, ?_⟩
  intro holds v keys
  obtain ⟨syms, lengths⟩ := inputs b q clause body yes ordinary translated v keys
  rw [← store]
  exact StateProof.Identities.headAnswersAgree σ T tc (heads fn) b j st u a.entry a.store a.history
    v f.readAct q clause wf translated syms lengths holds

/-- Pick the header witness before reading any question. The row reads and
header operands both consume that arrival, and the laws apply to every
extension by keyed values. -/
theorem laws_at_header {P : Type} {m : Machine P} {f : Frame P}
    {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {entry : SValuation}
    {own : σ.Ty → Option T} {rt : Root → Option T} {b : Body T} {input : AState T}
    {derive : State σ → Obligation → Bool}
    (read : HeaderPaths.Reading tc own b (pr fn) j (heads fn) E I h input)
    (slots : HeaderPaths.Slots σ tc own)
    (arrived : ArrivesAtHeader σ E h nexts I a entry) (describes : h.describesInput I = true)
    (selects : StateProof.HeaderArrived.InputSelects I a entry)
    (led : HeaderLed σ E I h entry a) (placed : HeaderPlaced σ E I h entry a)
    (store : a.store = m.store) (sound : DerivesSound σ derive)
    (questions : Questions tc prog pr fn j (headerSummaries E h))
    (rows : ∀ b hb, RowReads (questions.sites b hb) a f.act val)
    (reads : ∀ w, CoversUnder σ (headerSummaries E h) a w → SummaryFrom σ E I h entry w a →
      HeaderPaths.Corresponds tc own rt b j (heads fn) input E I h a f.act entry w w →
      AtPoint (headerSummaries E h) a w ∧ HeaderInputs tc prog heads pr fn j (headerSummaries E h) a w f.act val) :
    ∃ w, CoversUnder σ (headerSummaries E h) a w ∧ HeaderInputs tc prog heads pr fn j (headerSummaries E h) a w f.act val ∧
      AnswerLaws tc prog derive heads pr m f fn j (headerSummaries E h) a w val := by
  obtain ⟨w, cover, _, origin, target⟩ :=
    HeaderPaths.atHeader (rt := rt) (act := f.act) read slots arrived describes selects led placed
  obtain ⟨point, inputReads⟩ := reads w cover origin target
  exact ⟨w, cover, inputReads, lawsAt store point sound questions rows inputReads⟩

end Kernel.ArrivalValues
