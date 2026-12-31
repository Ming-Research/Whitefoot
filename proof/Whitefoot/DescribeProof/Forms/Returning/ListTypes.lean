module

public import Whitefoot.DescribeProof.Forms.ListStages
public import Whitefoot.DescribeProof.Forms.Returning.Lists

/-!
# Field types and the slots of a returned list (#2124)

The declaration gives the field at each result ordinal. The passing
equations give its type to the expression at that ordinal. At phase 17
the occupied list slots supply the contents of these expressions.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

namespace ListStage

variable {σ : StateSetting} {sp : SourceStateParams σ} {fn : SourceFn}
  {pos : SPos} {es : List Tree} {act : ActId} {before after : Store} {i : Nat}

/-- Only the completed prefix has types. Content in a symbolic valuation
is checked separately, at the row that packs the results. -/
def Occupied (params : SourceStateParams σ) (function : SourceFn) (p : SPos)
    (items : List Tree) (a : ActId) (store : Store) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ e, items[j]? = some e → ∀ w,
    store.get? (listSlot a j) = some (.owned w) →
    ∀ t, params.exprTy function p e = some t → typedHeld σ (.owned w) t = true

theorem Occupied.start : Occupied sp fn pos es act before 0 := by
  intro j lt
  exact False.elim (Nat.not_lt_zero j lt)

theorem Occupied.keep (old : Occupied sp fn pos es act before i)
    (same : ∀ j, j < i → after.get? (listSlot act j) = before.get? (listSlot act j)) :
    Occupied sp fn pos es act after i := by
  intro j lt e item w got
  rw [same j lt] at got
  exact old j lt e item w got

/-- This step also covers a result written by the callee. Only the final
store and the original expression's type matter here. -/
theorem Occupied.finish (old : Occupied sp fn pos es act before i)
    (same : ∀ j, j < i → after.get? (listSlot act j) = before.get? (listSlot act j))
    {e : Tree} (item : es[i]? = some e)
    (typed : ∀ w, after.get? (listSlot act i) = some (.owned w) →
      ∀ t, sp.exprTy fn pos e = some t → typedHeld σ (.owned w) t = true) :
    Occupied sp fn pos es act after (count es.length (afterListed es.length i)) := by
  rw [finished_count (List.getElem?_eq_some_iff.mp item).1]
  intro j lt x atSlot
  by_cases earlier : j < i
  · exact (old.keep same) j earlier x atSlot
  have eq : j = i := by omega
  subst j
  have eqExpr : x = e := Option.some.inj (atSlot.symm.trans item)
  subst x
  exact typed

end ListStage

theorem return_fields {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pos : SPos} {s0 : Tree} {es : List Tree}
    (types : TypesRead src prm sp) (places : PlacesRead src prm sp)
    (mem : fn ∈ src.fns) (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (many : es.length ≠ 1) (results : fn.results.length ≠ 1) {d : DeclaredFn σ}
    (decl : sp.declared fn.name = some d) :
    ∀ p ∈ es.zip fn.results, ∃ t, fieldTyOf (σ := σ) (some d.resultTy) p.2 = some t ∧
      sp.exprTy fn pos p.1 = some t := by
  rintro ⟨e, r⟩ pair
  obtain ⟨i, at_⟩ := List.getElem?_of_mem pair
  obtain ⟨⟨_, t⟩, field, _⟩ := Option.map_eq_some_iff.1
    (places.lists fn mem results d decl i r (List.getElem?_zip_eq_some.1 at_).2)
  have ty : fieldTyOf (σ := σ) (some d.resultTy) r = some t := by
    simp only [fieldTyOf, Option.bind_some, pathTy, field]
  refine ⟨t, ty, types.passed fn mem (fieldTyOf (σ := σ) (some d.resultTy) r, sp.exprTy fn pos e) ?_ t ty⟩
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  simp only [kind, beq_self_eq_true, ↓reduceIte, exprs, decl, Option.map_some]
  rcases es with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at pair
  · exact absurd rfl many
  · exact List.mem_map.2 ⟨(e, r), pair, rfl⟩

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- All earlier elements are available by ordinal at the packing row. -/
theorem Here.list_content (h : Here R src m prior s f strand fn s0 st0 inputs)
    (phase : f.point.phase = 17) (kind : s0.stmt.prod = "return_stmt")
    {i : Nat} {x : String} (name : (listNames (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)[i]? = some x)
    {value : Held} (got : (R.reading src m prior s f).store.get? (listSlot f.readAct i) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    contentIn (evalAll (R.setting src) v st0) (st0.canon x) = some value := by
  refine h.slot_content (slot := s!"#list{i}") (part := none) (x := x) ?_ got v hold covers
  unfold hiddenSlots
  dsimp only
  refine List.mem_append_right _ ?_
  rw [h.fn_, Option.bind_some, h.stands]
  simp only [Option.map_some, kind, beq_self_eq_true, ↓reduceIte, phase, List.take_length]
  refine List.mem_map.2 ⟨(x, i), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
  simpa only [listNames, h.stands, Option.map_some, Option.getD_some] using name

/-- Pack the actual owned results using their types at the occupied slots.
The separate content comparison uses the valuation at the returning row. -/
theorem Here.list_packed (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (kind : s0.stmt.prod = "return_stmt") {es : List Tree}
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es) (many : es.length ≠ 1)
    (occupied : ListStage.Occupied (R.stateParams src) fn f.point.pos es f.readAct
      (R.reading src m prior s f).store es.length)
    {ws : List Owned} (len : ws.length = es.length) (results : ws.length = fn.results.length)
    (got : ∀ (i : Nat) w, ws[i]? = some w →
      (R.reading src m prior s f).store.get? (listSlot f.readAct i) = some (.owned w))
    {ty : (R.setting src).Ty} (decl : ((R.stateParams src).declared fn.name).map (·.resultTy) = some ty) :
    (R.setting src).typed (.agg false 0 (Parts.ofList (ws.map some))) ty = true := by
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.1 decl
  have fields := return_fields reads.types reads.places h.mem (h.listed accepts reads).2.2 h.stands
    kind exprs many (by omega) found
  have fits : ∀ p ∈ es.zip (ws.map Held.owned), ∀ t,
      (R.stateParams src).exprTy fn f.point.pos p.1 = some t → typedHeld (R.setting src) p.2 t = true := by
    rintro ⟨e, value⟩ mem t ty
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨here, there⟩ := List.getElem?_zip_eq_some.1 at_
    rw [List.getElem?_map] at there
    obtain ⟨w, get, rfl⟩ := Option.map_eq_some_iff.1 there
    exact occupied i (List.getElem?_eq_some_iff.mp here).1 e here w (got i w get) t ty
  obtain ⟨ts, field, each⟩ := field_values (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    d.resultTy es fn.results ws len results fields fits
  have packed := reads.types.lists fn h.mem (by omega) d ts ws found field each
  rwa [pack_many (ws := ws) (by omega)] at packed

end Kernel.FormsProof
