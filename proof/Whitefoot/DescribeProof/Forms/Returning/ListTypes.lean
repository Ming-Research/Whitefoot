import Whitefoot.DescribeProof.Forms.Returning.Lists

/-!
# Field types and the slots of a returned list (#2124)

The declaration gives the field at each result ordinal. The passing
equations give its type to the expression at that ordinal. At phase 17
the occupied list slots supply the contents of these expressions.
-/

namespace Kernel.FormsProof

open DescribeProof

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

/-- Pair the earlier slots with the source expressions. The input about
each name concerns its node and its type, independent of the concrete
store that supplies the list to the row. -/
theorem Here.list_packed (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (phase : f.point.phase = 17) (kind : s0.stmt.prod = "return_stmt") {es : List Tree}
    (exprs : s0.stmt.kids.filter (·.prod == "expr") = es) (many : es.length ≠ 1)
    (nodes : ∀ (i : Nat) e, es[i]? = some e → ∃ x, (listNames (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)[i]? = some x ∧
      SlotValue st0 inputs x ∧ st0.tyOf (st0.canon x) = (R.stateParams src).exprTy fn f.point.pos e)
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
    obtain ⟨x, name, node, type⟩ := nodes i e here
    obtain ⟨v, hold, covers⟩ := h.admits
    obtain ⟨_, _, _, typed⟩ := node v hold
    exact typed _ t (h.list_content phase kind name (got i w get) v hold covers) (type.trans ty)
  obtain ⟨ts, field, each⟩ := field_values (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    d.resultTy es fn.results ws len results fields fits
  have packed := reads.types.lists fn h.mem (by omega) d ts ws found field each
  rwa [pack_many (ws := ws) (by omega)] at packed

end Kernel.FormsProof
