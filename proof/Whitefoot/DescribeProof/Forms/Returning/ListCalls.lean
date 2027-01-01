module

public import Whitefoot.DescribeProof.Forms.Returning.Stages
public import Whitefoot.DescribeProof.Forms.ListValues

/-!
# The call of a list item before and after its operands are held (#2124)

A stage that reads held operands evaluates the item with other operands.
The callee is the one the item states, so the rewritten expression calls a
declared function exactly when the item does (`ValueRow.declared_same`). A
stage whose value enters a function has an edge, so the declaration of that
function is known (`called_declared`).
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {e : Tree}

private theorem undeclared_kids (none_ : ∀ ck, e.kids ≠ [.node "call" ck]) : declaredCall? prm sp src caller e = none := by
  have call : callOf prm src e = none := by
    unfold callOf
    split
    · next ck kids => exact absurd kids (none_ ck)
    · rfl
  have instance_ : instanceOf? prm src caller none e = none := by
    unfold instanceOf?
    split
    · next ck kids => exact absurd kids (none_ ck)
    · rfl
  unfold declaredCall?
  rw [call, instance_]
  dsimp only
  split
  · next ck kids => exact absurd kids (none_ ck)
  · rfl

/-- Whether a call has a declaration, by its markers and its callee. -/
private theorem declared_form {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    (declaredCall? prm sp src caller e).isSome =
      (!(hasLeaf ck "musttail") && !(hasLeaf ck "spawn") &&
        match resolveCall prm src (.node "call" ck) with
        | .function name => ((src.fn? name).bind fun g => sp.declared g.name).isSome
        | .external _ => ((instanceAt prm caller (.node "call" ck)).bind fun t => sp.declared t.name).isSome
        | .operation row => (sp.declared row).isSome
        | _ => false) := by
  cases tail : hasLeaf ck "musttail" <;> cases spawned : hasLeaf ck "spawn" <;>
    cases callee : resolveCall prm src (.node "call" ck) with
    | function name =>
      cases found : src.fn? name <;> simp [declaredCall?, callOf, instanceOf?, kids, tail, spawned, callee, found]
    | external name =>
      cases inst : instanceAt prm caller (.node "call" ck) <;>
        simp [declaredCall?, callOf, instanceOf?, kids, tail, spawned, callee, inst]
    | _ => simp [declaredCall?, callOf, instanceOf?, kids, tail, spawned, callee]

/-- Other operands leave the declared function an expression calls. -/
theorem operands_declared (prod : e.prod = "expr") {ops : List Tree} (atoms : ∀ o ∈ ops, o.prod = "atom") :
    (declaredCall? prm sp src caller (withOperands e ops)).isSome = (declaredCall? prm sp src caller e).isSome := by
  by_cases is : ∃ ck, e.kids = [.node "call" ck]
  · obtain ⟨ck, kids⟩ := is
    have replaced : (withOperands e ops).kids = [.node "call" (ck.map (withArguments ops))] := by
      unfold withOperands
      rw [kids]
      rfl
    have callee : (ck.map (withArguments ops)).find? (·.prod == "callee") = ck.find? (·.prod == "callee") := by
      rw [List.find?_map]
      have same : ((fun k : Tree => k.prod == "callee") ∘ withArguments ops) = fun k => k.prod == "callee" := by
        funext k
        simp only [Function.comp, withArguments_prod]
      rw [same]
      cases found : ck.find? (·.prod == "callee") with
      | none => rfl
      | some k =>
        have is : k.prod = "callee" := eq_of_beq (by have h := List.find?_some found; exact h)
        simp [withArguments, is]
    have same : SourceStarts.SameCall (ck.map (withArguments ops)) ck := ⟨call_leaf ops ck "spawn", callee⟩
    rw [declared_form kids, declared_form replaced, call_leaf, call_leaf, call_resolved, same.target]
  · have before : ∀ ck, e.kids ≠ [.node "call" ck] := fun ck kids => is ⟨ck, kids⟩
    have after : ∀ ck, (withOperands e ops).kids ≠ [.node "call" ck] := fun ck kids => by
      obtain ⟨ck', eq, _⟩ := withOperands_call prod atoms kids
      exact before ck' eq
    rw [undeclared_kids before, undeclared_kids after]

variable {fn : SourceFn} {pt : SourcePt} {s0 value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {rd : ActReads σ} {written : Tree → Tree} {gone : List String}

/-- The value a stage evaluates calls a declared function when its item does. -/
theorem ValueRow.declared_same
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e i second stmt rd written value gone)
    (W : RootTypes.Written e) :
    (declaredCall? prm sp src caller value).isSome = (declaredCall? prm sp src caller e).isSome := by
  cases form with
  | direct => rfl
  | held move moves later =>
    have kids : RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [W.prod])
    obtain ⟨ops, shape, _, _, _, atoms, _⟩ := moved_written moves kids.rows W
    have moved : RowKids (withOperands e ops) move.stmt := by
      rw [shape]
      refine kids.moved W.prod fun c eq => ?_
      rw [eq]
      exact withOperands_one c ops
    rw [moved.rows]
    exact operands_declared W.prod atoms

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

/-- The item of a stage is written in the source. -/
theorem item_written (here : Here R program m prior s f strand fn s0 st0 inputs) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) : RootTypes.Written e := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) stageAt
  have mem := List.mem_of_getElem? item
  rw [← exprs] at mem
  exact row_written (root_of (stmt_derived reads here.mem here.stands))
    (show e ∈ rowExprs s0.stmt by simp only [rowExprs, ret]; exact mem)

/-- A stage without a declaration for the function it enters would have no
edge. -/
theorem called_declared {rd : ActReads (R.setting program)}
    (here : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e i second stmt rd written value gone)
    (calls : (callOf (R.params program) (R.source program) value).isSome = true ∨
      (instanceOf? (R.params program) (R.source program) f.point.fn none value).isSome = true) :
    ∃ dc, declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value = some dc := by
  have enters : ¬ (callOf (R.params program) (R.source program) value = none ∧
      instanceOf? (R.params program) (R.source program) f.point.fn none value = none) := by
    rintro ⟨call, instance_⟩
    rw [call, instance_] at calls
    rcases calls with bad | bad <;> simp at bad
  cases undeclared : declaredCall? (R.params program) (R.stateParams program) (R.source program) fn.name value with
  | some dc => exact ⟨dc, rfl⟩
  | none =>
    exfalso
    cases object : objectOf (R.params program) (R.source program) value with
    | some x => exact enters (object_only (op := x.1) (as := x.2) object f.point.fn)
    | none =>
      have nonempty := (here.listed accepts reads).1
      have edges : symEdgesOf (R.params program) (R.stateParams program) (R.source program) fn f.point =
          listEdges (R.params program) (R.stateParams program) (R.source program) fn f.point
            (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
            (s0.stmt.tokens.length * 4 + 8) es i second := by
        unfold symEdgesOf
        simp only [here.stands, ← here.named, stageAt]
        rfl
      rw [edges] at nonempty
      obtain ⟨edge, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
      unfold listEdges at mem
      cases form with
      | direct none_ =>
        simp only [item, listedItem, none_, undeclared, object] at mem
        split at mem
        · next gives => exact enters ⟨FormsProof.no_call gives, no_instance gives f.point.fn none⟩
        · cases mem
      | held move moves later =>
        simp only [item, listedItem, moves, later, ↓reduceIte, ListedItem.evaluated, undeclared, object] at mem
        split at mem
        · next gives => exact enters ⟨FormsProof.no_call gives, no_instance gives f.point.fn none⟩
        · cases mem

end Kernel.FormsProof.ListStage
