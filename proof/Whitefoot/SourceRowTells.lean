module

public import Whitefoot.StatementRow

/-!
# The accesses of the row at a source point (GRAM-13, WIN-3)

The row at a point of a function is that of its statement, but for a statement
that moves a part, which first holds its operands' values, and a return of a
list with a call, which takes its expressions one by one. Each of these rows
evaluates the same parts, so `P` admits every access of the row at the point
where it admits what those parts evaluate (`PointTells.row`).
-/

@[expose] public section


namespace Kernel.RowRuns

/-- What the first row of a statement that moves a part evaluates: the atoms it
holds, each written to a binding of its own. Such a write changes nothing that
the evaluation of the next asks of the store. -/
structure HoldTells (Q : Type) (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop)
    (prm : RowParams) (src : Source) (act : ActId) (pos : SPos) (scope : List (String × String)) (fuel : Nat)
    (m : PartMove) : Prop where
  atoms : ∀ h ∈ m.held, AtomTells Q I N V P prm src act scope fuel h.2
  own : ∀ h ∈ m.held, ∀ b u, P ⟨b, Place.binding act (binderName h.1 pos), u⟩
  kept : ∀ h ∈ m.held, ∀ u v t, I u → u.put (N (Place.binding act (binderName h.1 pos))) v = some t → I t

/-- What the rows at a position evaluate. -/
structure PointTells (Q : Type) (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop)
    (prm : RowParams) (src : Source) (act : ActId) (f : SourceFn) (pt : SourcePt) (pi : PosInfo) : Prop where
  kind : pi.stmt.prod ∈ rowKinds
  whole : listStage? prm src pt.fn pi.stmt pt.phase = none → partMove? pi.scope pi.stmt = none →
    StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt
  hold : listStage? prm src pt.fn pi.stmt pt.phase = none → ∀ m, partMove? pi.scope pi.stmt = some m →
    HoldTells Q I N V P prm src act pt.pos pi.scope pi.fuel m
  second : listStage? prm src pt.fn pi.stmt pt.phase = none → ∀ m, partMove? pi.scope pi.stmt = some m →
    StmtTells Q I N V P prm src act f.body pt.fn pt.pos (m.names pt.pos ++ pi.scope) pi.fuel m.stmt
  slot : ∀ i b u, P ⟨b, listSlot act i, u⟩
  one : ∀ es i second e, listStage? prm src pt.fn pi.stmt pt.phase = some (es, i, second) → es[i]? = some e →
    partMove? pi.scope (.node "return_stmt" [e]) = none → ExprTells Q I N V P prm src act pi.scope pi.fuel e
  first : ∀ es i second e, listStage? prm src pt.fn pi.stmt pt.phase = some (es, i, second) → es[i]? = some e →
    ∀ m, partMove? pi.scope (.node "return_stmt" [e]) = some m →
      HoldTells Q I N V P prm src act pt.pos pi.scope pi.fuel m ∧
      ExprTells Q I N V P prm src act (m.names pt.pos ++ pi.scope) pi.fuel ((rowExprs m.stmt).headD e)

section Rows

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop}
  {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat} {s : Store}
  {mk : SourcePt → List Passed → Q} {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}

theorem hold_all {pos : SPos} {hs : List (String × Tree)} {next : Row Q}
    (atoms : ∀ h ∈ hs, AtomTells Q I N V P prm src act scope fuel h.2)
    (own : ∀ h ∈ hs, ∀ b u, P ⟨b, Place.binding act (binderName h.1 pos), u⟩)
    (kept : ∀ h ∈ hs, ∀ u v t, I u → u.put (N (Place.binding act (binderName h.1 pos))) v = some t → I t)
    (rest : ∀ t, Follows I N V P next t Ended) :
    Follows I N V P (holdAll prm src act scope fuel pos hs next) s Ended := by
  induction hs generalizing s with
  | nil => exact rest _
  | cons h hs ih =>
    obtain ⟨x, a⟩ := h
    rw [holdAll]
    refine atoms (x, a) List.mem_cons_self _ _ fun _ _ =>
      .write (own (x, a) List.mem_cons_self _ _) (fun t => kept (x, a) List.mem_cons_self _ _ t) fun _ _ => ?_
    exact ih (fun h mem => atoms h (List.mem_cons_of_mem _ mem)) (fun h mem => own h (List.mem_cons_of_mem _ mem))
      fun h mem => kept h (List.mem_cons_of_mem _ mem)

theorem HoldTells.row {m : PartMove} {second : Nat}
    (h : HoldTells Q I N V P prm src act pt.pos pi.scope pi.fuel m) :
    Follows I N V P (holdRow mk prm src pt act pi m second) s Ended := by
  unfold holdRow
  split
  · exact .stop
  · exact hold_all h.atoms h.own h.kept fun _ => finished

theorem list_value {i : Nat} {next : Q} {e : Tree} (h : ExprTells Q I N V P prm src act scope fuel e)
    (slot : ∀ b u, P ⟨b, listSlot act i, u⟩) :
    Follows I N V P (match callOf prm src e with
      | some (g, as) => callRow mk prm src act scope fuel g as [listSlot act i] (some next)
      | none =>
        match instanceOf? prm src pt.fn none e with
        | some (t, as) => targetRow mk prm src act scope fuel t as (listSlot act i) (some next)
        | none =>
          match objectOf prm src e with
          | some (op, [a]) => withAtom prm src act scope fuel a fun h => op.apply h (listSlot act i) next
          | some _ => .outside "an object's creation or share with other than one argument"
          | none => withExpr prm src act scope fuel e fun h => .write (listSlot act i) h (.finish (.goto next))) s
      Ended := by
  split
  · rename_i is
    exact call_done fun a mem => h.args _ (call_operands is a mem)
  split
  · rename_i is
    exact target_done fun a mem => h.args _ (instance_operands is a mem)
  split
  · rename_i is
    exact .every (h.object _ is)
  · exact .stop
  · exact h.value _ _ fun _ _ => write_then slot fun _ => finished

/-- **Every access of the row at a source point is admitted**, where `P` admits
what the rows at the position evaluate. -/
theorem PointTells.row (h : PointTells Q I N V P prm src act f pt pi) (caller : pt.caller = none)
    (fn : src.fn? pt.fn = some f) (at_ : info f pt.pos = some pi) :
    Follows I N V P (sourceRowWith mk prm src info pt act) s Ended := by
  unfold sourceRowWith
  rw [caller, fn]
  dsimp only
  rw [at_]
  dsimp only
  cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
  | some r =>
    obtain ⟨es, i, second⟩ := r
    dsimp only
    unfold listRow
    cases here : es[i]? with
    | none => exact .stop
    | some e =>
      dsimp only
      cases moves : partMove? pi.scope (.node "return_stmt" [e]) with
      | none => exact list_value (h.one _ _ _ _ stage here moves) (h.slot i)
      | some m =>
        have ⟨hold, value⟩ := h.first _ _ _ _ stage here m moves
        dsimp only
        split
        · exact list_value value (h.slot i)
        · exact hold.row
  | none =>
    dsimp only
    cases moves : partMove? pi.scope pi.stmt with
    | none => exact (h.whole stage moves).row h.kind
    | some m =>
      dsimp only
      split
      · exact (h.hold stage m moves).row
      · refine StmtTells.row (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope })
          (pt := ⟨pt.fn, pt.pos, if pt.phase = afterPartMove then 0 else pt.phase, none⟩) (h.second stage m moves) ?_
        have same : m.stmt.prod = pi.stmt.prod := by
          unfold partMove? at moves
          split at moves
          · cases moves
          · cases moves
            rfl
        exact same ▸ h.kind

end Rows

#print axioms PointTells.row

end Kernel.RowRuns
