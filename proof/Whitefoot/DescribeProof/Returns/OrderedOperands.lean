import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.DescribeProof.Returns.WholeInputs

/-! # Table operands in the order of the actual parameters -/

namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {s : Store} {params : List (RootEntry σ.toRelSetting)}

private def toTarget (st : State σ) (r : String) (t : RefTarget) : Option TableTarget :=
  (st.rootVer t.root).map fun before =>
    ⟨t, st.writeSource (st.locationsOf t) t.root r, before⟩

private theorem selected_targets (st : State σ) (r : String) (v : SValuation)
    (ts : List RefTarget) :
    ((ts.filterMap (toTarget st r)).filter fun u => u.target.selected v (evalAll σ v st)) =
      (ts.filter (RefTarget.selected v (evalAll σ v st))).filterMap (toTarget st r) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold toTarget at ih ⊢
    cases root : st.rootVer t.root <;> cases pick : t.selected v (evalAll σ v st) <;>
      simp [root, pick, ih]

/-- At a reference keep the original selection witness. It identifies
the captured argument even if the table operand cannot be evaluated. -/
inductive OrderedOperands (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) :
    List TableOperand → List (RootEntry σ.toRelSetting) → Prop where
  | nil : OrderedOperands σ st v s [] []
  | value {args params x w} {e : RootEntry σ.toRelSetting}
      (held : e.held = .owned w) (ty : st.tyOf x = some e.ty)
      (read : contentValue (evalAll σ v st) x = some w)
      (rest : OrderedOperands σ st v s args params) :
      OrderedOperands σ st v s (.value x :: args) (e :: params)
  | ref {args params ty} {ts : List TableTarget} {t : TableTarget} {e : RootEntry σ.toRelSetting}
      (only : (ts.filter fun u => u.target.selected v (evalAll σ v st)) = [t])
      (read : contentIn (evalAll σ v st) t.src.ref = some e.held)
      (typed : st.tyOf t.src.ref = some e.ty) (refers : σ.referent e.ty = some ty)
      (target : targetAt σ st v s t.target e.held ty = true)
      (rest : OrderedOperands σ st v s args params) :
      OrderedOperands σ st v s (.ref ts :: args) (e :: params)

theorem ordered_operands (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v s r e.held ty ∧ TargetKept σ st v r) (op : String) :
    OrderedOperands σ st v s (tableCall st info op).operands params := by
  have h := CallReads.formed_of formed
  have names : params.map (·.name) = info.contract.params := by
    have first := congrArg (List.map Prod.fst) args.1
    rw [List.map_map, h.params] at first
    exact first
  have each := args.2.2
  clear args
  unfold tableCall
  rw [← names]
  clear names
  induction params with
  | nil => exact .nil
  | cons e es ih =>
    have tail := ih (fun a ha => initial a (List.mem_cons_of_mem _ ha))
      (fun a ha => each a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons, List.filterMap_cons]
    rcases (each e List.mem_cons_self).2 with
      ⟨x, w, val, held, read, ty⟩ | ⟨r, ty, ref, read, typed, refers, _⟩
    · have none : info.refs.lookup e.name = none := by
        cases lookup : info.refs.lookup e.name with
        | none => rfl
        | some r =>
          exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup _ lookup, rfl⟩)
            (CallReads.nodup_apart h.keys e.name (List.mem_map.mpr ⟨_, mem_of_lookup _ val, rfl⟩))
      rw [none]
      simp only [val, Option.map_some]
      exact .value held ty (by simp [contentValue, read, held]) tail
    · obtain ⟨t, only, target⟩ := (initial e List.mem_cons_self r ty ref refers).1
      have canon := Growing.canon_of_has well (has_of_tyOf typed)
      obtain ⟨_, before, _, _, ver, _, _, _⟩ := sourceAt_of_targetAt
        (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf) target
        (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
      rw [ref]
      refine .ref (t := ⟨t, st.writeSource (st.locationsOf t) t.root (st.canon r), before⟩)
        ?_ ?_ ?_ refers target tail
      · change (((st.targetsOf st.nodes.length (st.canon r)).filterMap (toTarget st (st.canon r))).filter
          fun u => u.target.selected v (evalAll σ v st)) = _
        rw [selected_targets, CallReads.targetsOf_canon canon, only]
        simp [toTarget, ver]
      · change contentIn _ (st.canon (st.canon r)) = _
        rw [canon, read]
      · change st.tyOf (st.canon (st.canon r)) = _
        rw [canon, typed]

theorem OrderedOperands.unique {args : List TableOperand}
    (inputs : OrderedOperands σ st v s args params) :
    args.all (TableOperand.picksOne v (evalAll σ v st)) = true := by
  induction inputs with
  | nil => rfl
  | value _ _ _ _ ih => simp [TableOperand.picksOne, ih]
  | ref only _ _ _ _ _ ih => simp [TableOperand.picksOne, only, ih]

end Kernel.DescribeProof.Returns
