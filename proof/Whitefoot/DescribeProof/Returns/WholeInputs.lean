module

public import Whitefoot.DescribeProof.Returns.WindowEvaluation

/-! # Value arguments, whole observations and ranges at a table call -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {v : SValuation} {memo : List (String × Option Held)}
  {tyOf : String → Option σ.Ty} {s : Store}

/-- Unselected targets cannot intercept the lookup of a selected window. -/
theorem selected_operand (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (ts : List TableTarget) :
    TableOperand.operand σ v memo tyOf (.ref ts) =
      (ts.filter fun t => t.target.selected v memo).findSome? (TableTarget.operand σ v memo tyOf) := by
  simp only [TableOperand.operand]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases pick : t.target.selected v memo with
    | true => simp only [List.filter_cons, pick, ↓reduceIte, List.findSome?_cons, ih]
    | false =>
      have miss : t.operand σ v memo tyOf = none := by
        simp [TableTarget.operand, TableTarget.place, pick]
      simp [pick, miss, ih]

/-- A range can be selected, but no target in that operand names a
single owned value. This also covers a range of length one. -/
theorem range_operand (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) {ts : List TableTarget} {base : RunBase} {ps ks : List Place}
    (captured : ∀ t ∈ ts.filter (fun u => u.target.selected v memo), contentIn memo t.src.ref = some (.range base ps ks)) :
    TableOperand.operand σ v memo tyOf (.ref ts) = none := by
  rw [selected_operand]
  apply List.findSome?_eq_none_iff.mpr
  intro t mem
  simp [TableTarget.operand, TableTarget.place, captured t mem]

/-- Whole agreement is needed at the chosen subvalue only. The
enclosing root's other fields can differ from the machine's. -/
inductive WholeInputs (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (s : Store) :
    List TableOperand → List (RootEntry σ.toRelSetting) → Prop where
  | nil : WholeInputs σ v memo tyOf s [] []
  | value {args params x w} {e : RootEntry σ.toRelSetting}
      (held : e.held = .owned w) (ty : tyOf x = some e.ty) (read : contentValue memo x = some w)
      (rest : WholeInputs σ v memo tyOf s args params) :
      WholeInputs σ v memo tyOf s (.value x :: args) (e :: params)
  | ref {args params p ks q old} {ts : List TableTarget} {t : TableTarget} {e : RootEntry σ.toRelSetting}
      (held : e.held = .ref p ks)
      (only : (ts.filter fun u => u.target.selected v memo) = [t])
      (place : t.place v memo = some (p, q)) (ty : tyOf t.src.ref = some e.ty)
      (before : contentValue memo t.before = some old) (part : old.at? q = ownedAt s p)
      (rest : WholeInputs σ v memo tyOf s args params) :
      WholeInputs σ v memo tyOf s (.ref ts :: args) (e :: params)
  | range {args params base ps ks} {ts : List TableTarget} {e : RootEntry σ.toRelSetting}
      (held : e.held = .range base ps ks)
      (one : (ts.filter fun t => t.target.selected v memo).length ≤ 1)
      (captured : ∀ t ∈ ts.filter (fun u => u.target.selected v memo), contentIn memo t.src.ref = some (.range base ps ks))
      (rest : WholeInputs σ v memo tyOf s args params) :
      WholeInputs σ v memo tyOf s (.ref ts :: args) (e :: params)

variable {args : List TableOperand} {params : List (RootEntry σ.toRelSetting)}

theorem WholeInputs.read (inputs : WholeInputs σ v memo tyOf s args params) :
    args.mapM (TableOperand.operand σ v memo tyOf) = params.mapM (storeOperand σ s) ∧
    args.all (TableOperand.picksOne v memo) = true := by
  induction inputs with
  | nil => exact ⟨rfl, rfl⟩
  | value held ty read _ ih =>
    simp [List.mapM_cons, TableOperand.operand, storeOperand, held, ty, read,
      TableOperand.picksOne, ih.1, ih.2]
  | @ref _ _ p _ _ _ ts t e held only place ty before part _ ih =>
    have first : TableOperand.operand σ v memo tyOf (.ref ts) = storeOperand σ s e := by
      rw [selected_operand, only]
      cases referent : σ.referent e.ty <;>
        simp [List.findSome?_cons, TableTarget.operand, place, ty, before, part, storeOperand, held, referent]
      cases ownedAt s p <;> rfl
    rw [List.mapM_cons, List.mapM_cons, first, ih.1]
    simp [TableOperand.picksOne, only, ih.2]
  | range held one captured _ ih =>
    rw [List.mapM_cons, List.mapM_cons, range_operand σ v memo tyOf captured]
    simp [storeOperand, held, TableOperand.picksOne, one, ih.2]

theorem WholeInputs.gives {call : TableCall}
    (inputs : WholeInputs σ v memo tyOf s call.operands params) :
    call.gives σ v memo tyOf = storeGives σ call.op s params := by
  unfold TableCall.gives storeGives
  rw [inputs.read.1]

theorem WholeInputs.output {call : TableCall} {ws : List Owned} {r : Owned} {k : Nat}
    (inputs : WholeInputs σ v memo tyOf s call.operands params)
    (store : storeGives σ call.op s params = some (ws, r))
    (count : ws.length = (windowPlaces params).length) (inside : k < (windowPlaces params).length) :
    (call.gives σ v memo tyOf).any (fun g => (g.1[k]?).isSome) = true := by
  rw [inputs.gives, store]
  rw [← count] at inside
  change ws[k]?.isSome = true
  rw [List.getElem?_eq_getElem inside]
  rfl

/-- For growth and front operations the selected reference needs
a successful version output. A construction with a range instead
uses only uniqueness and the selected target's bounds. -/
theorem WholeInputs.not_lacking {call : TableCall} {k : Nat} {t : TableTarget}
    (inputs : WholeInputs σ v memo tyOf s call.operands params)
    (bounds : t.target.selected v memo = true →
      t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn memo))
        (contentIn memo t.src.ref) (tyOf t.src.ref) (tyOf t.before) (contentValue memo t.before) = true)
    (whole : t.target.selected v memo = true → σ.changesLess call.callee = true →
      ∃ p q ws r, t.place v memo = some (p, q) ∧ storeGives σ call.op s params = some (ws, r) ∧
        ws.length = (windowPlaces params).length ∧ k < (windowPlaces params).length) :
    call.lacks σ v memo tyOf k t = false := by
  unfold TableCall.lacks
  cases selected : t.target.selected v memo with
  | false => rfl
  | true =>
    rw [inputs.read.2, bounds selected]
    cases less : σ.changesLess call.callee with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, place, store, count, inside⟩ := whole selected less
      rw [place, inputs.output store count inside]
      rfl

end Kernel.DescribeProof.Returns
