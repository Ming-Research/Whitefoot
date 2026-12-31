module

import all Init.Data.String.Defs
public import Whitefoot.DescribeProof.Expressions.OperationRow
public import Whitefoot.StateProof.DomainAtom
public import Whitefoot.StateProof.Header.Kept

/-!
# What the counter check gives at a back edge (part L8, #2265)

The sum can have either operand first. The bound is a fact of the input
state, so its right operand uses that state's name for the endpoint.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

variable {σ : StateSetting} {E S : State σ} {h : HeaderInfo} {nexts : List (State σ)} {b : Counted}

structure CountStep (E S : State σ) (h : HeaderInfo) (b : Counted) : Prop where
  sum : ∃ ver sum x y nv ns tv ts, S.rootVer b.root = some ver ∧
    S.node? ver = some ⟨nv, .ver (.value sum), tv⟩ ∧
    S.node? sum = some ⟨ns, .val (.row "+" [x, y]), ts⟩ ∧
    ∃ one n bits sg ty, S.node? one = some ⟨n, .val (.lit (.int bits sg 1)), ty⟩ ∧
      ((x = b.value ∧ y = one) ∨ (y = b.value ∧ x = one))
  bound : ∃ ru vu u f, S.names.lookup b.upper = some ru ∧ S.rootVer ru = some vu ∧
    S.valueOf vu = some u ∧ f ∈ S.facts ∧ f.plain = true ∧
    f.stated = .rel (.cmp .lt (.name b.value) (S.termOf u))
  endpoints : ∀ w ∈ h.writes, some w.1 ≠ E.names.lookup b.lower ∧ some w.1 ≠ E.names.lookup b.upper

theorem count_step (kept : h.keptByNexts E nexts = true) (next : S ∈ nexts) (counted : h.counted = some b) :
    CountStep E S h b := by
  have edge := List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next
  have counts := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 edge).1).1).1
  unfold HeaderInfo.countsIn at counts
  rw [counted, Option.all_some, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at counts
  obtain ⟨⟨⟨sum, bound⟩, _⟩, endpoints⟩ := counts
  constructor
  · split at sum
    · next nv s tv version =>
      obtain ⟨ver, root, node⟩ := Option.bind_eq_some_iff.1 version
      split at sum
      · next ns row x y ts rowNode =>
        obtain ⟨op, args⟩ := Bool.and_eq_true_iff.1 sum
        obtain rfl := beq_iff_eq.1 op
        refine ⟨ver, s, x, y, nv, ns, tv, ts, root, node, rowNode, ?_⟩
        rcases Bool.or_eq_true_iff.1 args with left | right
        · obtain ⟨same, one⟩ := Bool.and_eq_true_iff.1 left
          dsimp only at one
          split at one
          · next n bits sg z ty lit =>
            obtain rfl := beq_iff_eq.1 one
            exact ⟨y, n, bits, sg, ty, lit, .inl ⟨beq_iff_eq.1 same, rfl⟩⟩
          · cases one
        · obtain ⟨same, one⟩ := Bool.and_eq_true_iff.1 right
          dsimp only at one
          split at one
          · next n bits sg z ty lit =>
            obtain rfl := beq_iff_eq.1 one
            exact ⟨x, n, bits, sg, ty, lit, .inr ⟨beq_iff_eq.1 same, rfl⟩⟩
          · cases one
      · cases sum
    · cases sum
  · obtain ⟨u, has, fact⟩ := (Option.any_eq_true ..).1 bound
    obtain ⟨vu, root, value⟩ := Option.bind_eq_some_iff.1 has
    obtain ⟨ru, name, ver⟩ := Option.bind_eq_some_iff.1 root
    obtain ⟨f, mem, holds⟩ := List.any_eq_true.1 fact
    obtain ⟨plain, statement⟩ := Bool.and_eq_true_iff.1 holds
    refine ⟨ru, vu, u, f, name, ver, value, mem, plain, ?_⟩
    split at statement
    · next x t eq =>
      obtain ⟨same, term⟩ := Bool.and_eq_true_iff.1 statement
      rw [eq, beq_iff_eq.1 same, rel_term_beq_eq _ _ term]
    · cases statement
  · intro w mem
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 endpoints w mem)
    exact ⟨Ne.symm (bne_iff_ne.1 lo), Ne.symm (bne_iff_ne.1 hi)⟩

open StateProof StateProof.Growing

/-- Successful integer addition identifies both operands and the exact result. -/
theorem added {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reading : StateReading src prm sp bound) {ws : List Owned} {z : Owned} (result : σ.apply "+" ws = some z) :
    ∃ t : IntTy, ∃ x y, ws = [t.val x, t.val y] ∧ z = t.val (x + y) := by
  change σ.apply (rowKeyOf "+" []) ws = some z at result
  rw [reading.operation, count_parts, reading.table "+" [] _ .add spell_add] at result
  unfold tableOperation at result
  rw [spell_add] at result
  have computed : Op.apply .add [] ws = some z := by
    change (match Op.apply .add [] ws, Op.domainAt .add [] ws with
      | some v, _ => (Except.ok v : Except String Owned)
      | none, some false => .error (domainFailureText "+")
      | none, _ => .error s!"no row of {"+"} takes these operands").toOption = some z at result
    cases eq : Op.apply .add [] ws with
    | some v => rw [eq] at result; exact result
    | none => rw [eq] at result; split at result <;> contradiction
  rw [Op.apply_single rows_add] at computed
  unfold ScalarRow.eval at computed
  cases eq : rowAdd.decode .add [] ws with
  | none => rw [eq] at computed; cases computed
  | some d =>
    obtain ⟨t, x, y⟩ := d
    have args := int2?_some (t := t) (x := x) (y := y) (vs := ws) eq
    refine ⟨t, x, y, args.1, ?_⟩
    rw [eq] at computed
    dsimp only at computed
    split at computed
    · exact (Option.some.inj computed).symm
    · cases computed

theorem node_result (wf : S.WellFormed = true) (v : SValuation) {x : String} {n : SNode σ}
    (node : S.node? x = some n) :
    contentIn (evalAll σ v S) x = evalNode σ v (evalAll σ v S) S.tyOf n := by
  rw [← (node?_mem node).2]
  exact node_content wf v (node?_mem node).1

/-- A present value of the counter's version forces a successful addition.
The literal's width and sign then agree with the other operand's. -/
theorem CountStep.increment {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (step : CountStep E S h b) (reading : StateReading src prm sp bound)
    (wf : S.WellFormed = true) (v : SValuation) {ver : String} {result : Held}
    (root : S.rootVer b.root = some ver) (has : contentIn (evalAll σ v S) ver = some result) :
    ∃ t : IntTy, ∃ z, contentIn (evalAll σ v S) b.value = some (.owned (t.val z)) ∧
      result = .owned (t.val (z + 1)) := by
  obtain ⟨ver', sum, x, y, nv, ns, tv, ts, root', node, row, one, n, bits, sg, ty, lit, order⟩ := step.sum
  obtain rfl := Option.some.inj (root.symm.trans root')
  rw [node_result wf v node] at has
  change contentIn (evalAll σ v S) sum = some result at has
  rw [node_result wf v row, evalNode_val (sv := .row "+" [x, y]) rfl] at has
  have raw := filter_some_eq has
  change (([x, y].mapM (operandValue σ (evalAll σ v S) S.tyOf)).bind (σ.apply "+")).map Held.owned = some result at raw
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.1 raw
  obtain ⟨ws, operands, applied⟩ := Option.bind_eq_some_iff.1 computed
  obtain ⟨t, i, j, rfl, rfl⟩ := added reading applied
  obtain ⟨a, rest, eq, left, more⟩ := DomainAtom.mapM_cons_some (operandValues_some _ _ operands).1
  cases eq
  obtain ⟨c, tail, eq, right, _⟩ := DomainAtom.mapM_cons_some more
  cases eq
  have literal : ∀ k, contentValue (evalAll σ v S) one = some (t.val k) → k = 1 := by
    intro k atOne
    have value := contentValue_some atOne
    rw [node_result wf v lit, evalNode_val (sv := .lit (.int bits sg 1)) rfl] at value
    have same : some (Held.owned (.int bits sg 1)) = some (.owned (t.val k)) := filter_some_eq value
    exact (Owned.int.inj (Held.owned.inj (Option.some.inj same))).2.2.symm
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [literal j right]
    exact ⟨t, i, contentValue_some left, rfl⟩
  · rw [literal i left, Int.add_comm]
    exact ⟨t, j, contentValue_some right, rfl⟩

end Kernel.DescribeProof.Headers
