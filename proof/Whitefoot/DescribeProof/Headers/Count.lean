import Whitefoot.DescribeProof.Headers.Back
import Whitefoot.StateProof.Header.Kept

/-!
# What the counter check gives at a back edge (part L8, #2265)

The sum can have either operand first. The bound is a fact of the input
state, so its right operand uses that state's name for the endpoint.
-/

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
          split at one
          · next n bits sg z ty lit =>
            obtain rfl := beq_iff_eq.1 one
            exact ⟨y, n, bits, sg, ty, lit, .inl ⟨beq_iff_eq.1 same, rfl⟩⟩
          · cases one
        · obtain ⟨same, one⟩ := Bool.and_eq_true_iff.1 right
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

end Kernel.DescribeProof.Headers
