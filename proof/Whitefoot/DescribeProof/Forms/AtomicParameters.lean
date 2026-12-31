module

public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.RootTypes.Kept
public import Whitefoot.StateProof.Header.Iterations

/-!
# Parameters through a handle lookup (part L8, #2123)

An operand can consume a part and change the version of its root. The
root still has a version, its formal status is unchanged, and the node
that records its entry value is retained.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.Formed DescribeProof.RootTypes StateProof StateProof.Extend

variable {σ : StateSetting} {st : State σ}

private theorem operand_keeps (laws : StateLaws σ) (well : WF st) {act : Act σ}
    (formed : act.formedIn st = true) (operand : outsideOperand act = false) :
    (st.perform act).known = st.known ∧
      ∀ x, (st.perform act).rootTyOf x = st.rootTyOf x := by
  by_cases quiet : act.quiet = true
  · have same := (perform_quiet laws well act formed quiet).1
    exact ⟨same.known, rootTyOf_quiet well same⟩
  cases act with
  | write root path wk ver =>
    have fresh : st.fresh ver = true := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact formed.1.1.1.1.1
    exact ⟨write_known st root (path.canonical st.canon) (st.canonWrite wk) ver,
      rootTyOf_write well (root := root) (place := path.canonical st.canon) (wk := st.canonWrite wk)
        (Growing.fresh_parts fresh).1⟩
  | _ => first | exact absurd rfl quiet | cases operand

private theorem operand_rooted (laws : StateLaws σ) (well : WF st) {act : Act σ}
    (formed : act.formedIn st = true) (operand : outsideOperand act = false) (rooted : st.formalsRooted = true) :
    (st.perform act).formalsRooted = true := by
  obtain ⟨adds, wf⟩ := perform_addsWF laws well act formed
  obtain ⟨known, types⟩ := operand_keeps laws well formed operand
  have formals : ∀ x, (st.perform act).formal? x = st.formal? x := by
    intro x
    rw [Iterations.formal?_known wf.wellFormed, Iterations.formal?_known well.wellFormed, known]
  have roots := act_roots ((operand_one operand).rootless act List.mem_cons_self) st
  unfold State.formalsRooted at rooted ⊢
  refine List.all_eq_true.2 fun ⟨r, u⟩ mem => ?_
  obtain ⟨⟨r', old⟩, before, eq⟩ := roots (r, u) mem
  change r' = r at eq
  subst r'
  have prev := List.all_eq_true.1 rooted (r, old) before
  dsimp only at prev ⊢
  rw [formals]
  cases hd : st.formal? r with
  | none => rfl
  | some d =>
    rw [hd] at prev
    rw [Option.all_some] at prev ⊢
    refine List.all_eq_true.2 fun x hx => ?_
    have facts := List.all_eq_true.1 prev x hx
    simp only [Bool.and_eq_true] at facts ⊢
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 facts.1.1
    obtain ⟨ty, ht⟩ := Writes.version_typed well hv
    obtain ⟨v', hv', _⟩ := rootTyOf_ver ((types x).trans (rootTyOf_some hv ht))
    rw [formals, hv']
    exact ⟨⟨rfl, facts.1.2⟩, adds.kept.has facts.2⟩

/-- The walk makes no formal and ends none. -/
theorem operands_known (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {s : State σ},
    WF s → s.actsFormed acts = true → OperandActs acts → (s.applyAll acts).known = s.known
  | [], _, _, _, _ => rfl
  | act :: acts, s, well, formed, operands => by
    have both : (act.formedIn s && (s.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 both
    exact (operands_known laws (acts := acts) (perform_wf laws well one) rest
      (fun a mem => operands a (List.mem_cons_of_mem _ mem))).trans
        (operand_keeps laws well one (operands act List.mem_cons_self)).1

/-- Apply this to the walk of the handle and its final read. -/
theorem operands_rooted (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {s : State σ},
    WF s → s.actsFormed acts = true → OperandActs acts → s.formalsRooted = true →
      (s.applyAll acts).formalsRooted = true
  | [], _, _, _, _, rooted => rooted
  | act :: acts, s, well, formed, operands, rooted => by
    have both : (act.formedIn s && (s.perform act).actsFormed acts) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 both
    exact operands_rooted laws (acts := acts) (perform_wf laws well one) rest
      (fun a mem => operands a (List.mem_cons_of_mem _ mem))
      (operand_rooted laws well one (operands act List.mem_cons_self) rooted)

end Kernel.FormsProof
