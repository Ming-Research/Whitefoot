module

public import Whitefoot.DescribeProof.Returns.Shown
public import Whitefoot.DescribeProof.Returns.WholeAgreement
public import Whitefoot.StateProof.Extend.Call

/-! # Reading a returned window through the caller's formal capture -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Extend StateProof.CallWrites StateProof.Iterations

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a : ArrivalAt σ} {op : String} {k : Nat} {t : TableTarget}

/-- Use the table's source root to find the capture. No hypothesis
about the state after the call is needed. -/
theorem window_root (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) (member : (k, t) ∈ (tableCall st info op).windows)
    {p : Place} (written : (t.src.root, p) ∈ callPlaces σ st info v a.store) :
    WindowRoot st a (callPlaces σ st info v a.store) t.src.root := by
  refine ⟨List.any_eq_true.mpr ⟨_, written, beq_self_eq_true _⟩, ?_⟩
  intro d formal
  obtain ⟨_, _, ver, _, _, before, eq⟩ := tableTarget_spec (windows_targets member)
  have root : t.src.root = t.target.root := congrArg (fun u : TableTarget => u.src.root) eq
  rw [root] at formal ⊢
  have mem : (t.target.root, ver) ∈ st.roots := mem_of_lookup _ before
  obtain ⟨_, _, agree⟩ := cov.2.2.2.1 _ mem
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty, parts⟩ := formalParts_of laws agree
  have capture := (formal_frame cov rooted mem formal parts).1
  exact ⟨c, ty, capture, by rw [before, Option.bind_some, parts.verTy]⟩

end Kernel.DescribeProof.Returns
