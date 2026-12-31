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

/-- Move an existing comparison to the suffix read inside a window.
A lookup still compares admission at its index, not the whole length. -/
theorem part_inside {x y : Option Owned} {part : ObservedPart} {base tail : Path}
    (same : partAlike x y part = true) (path : part.path = base ++ tail) :
    partAlike (x.bind (·.at? base)) (y.bind (·.at? base)) { part with path := tail } = true := by
  have reads := alike_of_partAlike same
  apply part_alike
  refine ⟨?_, ?_, ?_⟩
  · intro q pre proper
    have along : base ++ q <+: part.path := by
      obtain ⟨rest, eq⟩ := pre
      exact ⟨rest, by rw [path, List.append_assoc, eq]⟩
    have shape := reads.1 _ along (by
      intro lookup eq
      rw [path] at eq
      exact proper lookup (List.append_cancel_left eq))
    unfold shapeAt at shape
    rw [at_append, at_append] at shape
    exact shape
  · intro none value
    have eq := reads.2.1 none value
    rw [path, at_append, at_append] at eq
    exact eq
  · intro z mark lookup
    have eq := reads.2.2 z mark lookup
    rw [path, at_append, at_append] at eq
    exact eq

end Kernel.DescribeProof.Returns
