module

public import Whitefoot.DescribeProof.Headers.Count
public import Whitefoot.StateProof.Bounds.Contents
public import Whitefoot.StateProof.Header.Binder

/-!
# The upper bound at an iteration's end (part L8, #2265)

The comparison is a plain fact. Its operands must read the actual integers,
even if the state names the upper endpoint by a read or folds it to a literal.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.ValueActs StateProof.HeaderBinder

variable {σ : StateSetting} {E S : State σ} {h : HeaderInfo} {b : Counted} {a : ArrivalAt σ} {v : SValuation}

theorem CountStep.less (step : CountStep E S h b) (laws : StateLaws σ) (wf : S.WellFormed = true)
    (covers : CoversUnder σ S a v) {bits bu : Nat} {sg su : Bool} {z zu : Int} {ru : String} {p : Place}
    (counter : contentIn (evalAll σ v S) b.value = some (.owned (.int bits sg z)))
    (name : S.names.lookup b.upper = some ru) (place : a.place ru = some p)
    (upper : a.store.get? p = some (.owned (.int bu su zu))) : z < zu := by
  obtain ⟨_, _, x, y, _, _, _, _, _, _, row, _, _, _, _, _, _, order⟩ := step.sum
  have args := StateProof.Bounds.kind_clause wf (node?_mem row).1
  dsimp only at args
  have member : b.value ∈ [x, y] := by
    rcases order with ⟨eq, _⟩ | ⟨eq, _⟩ <;> simp [eq]
  obtain ⟨m, mem, key, kind, is⟩ := isVal_mem (List.all_eq_true.1 (Bool.and_eq_true_iff.1 args).1 _ member)
  rw [← key] at counter
  have left := evalVal_node wf mem is counter a.entry a.store a.history
  rw [key] at left
  obtain ⟨r, ver, u, f, named, root, value, fact, plain, rel⟩ := step.bound
  obtain rfl := Option.some.inj (named.symm.trans name)
  obtain ⟨q, there, same, typed⟩ := plain_agrees covers (formal?_of_name named) root
  obtain rfl := Option.some.inj (there.symm.trans place)
  obtain ⟨ty, tyOf⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ root)))
  obtain ⟨n, hn, label, ⟨sv, val⟩, type, read⟩ := StateProof.Bounds.reads_value laws v wf
    (y := u) (p := []) (.inl ⟨rfl, value⟩) tyOf
  have written : contentIn (evalAll σ v S) n.name = some (.owned (.int bu su zu)) := by
    rw [label, read]
    exact Option.filter_eq_some_iff.2 ⟨same.symm.trans upper,
      inTypeRange_of_typedHeld (typed _ _ upper (tyOf.trans type))⟩
  have right := evalVal_termOf wf hn val written a.entry a.store a.history
  rw [label] at right
  obtain ⟨empty, none_⟩ := Bool.and_eq_true_iff.1 plain
  have holds := (covers.2.2.2.2 f fact (by rw [List.isEmpty_iff.1 empty]; rfl)).1
    (by unfold Fact.Selected; rw [Option.isNone_iff_eq_none.1 none_]; trivial)
  rw [rel] at holds
  simpa [Holds, evalRel, left, right, Val.ofOwned, Cmp.eval] using holds

end Kernel.DescribeProof.Headers
