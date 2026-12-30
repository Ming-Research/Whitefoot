import Whitefoot.SafetyProof.LaunchBindings

namespace Kernel.MemberEntry
open Creation

private theorem unrelated (t : History) (s o : StrandId) (act : ActId)
    (args : List (String × Held)) (root : Root)
    (other : ∀ x ∈ args.map Prod.fst, Root.binding act x ≠ root) :
    lastBind (appendEvents t s o (bindEvents act args)) root = lastBind t root := by
  induction args generalizing t with
  | nil => simp [bindEvents]
  | cons a as ih =>
    obtain ⟨x,v⟩ := a
    have ne := other x (by simp)
    have tail := ih (other := fun y mem => other y (by simp [mem]))
    cases ht : v.targets with
    | none =>
      rw [show bindEvents act ((x,v)::as) = bindEvents act as by simp [bindEvents, ht]]
      exact tail _
    | some ts =>
      rw [show bindEvents act ((x,v)::as) =
        .refBind (.binding act x) ts v.support :: bindEvents act as by simp [bindEvents, ht],
        append_cons, tail, last_push]
      simp [ne]

theorem finalBindingAt (t : History) (s o : StrandId) (act : ActId)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (ts : List Place) (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    lastBind (appendEvents t s o (bindEvents act (prior ++ (x,v)::rest)))
      (.binding act x) = some ((appendEvents t s o (bindEvents act prior)).size, ts, v.support) := by
  have splitArgs : bindEvents act (prior ++ (x,v)::rest) =
      bindEvents act prior ++ .refBind (.binding act x) ts v.support :: bindEvents act rest := by
    simp [bindEvents, targets]
  rw [splitArgs, append_more, append_cons, unrelated, last_push]
  · simp
  · intro y mem eq
    cases eq
    exact last mem

theorem finalBinding (t : History) (s o : StrandId) (act : ActId)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (ts : List Place) (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    ∃ i, lastBind (appendEvents t s o (bindEvents act (prior ++ (x,v)::rest)))
      (.binding act x) = some (i, ts, v.support) :=
  ⟨_, finalBindingAt t s o act prior x v rest ts targets last⟩

variable {P : Type}

private theorem nextRecord (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (pt : P) (args : List (String × Held)) (on : m.record = true) :
    let n := startNext m s o site cs r k pt args
    let a := (startBase m s o site cs r k pt args).originOf s
    let z := o ++ [(m.counts o).started]
    n.record = true ∧ n.trace = appendEvents (m.trace.push ⟨s, .start z, a, false⟩) s a
      (bindEvents (z,0) args) := by
  unfold startNext
  rw [Machine.emit, ite_eq_left (show (startBase m s o site cs r k pt args).record = true from on)]
  refine ⟨on, ?_⟩
  exact append_cons _ _ _ _ _

theorem batchUnrelated (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (es : List (P × List (String × Held))) (on : m.record = true)
    (root : Root) (other : ∀ d, (m.counts o).started ≤ d → ∀ x, Root.binding (o ++ [d],0) x ≠ root) :
    lastBind (startMembers m s o site cs r k es).1.trace root = lastBind m.trace root := by
  induction es generalizing m k with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨pt, args⟩ := a
    obtain ⟨recOn, trace⟩ := nextRecord m s o site cs r k pt args on
    rw [startMembers_cons, ih _ _ recOn, trace, unrelated, last_push]
    · exact fun x _ => other _ (Nat.le_refl _) x
    · intro d le
      rw [StrandOrigins.startNext_counts] at le
      exact other d (Nat.le_of_succ_le le)

private theorem appendBound (t : History) (s o : StrandId) (ks : List EvKind) :
    t.size ≤ (appendEvents t s o ks).size := by
  induction ks generalizing t with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [append_cons]
    refine Nat.le_trans ?_ (ih _)
    simp

theorem batchLast (m : Machine P) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (k : Nat) (es : List (P × List (String × Held))) (on : m.record = true)
    (i : Nat) (pt : P) (prior : List (String × Held)) (x : String) (v : Held)
    (rest : List (String × Held)) (ts : List Place)
    (entry : es[i]? = some (pt, prior ++ (x,v)::rest))
    (targets : v.targets = some ts) (last : x ∉ rest.map Prod.fst) :
    ∃ n, m.trace.size ≤ n ∧ lastBind (startMembers m s o site cs r k es).1.trace
      (.binding (o ++ [(m.counts o).started + i],0) x) = some (n,ts,v.support) := by
  induction es generalizing m k i with
  | nil => simp at entry
  | cons a es ih =>
    obtain ⟨p, args⟩ := a
    rw [startMembers_cons]
    obtain ⟨recOn, trace⟩ := nextRecord m s o site cs r k p args on
    cases i with
    | zero =>
      cases entry
      rw [batchUnrelated _ _ _ _ _ _ _ _ recOn, trace]
      · refine ⟨_, ?_, finalBindingAt _ _ _ _ _ _ _ _ _ targets last⟩
        refine Nat.le_trans ?_ (appendBound _ _ _ _)
        simp
      · intro d le name
        rw [StrandOrigins.startNext_counts] at le
        have diff : d ≠ (m.counts o).started := by omega
        simp [diff]
    | succ i =>
      have h := ih _ (k+1) recOn i entry
      rw [StrandOrigins.startNext_counts, Nat.add_assoc, Nat.add_comm 1 i] at h
      obtain ⟨n, fresh, bound⟩ := h
      rw [trace] at fresh
      refine ⟨n, ?_, bound⟩
      refine Nat.le_trans ?_ fresh
      refine Nat.le_trans ?_ (appendBound _ _ _ _)
      simp

#print axioms finalBindingAt
#print axioms finalBinding
#print axioms batchUnrelated
#print axioms batchLast

end Kernel.MemberEntry
