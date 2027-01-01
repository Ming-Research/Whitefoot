module

public import Whitefoot.ThirdCaseProof.Frame

/-! The control of a row sees the same active bindings after the caller's
storage is restored. The host outcome is still the execution's own. -/

@[expose] public section

namespace Kernel.HeapCase

abbrev Point := CallPoint SourcePt

variable {start : EntryStart} {m n : M} {env : Env} {st : Strand Point} {f : Frame Point}
  {stack : List (Frame Point)} {acc : List Access} {eff es : List Effect}

def localControl (base : Nat) (m : M) (st : Strand Point) (f : Frame Point)
    (stack : List (Frame Point)) : Control Point → Bool
  | .goto _ | .scopeExit .. => true
  | .call .. => decide (base ≤ (m.counts f.origin).acts)
  | .ret vs =>
    st.id.isEmpty && decide (base ≤ f.act.2) &&
    (stack.isEmpty || (if !f.dests.isEmpty then
      (f.dests.map st.reached).zip (vs.map Held.owned) else []).all
        (fun x => localRoot base x.1.root))
  | .host _ _ false dest [] _ => localRoot base (st.reached dest).root
  | _ => false

theorem extend_strand (start : EntryStart) (m : M) (st : Strand Point) :
    (extend start m).setStrand st = extend start (m.setStrand st) := rfl

theorem extend_counts (start : EntryStart) (m : M) (o : StrandId) (c : Counts) :
    (extend start m).setCounts o c = extend start (m.setCounts o c) := rfl

theorem extend_ended (start : EntryStart) (m : M) (vs : List Held) :
    { extend start m with ended := some vs } = extend start { m with ended := some vs } := rfl

private theorem return_control (args : start.args = []) {vs : List Owned}
    (valid : localControl start.act.2 m st f stack (.ret vs) = true)
    (step : applyControl env m st f stack (.ret vs) acc eff = .next n es) :
    applyControl env (extend start m) st f stack (.ret vs) acc eff =
      .next (extend start n) es := by
  simp only [localControl, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨root, newer⟩, dest⟩ := valid
  have apart := apart_of_entry (a := f.act) args newer
  cases stack with
  | nil =>
    simp only [applyControl, root, List.isEmpty_nil, Bool.and_true, ↓reduceIte] at step ⊢
    split at step
    · cases step
    · rename_i no
      simp only [no, ↓reduceIte, extend_ended, extend_emit]
      cases step
      rfl
  | cons g rest =>
    simp only [List.isEmpty_cons, Bool.false_or] at dest
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, show (extend start m).store = retain start m.store from rfl,
      apart.held, apart.scope, extend_emit, apart.remove] at step ⊢
    split at step
    · cases step
    · rename_i joined
      split at step
      · cases step
      · rename_i count
        split at step
        · cases step
        · rename_i clean
          split at step
          · cases step
          · rename_i kept
            split at step
            · rename_i after wrote
              simp only [joined, count, clean, kept, ↓reduceIte, extend_pairs args dest wrote]
              cases step
              rfl
            · cases step

theorem extend_control (args : start.args = []) {ctl : Control Point}
    (valid : localControl start.act.2 m st f stack ctl = true)
    (step : applyControl env m st f stack ctl acc eff = .next n es) :
    applyControl env (extend start m) st f stack ctl acc eff = .next (extend start n) es := by
  have same : (extend start m).counts f.origin = m.counts f.origin := rfl
  cases ctl with
  | goto => cases step; rfl
  | call entry vs ds resume =>
    have apart := apart_of_entry (a := (f.origin, (m.counts f.origin).acts)) args
      (of_decide_eq_true valid)
    simp only [applyControl, same, show (extend start m).store = retain start m.store from rfl,
      apart.bind, extend_store, extend_emit, extend_counts, extend_strand] at step ⊢
    cases step
    rfl
  | ret vs => exact return_control args valid step
  | scopeExit ends rel next =>
    simp only [applyControl] at step ⊢
    split at step
    · rename_i ok
      rw [if_pos ok]
      cases h : (ends.map (Root.binding f.act)).isEmpty <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, extend_emit] at step ⊢ <;> cases step <;> rfl
    · cases step
  | host fn vs waits dest writes next =>
    cases waits with
    | true => cases valid
    | false => skip
    cases writes with
    | cons => cases valid
    | nil => skip
    simp only [applyControl, same, Bool.false_eq_true, ↓reduceIte, List.map_nil,
      List.zip_nil_left, writePairs, extend_counts, extend_emit] at step ⊢
    split at step
    · rename_i after wrote
      rw [extend_write args valid wrote]
      cases step
      rfl
    · cases step
  | _ => cases valid

end Kernel.HeapCase
