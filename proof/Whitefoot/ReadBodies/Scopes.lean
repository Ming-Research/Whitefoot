module

public import Whitefoot.ReadBodies.Body

/-!
# Checking the scopes of numbered bodies from their events

Compare each incoming edge to the scope computed at the destination.
This also tests the first forward predecessor, whose names a meet could
otherwise discard. No derivation answers enter the event pass.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

def eventScopes (tc : TypeCells Ty) (b : Body Ty) : Bool :=
  let life := lifeOf b
  (List.range b.nodes.length).all fun j =>
    let enter := ((life.ins[j]?).bind id).map Life.scope
    let edges := (preds b j ++ backPreds b j).all fun i =>
      ((life.outs[i]?).bind id).map Life.scope == enter
    let tail := match b.nodes[j]?, (life.outs[j]?).bind id with
      | some node, some o =>
        !node.tailCalls || o.live.all fun x =>
          match b.decl? x with
          | some (t, .own) => tc.primitive t
          | _ => true
      | _, _ => true
    edges && tail

omit [DecidableEq Ty] in
private theorem projected {xs : List (Option (AState Ty))} {ys : List (Option Life)}
    (h : xs.map (Option.map lifeIn) = ys) (i : Nat) :
    (ys[i]?).bind id = ((xs[i]?).bind id).map lifeIn := by
  rw [← h, List.getElem?_map]
  cases xs[i]? <;> rfl

omit [DecidableEq Ty] in
private theorem same {a b : AState Ty} (eq : a.scope = b.scope) : a.sameScope b = true := by
  simp [AState.sameScope, eq, List.all_eq_true]

/-- The event test is sufficient for every answer to the reference queries
for which ownership accepts the program. This applies to the final bodies,
including any rerun of numbering after direct returns are selected. -/
theorem scopes_of_events {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {r : ReadBodies Ty} (clean : checkOwnership tc pr r.prog = [])
    (events : r.prog.all (eventScopes tc) = true) :
    scopesClosed tc pr r.prog = true := by
  unfold scopesClosed
  apply List.all_eq_true.mpr
  intro fn hf
  cases hb : r.prog[fn]? with
  | none => rfl
  | some b =>
    have good := List.all_eq_true.mp events b (List.mem_of_getElem? hb)
    unfold checkOwnership at clean
    have one := List.flatMap_eq_nil_iff.mp clean fn hf
    simp only [hb, List.append_eq_nil_iff] at one
    obtain ⟨ins, outs⟩ := analyzeBody_life tc (pr fn) b one.1.1.1
    let pass := (analyzeBody tc (pr fn) b).pass
    let outAt := fun i : Nat => (pass.outs[i]?).bind id
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨edges, tail⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp good j hj)
    have incoming : ∀ i ∈ preds b j ++ backPreds b j, ∀ s, outAt i = some s →
        some s.scope = ((pass.ins[j]?).bind id).map AState.scope := by
      intro i hi s hs
      have eq := eq_of_beq (List.all_eq_true.mp edges i hi)
      rw [projected outs, projected ins] at eq
      change ((outAt i).map lifeIn).map Life.scope = _ at eq
      rw [hs] at eq
      rw [Option.map_map] at eq
      exact eq
    refine Bool.and_eq_true.mpr ⟨Bool.and_eq_true.mpr ⟨?_, ?_⟩, ?_⟩
    · cases hs : (preds b j).filterMap outAt with
      | nil => rfl
      | cons s rest =>
        have agree : ∀ t ∈ s :: rest, some t.scope = ((pass.ins[j]?).bind id).map AState.scope := by
          intro t ht
          rw [← hs] at ht
          obtain ⟨i, hi, hit⟩ := List.mem_filterMap.mp ht
          exact incoming i (List.mem_append_left _ hi) t hit
        apply List.all_eq_true.mpr
        intro t ht
        exact same (Option.some.inj ((agree s (.head _)).trans (agree t (.tail _ ht)).symm))
    · cases he : (pass.ins[j]?).bind id with
      | none => rfl
      | some enter =>
        apply List.all_eq_true.mpr
        intro i hi
        cases ho : outAt i with
        | none => rfl
        | some t =>
          have eq := incoming i (List.mem_append_right _ hi) t ho
          rw [he, Option.map_some] at eq
          exact same (Option.some.inj eq.symm)
    · rw [projected outs] at tail
      generalize b.nodes[j]? = node at tail ⊢
      generalize (analyzeBody tc (pr fn) b).pass.outs[j]?.bind id = state at tail ⊢
      cases node <;> cases state <;> exact tail

end Kernel.ReadBodies
