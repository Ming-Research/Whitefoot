module

public import Whitefoot.ViewsProof.Order

/-!
# Reading the clauses of a program-wide check

Each premise of `RealizesProgram` on the bodies, and each clause of
`viewsAgree`, is a check over the events of a program. The derivations read
one event at a time: `evsAll_mono` carries a check of each event to another,
`viewAt_event` gives chapter 9's node of an event, and `accepted_node` what
chapter 9 judged there.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T K : Type} [DecidableEq T] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}

private theorem fold_mono (c : Ctx T) (ok ok' : AState T → Ev T → Bool) (evs : List (Ev T))
    (step : ∀ st, ∀ e ∈ evs, ok st e = true → ok' st e = true) (a a' : Bool) (st : AState T)
    (start : a = true → a' = true)
    (h : (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok acc.2 e, (evStep c acc.2 e).1)) (a, st)).1 = true) :
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok' acc.2 e, (evStep c acc.2 e).1)) (a', st)).1 = true := by
  induction evs generalizing a a' st with
  | nil => exact start h
  | cons e evs ih =>
    rw [List.foldl_cons] at h ⊢
    refine ih (fun st x hx => step st x (.tail _ hx)) (a && ok st e) (a' && ok' st e) (evStep c st e).1 ?_ h
    intro both
    obtain ⟨old, new⟩ := Bool.and_eq_true_iff.mp both
    exact Bool.and_eq_true_iff.mpr ⟨start old, step st e (.head _) new⟩

private theorem fold_and (c : Ctx T) (ok ok' : AState T → Ev T → Bool) (evs : List (Ev T)) (a a' b : Bool)
    (st : AState T) (start : a = true → a' = true → b = true)
    (h : (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok acc.2 e, (evStep c acc.2 e).1)) (a, st)).1 = true)
    (h' : (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok' acc.2 e, (evStep c acc.2 e).1)) (a', st)).1 = true) :
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && (ok acc.2 e && ok' acc.2 e), (evStep c acc.2 e).1))
      (b, st)).1 = true := by
  induction evs generalizing a a' b st with
  | nil => exact start h h'
  | cons e evs ih =>
    rw [List.foldl_cons] at h h' ⊢
    refine ih (a && ok st e) (a' && ok' st e) (b && (ok st e && ok' st e)) (evStep c st e).1 ?_ h h'
    intro one two
    obtain ⟨o₁, n₁⟩ := Bool.and_eq_true_iff.mp one
    obtain ⟨o₂, n₂⟩ := Bool.and_eq_true_iff.mp two
    exact Bool.and_eq_true_iff.mpr ⟨start o₁ o₂, Bool.and_eq_true_iff.mpr ⟨n₁, n₂⟩⟩

/-- `programEvsAll` node by node. -/
theorem evsAll_iff {ok : Nat → Body T → Ctx T → AState T → Ev T → Bool} :
    programEvsAll tc pr bodies ok = true ↔
      ∀ (fn : Nat) (b : Body T) (j : Nat) (node : Node T) (st : AState T), bodies[fn]? = some b →
        b.nodes[j]? = some node → ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id = some st →
        (node.evs.foldl (fun (acc : Bool × AState T) e =>
          (acc.1 && ok fn b (ctxAt tc (pr fn) b j) acc.2 e, (evStep (ctxAt tc (pr fn) b j) acc.2 e).1))
          (true, st)).1 = true := by
  constructor
  · intro h fn b j node st hb hn hs
    obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
    unfold programEvsAll at h
    have hf := List.all_eq_true.mp h fn (List.mem_range.mpr hfn)
    simp only [hb] at hf
    have he := List.all_eq_true.mp hf j (List.mem_range.mpr hj)
    simp only [hs, hn] at he
    exact he
  · intro h
    unfold programEvsAll
    refine List.all_eq_true.mpr fun fn _ => ?_
    split
    · rfl
    · rename_i b hb
      refine List.all_eq_true.mpr fun j _ => ?_
      split
      · rename_i st node hs hn
        exact h fn b j node st hb hn hs
      · rfl

/-- One check of each event gives another, wherever it does so at the event. -/
theorem evsAll_mono {ok ok' : Nat → Body T → Ctx T → AState T → Ev T → Bool}
    (h : programEvsAll tc pr bodies ok = true)
    (step : ∀ fn b j node st e, bodies[fn]? = some b → b.nodes[j]? = some node → e ∈ node.evs →
      ok fn b (ctxAt tc (pr fn) b j) st e = true → ok' fn b (ctxAt tc (pr fn) b j) st e = true) :
    programEvsAll tc pr bodies ok' = true := by
  rw [evsAll_iff] at h ⊢
  intro fn b j node st hb hn hs
  exact fold_mono _ _ _ node.evs (fun st e he => step fn b j node st e hb hn he) true true st id
    (h fn b j node st hb hn hs)

/-- Two checks of each event are one. -/
theorem evsAll_and {ok ok' : Nat → Body T → Ctx T → AState T → Ev T → Bool}
    (h : programEvsAll tc pr bodies ok = true) (h' : programEvsAll tc pr bodies ok' = true) :
    programEvsAll tc pr bodies (fun fn b c st e => ok fn b c st e && ok' fn b c st e) = true := by
  rw [evsAll_iff] at h h' ⊢
  intro fn b j node st hb hn hs
  exact fold_and _ _ _ node.evs true true true st (fun _ _ => rfl) (h fn b j node st hb hn hs)
    (h' fn b j node st hb hn hs)

variable [TypeSys T] [ContractReads K] {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Every node of a body is seen in the same function's view. -/
theorem viewAt_within {fn j : Nat} {f : Fn T K} {v : BodyView T} {n : Nat} {o : OverlapAt T}
    (h : viewAt prog states vm fn j = some (f, v, n, o)) (k : Nat) :
    viewAt prog states vm fn k = some (f, v, vm.node fn k, states (vm.name fn) (vm.node fn k)) := by
  unfold viewAt at h ⊢
  cases hf : prog.fn? (vm.name fn) with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf] at h
    simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨w, hw, rfl, rfl, _⟩ := h
    rw [Option.bind_some, hw]
    rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem viewAt_some {fn j : Nat} {f : Fn T K} {v : BodyView T} {n : Nat} {o : OverlapAt T}
    (h : viewAt prog states vm fn j = some (f, v, n, o)) :
    prog.fn? (vm.name fn) = some f ∧ f.body = some v ∧ n = vm.node fn j ∧
      o = states (vm.name fn) (vm.node fn j) := by
  unfold viewAt at h
  cases hf : prog.fn? (vm.name fn) with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf] at h
    simp only [Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, eq⟩ := h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    exact ⟨rfl, hw, rfl, rfl⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem fn_name {name : String} {f : Fn T K} (h : prog.fn? name = some f) : f ∈ prog ∧ f.name = name := by
  unfold Prog.fn? at h
  have named := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using named⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem functionsAll_at {ok : Nat → Body T → Fn T K → Bool} (h : functionsAll bodies prog vm ok = true) {k : Nat}
    {b : Body T} {f : Fn T K} (hb : bodies[k]? = some b) (hf : prog.fn? (vm.name k) = some f) : ok k b f = true := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hb
  have here := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [hb, hf] at here
  exact here

/-- What chapter 9 judged of an accepted function: each node, its row's form
and its row against its body. -/
theorem accepted_function (accepts : Accepted prog states) {f : Fn T K} (hf : f ∈ prog) {b : BodyView T}
    (hb : f.body = some b) :
    (∀ i < b.nodes.length, nodeCheck prog f.boundary (states f.name i) i (b.node i) = none) ∧
      eff1Check f.boundary.params f.boundary.row = none ∧ eff2Check prog f.boundary b = none := by
  have h := accepts f hf
  unfold fnCheck at h
  simp only [hb] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i nodes
      split at h
      · cases h
      · rename_i form
        refine ⟨?_, form, ?_⟩
        · intro i hi
          have empty := List.head?_eq_none_iff.mp nodes
          exact List.filterMap_eq_nil_iff.mp empty i (List.mem_range.mpr hi)
        · cases e : eff2Check prog f.boundary b with
          | none => rfl
          | some x => rw [e] at h; cases h

/-- What chapter 9 judged of the call a node makes: EFF-5 at the node's
answers, and FN-10 where the call is a marked transfer. -/
theorem accepted_call (accepts : Accepted prog states) {f : Fn T K} (hf : f ∈ prog) {b : BodyView T}
    (hb : f.body = some b) {i : Nat} (hi : i < b.nodes.length) {site : CallSite} {facts : TailFacts}
    (hn : b.node i = .tail site facts) : fn10Check f.boundary site facts = none := by
  have h := (accepted_function accepts hf hb).1 i hi
  rw [hn] at h
  unfold nodeCheck at h
  dsimp only at h
  cases e : fn10Check f.boundary site facts with
  | none => rfl
  | some x => rw [e] at h; cases h

end ViewsProof
end Kernel
