module

public import Whitefoot.OpJudgments
public import Whitefoot.Realizes

/-! # OP-11 judged on the places chapter 7 resolves

The input of `judgeOp11` built from chapter 7's own resolution of an
exchange's operands, and its verdict at every exchange of a program
(`programOp11`). Whether the operands' type is a copy type is given to it: a
generic's bound admits copy or not once, at the declaration, whatever types
an instance has (chapter 6's `exchangeCopy`). -/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty] [Repr Ty]

/-- The exchange `swap p q` as OP-11 judges it in the state before it. -/
def exchangeOf (c : Ctx Ty) (copy : Bool) (st : AState Ty) (p q : RPlace Ty) : Exchange :=
  { copy, first := reprStr p
    pairs := (exchangePairs st p q).map fun x => ⟨reprStr x.1, reprStr x.2, exchangeVerdict c.tc c.proves x.1 x.2⟩ }

/-- OP-11 admits an exchange exactly where its operands' type is no copy type
and every possible pair of its targets is equal or disjoint, which is part
L4's premise (`exchangeKept`). -/
theorem judgeOp11_accepts {c : Ctx Ty} {copy : Bool} {st : AState Ty} {p q : RPlace Ty} :
    (judgeOp11 (exchangeOf c copy st p q)).accepts = true ↔
      copy = false ∧ exchangeTargetsApart c st p q = true := by
  unfold judgeOp11 exchangeTargetsApart
  cases copy with
  | true => simp [exchangeOf, Verdict.accepts]
  | false =>
    simp only [exchangeOf, Bool.false_eq_true, ↓reduceIte, true_and]
    split
    · rename_i none
      rw [List.find?_eq_none] at none
      simp only [Verdict.accepts, true_iff, List.all_eq_true]
      intro x mem
      have := none _ (List.mem_map.mpr ⟨x, mem, rfl⟩)
      simpa [bne] using this
    · rename_i b found
      simp only [Verdict.accepts, Bool.false_eq_true, false_iff]
      intro all
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      have bad := List.find?_some found
      have good := List.all_eq_true.mp all x mem
      simp only [beq_iff_eq] at bad
      simp [bne, bad] at good

/-- OP-11's verdict at each exchange of a node's events from the `k`th on,
with the event's index, in the state the events before it leave. `copy` says
whether the type of the exchange at an index is a copy type. -/
def nodeOp11 (c : Ctx Ty) (copy : Nat → Bool) : Nat → AState Ty → List (Ev Ty) → List (Nat × Verdict)
  | _, _, [] => []
  | k, st, e :: es =>
    (match e with
      | .swap p q => [(k, judgeOp11 (exchangeOf c (copy k) st p q))]
      | _ => []) ++ nodeOp11 c copy (k + 1) (evStep c st e).1 es

/-- OP-11's verdict at every exchange of a program that its analysis reaches,
with the function, the node and the event it stands at. `copyAt` gives the
copy judgment there, made at the written bound (`exchangeCopy`). -/
def programOp11 (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (copyAt : Nat → Nat → Nat → Bool)
    (prog : OwnProgram Ty) : List ((Nat × Nat × Nat) × Verdict) :=
  (List.range prog.length).flatMap fun fn =>
    match prog[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody tc (pr fn) b
      (List.range b.nodes.length).flatMap fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node =>
          (nodeOp11 { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } (copyAt fn j) 0 st
            node.evs).map fun (k, v) => ((fn, j, k), v)
        | _, _ => []

theorem nodeOp11_accepts {c : Ctx Ty} {copy : Nat → Bool} {p q : RPlace Ty} {post : List (Ev Ty)} :
    ∀ (pre : List (Ev Ty)) (k : Nat) (st : AState Ty),
      (∀ x ∈ nodeOp11 c copy k st (pre ++ .swap p q :: post), x.2.accepts = true) →
      exchangeTargetsApart c (pre.foldl (fun a e => (evStep c a e).1) st) p q = true
  | [], k, st, all => by
    have here := all (k, judgeOp11 (exchangeOf c (copy k) st p q)) (by simp [nodeOp11])
    exact (judgeOp11_accepts.mp here).2
  | e :: es, k, st, all =>
    nodeOp11_accepts es (k + 1) (evStep c st e).1 fun x mem => all x (by
      simp only [List.cons_append, nodeOp11]
      exact List.mem_append_right _ mem)

/-- Where OP-11 admits every exchange of a program, each one it reaches meets
part L4's premise on exchanges, in the state before it. -/
theorem programOp11_accepts {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {copyAt : Nat → Nat → Nat → Bool} {prog : OwnProgram Ty}
    (all : ∀ x ∈ programOp11 tc pr copyAt prog, x.2.accepts = true)
    {fn j : Nat} {b : Body Ty} {st : AState Ty} {node : Node Ty} (body : prog[fn]? = some b)
    (state : ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id = some st) (atNode : b.nodes[j]? = some node)
    {pre post : List (Ev Ty)} {p q : RPlace Ty} (events : node.evs = pre ++ .swap p q :: post) :
    let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
    exchangeTargetsApart c (pre.foldl (fun a e => (evStep c a e).1) st) p q = true := by
  intro c
  apply nodeOp11_accepts (copy := copyAt fn j) (post := post) pre 0 st
  intro x mem
  refine all ((fn, j, x.1), x.2) ?_
  refine List.mem_flatMap.mpr ⟨fn, List.mem_range.mpr (List.getElem?_eq_some_iff.mp body).1, ?_⟩
  simp only [body]
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp atNode).1, ?_⟩
  simp only [state, atNode]
  rw [events]
  exact List.mem_map.mpr ⟨x, mem, rfl⟩

end Kernel
