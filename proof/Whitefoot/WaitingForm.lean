module

public import Whitefoot.Realizes

/-!
# Which functions wait, judged on the program alone (#1943)

`WaitsFormed waits prog` says that the assignment `waits` of the functions
that wait fits the program [WAIT-1, SHARE-2]: a body that begins an atomic
statement or closes a shared handle waits, and a call of a function that waits stands in the body of a
function that waits, at a node where no atomic statement is open. It reads the
bodies and the assignment alone. That no statement begins at a node where one
is open in the same body is `Body.atomicsFormed`'s, part of `programFormed`,
and is not asked again here.

The assignment is a parameter: a source declares which of its functions wait,
and chapter 7's bodies do not keep the declaration.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type}

/-- The function an event runs on its own strand, by a call, a self-tail call's
transfer included, or an in-place update [OP-12]. A start is none, unlike in `Ev.callee?`: the
call it starts runs on a strand of its own [WAIT-3]. -/
def Ev.strandCallee? : Ev Ty → Option Nat
  | .update _ f .. | .call f .. => some f
  | _ => none

/-- Whether an event begins an atomic statement. -/
def Ev.beginsAtomic : Ev Ty → Bool
  | .atomicBegin .. => true
  | _ => false

/-- Whether an event closes a shared handle. The close is a waiting call
[WAIT-1], whose body this event is. -/
def Ev.closesHandle : Ev Ty → Bool
  | .close .. => true
  | _ => false

/-- Whether no atomic statement of the body is open on entry to its node `j`
(`Body.opensOnEntry`). -/
def Body.closedAt (b : Body Ty) (j : Nat) : Bool :=
  match (b.opensOnEntry[j]?).bind id with
  | some (some _) => false
  | _ => true

/-- Every body that begins an atomic statement or closes a shared handle is a
function's that waits [WAIT-1]. -/
def atomicsWait (waits : Nat → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn => (prog[fn]?).all fun b =>
    waits fn || b.nodes.all fun node => node.evs.all fun e => !(e.beginsAtomic || e.closesHandle)

/-- Every call of a function that waits stands in the body of one that waits
[WAIT-1]. -/
def callsInWaiting (waits : Nat → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn => (prog[fn]?).all fun b =>
    waits fn || b.nodes.all fun node => node.evs.all fun e => (e.strandCallee?).all fun f => !waits f

/-- No call of a function that waits stands where an atomic statement is open
[SHARE-2]. -/
def callsOutsideStatements (waits : Nat → Bool) (prog : OwnProgram Ty) : Bool :=
  prog.all fun b => (List.range b.nodes.length).all fun j =>
    b.closedAt j || (b.nodes[j]?).all fun node => node.evs.all fun e => (e.strandCallee?).all fun f => !waits f

/-- The assignment `waits` of the functions that wait fits the program. -/
structure WaitsFormed (waits : Nat → Bool) (prog : OwnProgram Ty) : Prop where
  atomics : atomicsWait waits prog = true
  callers : callsInWaiting waits prog = true
  outside : callsOutsideStatements waits prog = true

instance (waits : Nat → Bool) (prog : OwnProgram Ty) : Decidable (WaitsFormed waits prog) :=
  decidable_of_iff
    (atomicsWait waits prog = true ∧ callsInWaiting waits prog = true ∧ callsOutsideStatements waits prog = true)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.atomics, h.callers, h.outside⟩⟩

variable {waits : Nat → Bool} {prog : OwnProgram Ty}

/-- A body with a begin is a function's that waits. -/
theorem WaitsFormed.begin_waits (h : WaitsFormed waits prog) {fn : Nat} {b : Body Ty} {node : Node Ty}
    {e : Ev Ty} (hb : prog[fn]? = some b) (hn : node ∈ b.nodes) (he : e ∈ node.evs)
    (begins : e.beginsAtomic = true) : waits fn = true := by
  have hfn := List.all_eq_true.mp h.atomics fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb, Option.all_some] at hfn
  rcases Bool.or_eq_true_iff.mp hfn with hw | hall
  · exact hw
  · have := List.all_eq_true.mp (List.all_eq_true.mp hall node hn) e he
    simp [begins] at this

/-- A call of a function that waits stands in the body of one that waits, at
a node where no statement is open. -/
theorem WaitsFormed.call_waits (h : WaitsFormed waits prog) {fn j f : Nat} {b : Body Ty} {node : Node Ty}
    {e : Ev Ty} (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node) (he : e ∈ node.evs)
    (calls : e.strandCallee? = some f) (hf : waits f = true) : waits fn = true ∧ b.closedAt j = true := by
  constructor
  · have hfn := List.all_eq_true.mp h.callers fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
    simp only [hb, Option.all_some] at hfn
    rcases Bool.or_eq_true_iff.mp hfn with hw | hall
    · exact hw
    · have := List.all_eq_true.mp (List.all_eq_true.mp hall node (List.mem_of_getElem? hn)) e he
      simp [calls, hf] at this
  · have hj := List.all_eq_true.mp (List.all_eq_true.mp h.outside b (List.mem_of_getElem? hb)) j
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
    rcases Bool.or_eq_true_iff.mp hj with hc | hall
    · exact hc
    · simp only [hn, Option.all_some] at hall
      have := List.all_eq_true.mp hall e he
      simp [calls, hf] at this

end Kernel
