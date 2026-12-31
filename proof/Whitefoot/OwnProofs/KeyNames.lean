module

public import Whitefoot.OwnProofs.KeyOrigins
public import Whitefoot.Attempts
public import Whitefoot.OwnProofs.RowOwners

/-! # Names read inside direct map keys -/

@[expose] public section

namespace Kernel
variable {Ty : Type} {b : Body Ty} {tc : TypeCells Ty} {p q : RPlace Ty} {i : Sym}

def Body.inputPlaces (b : Body Ty) : Sym → List (RPlace Ty) :=
  foldKeyOrigins (fun prior _ p => p.keyInputs prior ++ [p]) b.directKeys (fun _ => [])

/-- At each use the earlier operands have their definition-time meaning. -/
theorem Body.inputPlaces_direct [DecidableEq Ty] (order : directKeysOrdered tc b [] b.directKeys = true)
    (defn : (i, q) ∈ b.directKeys) :
    b.inputPlaces i = q.keyInputs b.inputPlaces ++ [q] := by
  obtain ⟨before, after, defs⟩ := List.append_of_mem defn
  unfold inputPlaces
  rw [defs] at order ⊢
  rw [directKeysOrdered_at _ _ _ _ _ _ order]
  congr 1
  unfold RPlace.keyInputs
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  cases s with
  | key j => exact directKeysOrdered_agree _ _ before after i q order hs
  | _ => rfl

variable {e : Ev Ty}

/-- All key inputs of this place are checked by the event. -/
def Ev.checksInputs (e : Ev Ty) (b : Body Ty) (p : RPlace Ty) : Prop :=
  p.keyInputs b.inputPlaces ⊆ e.keyInputs b

theorem Ev.checksInputs_start (member : p ∈ e.places ++ e.guardPlaces) : e.checksInputs b p :=
  fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_append_left _ member, h⟩)

/-- A computed offset reached from a place of the event is an input itself,
and so are its keys. -/
theorem Ev.checksInputs_offset (member : p ∈ e.places ++ e.guardPlaces)
    (used : q ∈ computedInputs b b.inlineOffsets p) : q ∈ e.keyInputs b ∧ e.checksInputs b q := by
  have here : q ∈ (e.places ++ e.guardPlaces).flatMap (computedInputs b b.inlineOffsets) :=
    List.mem_flatMap.mpr ⟨p, member, used⟩
  exact ⟨List.mem_append_right _ here, fun _ h =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, List.mem_append_right _ here, h⟩)⟩

theorem Ev.checksInputs_step [DecidableEq Ty] (order : directKeysOrdered tc b [] b.directKeys = true)
    (checked : e.checksInputs b p) (use : .key i ∈ p.steps) (defn : (i, q) ∈ b.directKeys) :
    q ∈ e.keyInputs b ∧ e.checksInputs b q := by
  have all : b.inputPlaces i ⊆ e.keyInputs b := fun _ h =>
    checked (List.mem_flatMap.mpr ⟨.key i, use, h⟩)
  rw [Body.inputPlaces_direct order defn] at all
  exact ⟨all (List.mem_append_right _ List.mem_cons_self), fun _ h => all (List.mem_append_left _ h)⟩

theorem Ev.input_capture (member : q ∈ e.keyInputs b) {s : StepR Ty}
    (step : s ∈ q.steps) (sym : i ∈ s.syms) : i ∈ e.capturesIn b :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, member, List.mem_flatMap.mpr ⟨s, step, sym⟩⟩)

theorem Ev.input_offset (member : q ∈ e.keyInputs b) {s : StepR Ty}
    (step : s ∈ q.steps) (sym : i ∈ s.offsets) : i ∈ e.offsetsIn b :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, member, List.mem_flatMap.mpr ⟨s, step, sym⟩⟩)

end Kernel

namespace Kernel

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
  {prog : OwnProgram Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
  {pre post : List (Ev Ty)} {e : Ev Ty}

/-- Readability and offset mode follow from the original program
judgment at this cut, including inside guards and nested operands. -/
theorem input_named (named : programPlacesNamed tc pr prog = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a))
    (split : node.evs = pre ++ e :: post)
    {p : RPlace Ty} (member : p ∈ e.keyInputs b) {s : StepR Ty} (step : s ∈ p.steps)
    {i : Sym} {x : Sym × String} (found : b.syms.find? (·.1 == i) = some x) :
    (i ∈ s.syms → (pre.foldl (fun st ev => (evStep (ctxAt tc (pr fn) b j) st ev).1) a).readable x.2 = true) ∧
    (i ∈ s.offsets → b.isRef x.2 = false) := by
  have checked := RowOwners.evs_check _ named body atNode ins split
  simp only [Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨_, captured⟩, mode⟩, _⟩ := checked
  constructor
  · intro sym
    have h := captured i (Ev.input_capture member step sym)
    rwa [found, Option.all_some] at h
  · intro sym
    have h := mode i (Ev.input_offset member step sym)
    rwa [found, Option.all_some, Bool.not_eq_true'] at h

end Kernel
