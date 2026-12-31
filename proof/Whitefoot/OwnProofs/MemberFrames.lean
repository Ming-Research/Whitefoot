module

public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.Realizes

/-!
# The frames of a group executed in source order

A launch checks the entries in the control, before the machine makes any
frames. The frames `inOrderMembers` makes from those entries follow the same
edges and read one activation. The empty return at the end of a member
exposes exactly the state the returning frame represents.
-/

@[expose] public section


namespace Kernel.MemberControl

variable {P Ty : Type} [PointReading P] {b : Body Ty} {fn : Nat}
  {nodes : NodeMap P Ty} {starter : Frame P} {next : P}

/-- The private bindings the launch adds have distinct names and all
their references go to the starter's bindings. -/
theorem bindings {a : ActId} {args : List (String × Held)} (ok : arguments b a args = true) :
    (args.map Prod.fst).Nodup ∧ ∀ z ∈ args, ∃ y, z.2 = .ref (Place.binding a y) := by
  obtain ⟨names, refs⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true names, ?_⟩
  rintro ⟨x, h⟩ mem
  have ref := List.all_eq_true.mp refs (x, h) mem
  simp only [Bool.and_eq_true] at ref
  obtain ⟨_, ref⟩ := ref
  split at ref
  · rename_i act y
    obtain rfl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ref).1
    exact ⟨y, rfl⟩
  · cases ref

/-- The part of a strand's stack installed by a launch, including the
starter at the continuation. No state of a later member is required to hold
before that member runs. -/
inductive Queued (b : Body Ty) (fn : Nat) (nodes : NodeMap P Ty) (starter : Frame P) (next : P) :
    Node Ty → List (Frame P) → Prop where
  | done {prev : Node Ty} (edge : follows b fn nodes prev next = true)
      (same : ({ starter with point := next } : Frame P).readAct = starter.act) :
      Queued b fn nodes starter next prev [{ starter with point := next }]
  | member {prev node : Node Ty} {f : Frame P} {rest : List (Frame P)}
      (edge : follows b fn nodes prev f.point = true) (same : f.readAct = starter.act)
      (empty : f.dests = []) (children : f.children = [])
      (atNode : (nodes f.point).bind (fun p => b.nodes[p.2]?) = some node)
      (call : callNode node = true) (tail : Queued b fn nodes starter next node rest) :
      Queued b fn nodes starter next prev (f :: rest)

/-- In-order execution builds the checked stack, with the first member on
top. The machine increments the count after each entry. -/
theorem queued {site : Nat} (ms : List (P × List (String × Held))) (m : Machine P) (i : Nat) (prev : Node Ty)
    (check : chain b fn nodes starter next prev (m.counts starter.origin).started ms = true) :
    Queued b fn nodes starter next prev
      ((inOrderMembers m starter.origin site i ms).2 ++ [{ starter with point := next }]) := by
  induction ms generalizing m i prev with
  | nil =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at check
    exact .done check.1 check.2
  | cons first ms ih =>
    obtain ⟨pt, args⟩ := first
    rw [inOrderMembers_cons]
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨⟨edge, same⟩, _⟩, rest⟩ := check
    split at rest
    · rename_i node atNode
      obtain ⟨call, later⟩ := Bool.and_eq_true_iff.mp rest
      refine .member edge same rfl rfl atNode call (ih (inOrderNext m starter.origin site i args) (i + 1) node ?_)
      simp only [inOrderNext, StepWalk.counts_setCounts]
      exact later
    · cases rest

/-- The return runs no node, passes the starter's bindings to the frame
below it and leaves the state unchanged. -/
theorem handover {f g : Frame P} {row : Row P} (ok : ends nodes f g row = true) :
    row = .finish (.ret []) ∧ nodes f.point = none ∧ f.act ≠ f.readAct ∧ f.readAct = g.readAct ∧
      ∃ p, nodes.stateNode f.point = some p ∧ nodes g.point = some p ∧ nodes.stateNode g.point = some p := by
  unfold ends at ok
  split at ok
  · simp only [resumes, Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, beq_iff_eq] at ok
    obtain ⟨⟨⟨none_, different⟩, same⟩, found⟩ := ok
    obtain ⟨p, hp, next⟩ := (Option.any_eq_true _ _).mp found
    have there := beq_iff_eq.mp (Bool.and_eq_true_iff.mp next).1
    exact ⟨rfl, none_, different, same, p, by simp [NodeMap.stateNode, none_, hp], there,
      by simp [NodeMap.stateNode, there]⟩
  · cases ok

end Kernel.MemberControl
