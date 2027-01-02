module

public import Whitefoot.DescribeProof.Expressions.ProjectedPlaces
public import Whitefoot.DescribeProof.Walks

/-! # Local installations before a projected slice (#2272)

Inspect the actual prefix, including the states just before a write
and just after a declaration. In particular a declaration may install
a binding even when its initializer consists entirely of operands.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- Steps that install no new object state. A consumption never fills a vacant root. -/
inductive LocalInstallation : Act σ → Prop
  | operand {act} (op : outsideOperand act = false) : LocalInstallation act
  | quiet {act} (store : leavesStore act = true) (inside : crosses act = false) : LocalInstallation act
  | leave (root) : LocalInstallation (.leave root)
  | bind {x root y ver} (own : referentBinding root = none) : LocalInstallation (.declare x root y ver)
  | write {act : Act σ} (writes : act.writes = true) : LocalInstallation act

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
  {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
  {acts : List (Act (R.setting src))} {name : String}

theorem projected_next {act : Act (R.setting src)}
    (edge : Kernel.OnEdge R src m past s f (act :: acts) S a inputs)
    (taken : ActsTaken (R.setting src) S [act] a b inputs out) :
    Kernel.OnEdge R src m past s f acts (S.perform act) b out := by
  obtain ⟨initial, entry, pre, post, vals, listed, rfl, origin, before⟩ := edge
  refine ⟨initial, entry, pre ++ [act], post, vals, ?_, ?_, origin, before.append taken⟩
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using listed
  · rw [State.applyAll_append]; rfl

theorem projected_local_step {act : Act (R.setting src)}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (mem : fn ∈ (R.source src).fns) (here : f.point.fn = fn.name)
    (apart : ProjectedApart R src m past s f)
    (edge : Kernel.OnEdge R src m past s f (act :: acts) S a inputs)
    (taken : ActsTaken (R.setting src) S [act] a b inputs out)
    (admitted : ∃ v, inputs v ∧ CoversUnder (R.setting src) S a v)
    (step : LocalInstallation act) (placed : RootsPlaced R src m past s f a)
    (empty : a.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    RootsPlaced R src m past s f b ∧ b.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨v, held, covers⟩ := admitted
  obtain ⟨batch, fresh, one⟩ := prepare_one taken v held covers
  obtain ⟨wf, formed⟩ := edge.formed accepts reads laws
  have first := (RootTypes.formed_cons formed).1
  have unchanged := (act_keeps one).2.2
  constructor
  · intro r
    by_cases h : FormsProof.placed act = some r
    · cases step with
      | operand op => cases act <;> first | (solve | cases h) | cases op
      | quiet store inside => cases act <;> first | (solve | cases h) | (solve | cases store) | cases inside
      | leave => cases h
      | write writes => cases act <;> first | (solve | cases h) | cases writes
      | bind own =>
        cases Option.some.inj h
        obtain ⟨p, at_, _, _, _, _, _, _, _, _, _, same⟩ := one
        rw [same _ (OwnWriteApart.value_place placed own)] at at_
        exact .inl (at_.trans (reading_place own).symm)
    · rw [unchanged r h]
      exact placed r
  · cases step with
    | operand op => exact operand_empty op one empty
    | quiet store inside => rw [act_store one store inside]; exact empty
    | leave => rw [one.1]; exact empty
    | bind own =>
      exact declaration_keeps_projected reads mem placed own first one
        (projected_root_names accepts reads laws mem here (projected_next edge taken)) empty
    | write writes =>
      obtain ⟨r, p, h, into, at_, put, _⟩ := OwnWriteApart.taken_write fresh writes one
      exact apart.write reads mem laws wf covers placed first at_ into put
        (projected_root_names accepts reads laws mem here edge) empty

/-- The in-place call changes history after evaluating the arguments.
Neither operation changes the assignment of names to places. -/
theorem projected_entry_placements (reads : R.Reads src)
    (origin : EdgeFrom R src m past s f S a inputs) (admitted : ∃ v, inputs v) :
    RootsPlaced R src m past s f a := by
  cases origin with
  | point => exact fun _ => .inl rfl
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have same := (acts_back taken ⟨v, held, covers⟩).2.2.2
    exact fun r => .inl (same r (FormsProof.unplaced (WaysKept.call_operands reads into).rootless r))

end Kernel.DescribeProof
