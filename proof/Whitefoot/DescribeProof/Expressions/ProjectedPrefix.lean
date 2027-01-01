module

public import Whitefoot.DescribeProof.Expressions.ProjectedSlots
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

/-- Steps that need no information about placements of opened states
or incoming referents. A consumption never fills a vacant root. -/
inductive LocalInstallation : Act σ → Prop
  | operand {act} (op : outsideOperand act = false) : LocalInstallation act
  | quiet {act} (store : leavesStore act = true) (inside : crosses act = false) : LocalInstallation act
  | leave (root) : LocalInstallation (.leave root)
  | bind {x root y ver} (own : referentBinding root = none) : LocalInstallation (.declare x root y ver)
  | write {act : Act σ} (writes : act.writes = true)
      (own : ∀ (S : State σ) v root, OwnWriteApart.WritesInto S v root act → referentBinding root = none) :
      LocalInstallation act

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {fn : SourceFn}
  {S : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
  {acts : List (Act (R.setting src))} {name : String}

private theorem advanced {act : Act (R.setting src)}
    (edge : Kernel.OnEdge R src m past s f (act :: acts) S a inputs)
    (taken : ActsTaken (R.setting src) S [act] a b inputs out) :
    Kernel.OnEdge R src m past s f acts (S.perform act) b out := by
  obtain ⟨initial, entry, pre, post, vals, listed, rfl, origin, before⟩ := edge
  refine ⟨initial, entry, pre ++ [act], post, vals, ?_, ?_, origin, before.append taken⟩
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using listed
  · rw [State.applyAll_append]; rfl

private theorem local_step {act : Act (R.setting src)}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (mem : fn ∈ (R.source src).fns) (here : f.point.fn = fn.name)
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
        (projected_root_names accepts reads laws mem here (advanced edge taken)) empty
    | write writes own =>
      obtain ⟨r, p, h, into, at_, put, _⟩ := OwnWriteApart.taken_write fresh writes one
      exact write_keeps_projected reads mem laws wf covers placed (own S v r into) first at_ into put
        (projected_root_names accepts reads laws mem here edge) empty

theorem local_prefix_empty (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (mem : fn ∈ (R.source src).fns) (here : f.point.fn = fn.name)
    {later : List (Act (R.setting src))}
    (edge : Kernel.OnEdge R src m past s f (acts ++ later) S a inputs)
    (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (steps : ∀ act ∈ acts, LocalInstallation act)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (S.applyAll acts) b v)
    (placed : RootsPlaced R src m past s f a)
    (empty : a.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    RootsPlaced R src m past s f b ∧ b.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  induction acts generalizing S a inputs with
  | nil => cases taken; exact ⟨placed, empty⟩
  | cons act acts ih =>
    obtain ⟨mid, vals, head, tail⟩ := taken_split [act] taken
    obtain ⟨next, vacant⟩ := local_step accepts reads laws mem here
      (acts := acts ++ later) edge head (acts_back taken admitted).1 (steps act List.mem_cons_self) placed empty
    exact ih (advanced (acts := acts ++ later) edge head) tail
      (fun x hx => steps x (List.mem_cons_of_mem _ hx)) admitted next vacant

/-- The in-place call changes history after evaluating the arguments.
Neither operation changes the assignment of names to places. -/
private theorem entry_placements (reads : R.Reads src)
    (origin : EdgeFrom R src m past s f S a inputs) (admitted : ∃ v, inputs v) :
    RootsPlaced R src m past s f a := by
  cases origin with
  | point => exact fun _ => .inl rfl
  | called _ _ _ _ _ _ _ _ _ _ _ into _ _ taken _ _ _ =>
    obtain ⟨_, fromCall⟩ := admitted
    obtain ⟨v, held, covers, _⟩ := fromCall.1
    have same := (acts_back taken ⟨v, held, covers⟩).2.2.2
    exact fun r => .inl (same r (FormsProof.unplaced (WaysKept.call_operands reads into).rootless r))

theorem OperandPremises.projected_after_local {env : Env} {start : EntryStart}
    {received : start.Formed} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m past s f K fn rd q written) (name : String)
    {later : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some S, acts ++ later) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m past s f S a inputs)
    (taken : ActsTaken (R.setting src) S acts a b inputs out)
    (steps : ∀ act ∈ acts, LocalInstallation act)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) (S.applyAll acts) b v) :
    RootsPlaced R src m past s f b ∧ b.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨v, hv, _⟩ := (acts_back taken admitted).1
  have begin_ : Kernel.OnEdge R src m past s f (acts ++ later) S a inputs :=
    ⟨S, a, [], [], inputs, by simpa using listed, rfl, origin, .nil _ _ _⟩
  have found := given.fn_
  unfold Source.fn? at found
  have matchesName := List.find?_some found
  have here : fn.name = f.point.fn := eq_of_beq matchesName
  exact local_prefix_empty prem.accepts prem.reads prem.laws (List.mem_of_find?_eq_some found)
    here.symm begin_ taken steps admitted (entry_placements prem.reads origin ⟨v, hv⟩)
    (edge_keep_empty prem.reads origin ⟨v, hv⟩ (given.projectedEmpty name))

end Kernel.DescribeProof
