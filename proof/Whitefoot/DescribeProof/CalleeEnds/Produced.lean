module

public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.DescribeProof.CalleeEnds.Tags

/-!
# Keeping the type of a return value until the exit (part L8, #2189)

The return may still have scopes to leave. Follow the valuation of the
actual acts backwards to the one at production. Its canonical node keeps
both its type and its content, even over acts that change the roots.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs RootTypes FormsProof

variable {σ : StateSetting} {st : State σ} {x : String} {ty : σ.Ty}
  {a b : ArrivalAt σ} {prior out : SValuation → Prop} {acts : List (Act σ)}

structure Produced (st : State σ) (prior : SValuation → Prop) (x : String) (ty : σ.Ty) : Prop where
  node : valueTy st x = some ty
  typed : st.readsVal x = true → ∀ v, prior v → ValueTyped st v x

theorem Produced.restrict (made : Produced st prior x ty) (sub : ∀ v, out v → prior v) :
    Produced st out x ty :=
  ⟨made.node, fun read v h => made.typed read v (sub v h)⟩

theorem Produced.grows {T : State σ} (made : Produced st prior x ty)
    (more : Grows st T) (inputs : ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w) :
    Produced T out x ty := by
  have kept : Keeps st T :=
    ⟨KnownReferents.kept_of_mem (wellFormed_iff.1 more.two) more.nodes, more.names⟩
  refine ⟨kept.value made.node, ?_⟩
  intro read w hw h t content type
  obtain ⟨v, earlier, same⟩ := inputs w hw
  have old := made.node
  unfold valueTy at old
  have new := kept.value made.node
  unfold valueTy at new
  obtain rfl := Option.some.inj (type.symm.trans new)
  obtain ⟨n, mem, name⟩ := node_of_has (has_of_tyOf old)
  have canon := kept.names.canon (known_of_ty made.node)
  rw [canon, ← name, content_sub w more.one more.two more.nodes n mem, ← same n mem, name] at content
  obtain ⟨k, found, _⟩ := node?_of_tyOf old
  rw [State.readsVal, canon, State.isVal, kept.nodes _ _ found] at read
  refine made.typed ?_ v earlier h _ content old
  rw [State.readsVal, State.isVal, found]
  exact read

theorem Produced.kept (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) (made : Produced st prior x ty) :
    Produced (st.applyAll acts) out x ty :=
  made.grows (Grows.acts laws wf.wellFormed formed) (Identities.acts_keep laws taken wf.wellFormed formed)

/-- The exit can skip obligations for other variants only when a node
fixes the tag. Its declared type is required even for an unrouted exit. -/
structure ExitValue (st : State σ) (prior : SValuation → Prop) (ex : SymExit) (ty : σ.Ty) : Prop where
  made : Produced st prior ex.value ty
  variants : ∀ ns, ex.info.mayHold = some ns → ∃ k ∈ ns, Tagged st ex.value k

variable {ex : SymExit}

theorem ExitValue.grows {T : State σ} (value : ExitValue st prior ex ty)
    (more : Grows st T) (inputs : ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w) :
    ExitValue T out ex ty := by
  refine ⟨value.made.grows more inputs, ?_⟩
  intro ns eq
  obtain ⟨k, mem, tag⟩ := value.variants ns eq
  exact ⟨k, mem, tag.kept more.one (KnownReferents.kept_of_mem (wellFormed_iff.1 more.two) more.nodes)⟩

theorem ExitValue.kept (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) (value : ExitValue st prior ex ty) :
    ExitValue (st.applyAll acts) out ex ty :=
  value.grows (Grows.acts laws wf.wellFormed formed) (Identities.acts_keep laws taken wf.wellFormed formed)

theorem ExitValue.measures (laws : StateLaws σ) (well : st.WellFormed = true) (made : ExitValue st prior ex ty) :
    ExitValue st.readMeasures prior ex ty :=
  made.grows (Grows.measures laws well) fun v hv => ⟨v, hv, Identities.keeps_refl _ _⟩

/-- A covered arrival selects a live input, whose aliases the join keeps. -/
theorem ExitValue.joined (laws : StateLaws σ) (made : ExitValue st prior ex ty)
    {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (place : inputs[i]? = some st) {u : SValuation}
    (cover : CoversUnder σ (join σ j fork inputs).readMeasures b u) (took : b.took j = some i) :
    ExitValue (join σ j fork inputs).readMeasures
      (fun w => ∃ v, prior v ∧ CoversUnder σ st a v ∧ w = v.atJoin st a j i) ex ty := by
  have possible := input_possible laws formed wfs place cover took
  have mem := List.mem_of_getElem? place
  have unnamed : st.namesJoin j = false := by
    have parts := formed
    simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := parts
    simpa using (names _ mem).1
  obtain ⟨after, grows⟩ := (transfersExtend σ (fun _ _ => false) laws).2.2.2.2.2.2 j fork inputs formed wfs
  apply ExitValue.measures laws after
  refine made.grows ⟨wfs _ mem, after, (grows i _ place (.inl possible)).1,
    keepsNames_join laws formed wfs place possible⟩ ?_
  rintro _ ⟨v, held, _, rfl⟩
  exact ⟨v, held, Identities.keeps_atJoin unnamed v a i⟩

/-- A forwarded call has already returned on the path to this exit. -/
theorem produced_call (laws : StateLaws σ) (wf : WF st) {info : CallInfo σ}
    (formed : info.formedIn st = true) {result : RootEntry σ.toRelSetting}
    {input : ArrivalAt σ} (given : ResultEntry σ info result)
    (after : (callContinuation σ st info).actsFormed acts = true)
    (taken : ActsTaken σ (callContinuation σ st info) acts a b (FromCall st info input a result.held prior) out) :
    Produced ((callContinuation σ st info).applyAll acts) out info.result info.resultTy := by
  have next := (callContinuation_wf laws wf formed).2
  have node := callContinuation_value laws wf formed
  refine Produced.kept laws next after taken ⟨node, ?_⟩
  intro _ v from_ h t content type
  obtain ⟨_, _, w, held, fits⟩ := given
  have value := from_.2.1
  rw [held] at value
  obtain ⟨n, mem, name⟩ := node_of_content value
  have has := has_of_mem mem
  rw [name] at has
  rw [canon_of_has next.wellFormed has, value] at content
  cases content
  unfold valueTy at node
  obtain rfl := Option.some.inj (type.symm.trans node)
  exact Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed laws fits, fits⟩

/-- These acts always allocate the result node, including a constructor
without fields, which is represented by a literal. -/
inductive Allocates (x : String) (ty : σ.Ty) : Act σ → Prop
  | literal (w : Owned) : Allocates x ty (.lit x w ty)
  | own : Allocates x ty (.own x ty)
  | construct (k : Nat) (fs : List (SStep × String)) : Allocates x ty (.construct x k fs ty)

theorem Allocates.produced {act : Act σ} (alloc : Allocates x ty act)
    (formed : act.formedIn st = true) (next : WF (st.perform act)) :
    Produced (st.perform act) (FromAct st act a b prior) x ty := by
  have fresh : st.fresh x = true := by
    cases alloc with
    | construct => exact (Bool.and_eq_true_iff.1 formed).1
    | _ => exact formed
  have absent := (fresh_name fresh).new
  have val : (st.perform act).isVal x = true := by
    cases alloc <;> unfold State.perform <;> apply addValue_isVal <;> simp [absent]
  have node : valueTy (st.perform act) x = some ty := by
    cases alloc with
    | literal => exact value_lit formed
    | own => exact value_own formed
    | construct => exact value_construct formed
  refine ⟨node, ?_⟩
  intro _ v from_ h t content type
  obtain ⟨u, batch, _, _, _, took, _, same⟩ := from_
  have added : NewNodesTaken σ st (u.supply batch) act := by cases alloc <;> exact took.2
  obtain ⟨n, mem, name⟩ := node_of_has (has_of_isVal val)
  have canon := canon_of_has next.wellFormed (has_of_isVal val)
  rw [canon, ← same x val, ← name] at content
  rw [canon, ← name, tyOf_of_mem (wf_parts next.wellFormed).1 mem] at type
  cases type
  exact (added n mem (by rw [name]; exact absent)).2 h content

theorem allocated_in (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) {act : Act σ} (mem : act ∈ acts)
    (alloc : Allocates x ty act) : Produced (st.applyAll acts) out x ty := by
  induction acts generalizing st a prior with
  | nil => cases mem
  | cons first rest ih =>
    obtain ⟨_, _, sub, tail⟩ := taken_cons taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have next := perform_wf laws wf formed.1
    rcases List.mem_cons.1 mem with rfl | later
    · exact Produced.kept (st := st.perform act) (acts := rest) laws next formed.2 tail ((alloc.produced formed.1 next).restrict sub)
    · exact ih next formed.2 tail later

/-- Packing a result list and forwarding a propagated error both build
a single result. Only the propagated error selects a specific variant. -/
theorem ExitValue.construct (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) {k : Nat} {fs : List (SStep × String)}
    (mem : Act.construct ex.value k fs ty ∈ acts)
    (selects : ∀ ns, ex.info.mayHold = some ns → k ∈ ns) :
    ExitValue (st.applyAll acts) out ex ty :=
  ⟨allocated_in laws wf formed taken mem (.construct k fs),
    fun ns eq => ⟨k, selects ns eq, makes_in laws wf formed mem (.construct fs ty)⟩⟩

end Kernel.DescribeProof.CalleeEnds
