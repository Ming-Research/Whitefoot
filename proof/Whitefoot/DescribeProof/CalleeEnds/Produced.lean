import Whitefoot.DescribeProof.RootTypes.Calls
import Whitefoot.DescribeProof.CalleeEnds.Tags

/-!
# Keeping the type of a return value until the exit (part L8, #2189)

The return may still have scopes to leave. Follow the valuation of the
actual acts backwards to the one at production. Its canonical node keeps
both its type and its content, even over acts that change the roots.
-/

namespace Kernel.DescribeProof.CalleeEnds

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs RootTypes FormsProof

variable {σ : StateSetting} {st : State σ} {x : String} {ty : σ.Ty}
  {a b : ArrivalAt σ} {prior out : SValuation → Prop} {acts : List (Act σ)}

structure Produced (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (x : String) (ty : σ.Ty) : Prop where
  node : valueTy st x = some ty
  typed : st.readsVal x = true → ∀ v, prior v → CoversUnder σ st a v → ValueTyped st v x

theorem Produced.kept (laws : StateLaws σ) (wf : WF st) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) (made : Produced st a prior x ty) :
    Produced (st.applyAll acts) b out x ty := by
  induction taken with
  | nil => exact made
  | cons s act rest a c b pre post _ _ ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have next := perform_wf laws wf formed.1
    have kept := keeps_act laws wf formed.1
    refine ih next formed.2 ⟨kept.value made.node, ?_⟩
    intro read w from_ _ h t content type
    obtain ⟨v, earlier, covered, same⟩ := fromAct_keeps from_
    have old := made.node
    unfold valueTy at old
    have new := kept.value made.node
    unfold valueTy at new
    obtain rfl := Option.some.inj (type.symm.trans new)
    obtain ⟨n, mem, name⟩ := node_of_has (has_of_tyOf old)
    have sub := (transfersExtend σ (fun _ _ => false) laws).2.1 s act wf.wellFormed formed.1
    rw [kept.names.canon (known_of_ty made.node), ← name,
      content_sub w wf.wellFormed next.wellFormed sub.1.1.1 n mem, ← same n mem, name] at content
    have readable : s.readsVal x = true := by
      obtain ⟨k, found, _⟩ := node?_of_tyOf old
      rw [State.readsVal, kept.names.canon (known_of_ty made.node), State.isVal, kept.nodes _ _ found] at read
      rw [State.readsVal, State.isVal, found]
      exact read
    exact made.typed readable v earlier covered h _ content old

/-- A forwarded call has already returned on the path to this exit. -/
theorem produced_call (laws : StateLaws σ) (wf : WF st) {info : CallInfo σ}
    (formed : info.formedIn st = true) {result : RootEntry σ.toRelSetting}
    {input : ArrivalAt σ} (given : ResultEntry σ info result)
    (after : (callContinuation σ st info).actsFormed acts = true)
    (taken : ActsTaken σ (callContinuation σ st info) acts a b (FromCall st info input a result.held prior) out) :
    Produced ((callContinuation σ st info).applyAll acts) b out info.result info.resultTy := by
  have next := (callContinuation_wf laws wf formed).2
  have node := callContinuation_value laws wf formed
  refine Produced.kept laws next after taken ⟨node, ?_⟩
  intro _ v from_ _ h t content type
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
    Produced (st.perform act) b (FromAct st act a b prior) x ty := by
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
  intro _ v from_ _ h t content type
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
    (alloc : Allocates x ty act) : Produced (st.applyAll acts) b out x ty := by
  induction taken with
  | nil => cases mem
  | cons s first rest a c b pre post _ tail ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have next := perform_wf laws wf formed.1
    rcases List.mem_cons.1 mem with rfl | later
    · exact Produced.kept (st := s.perform act) (acts := rest) laws next formed.2 tail (alloc.produced formed.1 next)
    · exact ih next formed.2 later

end Kernel.DescribeProof.CalleeEnds
