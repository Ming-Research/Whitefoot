module

public import Whitefoot.DescribeProof.CalleeEnds.Produced
public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.DescribeProof.LedProduced

/-!
# Returning a value computed by an operation (part L8, #2189)

The act can reuse an older node. Read its operands in the order of the
current expression, using the row's commutation law where necessary.
Each operand was produced by this evaluation, so its value has the type
used in the source's equation for the operation.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes LedAlike

variable {σ : StateSetting} {st : State σ} {rd : ActReads σ} {B : String → Option σ.Ty}
  {a b : ArrivalAt σ} {prior out : SValuation → Prop} {acts : List (Act σ)}

/-- The type of each atom and the act that gave the operand its name. -/
def Inputs (st : State σ) (acts : List (Act σ)) (rd : ActReads σ) (ns : List Tree) (xs : List String) : Prop :=
  ns.length = xs.length ∧ ∀ n x, (n, x) ∈ ns.zip xs →
    Supplied acts x ∧ ∃ t, rd.exprTy (atomExpr n) = some t ∧ valueTy st x = some t

theorem parts_inputs (laws : StateLaws σ) (wf : WF st) (roots : Rooted rd B st)
    {fuel : Nat} {ns : List Tree} {ps : List (List (Act σ) × String)} (made : PartsOf rd fuel ns ps)
    (types : ∀ n ∈ ns, AtomTyped rd B n) (formed : st.actsFormed (ps.flatMap (·.1)) = true) :
    Inputs (st.applyAll (ps.flatMap (·.1))) (ps.flatMap (·.1)) rd ns (ps.map (·.2)) := by
  induction made generalizing st with
  | nil => exact ⟨rfl, by simp⟩
  | @cons n ns p ps name first _ ih =>
    obtain ⟨as, x⟩ := p
    simp only [List.flatMap_cons, List.map_cons] at formed ⊢
    obtain ⟨left, right⟩ := formed_append formed
    have next := applyAll_wf laws wf left
    have rest := ih next (roots.along laws wf left (Formed.atom_rootless first))
      (fun y hy => types y (List.mem_cons_of_mem _ hy)) right
    rw [State.applyAll_append]
    refine ⟨congrArg Nat.succ rest.1, fun y i mem => ?_⟩
    rw [List.zip_cons_cons] at mem
    rcases List.mem_cons.1 mem with eq | tail
    · cases eq
      obtain ⟨t, node, read⟩ := atom_value laws first wf left roots (types _ List.mem_cons_self)
      exact ⟨(supplied_atom first).2.left _, t, read, (keeps_acts laws next right).value node⟩
    · obtain ⟨supplied, value⟩ := rest.2 y i tail
      exact ⟨supplied.right _, value⟩

theorem Inputs.values (laws : StateLaws σ) (counts : CountsFit σ) (wf : WF st)
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out)
    {v : SValuation} (held : out v)
    {memo : List (String × Option Held)}
    (same : ∀ n ∈ (st.applyAll acts).nodes,
      contentIn memo n.name = contentIn (evalAll σ v (st.applyAll acts)) n.name)
    {ns : List Tree} {xs : List String} (inputs : Inputs (st.applyAll acts) acts rd ns xs)
    (read : ∀ x ∈ xs, (st.applyAll acts).readsVal x = true)
    {ws : List Owned} (values : (xs.map (st.applyAll acts).canon).mapM (contentValue memo) = some ws) :
    ∃ ts, ns.map (fun n => rd.exprTy (atomExpr n)) = ts.map some ∧ TypedAs σ ts ws := by
  induction xs generalizing ns ws with
  | nil =>
    have empty : ns = [] := List.eq_nil_of_length_eq_zero inputs.1
    subst ns
    cases values
    exact ⟨[], rfl, rfl, by simp⟩
  | cons x xs ih =>
    cases ns with
    | nil => cases inputs.1
    | cons n ns =>
      rw [List.map_cons, List.mapM_cons] at values
      obtain ⟨w, head, values⟩ := Option.bind_eq_some_iff.1 values
      obtain ⟨rest, tail, values⟩ := Option.bind_eq_some_iff.1 values
      cases values
      obtain ⟨len, pairs⟩ := inputs
      rw [List.zip_cons_cons] at pairs
      obtain ⟨supplied, t, type, node⟩ := pairs n x List.mem_cons_self
      have typed := supplied_value_typed laws counts supplied wf.wellFormed formed taken held
        (read _ List.mem_cons_self)
      obtain ⟨k, mem, name⟩ := node_of_has (has_of_tyOf node)
      have content := same k mem
      rw [name] at content
      have fits := typed (.owned w) t (content.symm.trans (contentValue_some head)) node
      have first : σ.typed w t = true := (Bool.and_eq_true_iff.1 fits).2
      obtain ⟨ts, types, length, valid⟩ := ih (ns := ns)
        ⟨Nat.succ.inj len, fun y i h => pairs y i (List.mem_cons_of_mem _ h)⟩
        (fun y h => read y (List.mem_cons_of_mem _ h)) tail
      refine ⟨t :: ts, by rw [List.map_cons, type, types, List.map_cons], congrArg Nat.succ length, ?_⟩
      intro pair mem
      rw [List.zip_cons_cons] at mem
      rcases List.mem_cons.1 mem with rfl | later
      · exact first
      · exact valid pair later

theorem produced_row (laws : StateLaws σ) (counts : CountsFit σ) (wf : WF st)
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out)
    {x r : String} {xs : List String} {ty : σ.Ty} {ns : List Tree}
    (inputs : Inputs (st.applyAll acts) acts rd ns xs)
    (ready : (Act.row x r xs ty).formedIn (st.applyAll acts) = true)
    (result : ∀ (ts : List σ.Ty) (ws : List Owned) (w : Owned),
      ns.map (fun n => rd.exprTy (atomExpr n)) = ts.map some → TypedAs σ ts ws → σ.apply r ws = some w →
        σ.typed w ty = true) {c : ArrivalAt σ} :
    Produced ((st.applyAll acts).perform (.row x r xs ty))
      (FromAct (st.applyAll acts) (.row x r xs ty) b c out) x ty := by
  have before := applyAll_wf laws wf formed
  have after : WF ((st.applyAll acts).applyRow x r xs ty) := RootTypes.perform_wf laws before ready
  have node := value_row laws before ready
  refine ⟨node, ?_⟩
  intro _ u from_ h t content type
  obtain ⟨v, held, _, keeps⟩ := FormsProof.fromAct_keeps from_
  rw [Option.some.inj (type.symm.trans node)]
  simp only [Act.formedIn, Bool.and_eq_true] at ready
  obtain ⟨m, ys, found⟩ := applyRow_found laws before.wellFormed ready.1.1 r xs ty
  change contentIn (evalAll σ u ((st.applyAll acts).applyRow x r xs ty))
    (((st.applyAll acts).applyRow x r xs ty).canon x) = some h at content
  rw [← found.called, node_content after.wellFormed u found.mem, evalNode_val found.kind] at content
  have got := filter_some_eq content
  unfold nodeContent at got
  rw [found.kind] at got
  dsimp only at got
  rw [sameOperands_content laws found.same] at got
  obtain ⟨w, applied, rfl⟩ := Option.map_eq_some_iff.1 got
  obtain ⟨ws, values, gives⟩ := Option.bind_eq_some_iff.1 applied
  obtain ⟨ts, types, valid⟩ := Inputs.values laws counts wf formed taken held
    (fun n hn => (content_sub u before.wellFormed after.wellFormed found.kept n hn).trans (keeps n hn).symm)
    inputs (List.all_eq_true.1 ready.1.2) (operandValues_some _ _ values).1
  have fits := result ts ws w types valid gives
  exact Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed laws fits, fits⟩

/-- The result type in the row act is the type read back from the
expression. The list of operands is the one that gave its arguments. -/
theorem returned_operation (laws : StateLaws σ) (counts : CountsFit σ) (wf : WF st)
    (roots : Rooted rd B st) {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {e : Tree} {r x v : String} {ns : List Tree} {fuel : Nat} {ty : σ.Ty}
    (applied : rowApplied prm src e = some (r, ns))
    (eval : exprActs prm sp src rd σ.truth fuel x e = some (acts, v))
    (types : ∀ n ∈ ns, AtomTyped rd B n)
    (node : valueTy (st.applyAll acts) v = some ty)
    (result : ∀ (ts : List σ.Ty) (ws : List Owned) (w : Owned),
      ns.map (fun n => rd.exprTy (atomExpr n)) = ts.map some → TypedAs σ ts ws → σ.apply r ws = some w →
        σ.typed w ty = true)
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out) :
    Produced (st.applyAll acts) out x ty := by
  obtain ⟨_, _, ps, t, _, _, made, rfl, rfl, _⟩ := operation_shape applied eval Unit ([], 0) [] fuel
  obtain ⟨left, right⟩ := formed_append formed
  obtain ⟨c, mid, first, last⟩ := FormsProof.taken_split (ps.flatMap (·.1)) taken
  simp only [State.actsFormed, Bool.and_eq_true, and_true] at right
  have ready := right
  have values := parts_inputs laws wf roots made types left
  rw [State.applyAll_append] at node ⊢
  have actual := value_row laws (applyAll_wf laws wf left) ready
  obtain rfl := Option.some.inj (actual.symm.trans node)
  obtain ⟨_, _, sub, tail⟩ := FormsProof.taken_cons last
  cases tail
  exact (produced_row laws counts wf left first values ready result).restrict sub

end Kernel.DescribeProof.CalleeEnds
