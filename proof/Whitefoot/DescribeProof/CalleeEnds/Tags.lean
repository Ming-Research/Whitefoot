module

public import Whitefoot.DescribeProof.RootTypes.Code

/-!
# The variant of a constructed return value (part L8, #2189)

The last act of a construction either names the literal without fields
or names a value constructed from the fields. Both node definitions fix
the tag of any content they give, through later acts and joins.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {st T : State σ} {x : String} {k : Nat}

def Tagged (st : State σ) (x : String) (k : Nat) : Prop :=
  ∃ ty sv, (⟨x, .val sv, ty⟩ : SNode σ) ∈ st.nodes ∧
    ((∃ fs, sv = .construct k fs) ∨ sv = .lit (.agg false k .nil))

theorem Tagged.kept (h : Tagged st x k) (wf : st.WellFormed = true) (nodes : NodesKept st T) :
    Tagged T x k := by
  obtain ⟨ty, sv, mem, kind⟩ := h
  exact ⟨ty, sv, (node?_mem (nodes x _ (node?_of_mem (wf_parts wf).1 mem))).1, kind⟩

theorem Tagged.acts (laws : StateLaws σ) (h : Tagged st x k) (wf : WF st) {acts : List (Act σ)}
    (formed : st.actsFormed acts = true) : Tagged (st.applyAll acts) x k :=
  h.kept wf.wellFormed (RootTypes.keeps_acts laws wf formed).nodes

theorem Tagged.content (h : Tagged st x k) (wf : st.WellFormed = true) {v : SValuation} {w : Owned}
    (content : contentIn (evalAll σ v st) (st.canon x) = some (.owned w)) : w.tag? = some k := by
  obtain ⟨ty, sv, mem, kind⟩ := h
  obtain ⟨nr, ro, _⟩ := wf_parts wf
  have eq := fold_content v st.tyOf st.nodes nr ro _ mem
  rw [canon_of_has wf (has_of_mem mem)] at content
  rw [evalNode_val (sv := sv) rfl] at eq
  have got := filter_some_eq (eq.symm.trans content)
  rcases kind with ⟨fs, rfl⟩ | rfl
  · simp only [nodeContent, Option.map_eq_some_iff] at got
    obtain ⟨_, _, eq⟩ := got
    cases eq
    rfl
  · cases got
    rfl

/-- An act that names a value with a fixed tag. -/
inductive Makes (x : String) (k : Nat) : Act σ → Prop
  | literal (ty : σ.Ty) : Makes x k (.lit x (.agg false k .nil) ty)
  | construct (fs : List (SStep × String)) (ty : σ.Ty) : Makes x k (.construct x k fs ty)

theorem Makes.tagged {act : Act σ} (made : Makes x k act) (formed : act.formedIn st = true) :
    Tagged (st.perform act) x k := by
  cases made with
  | literal ty =>
    refine ⟨ty, .lit (.agg false k .nil), ?_, .inr rfl⟩
    unfold State.perform
    rw [addValue_new_nodes _ _ _ _ (fresh_name formed).new]
    exact List.mem_cons_self
  | construct fs ty =>
    have fresh : st.fresh x = true := (Bool.and_eq_true_iff.1 formed).1
    refine ⟨ty, .construct k (fs.map fun (s, y) => (s, st.canon y)), ?_, .inl ⟨_, rfl⟩⟩
    unfold State.perform
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self

theorem makes_in (laws : StateLaws σ) (wf : WF st) {acts : List (Act σ)}
    (formed : st.actsFormed acts = true) {act : Act σ} (mem : act ∈ acts) (made : Makes x k act) :
    Tagged (st.applyAll acts) x k := by
  induction acts generalizing st with
  | nil => cases mem
  | cons b bs ih =>
    have both : (b.formedIn st && (st.perform b).actsFormed bs) = true := formed
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.1 both
    have next := RootTypes.perform_wf laws wf first
    rcases List.mem_cons.1 mem with rfl | tail
    · exact (made.tagged first).acts laws next rest
    · exact ih next rest tail

theorem construction_makes {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {e : Tree} {ck : List Tree} {fields : List String}
    (call : e.kids = [.node "call" ck]) (resolved : resolveCall prm src (.node "call" ck) = .construction k fields)
    {acts : List (Act σ)} {v : String} (eval : exprActs prm sp src rd truth fuel x e = some (acts, v)) :
    ∃ act ∈ acts, Makes x k act := by
  cases fields with
  | nil =>
    simp only [exprActs, call, resolved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at eval
    obtain ⟨ty, _, rfl, _⟩ := eval
    exact ⟨_, List.mem_cons_self, .literal ty⟩
  | cons field fields =>
    simp only [exprActs, call, resolved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at eval
    obtain ⟨_, _, ty, _, fs, _, rfl, _⟩ := eval
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, .construct fs ty⟩

end Kernel.DescribeProof.CalleeEnds
