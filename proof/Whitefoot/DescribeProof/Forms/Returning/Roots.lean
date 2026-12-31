module

public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Returning.Releasing

/-!
# The roots a statement's acts keep (part L8, #2124)

A postcondition reads the parameters of the function where it returns, so the
parameters are roots of the state there. Of an edge's acts, only a root's
leaving takes a root out of the state: an evaluation's acts, a write and a
binding's declaration leave every root the state has (`act_root`,
`acts_root`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting} {x : String}

/-- An act of an evaluation, a write or a binding's declaration. -/
def staying : Act σ → Bool
  | .atomic .. | .binder .. | .leave _ => false
  | _ => true

theorem setRoot_root {st : State σ} (r ver : String) (has : HasRoot st x) : HasRoot (st.setRoot r ver) x := by
  obtain ⟨y, mem, eq⟩ := has
  by_cases same : x = r
  · exact ⟨(r, ver), List.mem_cons_self, same.symm⟩
  · refine ⟨y, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem, ?_⟩), eq⟩
    exact bne_iff_ne.2 fun is => same (eq.symm.trans is)

theorem same_root {st st1 : State σ} (same : st1.roots = st.roots) (has : HasRoot st x) : HasRoot st1 x := by
  obtain ⟨y, mem, eq⟩ := has
  exact ⟨y, by rw [same]; exact mem, eq⟩

theorem addNode_root {st : State σ} (name : String) (k : NodeKind) (ty : σ.Ty) (has : HasRoot st x) :
    HasRoot (st.addNode name k ty) x :=
  same_root (addNode_roots st name k ty) has

theorem foldl_root {α : Type} {g : State σ → α → State σ} (each : ∀ st a, HasRoot st x → HasRoot (g st a) x) :
    ∀ (l : List α) (st : State σ), HasRoot st x → HasRoot (l.foldl g st) x
  | [], _, has => has
  | a :: l, st, has => foldl_root each l (g st a) (each st a has)

theorem declare_root {st : State σ} (y root v ver : String) (has : HasRoot st x) :
    HasRoot (st.declare y root v ver) x := by
  unfold State.declare
  dsimp only
  split
  · exact setRoot_root (st := st.addNode _ _ _) root ver (addNode_root _ _ _ has)
  · exact has

theorem writeThrough_root {st : State σ} (ref : String) (targets : List RefTarget) (place : SPath) (w : WriteKind)
    (ver : String) (region : State.ThroughSource) (has : HasRoot st x) :
    HasRoot (st.writeThrough ref targets place w ver region) x := by
  unfold State.writeThrough
  refine foldl_root (fun s a has => ?_) _ _ has
  obtain ⟨t, i⟩ := a
  dsimp only
  split
  · split
    · exact setRoot_root _ _ (addNode_root _ _ _ (addNode_root _ _ _ has))
    · exact has
  · exact has

theorem constRead_root {st : State σ} (name k : String) (has : HasRoot st x) : HasRoot (st.constRead name k) x := by
  have rest : StateProof.Bounds.Grown (st.constRoot k) (st.constRead name k) := by
    have read := grown_readInto (st.constRoot k) name (State.constRootName k) []
    unfold State.constRead
    dsimp only
    split
    · exact read.trans ((grown_addFact _ _ _ _ (by decide)).trans (grown_addFact _ _ _ _ (by decide)))
    · exact read
  refine same_root rest.roots ?_
  unfold State.constRoot
  dsimp only
  split
  · exact setRoot_root _ _ (addNode_root _ _ _ has)
  · exact has

/-- Such an act keeps each root of the state. -/
theorem act_root (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    (stays : staying act = true) (has : HasRoot st x) : HasRoot (st.perform act) x := by
  by_cases only : act.quiet = true
  · exact same_root (perform_quiet laws w act formed only).1.roots has
  · cases act with
    | constant name k => exact constRead_root name k has
    | write root place k ver => exact (write_root_iff st root ver _ _ x).2 has
    | through ref place k ver => exact writeThrough_root _ _ _ _ _ _ has
    | declare y root v ver => exact declare_root y root v ver has
    | atomic => cases stays
    | binder => cases stays
    | leave => cases stays
    | _ => exact absurd rfl only

theorem acts_root (laws : StateLaws σ) : ∀ (acts : List (Act σ)) {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → (∀ act ∈ acts, staying act = true) → HasRoot st x → HasRoot (st.applyAll acts) x
  | [], _, _, _, _, has => has
  | act :: acts, st, wf, formed, stays, has => by
    have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
    rw [Bool.and_eq_true] at formed
    have w := wellFormed_iff.1 wf
    exact acts_root laws acts (perform_addsWF laws w act formed.1).2.wellFormed formed.2
      (fun a mem => stays a (List.mem_cons_of_mem act mem)) (act_root laws w formed.1 (stays act List.mem_cons_self) has)

/-- The acts of an evaluation are such acts. -/
theorem rootless_stays {acts : List (Act σ)} (h : DescribeProof.Formed.Rootless acts) :
    ∀ act ∈ acts, staying act = true := by
  intro act mem
  have rootless := h act mem
  cases act <;> first | rfl | exact absurd rootless (by simp [DescribeProof.Formed.rooting])

end FormsProof

end Kernel
