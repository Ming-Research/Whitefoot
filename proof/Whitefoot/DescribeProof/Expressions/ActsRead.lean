module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Selections

/-!
# Acts that name a value are taken (part L8, #2033)

An act of an expression names what a step of the row computes or reads. It is
taken where the node it makes has a content of its type (`NewNodesTaken`), and
after it the name stands for that content under every valuation the act admits
(`named_after`), a value of the type of the name's node. This file gives both for
a literal (`lit_named`) and for the read of a whole root (`whole_named`): the read of a version names an older value
or a new one, and either holds the version's content, which is what the
arrival's store holds at the root's place.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- The name `x` has a node in the state, of a type that `h` is a value of. -/
abbrev TypeHolds (st : State σ) (x : String) (h : Held) : Prop :=
  ∃ ty, st.tyOf (st.canon x) = some ty ∧ typedHeld σ h ty = true

/-- Under the valuation `v` the act changes nothing of the arrival and is
taken, and `name` then stands for `h`, a value of its type. -/
structure Named (st : State σ) (act : Act σ) (name : String) (a : ArrivalAt σ) (v : SValuation)
    (h : Held) : Prop where
  taken : ActTaken σ st v a a act
  value : (st.perform act).isVal ((st.perform act).canon name) = true
  content : contentIn (evalAll σ v (st.perform act)) ((st.perform act).canon name) = some h
  typed : TypeHolds (st.perform act) name h

/-- An act is taken where each valuation that covers the arrival, with the
contents one that the run admits gives the nodes, takes it, and its name stands
for the value after it. -/
theorem named_after {st : State σ} {act : Act σ} {name : String} {a : ArrivalAt σ} {prior : SValuation → Prop}
    {h : Held} (named : ∀ v, (∃ u, prior u ∧ CoversUnder σ st a u ∧ KeepsInputs st u v) → CoversUnder σ st a v →
      Named st act name a v h)
    (permit : ExchangeOrigin.Permit st act a a prior := by exact .ordinary trivial) :
    ActsTaken σ st [act] a a prior (FromAct st act a a prior) ∧
      ∀ w, FromAct st act a a prior w →
        contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some h ∧
          TypeHolds (st.perform act) name h := by
  refine ⟨FormsProof.taken_here (fun v holds covers =>
    (named v ⟨v, holds, covers, fun _ _ => rfl⟩ covers).taken) permit, ?_⟩
  rintro w ⟨v, batch, holds, covers, fresh, _, _, keeps⟩
  have one := named (v.supply batch) ⟨v, holds, covers, fun n _ => by rw [evalAll_supply v st batch fresh]⟩
    (coversUnder_supply batch fresh covers)
  refine ⟨?_, one.typed⟩
  rw [← keeps _ one.value]
  exact one.content

/-- The one node a read or a value adds has a content of its type where the
node its name stands for does. -/
theorem new_nodes {st T : State σ} {name : String} (named : ReadNamed st name T) (wf : T.WellFormed = true)
    {v : SValuation} {n : SNode σ} (mem : n ∈ T.nodes) (is : n.name = T.canon name) {h : Held}
    (content : contentIn (evalAll σ v T) n.name = some h) (typed : typedHeld σ h n.ty = true) :
    ∀ k ∈ T.nodes, st.has k.name = false → (contentIn (evalAll σ v T) k.name).isSome = true ∧
      ∀ h, contentIn (evalAll σ v T) k.name = some h → typedHeld σ h k.ty = true := by
  intro k memk new
  have called : k.name = name := by
    rcases named.nodes k memk with old | called
    · rw [has_of_mem old] at new
      cases new
    · exact called
  have same : k = n := by
    have one := node?_of_mem (wf_parts wf).1 memk
    have two := node?_of_mem (wf_parts wf).1 mem
    rw [is, named.self ⟨k, memk, called⟩, ← called, one] at two
    exact Option.some.inj two
  subst same
  rw [content]
  exact ⟨rfl, fun h' eq => by cases eq; exact typed⟩

/-! ## A literal -/

theorem lit_named (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name : String} {w : Owned}
    {ty : σ.Ty} (formed : (Act.lit name w ty).formedIn st = true) (typed : typedHeld σ (.owned w) ty = true)
    (a : ArrivalAt σ) (v : SValuation) : Named st (.lit name w ty) name a v (.owned w) := by
  obtain ⟨new, alias_, made, _⟩ := fresh_parts (show st.fresh name = true from formed)
  have alias_ : st.aliases.lookup name = none := Option.isNone_iff_eq_none.mp alias_
  have wf' := (perform_wf transfersExtend laws wf formed).2
  have named : ReadNamed st name (st.addValue name (.lit w) ty) :=
    readNamed_addValue new alias_ (ne_entry_of_made made) _ _
  have self : (st.addValue name (.lit w) ty).canon name = name := addValue_canon_self alias_ _ _
  have mem : (⟨name, .val (.lit w), ty⟩ : SNode σ) ∈ (st.addValue name (.lit w) ty).nodes := by
    rw [addValue_new_nodes st name _ ty new]
    exact List.mem_cons_self
  have wf' : (st.addValue name (.lit w) ty).WellFormed = true := wf'
  have content : contentIn (evalAll σ v (st.addValue name (.lit w) ty)) name = some (.owned w) := by
    have shown := node_content wf' v mem
    rw [evalNode_val rfl] at shown
    rw [shown]
    exact filter_some_of (inTypeRange_of_typedHeld typed)
  refine ⟨⟨rfl, new_nodes named wf' mem self.symm content typed⟩, ?_, ?_, ty, ?_, typed⟩
  · show (st.addValue name (.lit w) ty).isVal ((st.addValue name (.lit w) ty).canon name) = true
    rw [self]
    exact isVal_of_node (wf_parts wf').1 mem rfl
  · show contentIn _ ((st.addValue name (.lit w) ty).canon name) = _
    rw [self]
    exact content
  · show (st.addValue name (.lit w) ty).tyOf ((st.addValue name (.lit w) ty).canon name) = _
    rw [self]
    exact tyOf_of_mem (wf_parts wf').1 mem

/-! ## The read of a whole root -/

/-- A name given to the read of a whole version stands for what the version
holds, a reference included. -/
theorem version_named (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name ver : String}
    (fresh : st.fresh name = true) (wf' : (st.readVer name ver []).WellFormed = true) {v : SValuation} {h : Held}
    {ty : σ.Ty} (type : st.tyOf ver = some ty) (content : contentIn (evalAll σ v st) ver = some h)
    (typed : typedHeld σ h ty = true) :
    ∃ n ∈ (st.readVer name ver []).nodes, n.name = (st.readVer name ver []).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ contentIn (evalAll σ v (st.readVer name ver [])) n.name = some h := by
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh
  have alias_ : st.aliases.lookup name = none := Option.isNone_iff_eq_none.mp alias_
  have read := readable_of_wf wf
  obtain ⟨n, mem, is, nty, ⟨sv, kind⟩, holds⟩ :=
    readVer_found (path := []) (ver := ver) (ty := ty) laws read new alias_ (by rw [type]; rfl)
  have kept : contentIn (evalAll σ v (st.readVer name ver [])) ver = some h := by
    obtain ⟨k, memk, called⟩ := node_of_content content
    have same := content_sub v wf wf'
      (readVer_named laws read new alias_ (ne_entry_of_made made) ver []).spec.sub k memk
    rw [called] at same
    exact same.trans content
  refine ⟨n, mem, is, nty, ⟨sv, kind⟩, ?_⟩
  rcases holds.whole_cases rfl with here | ⟨k, memk, called, is_⟩
  · rw [node_content wf' v mem, evalNode_val here]
    unfold nodeContent
    rw [here]
    show Option.filter _ (readContent σ _ _ ver []) = _
    unfold readContent
    rw [ite_eq_left (by rfl), kept]
    exact filter_some_of (by rw [nty]; exact inTypeRange_of_typedHeld typed)
  · have shown := node_content wf' v memk
    rw [called, kept] at shown
    unfold evalNode nodeContent at shown
    rw [is_] at shown
    exact shown.symm

/-- The read of a root of the function's own, whole, is taken where the
arrival's store holds a value at the root's place and a reference there is
valid, and names that value. -/
theorem whole_named (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root ver : String}
    (formed : (Act.read (σ := σ) name root []).formedIn st = true) (own : st.formal? root = none)
    (at_ : st.rootVer root = some ver) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {p : Place}
    (place : a.place root = some p) {h : Held} (there : a.store.get? p = some h) (valid : holderValid a root = true) :
    Named st (.read name root []) name a v h := by
  have fresh : st.fresh name = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1
  have wf' := (perform_wf transfersExtend laws wf formed).2
  have known : st.versionRead root [] = true := versionRead_none [] own
  have performed : st.perform (.read name root []) = st.readVer name ver [] := by
    show st.readPlace name root [] = _
    unfold State.readPlace State.readInto State.projectionOf
    rw [ite_eq_left known, at_, own]
    rfl
  rw [performed] at wf'
  obtain ⟨q, atq, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
  rw [place] at atq
  cases atq
  unfold RootAgreement at agrees
  rw [own] at agrees
  obtain ⟨same, typedAs, _⟩ := agrees
  have content : contentIn (evalAll σ v st) ver = some h := same.symm.trans there
  obtain ⟨k, memk, called⟩ := node_of_content content
  have type : st.tyOf ver = some k.ty := by
    rw [← called]
    exact tyOf_of_mem (wf_parts wf).1 memk
  have typed : typedHeld σ h k.ty = true := typedAs h k.ty there type
  obtain ⟨n, mem, is, nty, ⟨sv, kind⟩, holds⟩ := version_named laws wf fresh wf' type content typed
  obtain ⟨new, alias_, made, _⟩ := fresh_parts fresh
  have named := readVer_named laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
    (ne_entry_of_made made) ver []
  have shown : contentIn (evalAll σ v (st.perform (.read name root [])))
      ((st.perform (.read name root [])).canon name) = some h := by
    rw [performed, ← is]
    exact holds
  refine ⟨⟨rfl, ?_, ?_, valid, ?_, ?_, ?_⟩, ?_, shown, n.ty, ?_, by rw [nty]; exact typed⟩
  · unfold NewNodesTaken
    rw [performed]
    exact new_nodes named wf' mem is holds (by rw [nty]; exact typed)
  · unfold formalValid
    rw [own]
    rfl
  · rw [known]
    rfl
  · rw [shown]
    rfl
  · rw [performed]
    exact named_typed wf' mem is holds (by rw [nty]; exact typed)
  · rw [performed, ← is]
    exact isVal_of_node (wf_parts wf').1 mem kind
  · rw [performed, ← is]
    exact tyOf_of_mem (wf_parts wf').1 mem

end DescribeProof
end Kernel
