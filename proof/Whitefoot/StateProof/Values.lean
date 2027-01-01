module

public import Whitefoot.CoverCheck
public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.CallReadInputs
public import Whitefoot.StateProof.Fits

/-!
# Piece 1 of part L8's proofs: the acts that make values (#894)

`valueActsCovered` proves `ValueActsCovered` from `TransfersExtend`: a
literal, a read, a read through a reference, a row's application, a
construction, a measure's read, a constant's read, a value of its own, a reference's
formation and a payload binder's referent keep a covered arrival covered
under the same valuation. Such an act leaves the store, the places and the
choices as they were and adds nodes, names for older values and facts, so
each case proves only that the facts it adds hold. A read that names an
older value publishes its type's facts over that value again. A constant's
first read also places the constant's root.

`sourceFactsHold_of_pieces` gives `SourceFactsHold` from `ValueActsCovered`
and `EdgeActsCovered` by cases on the act. The case split is exhaustive, so
a constructor of `Act` that neither statement lists, and that is no write,
fails this file's build.

The file reads the lemmas of `StateProof/Basics.lean`,
`StateProof/Growing.lean`, `StateProof/Call.lean`,
`StateProof/Selections.lean` and `StateProof/CallReadInputs.lean`.
`research/investigations/spec-redesign/LEAN-L8.md`,
"The pieces of the proofs", says what the piece may take.
-/

@[expose] public section


namespace Kernel

/-- Every act but a write is listed by `ValueActsCovered` or by
`EdgeActsCovered`, so the two give `SourceFactsHold`. -/
theorem sourceFactsHold_of_pieces (hv : ValueActsCovered) (he : EdgeActsCovered) :
    SourceFactsHold := by
  intro σ st a a' v act hl hwf hf hc hw ht htk
  cases act with
  | lit n x ty => exact hv σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, rfl⟩) htk
  | read n r p => exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | readThrough n r p =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))) htk
  | row n r args ty =>
    exact hv σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | measureThrough n r p m =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))) htk
  | constant n k =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))) htk
  | own n ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))) htk
  | form n r p ty e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, rfl⟩)))))))) htk
  | formRange n len r p ty sel e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩))))))))) htk
  | refPart n r p ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, _, _, rfl⟩)))))))))) htk
  | construct n tag fields ty =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))))))))) htk
  | measureAt n r p m =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))))))))))) htk
  | lengthOf n r =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))))))) htk
  | slice n len r mode lo hi ty e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))))))))))))) htk
  | entries n len m s ty e =>
    exact hv σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, rfl⟩)))))))))))))) htk
  | declare x r y ver => exact he σ st a a' v _ hl hwf hf hc (Or.inl ⟨_, _, _, _, rfl⟩) htk
  | write r p w ver => exact (hw _ _ _ _ rfl).elim
  | through r p w ver => exact (ht _ _ _ _ rfl).elim
  | branch c t site => exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) htk
  | arm s arms k site =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) htk
  | atomic r ver ty site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))) htk
  | binder x u inside site =>
    exact he σ st a a' v _ hl hwf hf hc
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))) htk
  | leave r =>
    exact he σ st a a' v _ hl hwf hf hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))) htk

end Kernel

/-! ## The acts that make values

`StateProof/Growing.lean` carries an old covering to the larger state; each
act's case then proves only what it adds. -/

namespace Kernel
namespace StateProof
namespace ValueActs

open Growing

variable {σ : StateSetting}

theorem name_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) : n.name = x := by
  unfold State.node? at h
  simpa using List.find?_some h

/-! ### A value of its own state and its type's facts -/

/-- A new value of a state keeps a covered arrival covered under the same
valuation where it has a content there. -/
theorem addValue_covers (hl : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {name : String} {sv : SVal} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hw' : (st.addValue name sv ty).WellFormed = true) (hfr : st.fresh name = true)
    (hcontent : (contentIn (evalAll σ v (st.addValue name sv ty)) name).isSome = true)
    (hc : CoversUnder σ st a v) : CoversUnder σ (st.addValue name sv ty) a v := by
  obtain ⟨hhas, _, hmade, _⟩ := fresh_parts hfr
  have hsub := (addValue_keeps st name sv ty).1
  have hnodes := addValue_new_nodes st name sv ty hhas
  have hentry : ∀ x, (st.addValue name sv ty).has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    rcases addValue_has hx with h | h
    · exact absurd h.symm (ne_entry_of_made hmade x)
    · exact h
  refine coversUnder_grow hw hw' hsub (addValue_joins st name sv ty)
    (roots_grow hw hw' hsub (addValue_roots st name sv ty) (addValue_known st name sv ty)
      (addValue_names st name sv ty) hentry hc) ?_ hc
  intro fact hm
  rcases addValue_facts_mem st name sv ty hm with h | ⟨_, _, _, hs⟩
  · exact Or.inl h
  · refine Or.inr fun _ => ⟨fun _ => ?_, fun _ x hx _ => ?_⟩
    · have hn : (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.addValue name sv ty).nodes := by
        rw [hnodes]
        exact List.mem_cons_self
      exact typeFacts_hold hl hw' v a.entry a.store a.history hn rfl fact.stated hs
    · rw [typeFacts_names hs x hx]
      exact hcontent

/-- What `TransfersExtend` gives of a formed act. -/
theorem perform_wf (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {act : Act σ}
    (hw : st.WellFormed = true) (hf : act.formedIn st = true) :
    st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true :=
  (hT σ (fun _ _ => false) hl).2.1 st act hw hf

/-- The new node of a value of its own: its content, the act's
`NewNodesTaken` giving it. -/
theorem addValue_taken {st : State σ} {v : SValuation} {act : Act σ} {name : String} {sv : SVal}
    {ty : σ.Ty} (hp : st.perform act = st.addValue name sv ty) (hhas : st.has name = false)
    (hn : NewNodesTaken σ st v act) :
    (contentIn (evalAll σ v (st.addValue name sv ty)) name).isSome = true := by
  have hm : (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.perform act).nodes := by
    rw [hp, addValue_new_nodes st name sv ty hhas]
    exact List.mem_cons_self
  have := (hn _ hm hhas).1
  rw [hp] at this
  exact this

theorem lit_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name : String} {w : Owned} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.lit name w ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.lit name w ty)) :
    ∃ u, CoversUnder σ (st.perform (.lit name w ty)) a' u ∧ ActOutput st (.lit name w ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.lit name w ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hfr : st.fresh name = true := hf
  have hp : st.perform (.lit name w ty) = st.addValue name (.lit w) ty := rfl
  have hw' := (perform_wf hT hl hw hf).2
  rw [hp] at hw'
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp]
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

theorem own_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name : String} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.own name ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.own name ty)) :
    ∃ u, CoversUnder σ (st.perform (.own name ty)) a' u ∧ ActOutput st (.own name ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.own name ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hfr : st.fresh name = true := hf
  have hp : st.perform (.own name ty) = st.addValue name .own ty := rfl
  have hw' := (perform_wf hT hl hw hf).2
  rw [hp] at hw'
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp]
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

theorem construct_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name : String} {tag : Nat} {fields : List (SStep × String)} {ty : σ.Ty}
    (hw : st.WellFormed = true) (hf : (Act.construct name tag fields ty).formedIn st = true)
    (hc : CoversUnder σ st a v) (htk : ActTaken σ st v a a' (.construct name tag fields ty)) :
    ∃ u, CoversUnder σ (st.perform (.construct name tag fields ty)) a' u ∧
      ActOutput st (.construct name tag fields ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.construct name tag fields ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hf' : (st.fresh name && fields.all fun f => st.readsVal f.2) = true := hf
  rw [Bool.and_eq_true] at hf'
  have hp : st.perform (.construct name tag fields ty) =
      st.addValue name (.construct tag (fields.map fun (s, x) => (s, st.canon x))) ty := rfl
  have hw' := (perform_wf hT hl hw hf).2
  rw [hp] at hw'
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp]
  exact addValue_covers hl hw hw' hf'.1 (addValue_taken hp (fresh_parts hf'.1).1 hn) hc

/-! ### What a state keeps through the small transfers -/

theorem fresh_ne_entry {st : State σ} {x : String} (h : st.fresh x = true) (y : String) :
    x ≠ entryVerName y := ne_entry_of_made (fresh_parts h).2.2.1 y

/-! ### Names `State.unused` gives -/

theorem target_ne_entry (st : State σ) (name y : String) : st.formationTarget name ≠ entryVerName y := by
  have h : "target ".toList = 't' :: ['a', 'r', 'g', 'e', 't', ' '] := by decide
  exact unused_ne_entry st [name] (c := 't') (cs := ['a', 'r', 'g', 'e', 't', ' '] ++ name.toList)
    (by rw [String.toList_append, h]; rfl) (by decide) y

theorem length_ne_entry (st : State σ) (name y : String) : st.unused ("length " ++ name) ≠ entryVerName y := by
  have h : "length ".toList = 'l' :: ['e', 'n', 'g', 't', 'h', ' '] := by decide
  exact unused_ne_entry st [] (c := 'l') (cs := ['e', 'n', 'g', 't', 'h', ' '] ++ name.toList)
    (by rw [String.toList_append, h]; rfl) (by decide) y

/-! ### New facts that hold -/

theorem relFact_true {st : State σ} {a : ArrivalAt σ} {v : SValuation} {fact : Fact} {r : Rel}
    (hs : fact.stated = .rel r) (hsrc : fact.source ≠ .type)
    (h : evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) r = some true) :
    FactTrue st a v fact := by
  intro _
  refine ⟨fun _ => ?_, fun he => absurd he hsrc⟩
  rw [hs]
  exact h

/-! ### Contents and values of nodes -/

theorem frame_node_owned {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History) :
    (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
      some { name := n.name, root := .binding ([], 0) n.name, held := .owned w, ty := n.ty } := by
  have hfh : frameHeld σ (evalAll σ v st) n = some (.owned w) := by
    unfold frameHeld
    rw [hc]
  have hlook : (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
      frameEntry σ (evalAll σ v st) n := by
    rw [frame_lookup _ _ _ _ (wf_parts hw).1, node?_of_mem (wf_parts hw).1 hn]
    rfl
  rw [hlook]
  obtain ⟨nm, kind, ty⟩ := n
  cases hk
  unfold frameEntry
  rw [hfh]
  rfl

theorem evalVal_node {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.name n.name) =
      some (Val.ofOwned w) := by
  have he := frame_node_owned hw hn hk hc entry now history
  have hb : List.lookup n.name (frameOf σ st (evalAll σ v st) entry now history).bound = none := rfl
  simp [evalVal, hb, he]

theorem evalVal_node_measure {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History)
    (m : String) (z : Int) (hz : σ.measure n.ty m w = some z) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.measure (.name n.name) m) =
      some (.int z) := by
  have he := frame_node_owned hw hn hk hc entry now history
  have hb : List.lookup n.name (frameOf σ st (evalAll σ v st) entry now history).bound = none := rfl
  have hr : readAt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) false (.name n.name) =
      some (.held (.binding ([], 0) n.name) (.owned w), n.ty, false) := by
    simp only [readAt, hb, he]
  rw [rel_evalVal_measure, hr]
  change (σ.measure n.ty m w).map Val.int = some (.int z)
  rw [hz]
  rfl

theorem evalVal_termOf {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : contentIn (evalAll σ v st) n.name = some (.owned w)) (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf n.name) =
      some (Val.ofOwned w) := by
  have hname := evalVal_node hw hn hk hc entry now history
  have hcontent := val_content hw hn hk hc
  unfold State.termOf
  rw [wf_canon hw n hn, node?_of_mem (wf_parts hw).1 hn]
  split
  · next b s z t heq =>
    have hn' := Option.some.inj heq
    rw [hn'] at hcontent
    have hw' : Held.owned (.int b s z) = .owned w := Option.some.inj hcontent
    cases hw'
    simp [evalVal, Val.ofOwned]
  · exact hname

theorem termOf_of_nodes {st st' : State σ} (hn : st'.nodes = st.nodes) (ha : st'.aliases = st.aliases) :
    st'.termOf = st.termOf := by
  funext x
  unfold State.termOf State.canon State.node?
  rw [hn, ha]

/-! ### Relations added by a fold -/

/-- A fold that adds a relation at each step, all from one source. -/
structure RelsAdded (st : State σ) (l : List (Rel × Nat)) (src : FactSource) (T : State σ) : Prop where
  kept : Kept st T
  nodes : T.nodes = st.nodes
  aliases : T.aliases = st.aliases
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨ ∃ r i, (r, i) ∈ l ∧ f.stated = .rel r ∧ f.source = src

theorem foldl_relsAdded {g : State σ → Rel × Nat → State σ} {src : FactSource}
    (hg : ∀ s r i, ∃ id, g s (r, i) = s.addFact id [] (.rel r) src) :
    ∀ (l : List (Rel × Nat)) (st : State σ), RelsAdded st l src (l.foldl g st)
  | [], st => ⟨Kept.refl st, rfl, rfl, fun _ h => Or.inl h⟩
  | (r, i) :: l, st => by
    obtain ⟨id, hid⟩ := hg st r i
    have ih := foldl_relsAdded hg l (g st (r, i))
    rw [hid] at ih
    rw [List.foldl_cons, hid]
    refine ⟨(addFact_kept st id [] (.rel r) src none).trans ih.kept, ih.nodes.trans (addFact_nodes _ _ _ _ _),
      ih.aliases.trans (addFact_aliases _ _ _ _ _), fun f hf => ?_⟩
    rcases ih.facts f hf with h | ⟨r', i', hm, h1, h2⟩
    · rcases addFact_mem st id [] (.rel r) src none h with h | h
      · exact Or.inl h
      · subst h
        exact Or.inr ⟨r, i, List.mem_cons_self, rfl, rfl⟩
    · exact Or.inr ⟨r', i', List.mem_cons_of_mem _ hm, h1, h2⟩

/-! ### A row's application -/

/-- What `State.applyRow` adds: the row's node with its type's facts and the
row's facts, or a name for an older application. -/
structure RowSpec (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) (T : State σ) : Prop where
  kept : Kept st T
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨
    ((⟨name, .val (.row r (args.map st.canon)), ty⟩ : SNode σ) ∈ T.nodes ∧
      (f.stated ∈ typeFacts σ name ty ∨
        ∃ rel ∈ σ.rowFacts r ((args.map st.canon).map (st.rowOperand r)) (.name name),
          f.stated = .rel rel ∧ f.source = .row))

theorem rowSpec_of_rels {st : State σ} {name r : String} {args : List String} {ty : σ.Ty} {T : State σ}
    (hhas : st.has name = false) (hne : ∀ x, name ≠ entryVerName x)
    (h : RelsAdded (st.addValue name (.row r (args.map st.canon)) ty)
      (σ.rowFacts r ((args.map st.canon).map (st.rowOperand r))
        (.name name)).zipIdx .row T) : RowSpec st name r args ty T := by
  refine ⟨(addValue_kept st name _ ty hne).trans h.kept, fun f hf => ?_⟩
  have hm : (⟨name, .val (.row r (args.map st.canon)), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [h.nodes, addValue_new_nodes st name _ ty hhas]
    exact List.mem_cons_self
  rcases h.facts f hf with h1 | ⟨rel, i, hi, h1, h2⟩
  · rcases addValue_facts_mem st name _ ty h1 with h1 | ⟨_, _, _, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hm, Or.inl h1⟩
  · refine Or.inr ⟨hm, Or.inr ⟨rel, ?_, h1, h2⟩⟩
    exact mem_of_mem_zipIdx hi

theorem applyRow_spec (st : State σ) (name r : String) (args : List String) (ty : σ.Ty)
    (hhas : st.has name = false) (hne : ∀ x, name ≠ entryVerName x) :
    RowSpec st name r args ty (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · refine ⟨alias_kept st name _, fun f hf => Or.inl ?_⟩
    rw [alias_facts] at hf
    exact hf
  · exact rowSpec_of_rels hhas hne (foldl_relsAdded (src := .row) (fun s r i => ⟨_, rfl⟩) _ _)

/-- The operands' terms have the values the row reads. -/
theorem mapM_operand {operand : String → Term} {f : RelFrame σ.toRelSetting}
    {memo : List (String × Option Held)} :
    ∀ (xs : List String) (ws : List Owned),
      (∀ y ∈ xs, ∀ w, contentValue memo y = some w →
        evalVal σ.toRelSetting f (operand y) = some (Val.ofOwned w)) →
      xs.mapM (contentValue memo) = some ws →
      (xs.map operand).mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned)
  | [], ws, _, h => by
    have hw : [] = ws := by simpa using h
    subst hw
    simp
  | x :: xs, ws, hx, h => by
    rw [List.mapM_cons] at h
    cases h1 : contentValue memo x with
    | none => simp [h1] at h
    | some w =>
      cases h2 : xs.mapM (contentValue memo) with
      | none => simp [h1, h2] at h
      | some ws' =>
        have hw : w :: ws' = ws := by simpa [h1, h2] using h
        subst hw
        have ih := mapM_operand xs ws' (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2
        have h3 := hx x List.mem_cons_self w h1
        rw [List.map_cons, List.mapM_cons]
        simp only [h3, ih]
        rfl

theorem eq_of_pairs : ∀ (xs ys : List String), xs.length = ys.length →
    ((xs.zip ys).all fun (x, y) => x == y) = true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, hn, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [eq_of_beq h.1, eq_of_pairs xs ys (Nat.succ.inj hn) h.2]

/-- Two lists of operands `StateSetting.sameOperands` takes for one give a row
one content, however the row reads an operand, so the older result an application names holds what the row gives
it. -/
theorem sameOperands_content (hl : StateLaws σ) {g : String → Option Owned} {r : String}
    {xs ys : List String} (h : σ.sameOperands (· == ·) r xs ys = true) :
    (xs.mapM g).bind (σ.apply r) = (ys.mapM g).bind (σ.apply r) := by
  unfold StateSetting.sameOperands at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Bool.and_eq_true] at h
    rw [eq_of_pairs xs ys (eq_of_beq h.1) h.2]
  · rw [Bool.and_eq_true] at h
    obtain ⟨hc, h⟩ := h
    obtain ⟨a, b, c, d, rfl, rfl, had, hbc⟩ :
        ∃ a b c d, xs = [a, b] ∧ ys = [c, d] ∧ a = d ∧ b = c := by
      split at h
      · rw [Bool.and_eq_true] at h
        exact ⟨_, _, _, _, rfl, rfl, eq_of_beq h.1, eq_of_beq h.2⟩
      · cases h
    subst had hbc
    cases ha : g a <;> cases hb : g b <;>
      first
      | (simp [ha, hb]; done)
      | (simp [ha, hb]; exact hl.row_commutes r _ _ hc)

/-- Arithmetic over state values alone gives the same answer with empty
stores. A row's coverage does not assume a store of folded constants. -/
private theorem scalar_input (f : RelFrame σ.toRelSetting) :
    ∀ t, State.scalarInput σ t = true →
      evalVal σ.toRelSetting { f with entry := {}, now := {} } t = evalVal σ.toRelSetting f t
  | .lit .., _ => rfl
  | .name x, h => by
    have none : σ.constant x = none := Option.isNone_iff_eq_none.mp h
    simp only [evalVal, RelFrame.lookup, constRead, none]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [State.scalarInput, Bool.and_eq_true] at h
    simp only [evalVal, scalar_input f a h.1, scalar_input f b h.2]
  | .flt .., h | .field .., h | .payload .., h | .index .., h | .entry .., h
  | .measure .., h | .row .., h | .deref .., h => by cases h

private theorem fixedFactor_value (hl : StateLaws σ) {st : State σ} {a : ArrivalAt σ}
    {v : SValuation} {n : SNode σ} {sv : SVal} {w : Owned} {r : String} {z : Int}
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) (hn : n ∈ st.nodes) (hk : n.kind = .val sv)
    (content : contentIn (evalAll σ v st) n.name = some (.owned w))
    (fixed : st.fixedFactor r n.name = some z) : Val.ofOwned w = .int z := by
  let fr := frameOf σ st (evalAll σ v st) {} {} a.history
  have constants : ConstantsRead σ.toRelSetting fr := by
    apply Bounds.constants_read hw
    intro x ty k _
    exact ⟨rfl, fun _ _ _ bad => by cases bad⟩
  have truth : ∀ p ∈ st.productBounds, evalRel σ.toRelSetting fr p = some true := by
    intro p hp
    obtain ⟨fact, hf, e⟩ := List.mem_filterMap.mp hp
    obtain ⟨mem, plain⟩ := List.mem_filter.mp hf
    obtain ⟨cond, route⟩ := Bool.and_eq_true_iff.mp plain
    have holds := (hc.2.2.2.2 fact mem (by rw [List.isEmpty_iff.mp cond]; rfl)).1
      (by unfold Fact.Selected; rw [Option.isNone_iff_eq_none.mp route]; trivial)
    split at e
    · rename_i op x y eq
      split at e
      · rename_i both
        cases e
        rw [eq] at holds
        let old := frameOf σ st (evalAll σ v st) a.entry a.store a.history
        obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp both
        change evalRel σ.toRelSetting { old with entry := {}, now := {} } (.cmp op x y) = _
        rw [evalRel, scalar_input old x hx, scalar_input old y hy]
        exact holds
      · cases e
    · cases e
  unfold State.fixedFactor at fixed
  split at fixed
  · cases fixed
  dsimp only at fixed
  split at fixed
  · rename_i hi neg upper lower
    split at fixed
    · rename_i same
      cases fixed
      have up := hl.sup_holds _ _ _ fr constants upper truth
      have lo := hl.sup_holds _ _ _ fr constants lower truth
      have val : evalVal σ.toRelSetting fr (.name n.name) = some (Val.ofOwned w) :=
        evalVal_node hw hn hk content {} {} a.history
      have he := eq_of_beq same
      cases h : Val.ofOwned w with
      | other obj => rw [evalRel, val, h] at up; cases up
      | int k =>
        have negative : evalVal σ.toRelSetting fr (.sub (.lit 128 true 0) (.name n.name)) =
            some (.int (0 - k)) := by
          rw [evalVal, val, h]
          rfl
        rw [evalRel, val, h] at up
        rw [evalRel, negative] at lo
        change some (decide (k ≤ z)) = some true at up
        change some (decide (0 - k ≤ neg)) = some true at lo
        have upperBound := of_decide_eq_true (Option.some.inj up)
        have lowerBound := of_decide_eq_true (Option.some.inj lo)
        congr 1
        omega
    · cases fixed
  · cases fixed

theorem row_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name r : String} {args : List String} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.row name r args ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.row name r args ty)) :
    ∃ u, CoversUnder σ (st.perform (.row name r args ty)) a' u ∧ ActOutput st (.row name r args ty) v u := by
  have htk' : a' = a ∧ NewNodesTaken σ st v (.row name r args ty) := htk
  obtain ⟨rfl, hn⟩ := htk'
  have hf' : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := hf
  simp only [Bool.and_eq_true] at hf'
  obtain ⟨⟨hfr, hargs⟩, _⟩ := hf'
  have hx := perform_wf hT hl hw hf
  have hspec : RowSpec st name r args ty (st.perform (.row name r args ty)) :=
    applyRow_spec st name r args ty (fresh_parts hfr).1 (fresh_ne_entry hfr)
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hw' := hx.2
  have hsub := hx.1.1.1
  unfold NewNodesTaken at hn
  generalize st.perform (.row name r args ty) = T at hn hw' hsub hspec ⊢
  refine kept_covers hw hw' hsub hspec.kept (fun f hf => ?_) hc
  rcases hspec.facts f hf with h | ⟨hm, h⟩
  · exact Or.inl h
  have hcs := (hn _ hm (fresh_parts hfr).1).1
  rcases h with h | ⟨rel, hrel, h1, h2⟩
  · exact Or.inr (typeFact_true hl hw' a' hm rfl hcs h)
  · refine Or.inr (relFact_true h1 (by rw [h2]; decide) ?_)
    obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hcs
    have hcont : ((((args.map st.canon).mapM (operandValue σ (evalAll σ v T) T.tyOf)).bind (σ.apply r)).map Held.owned) =
        some h0 := val_content hw' hm rfl hh0
    cases hws : (args.map st.canon).mapM (operandValue σ (evalAll σ v T) T.tyOf) with
    | none => rw [hws] at hcont; cases hcont
    | some ws =>
      rw [hws] at hcont
      have hcont' : (σ.apply r ws).map Held.owned = some h0 := hcont
      cases hz : σ.apply r ws with
      | none => rw [hz] at hcont'; cases hcont'
      | some z =>
        rw [hz] at hcont'
        have hh : Held.owned z = h0 := Option.some.inj hcont'
        subst hh
        refine hl.row_facts r _ (.name name) ws z _ hz (mapM_operand _ ws ?_ (operandValues_some _ ws hws).1)
          (evalVal_node hw' hm rfl hh0 a'.entry a'.store a'.history) rel hrel
        intro y hy w hyw
        obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hy
        obtain ⟨n, hnm, hname, sv, hk⟩ := isVal_mem (List.all_eq_true.1 hargs x hxm)
        rw [← hname] at hyw ⊢
        have old := (content_sub v hw hw' hsub n hnm).symm.trans (contentValue_some hyw)
        unfold State.rowOperand
        split
        · rename_i fixed
          have eq := fixedFactor_value hl hw hc hnm hk old fixed
          rw [eq]
          rfl
        · have same : T.termOf n.name = st.termOf n.name := by
            unfold State.termOf
            rw [wf_canon hw' _ (hsub n hnm), wf_canon hw _ hnm,
              node?_of_mem (wf_parts hw').1 (hsub n hnm), node?_of_mem (wf_parts hw).1 hnm]
          rw [← same]
          exact evalVal_termOf hw' (hsub n hnm) hk (contentValue_some hyw) a'.entry a'.store a'.history

/-! ### A measure's read -/

/-- What `State.measureRead` adds of a value whose type the state has. -/
structure MeasureSpecAt (st : State σ) (name x m base : String) (T : State σ) (linked : Bool) : Prop where
  kept : Kept st T
  canon : ∀ y, T.canon y = st.canon y
  sub : ∀ n ∈ st.nodes, n ∈ T.nodes
  made : ∀ ty, st.tyOf (st.canon x) = some ty →
    (⟨name, .val (.measure base m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes
  facts : ∀ f ∈ T.facts, f ∈ st.facts ∨ ∃ ty, st.tyOf (st.canon x) = some ty ∧
    (f.stated ∈ typeFacts σ name (σ.int 64 false) ∨
      ∃ rel ∈ σ.readFacts linked ty m (.name (st.canon x)) (.name name), f.stated = .rel rel ∧ f.source = .measure)

abbrev MeasureSpec (st : State σ) (name x m : String) :=
  MeasureSpecAt st name x m (st.canon x)

theorem measureSpec_of_rels {linked : Bool} {st : State σ} {name x m base : String} {ty : σ.Ty} {T : State σ}
    (hhas : st.has name = false) (hne : ∀ y, name ≠ entryVerName y) (hty : st.tyOf (st.canon x) = some ty)
    (h : RelsAdded (st.addValue name (.measure base m) (σ.int 64 false))
      (σ.readFacts linked ty m (.name (st.canon x))
        (.name name)).zipIdx .measure T) : MeasureSpecAt st name x m base T linked := by
  have hnodes := addValue_new_nodes st name (.measure base m) (σ.int 64 false) hhas
  refine ⟨(addValue_kept st name _ _ hne).trans h.kept, fun y => ?_, fun n hn => ?_, fun _ _ => ?_, fun f hf => ?_⟩
  · rw [canon_of_aliases h.aliases, addValue_canon]
  · rw [h.nodes, hnodes]
    exact List.mem_cons_of_mem _ hn
  · rw [h.nodes, hnodes]
    exact List.mem_cons_self
  · rcases h.facts f hf with h1 | ⟨rel, i, hi, h1, h2⟩
    · rcases addValue_facts_mem st name _ _ h1 with h1 | ⟨_, _, _, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨ty, hty, Or.inl h1⟩
    · refine Or.inr ⟨ty, hty, Or.inr ⟨rel, ?_, h1, h2⟩⟩
      exact mem_of_mem_zipIdx hi

theorem measureRead_spec (st : State σ) (name x m : String) (hhas : st.has name = false)
    (hne : ∀ y, name ≠ entryVerName y) (linked := true) (base : String := st.canon x) :
    MeasureSpecAt st name x m base (st.measureRead name x m linked base) linked := by
  unfold State.measureRead
  dsimp only
  split
  · next ty hty =>
    exact measureSpec_of_rels hhas hne hty (foldl_relsAdded (src := .measure) (fun s r i => ⟨_, rfl⟩) _ _)
  · next hty =>
    refine ⟨Kept.refl st, fun _ => rfl, fun _ h => h, fun ty h => ?_, fun _ h => Or.inl h⟩
    rw [hty] at h
    cases h

/-- What the content of a measure's node says of the value it measures. -/
theorem measure_content {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {name x m : String}
    (hm : (⟨name, .val (.measure x m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes)
    (hc : (contentIn (evalAll σ v T) name).isSome = true) :
    ∃ w ty z, contentIn (evalAll σ v T) x = some (.owned w) ∧ T.tyOf x = some ty ∧ σ.measure ty m w = some z ∧
      contentIn (evalAll σ v T) name = some (.owned (.int 64 false z)) := by
  obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hc
  have hcont := val_content hw hm rfl hh0
  unfold nodeContent at hcont
  dsimp only at hcont
  split at hcont
  · next w ty hw1 hty =>
    cases hz : σ.measure ty m w with
    | none => rw [hz] at hcont; cases hcont
    | some z =>
      rw [hz] at hcont
      have hh : Held.owned (.int 64 false z) = h0 := Option.some.inj hcont
      subst hh
      exact ⟨w, ty, z, contentValue_some hw1, hty, hz, hh0⟩
  · cases hcont

/-- The facts a measure's read adds hold where the measure has a content. -/
theorem measure_facts_true (hl : StateLaws σ) {T : State σ} (hw : T.WellFormed = true) (a : ArrivalAt σ)
    {v : SValuation} {name m : String} {ty : σ.Ty} {n : SNode σ}
    (hn : n ∈ T.nodes) {sv : SVal} (hk : n.kind = .val sv) (hty : T.tyOf n.name = some ty)
    (hm : (⟨name, .val (.measure n.name m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes)
    (hc : (contentIn (evalAll σ v T) name).isSome = true) {f : Fact}
    (h : f.stated ∈ typeFacts σ name (σ.int 64 false) ∨
      ∃ rel ∈ σ.measureFacts ty m (.name n.name) (.name name), f.stated = .rel rel ∧ f.source = .measure) :
    FactTrue T a v f := by
  rcases h with h | ⟨rel, hrel, h1, h2⟩
  · exact typeFact_true hl hw a hm rfl hc h
  · obtain ⟨w, ty', z, hx, hty', hz, hh⟩ := measure_content hw hm hc
    rw [hty] at hty'
    cases hty'
    exact relFact_true h1 (by rw [h2]; decide)
      (hl.literal_measures ty m _ (.name name) _ w z (evalVal_node hw hn hk hx a.entry a.store a.history) hz
        (evalVal_node hw hm rfl hh a.entry a.store a.history) rel hrel)

theorem linked_facts_true (hl : StateLaws σ) {T : State σ} (hw : T.WellFormed = true) (a : ArrivalAt σ)
    {v : SValuation} {name m : String} {ty : σ.Ty} {n : SNode σ}
    (hn : n ∈ T.nodes) {sv : SVal} (hk : n.kind = .val sv) (hty : T.tyOf n.name = some ty)
    (hm : (⟨name, .val (.measure n.name m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes)
    (hc : (contentIn (evalAll σ v T) name).isSome = true) {f : Fact}
    (typed : ∀ c, contentIn (evalAll σ v T) n.name = some (.owned c) → σ.typed c n.ty = true)
    {rel : Rel} (mem : rel ∈ σ.fullMeasureFacts ty m (.name n.name) (.name name))
    (stated : f.stated = .rel rel) (src : f.source = .measure) : FactTrue T a v f := by
  obtain ⟨w, ty', z, hx, hty', hz, hh⟩ := measure_content hw hm hc
  rw [hty] at hty'
  cases hty'
  have eq := (tyOf_of_mem (wf_parts hw).1 hn).symm.trans hty
  cases Option.some.inj eq
  exact relFact_true stated (by rw [src]; decide)
    (hl.measures _ m _ (.name name) _ w z (evalVal_node hw hn hk hx a.entry a.store a.history) hz
      (evalVal_node hw hm rfl hh a.entry a.store a.history) (typed w hx)
      (evalVal_node_measure hw hn hk hx a.entry a.store a.history) rel mem)

/-! ### Reads -/

theorem readable_of_wf {st : State σ} (hw : st.WellFormed = true) : Readable st :=
  ⟨wf_canon hw, fun _ _ _ _ h => wf_value hw (List.mem_of_find?_eq_some h), (wf_parts hw).1⟩

theorem pathTy_canonical (f : String → String) : ∀ (p : SPath) (ty : σ.Ty),
    pathTy σ ty (p.canonical f) = pathTy σ ty p
  | [], _ => rfl
  | .field x :: rest, ty => by
    show ((σ.field ty x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.field ty x).bind fun (_, t) => pathTy σ t rest
    cases σ.field ty x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .payload u x :: rest, ty => by
    show ((σ.payloadField ty u x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.payloadField ty u x).bind fun (_, t) => pathTy σ t rest
    cases σ.payloadField ty u x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .index x :: rest, ty => by
    show ((σ.element ty).bind fun t => pathTy σ t (SPath.canonical rest f)) =
      (σ.element ty).bind fun t => pathTy σ t rest
    cases σ.element ty with
    | none => rfl
    | some t => exact pathTy_canonical f rest t

theorem readInto_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadSpec st name (st.readInto name root path) := by
  unfold State.readInto
  cases st.rootVer root with
  | none => exact readSpec_refl st name
  | some ver =>
    dsimp only
    cases st.projectionOf root with
    | none => exact readVer_spec hl hr hhas hal hne ver path
    | some ref =>
      dsimp only
      cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact readSpec_refl st name
      | some ty => exact addValue_readSpec hhas hal hne _ _

theorem readPlace_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadSpec st name (st.readPlace name root path) := by
  unfold State.readPlace
  cases st.versionRead root path with
  | true => exact readInto_spec hl hr hhas hal hne root path
  | false =>
    show ReadSpec st name (match ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
      | some ty => st.addValue name .own ty
      | none => st)
    cases ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
    | none => exact readSpec_refl st name
    | some ty => exact addValue_readSpec hhas hal hne _ _

/-- The value a read of a place names, where the root's version has the
path: an input of its own where the read is not one of the version, else the
version's read, at an offset of the projection where the root has one. -/
theorem readPlace_found (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) {root ver : String} {path : SPath} {ty : σ.Ty}
    (hv : st.rootVer root = some ver) (hty : (st.tyOf ver).bind (fun t => pathTy σ t path) = some ty) :
    ∃ n ∈ (st.readPlace name root path).nodes, n.name = (st.readPlace name root path).canon name ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧
      ((st.versionRead root path = false ∧ n.name = name ∧ n.kind = .val .own) ∨
        st.versionRead root path = true ∧
          ((st.projectionOf root = none ∧
              HoldsRead (st.readPlace name root path) ver (path.canonical st.canon) n) ∨
            ∃ ref, st.projectionOf root = some ref ∧
              n.kind = .val (.slot ver (st.rangeSource root ref) (path.canonical st.canon)))) := by
  have added : ∀ sv, (⟨name, .val sv, ty⟩ : SNode σ) ∈ (st.addValue name sv ty).nodes := fun sv => by
    rw [addValue_new_nodes st name sv ty hhas]
    exact List.mem_cons_self
  cases hvr : st.versionRead root path with
  | false =>
    have he : st.readPlace name root path = st.addValue name .own ty := by
      unfold State.readPlace
      rw [ite_eq_right (by rw [hvr]; exact Bool.false_ne_true), hv]
      show (match (st.tyOf ver).bind (fun t => pathTy σ t path) with
        | some ty => st.addValue name .own ty
        | none => st) = _
      rw [hty]
    rw [he]
    exact ⟨_, added .own, (addValue_canon_self hal _ _).symm, rfl, ⟨_, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | true =>
    have hi : st.readPlace name root path = st.readInto name root path := by
      unfold State.readPlace
      exact ite_eq_left hvr
    cases hpr : st.projectionOf root with
    | none =>
      have he : st.readPlace name root path = st.readVer name ver path := by
        rw [hi]
        unfold State.readInto
        simp only [hv, hpr]
      have hty' : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) = some ty := by
        rw [← hty]
        congr 1
        funext t
        exact pathTy_canonical _ path t
      rw [he]
      obtain ⟨n, hn, h1, h2, h3, h4⟩ := readVer_found hl hr hhas hal hty'
      exact ⟨n, hn, h1, h2, h3, Or.inr ⟨rfl, Or.inl ⟨rfl, h4⟩⟩⟩
    | some ref =>
      have he : st.readPlace name root path =
          st.addValue name (.slot ver (st.rangeSource root ref) (path.canonical st.canon)) ty := by
        rw [hi]
        unfold State.readInto
        simp only [hv, hpr, hty]
      rw [he]
      exact ⟨_, added _, (addValue_canon_self hal _ _).symm, rfl, ⟨_, rfl⟩, Or.inr ⟨rfl, Or.inr ⟨ref, rfl, rfl⟩⟩⟩

/-- A read keeps a covered arrival covered where the value it names has a
content. -/
theorem readSpec_covers (hl : StateLaws σ) {st T : State σ} {a : ArrivalAt σ} {v : SValuation} {name : String}
    (hw : st.WellFormed = true) (hw' : T.WellFormed = true) (hs : ReadSpec st name T)
    (hc : (contentIn (evalAll σ v T) (T.canon name)).isSome = true) (h : CoversUnder σ st a v) :
    CoversUnder σ T a v := by
  refine kept_covers hw hw' hs.sub hs.kept (fun f hf => ?_) h
  rcases hs.facts f hf with h1 | ⟨n, hn, ⟨sv, hk⟩, hname, h1⟩
  · exact Or.inl h1
  · rw [← hname] at hc
    exact Or.inr (typeFact_true hl hw' a hn hk hc h1)

theorem fresh_alias {st : State σ} {x : String} (h : st.fresh x = true) : st.aliases.lookup x = none :=
  lookup_none_of_isNone (fresh_parts h).2.1

theorem read_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} (hw : st.WellFormed = true)
    (hf : (Act.read name root path : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.read name root path)) :
    ∃ u, CoversUnder σ (st.perform (.read name root path)) a' u ∧ ActOutput st (.read name root path) v u := by
  obtain ⟨rfl, _, _, _, _, hcont, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1
  exact ⟨v, readSpec_covers hl hw (perform_wf hT hl hw hf).2
    (readPlace_spec hl (readable_of_wf hw) (fresh_parts hfr).1 (fresh_alias hfr) (fresh_ne_entry hfr) root path)
    hcont hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem alias_find_readSpec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) {p : SNode σ → Bool} {older : SNode σ} {ty : σ.Ty}
    (h : st.nodes.find? p = some older)
    (hp : ∀ m, p m = true → (∃ sv, m.kind = .val sv) ∧ σ.sameTy ty m.ty = true) :
    ReadSpec st name ((st.alias name older.name).addTypeFacts name older.name ty) := by
  obtain ⟨⟨sv, hk⟩, hs⟩ := hp older (List.find?_some h)
  exact alias_readSpec hhas hr.canon (List.mem_of_find?_eq_some h) hk (hl.same_ty _ _ hs)

theorem readThrough_spec (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ref : String) (path : SPath) : ReadSpec st name (st.readThrough name ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact readSpec_refl st name
    | exact readVer_spec hl hr hhas hal hne _ _
    | exact addValue_readSpec hhas hal hne _ _
    | (refine alias_find_readSpec hl hr hhas (by assumption) ?_
       intro m hm
       split at hm
       · next rs sel hk =>
         simp only [Bool.and_eq_true] at hm
         exact ⟨⟨_, hk⟩, hm.2⟩
       · cases hm)

theorem readThrough_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} (hw : st.WellFormed = true)
    (hf : (Act.readThrough name ref path : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.readThrough name ref path)) :
    ∃ u, CoversUnder σ (st.perform (.readThrough name ref path)) a' u ∧
      ActOutput st (.readThrough name ref path) v u := by
  obtain ⟨rfl, _, _, t, p, h, _, _, _, hcont, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1
  have hsome : (contentIn (evalAll σ v (st.readThrough name ref path))
      ((st.readThrough name ref path).canon name)).isSome = true := by
    rw [hcont]
    rfl
  exact ⟨v, readSpec_covers hl hw (perform_wf hT hl hw hf).2
    (readThrough_spec hl (readable_of_wf hw) (fresh_parts hfr).1 (fresh_alias hfr) (fresh_ne_entry hfr) ref path)
    hsome hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-! ### A program's reads of a measure and of a run's length

A value its operands determine is one with an older node of the same
definition. The measure of a place is that of the value `State.readMeasured`,
or through a reference `State.readMeasuredThrough`, gives the place, a node the program names nowhere. -/

/-- What a step that names one value `name` makes: `ReadSpec`, with no node
and no name beside `name`'s, and `name` standing for a value or for nothing. -/
structure ReadNamed (st : State σ) (name : String) (W : State σ) : Prop where
  spec : ReadSpec st name W
  nodes : ∀ n ∈ W.nodes, n ∈ st.nodes ∨ n.name = name
  aliases : ∀ y, y ≠ name → W.aliases.lookup y = st.aliases.lookup y
  self : (∃ n ∈ W.nodes, n.name = name) → W.canon name = name
  value : (∀ n ∈ W.nodes, n.name ≠ W.canon name) ∨ ∃ n ∈ W.nodes, n.name = W.canon name ∧ ∃ sv, n.kind = .val sv

theorem canon_unaliased {st : State σ} {x : String} (h : st.aliases.lookup x = none) : st.canon x = x := by
  unfold State.canon
  rw [h]
  rfl

theorem not_named {st : State σ} {name : String} (hhas : st.has name = false) {n : SNode σ} (hn : n ∈ st.nodes) :
    n.name ≠ name := by
  intro he
  rw [← he, has_of_mem hn] at hhas
  cases hhas

theorem readNamed_refl {st : State σ} {name : String} (hhas : st.has name = false)
    (hal : st.aliases.lookup name = none) : ReadNamed st name st :=
  ⟨readSpec_refl st name, fun _ h => Or.inl h, fun _ _ => rfl, fun _ => canon_unaliased hal,
    Or.inl fun n hn => by
      rw [canon_unaliased hal]
      exact not_named hhas hn⟩

theorem readNamed_addValue {st : State σ} {name : String} (hhas : st.has name = false)
    (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x) (sv : SVal) (ty : σ.Ty) :
    ReadNamed st name (st.addValue name sv ty) := by
  have hcan := addValue_canon_self hal sv ty
  refine ⟨addValue_readSpec hhas hal hne sv ty, fun n hn => ?_, fun y _ => by rw [addValue_aliases], fun _ => hcan,
    Or.inr ⟨⟨name, .val sv, ty⟩, ?_, hcan.symm, sv, rfl⟩⟩
  · rw [addValue_new_nodes st name sv ty hhas] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Or.inr rfl
    · exact Or.inl hn
  · rw [addValue_new_nodes st name sv ty hhas]
    exact List.mem_cons_self

theorem alias_lookup_ne (st : State σ) (name x : String) {y : String} (hy : y ≠ name) :
    (st.alias name x).aliases.lookup y = st.aliases.lookup y := by
  unfold State.alias
  split
  · rfl
  · have hb : (y == name) = false := by simpa using hy
    simp only [List.lookup_cons, hb]

theorem readNamed_alias {st : State σ} {name : String} (hhas : st.has name = false)
    (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name) {n : SNode σ} (hn : n ∈ st.nodes)
    (hk : ∃ sv, n.kind = .val sv) : ReadNamed st name (st.alias name n.name) := by
  have hcan : (st.alias name n.name).canon name = n.name :=
    alias_canon_self hhas (fun he => not_named hhas hn he.symm) (hca n hn)
  refine ⟨⟨alias_kept st name n.name, fun m hm => by rw [alias_nodes]; exact hm,
    fun y hy => alias_canon_ne st name n.name hy, fun f hf => Or.inl (by rw [alias_facts] at hf; exact hf)⟩,
    fun m hm => Or.inl (by rw [alias_nodes] at hm; exact hm), fun y hy => alias_lookup_ne st name n.name hy,
    fun ⟨m, hm, he⟩ => ?_, Or.inr ⟨n, by rw [alias_nodes]; exact hn, hcan.symm, hk⟩⟩
  rw [alias_nodes] at hm
  exact absurd he (not_named hhas hm)

theorem readNamed_aliasTyped {st : State σ} {name : String} (hhas : st.has name = false)
    (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name) {n : SNode σ} (hn : n ∈ st.nodes)
    (hk : ∃ sv, n.kind = .val sv) {ty : σ.Ty} (hty : ty = n.ty) :
    ReadNamed st name ((st.alias name n.name).addTypeFacts name n.name ty) := by
  have h := readNamed_alias hhas hca hn hk
  have hcan := aliased_canon hhas hca hn ty
  have hnodes := aliased_nodes st name n.name ty
  obtain ⟨sv, hk'⟩ := hk
  refine ⟨alias_readSpec hhas hca hn hk' hty, fun m hm => Or.inl (by rw [hnodes] at hm; exact hm),
    fun y hy => by rw [addTypeFacts_aliases]; exact h.aliases y hy, fun ⟨m, hm, he⟩ => ?_,
    Or.inr ⟨n, by rw [hnodes]; exact hn, hcan.symm, sv, hk'⟩⟩
  rw [hnodes] at hm
  exact absurd he (not_named hhas hm)

/-- A private value, which has no fact of its type. -/
theorem readNamed_addNode {st : State σ} {name : String} (hhas : st.has name = false)
    (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x) (sv : SVal) (ty : σ.Ty) :
    ReadNamed st name (st.addNode name (.val sv) ty) := by
  have hcan : (st.addNode name (.val sv) ty).canon name = name := by
    rw [addNode_canon]
    exact canon_unaliased hal
  refine ⟨⟨(grow_addNode (fun _ => ⟨hal, hne⟩) _ ty).kept, addNode_keeps st name _ ty,
    fun y _ => addNode_canon st name _ ty y, fun f hf => Or.inl (by rw [addNode_facts] at hf; exact hf)⟩,
    fun n hn => ?_, fun y _ => by rw [addNode_aliases], fun _ => hcan,
    Or.inr ⟨⟨name, .val sv, ty⟩, ?_, hcan.symm, sv, rfl⟩⟩
  · rw [addNode_nodes st name _ ty hhas] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact Or.inr rfl
    · exact Or.inl hn
  · rw [addNode_nodes st name _ ty hhas]
    exact List.mem_cons_self

theorem ReadNamed.has {st W : State σ} {name y : String} (h : ReadNamed st name W) (hy : y ≠ name)
    (hhas : st.has y = false) : W.has y = false := by
  cases hw : W.has y with
  | false => rfl
  | true =>
    obtain ⟨n, hn, he⟩ := node_of_has hw
    rcases h.nodes n hn with h1 | h1
    · exact absurd he (not_named hhas h1)
    · exact absurd (he.symm.trans h1) hy

theorem ReadNamed.canon {st W : State σ} {name : String} (h : ReadNamed st name W) (hhas : st.has name = false)
    (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name) : ∀ n ∈ W.nodes, W.canon n.name = n.name := by
  intro n hn
  rcases h.nodes n hn with h1 | h1
  · rw [h.spec.canon n.name (not_named hhas h1)]
    exact hca n h1
  · rw [h1]
    exact h.self ⟨n, hn, h1⟩

theorem readVer_named (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ver : String) (path : SPath) : ReadNamed st name (st.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact readNamed_refl hhas hal
  · split
    · next x hx =>
      obtain ⟨n, hn, rfl, hty, hk, _⟩ := olderRead_spec hl hr hx
      exact readNamed_aliasTyped hhas hr.canon hn hk hty
    · exact readNamed_addValue hhas hal hne _ _

theorem readPlace_named (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) : ReadNamed st name (st.readPlace name root path) := by
  unfold State.readPlace
  split
  · unfold State.readInto
    cases st.rootVer root with
    | none => exact readNamed_refl hhas hal
    | some ver =>
      dsimp only
      cases st.projectionOf root with
      | none => exact readVer_named hl hr hhas hal hne ver path
      | some ref =>
        dsimp only
        cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
        | none => exact readNamed_refl hhas hal
        | some ty => exact readNamed_addValue hhas hal hne _ _
  · cases ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
    | none => exact readNamed_refl hhas hal
    | some ty => exact readNamed_addValue hhas hal hne _ _

theorem readMeasured_named (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (root : String) (path : SPath) (m : String) : ReadNamed st name (st.readMeasured name root path m) := by
  unfold State.readMeasured
  split
  · exact readPlace_named hl hr hhas hal hne root path
  · cases st.rootVer root with
    | none => exact readNamed_refl hhas hal
    | some ver =>
      dsimp only
      cases (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact readNamed_refl hhas hal
      | some ty =>
        dsimp only
        split
        · next n h =>
          have hp := List.find?_some h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          exact readNamed_alias hhas hr.canon (List.mem_of_find?_eq_some h) ⟨_, hp.1⟩
        · exact readNamed_addNode hhas hal hne _ _

theorem readThrough_named (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ref : String) (path : SPath) : ReadNamed st name (st.readThrough name ref path) := by
  have older : ∀ {p : SNode σ → Bool} {m : SNode σ} {ty : σ.Ty}, st.nodes.find? p = some m →
      (∀ n, p n = true → (∃ sv, n.kind = .val sv) ∧ σ.sameTy ty n.ty = true) →
      ReadNamed st name ((st.alias name m.name).addTypeFacts name m.name ty) := fun h hp => by
    obtain ⟨hk, hs⟩ := hp _ (List.find?_some h)
    exact readNamed_aliasTyped hhas hr.canon (List.mem_of_find?_eq_some h) hk (hl.same_ty _ _ hs)
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact readNamed_refl hhas hal
    | exact readVer_named hl hr hhas hal hne _ _
    | exact readNamed_addValue hhas hal hne _ _
    | (refine older (by assumption) ?_
       intro m hm
       split at hm
       · next rs sel hk =>
         simp only [Bool.and_eq_true] at hm
         exact ⟨⟨_, hk⟩, hm.2⟩
       · cases hm)

theorem readMeasuredThrough_named (hl : StateLaws σ) {st : State σ} (hr : Readable st) {name : String}
    (hhas : st.has name = false) (hal : st.aliases.lookup name = none) (hne : ∀ x, name ≠ entryVerName x)
    (ref : String) (path : SPath) (m : String) : ReadNamed st name (st.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact readThrough_named hl hr hhas hal hne ref path
  · split
    · exact readNamed_refl hhas hal
    · split
      · next n h =>
        have hp := List.find?_some h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact readNamed_alias hhas hr.canon (List.mem_of_find?_eq_some h) ⟨_, hp.1⟩
      · exact readNamed_addNode hhas hal hne _ _

theorem measuredName_ne_entry (st : State σ) (name y : String) : st.measuredName name ≠ entryVerName y := by
  have h : "measured ".toList = 'm' :: ['e', 'a', 's', 'u', 'r', 'e', 'd', ' '] := by decide
  exact unused_ne_entry st [name] (base := "measured " ++ name) (c := 'm')
    (cs := ['e', 'a', 's', 'u', 'r', 'e', 'd', ' '] ++ name.toList)
    (by rw [String.toList_append, h]; rfl) (by decide) y

theorem addSame_spec (hl : StateLaws σ) {st : State σ} (hca : ∀ n ∈ st.nodes, st.canon n.name = n.name)
    {name : String} (hhas : st.has name = false) (hal : st.aliases.lookup name = none)
    (hne : ∀ x, name ≠ entryVerName x) (sv : SVal) (ty : σ.Ty) :
    ReadSpec st name (st.addSame name sv ty) ∧
      (⟨(st.addSame name sv ty).canon name, .val sv, ty⟩ : SNode σ) ∈ (st.addSame name sv ty).nodes := by
  unfold State.addSame
  split
  · next m h =>
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hm := List.mem_of_find?_eq_some h
    have hty := hl.same_ty _ _ hp.2
    refine ⟨alias_readSpec hhas hca hm hp.1 hty, ?_⟩
    rw [aliased_canon hhas hca hm, aliased_nodes, hty, ← hp.1]
    exact hm
  · refine ⟨addValue_readSpec hhas hal hne sv ty, ?_⟩
    rw [addValue_canon_self hal, addValue_new_nodes _ _ _ _ hhas]
    exact List.mem_cons_self

/-- A program's read of a measure keeps a covered arrival covered where the
read has a content: `W` is the state once the measured value `x` is named. -/
theorem measureOf_covers (hl : StateLaws σ) {st W : State σ} {a : ArrivalAt σ} {v : SValuation} {name x m : String}
    (hw : st.WellFormed = true) (hw' : (W.measureOf name x m).WellFormed = true)
    (hca : ∀ n ∈ W.nodes, W.canon n.name = n.name) (hhas : W.has name = false)
    (hal : W.aliases.lookup name = none) (hne : ∀ y, name ≠ entryVerName y) (h1 : ReadSpec st x W)
    (hx : (∀ n ∈ W.nodes, n.name ≠ W.canon x) ∨ ∃ n ∈ W.nodes, n.name = W.canon x ∧ ∃ sv, n.kind = .val sv)
    (hcont : (contentIn (evalAll σ v (W.measureOf name x m)) ((W.measureOf name x m).canon name)).isSome = true)
    (source : MeasuredSourceTyped (W.measureOf name x m) v (W.canon x))
    (hc : CoversUnder σ st a v) : CoversUnder σ (W.measureOf name x m) a v := by
  rcases hx with hx | ⟨n, hn, hname, sv, hk⟩
  · have hty : W.tyOf (W.canon x) = none := by
      cases h : W.tyOf (W.canon x) with
      | none => rfl
      | some ty =>
        unfold State.tyOf at h
        obtain ⟨n, h2, _⟩ := Option.map_eq_some_iff.1 h
        exact absurd (name_of_node? h2) (hx n (List.mem_of_find?_eq_some h2))
    have he : W.measureOf name x m = W := by
      unfold State.measureOf
      dsimp only
      rw [hty]
    rw [he] at hw' ⊢
    refine kept_covers hw hw' h1.sub h1.kept (fun f hf => ?_) hc
    rcases h1.facts f hf with h | ⟨n, hn, _, hname, _⟩
    · exact Or.inl h
    · exact absurd hname (hx n hn)
  · cases hty : W.tyOf (W.canon x) with
    | none =>
      have hh := has_of_mem hn
      unfold State.tyOf at hty
      unfold State.has at hh
      rw [hname] at hh
      cases h : W.node? (W.canon x) with
      | none =>
        rw [h] at hh
        cases hh
      | some _ =>
        rw [h] at hty
        cases hty
    | some ty =>
      have hS := addSame_spec hl hca hhas hal hne (.measure (W.canon x) m) (σ.int 64 false)
      have hR : RelsAdded (W.addSame name (.measure (W.canon x) m) (σ.int 64 false))
          (σ.fullMeasureFacts ty m (.name (W.canon x))
            (.name ((W.addSame name (.measure (W.canon x) m) (σ.int 64 false)).canon name))).zipIdx .measure
          (W.measureOf name x m) := by
        unfold State.measureOf
        dsimp only
        rw [hty]
        exact foldl_relsAdded (src := .measure) (fun s r i => ⟨_, rfl⟩) _ _
      generalize W.addSame name (.measure (W.canon x) m) (σ.int 64 false) = S at hS hR
      generalize W.measureOf name x m = T at hw' hcont hR source ⊢
      obtain ⟨hS, hm⟩ := hS
      have hdist := (wf_parts hw').1
      have hWT : ∀ n ∈ W.nodes, n ∈ T.nodes := fun n hn => by
        rw [hR.nodes]
        exact hS.sub n hn
      have hnT := hWT n hn
      have hcan : T.canon name = S.canon name := canon_of_aliases hR.aliases name
      rw [← hcan, ← hname, ← hR.nodes] at hm
      obtain ⟨w, ty', z, hxc, _, _, _⟩ := measure_content hw' hm hcont
      have hxs : (contentIn (evalAll σ v T) n.name).isSome = true := by
        rw [hxc]
        rfl
      have htyT : T.tyOf n.name = some ty := by
        rw [← hname] at hty
        obtain ⟨n', h2, h3⟩ := Option.map_eq_some_iff.1 (show (W.node? n.name).map (·.ty) = some ty from hty)
        have h4 := tyOf_of_mem hdist (hWT n' (List.mem_of_find?_eq_some h2))
        rw [name_of_node? h2, h3] at h4
        exact h4
      refine kept_covers hw hw' (fun n hn => hWT n (h1.sub n hn)) ((h1.kept.trans hS.kept).trans hR.kept)
        (fun f hf => ?_) hc
      rcases hR.facts f hf with hf | ⟨rel, i, hi, h2, h3⟩
      · rcases hS.facts f hf with hf | ⟨k, hkm, ⟨svk, hkk⟩, hkn, hf⟩
        · rcases h1.facts f hf with hf | ⟨k, hkm, ⟨svk, hkk⟩, hkn, hf⟩
          · exact Or.inl hf
          · refine Or.inr (typeFact_true hl hw' a (hWT k hkm) hkk ?_ hf)
            rw [hkn, ← hname]
            exact hxs
        · refine Or.inr (typeFact_true hl hw' a (by rw [hR.nodes]; exact hkm) hkk ?_ hf)
          rw [hkn, ← hcan]
          exact hcont
      · have hrel := mem_of_mem_zipIdx hi
        rw [← hcan, ← hname] at hrel
        exact Or.inr (linked_facts_true hl hw' a hnT hk htyT hm hcont (source.2 n hnT hname) hrel h2 h3)

theorem measureAt_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} {m : String} (hw : st.WellFormed = true)
    (hf : (Act.measureAt name root path m : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.measureAt name root path m)) :
    ∃ u, CoversUnder σ (st.perform (.measureAt name root path m)) a' u ∧
      ActOutput st (.measureAt name root path m) v u := by
  obtain ⟨rfl, _, _, _, hcont, source⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨hy1, hy2, hy3⟩ := unused_apart st ("measured " ++ name) [name]
  have hne : name ≠ st.measuredName name := fun he => hy1 (by
    rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
    exact List.mem_cons_self)
  have N := readMeasured_named hl (readable_of_wf hw) (name := st.measuredName name) hy2 hy3
    (measuredName_ne_entry st name) root path m
  have hp : st.perform (.measureAt name root path m) =
      (st.readMeasured (st.measuredName name) root path m).measureOf name (st.measuredName name) m := rfl
  have hcont' : (contentIn (evalAll σ v (st.perform (.measureAt name root path m)))
      ((st.perform (.measureAt name root path m)).canon name)).isSome = true := hcont
  rw [hp] at hw' hcont' ⊢
  exact measureOf_covers hl hw hw' (N.canon hy2 (wf_canon hw)) (N.has hne (fresh_parts hfr).1)
    ((N.aliases name hne).trans (fresh_alias hfr)) (fresh_ne_entry hfr) N.spec N.value hcont' source hc

theorem measureThrough_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} {m : String} (hw : st.WellFormed = true)
    (hf : (Act.measureThrough name ref path m : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.measureThrough name ref path m)) :
    ∃ u, CoversUnder σ (st.perform (.measureThrough name ref path m)) a' u ∧
      ActOutput st (.measureThrough name ref path m) v u := by
  obtain ⟨rfl, _, _, _, hcont, source⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨hy1, hy2, hy3⟩ := unused_apart st ("measured " ++ name) [name]
  have hne : name ≠ st.measuredName name := fun he => hy1 (by
    rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
    exact List.mem_cons_self)
  have N := readMeasuredThrough_named hl (readable_of_wf hw) (name := st.measuredName name) hy2 hy3
    (measuredName_ne_entry st name) ref path m
  have hp : st.perform (.measureThrough name ref path m) =
      (st.readMeasuredThrough (st.measuredName name) ref path m).measureOf name (st.measuredName name) m := rfl
  have hcont' : (contentIn (evalAll σ v (st.perform (.measureThrough name ref path m)))
      ((st.perform (.measureThrough name ref path m)).canon name)).isSome = true := hcont
  rw [hp] at hw' hcont' ⊢
  exact measureOf_covers hl hw hw' (N.canon hy2 (wf_canon hw)) (N.has hne (fresh_parts hfr).1)
    ((N.aliases name hne).trans (fresh_alias hfr)) (fresh_ne_entry hfr) N.spec N.value hcont' source hc

theorem lengthOf_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name ref : String} (hw : st.WellFormed = true)
    (hf : (Act.lengthOf name ref : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.lengthOf name ref)) :
    ∃ u, CoversUnder σ (st.perform (.lengthOf name ref)) a' u ∧ ActOutput st (.lengthOf name ref) v u := by
  obtain ⟨rfl, _, _, hcont⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1.1.1
  exact ⟨v, readSpec_covers hl hw (perform_wf hT hl hw hf).2
    (addSame_spec hl (wf_canon hw) (fresh_parts hfr).1 (fresh_alias hfr) (fresh_ne_entry hfr) _ _).1
    hcont hc, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-! ### The content of a version's read -/

theorem readContent_sub (v : SValuation) {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {ver : String} {p : SPath} (hver : st.has ver = true)
    (hp : ∀ x ∈ p.subscripts, st.has x = true) :
    readContent σ (evalAll σ v T) T.tyOf ver p = readContent σ (evalAll σ v st) st.tyOf ver p := by
  refine readContent_congr ver p (fun x hx => ?_) (tyOf_cases hw hw' hsub (Or.inl hver))
  rcases List.mem_cons.1 hx with rfl | hx
  · exact content_cases v hw hw' hsub (Or.inl hver)
  · exact content_cases v hw hw' hsub (Or.inl (hp x hx))

theorem intIn_eq (memo : List (String × Option Held)) : intIn memo = contentIndex memo := by
  funext x
  unfold intIn contentIndex contentValue
  cases contentIn memo x with
  | none => rfl
  | some h =>
    cases h with
    | owned w => cases w <;> rfl
    | _ => rfl

theorem placeUnder_eq (st : State σ) (v : SValuation) (root : String) (path : SPath) :
    placeUnder σ st v root path =
      match v.place root, st.rootVer root with
      | some p, some ver =>
        if let some ref := st.projectionOf root then
          (rangeAddress σ st v (st.rangeSource root ref) (path.canonical st.canon)).map Prod.fst
        else if (path.canonical st.canon).isEmpty then some p
        else
          match contentIn (evalAll σ v st) ver, st.tyOf ver with
          | some (.owned w), some ty =>
            (walkPath σ (intIn (evalAll σ v st)) w ty (path.canonical st.canon)).bind fun (q, _) =>
              if w.partAt q then some ⟨p.root, p.path ++ q⟩ else none
          | _, _ => none
      | _, _ => none := rfl

/-- What the version of a root with no projection holds along a path it may be
read along is what the store holds at the place the path names. -/
theorem version_read (hl : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) {root ver : String} {path : SPath} {q : Place} {u : Owned}
    {ty : σ.Ty} (hv : st.rootVer root = some ver) (hty : st.tyOf ver = some ty)
    (hread : st.versionRead root (path.canonical st.canon) = true)
    (hcanon : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.canon y = y)
    (hpr : st.projectionOf root = none) (hp : placeUnder σ st v root path = some q)
    (hu : readContent σ (evalAll σ v st) st.tyOf ver (path.canonical st.canon) = some (.owned u)) :
    ownedAt a.store q = some u := by
  obtain ⟨_, hpl, _, hroots, _⟩ := hc
  obtain ⟨p0, hp0, hag⟩ := hroots (root, ver) (mem_of_lookup _ hv)
  dsimp only at hp0 hag
  have hpv : v.place root = some p0 := by
    rw [hpl]
    exact hp0
  obtain ⟨V, r, ty', hV, hwalk, hat⟩ := readContent_parts hty hu
  have hq : q = ⟨p0.root, p0.path ++ r⟩ := by
    rw [placeUnder_eq, hpv, hv] at hp
    dsimp only at hp
    rw [hpr] at hp
    dsimp only at hp
    by_cases he : (path.canonical st.canon).isEmpty = true
    · rw [ite_eq_left he] at hp
      rw [List.isEmpty_iff.1 he] at hwalk
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hwalk
      rw [← hwalk.1, List.append_nil]
      exact (Option.some.inj hp).symm
    · rw [ite_eq_right he, contentValue_some hV, hty] at hp
      dsimp only at hp
      rw [intIn_eq, hwalk, Option.bind_some] at hp
      dsimp only at hp
      split at hp
      · exact (Option.some.inj hp).symm
      · cases hp
  rw [hq]
  exact version_held hw (versionOf_of_agreement hl hag) hty hpr hread hcanon hV hwalk hat

/-- What the version of a projected root holds at the offset a path names is
what the store holds at the place the path names. -/
theorem slot_read (hl : StateLaws σ) {st T : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (hw' : T.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (hc : CoversUnder σ st a v) {root ver ref : String} {path : SPath} {q : Place} {u : Owned} {ty : σ.Ty}
    (hv : st.rootVer root = some ver) (hver : st.has ver = true) (hty : st.tyOf ver = some ty)
    (hread : st.versionRead root (path.canonical st.canon) = true)
    (hsubs : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true)
    (hpr : st.projectionOf root = some ref) (hp : placeUnder σ st v root path = some q) {n : SNode σ}
    (hn : n ∈ T.nodes) (hk : n.kind = .val (.slot ver (st.rangeSource root ref) (path.canonical st.canon)))
    (hu : contentIn (evalAll σ v T) n.name = some (.owned u)) : ownedAt a.store q = some u := by
  obtain ⟨_, hpl, _, hroots, _⟩ := hc
  obtain ⟨p0, hp0, hag⟩ := hroots (root, ver) (mem_of_lookup _ hv)
  dsimp only at hp0 hag
  have hpv : v.place root = some p0 := by
    rw [hpl]
    exact hp0
  have hof := versionOf_of_agreement hl hag
  obtain ⟨d, hf, hm, rfl⟩ := projection_formal hpr
  obtain ⟨hhc, hrt⟩ := formal_base hl hw hag hpr hty
  obtain ⟨_, es, _, _, V, hh, _, _, hV, _⟩ := versionOf_projected hof hf hm hty
  have hsrc : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
    unfold State.rangeSource
    rw [hpr, canon_of_has hw hhc]
  rw [placeUnder_eq, hpv, hv] at hp
  dsimp only at hp
  rw [hpr] at hp
  dsimp only at hp
  rw [hsrc] at hp hk
  obtain ⟨⟨q', k⟩, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
  replace ha := (rangeAddress_spec ha).1
  simp only [hv, Option.bind_some, hh, hV] at ha
  have hreads : ∀ y ∈ n.reads, st.has y = true := by
    intro y hy
    unfold SNode.reads at hy
    rw [hk] at hy
    have h1 : y ∈ ver :: d.capture :: d.capture :: SPath.subscripts (path.canonical st.canon) := hy
    simp only [List.mem_cons] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · rw [h1]; exact hver
    · rw [h1]; exact hhc
    · rw [h1]; exact hhc
    · exact hsubs y h1
  have hnc := val_content hw' hn hk hu
  rw [nodeContent_congr v n (fun y hy => content_cases v hw hw' hsub (Or.inl (hreads y hy)))
    (fun y hy => tyOf_cases hw hw' hsub (Or.inl (hreads y hy)))] at hnc
  obtain ⟨nm, kind, nty⟩ := n
  dsimp only at hk
  subst hk
  simp only [nodeContent, RangeSource.read, Option.bind_eq_bind, Option.bind_some, hh, hV, ha] at hnc
  obtain ⟨u', hat, he⟩ := Option.map_eq_some_iff.1 hnc
  cases he
  exact slot_held hw hof hty hf hm hread (fun y hy => canon_of_has hw (hsubs y hy)) hrt hh hV ha hat

/-- A direct read outside a formal's known paths has the store's content. -/
theorem independentRead_own {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root : String} {path : SPath}
    (h : independentRead σ st v a name root path = true) :
    v.own name = (formalPlace σ st v a root path).bind a.store.get? := by
  unfold independentRead at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  cases ht : st.versionType root path with
  | none => rw [ht] at h; cases h
  | some ty =>
    rw [ht] at h
    exact sameHeld_eq (Bool.and_eq_true_iff.1 h).2

theorem own_content (v : SValuation) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    {n : SNode σ} (h : n.kind = .val .own) : nodeContent σ v memo tyOf n = v.own n.name := by
  obtain ⟨_, _, _⟩ := n
  cases h
  rfl

theorem subscripts_canonical (f : String → String) : ∀ p : SPath,
    SPath.subscripts (p.canonical f) = p.subscripts.map f
  | [] => rfl
  | .field _ :: rest => subscripts_canonical f rest
  | .payload _ _ :: rest => subscripts_canonical f rest
  | .index i :: rest => by
    show f i :: SPath.subscripts (SPath.canonical rest f) = f i :: (SPath.subscripts rest).map f
    rw [subscripts_canonical f rest]

/-! ### An extent's value in a larger state -/

/-- A term over a state's values has its integer in a larger state. -/
theorem evalVal_sub (v : SValuation) {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) {e : Term} (ht : st.termReadsValues e = true) {k : Int}
    (entry now : Store) (history : σ.History)
    (h : evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e = some k) :
    evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history) e = some (.int k) := by
  have hv : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e = some (.int k) := by
    unfold evalInt at h
    cases hx : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) e with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      cases x with
      | int z =>
        have hz : z = k := Option.some.inj h
        rw [hz]
      | other _ => cases h
  have hs : Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history)
      (.rel (.cmp .eq (.lit 128 true k) e)) := by
    show evalRel _ _ _ = some true
    simp [evalRel, evalVal, hv, Cmp.eval]
  unfold State.termReadsValues at ht
  rw [Bool.and_eq_true] at ht
  have hr : st.readsValues (.rel (.cmp .eq (.lit 128 true k) e)) = true := by
    unfold State.readsValues
    rw [List.all_eq_true]
    intro x hx
    have hx' : x ∈ e.names := by
      have h1 : x ∈ (((Term.lit 128 true k).reads ++ e.reads).filterMap Term.root?).eraseDups := hx
      rw [List.mem_eraseDups, List.filterMap_append, List.mem_append, reads_lit] at h1
      rcases h1 with h1 | h1
      · simp at h1
      · exact List.mem_eraseDups.2 h1
    rw [List.all_eq_true.1 ht.2 x hx']
    rfl
  have h1 := (holds_sub v hw hw' hsub entry now history _ hr rfl).1 hs
  have h2 : evalRel σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history)
    (.cmp .eq (.lit 128 true k) e) = some true := h1
  cases hx : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) entry now history) e with
  | none => simp [evalRel, evalVal, hx] at h2
  | some x =>
    cases x with
    | other w => simp [evalRel, evalVal, hx] at h2
    | int z =>
      have hz : k = z := by simpa [evalRel, evalVal, hx, Cmp.eval] using h2
      rw [hz]

theorem evalRel_eq {f : RelFrame σ.toRelSetting} {s t : Term} {z : Int}
    (hs : evalVal σ.toRelSetting f s = some (.int z)) (ht : evalVal σ.toRelSetting f t = some (.int z)) :
    evalRel σ.toRelSetting f (.cmp .eq s t) = some true := by
  simp [evalRel, hs, ht, Cmp.eval]

/-! ### A reference's formation -/

theorem extentAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {root : String} {path : SPath} {ty : σ.Ty}
    {e : Term} (h : extentAt σ st v a root path ty (some e) = true) :
    ∃ target q w k, σ.referent ty = some target ∧ placeUnder σ st v root path = some q ∧
      ((st.formal? root).isSome = true → formalPlace σ st v a root path = some q) ∧
      a.store.get? q = some (.owned w) ∧ σ.typed w target = true ∧ σ.measure target "len" w = some k ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) e = some k := by
  unfold extentAt at h
  dsimp only at h
  generalize hA : (if (st.formal? root).isSome then formalPlace σ st v a root path
    else placeUnder σ st v root path) = actual at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, h2⟩ := h
  have hform : (st.formal? root).isSome = true → formalPlace σ st v a root path = actual := by
    intro hs
    rw [← hA, ite_eq_left hs]
  split at h2
  · next target w hr hg =>
    split at h2
    · next k hm =>
      obtain ⟨typed, read⟩ := Bool.and_eq_true_iff.mp h2
      have h3 := beq_iff_eq.1 read
      cases actual with
      | none => cases hg
      | some q => exact ⟨target, q, w, k, hr, hp, hform, hg, typed, hm, h3⟩
    · cases h2
  · cases h2

theorem referencePath_spec {st : State σ} {root : String} {path : SPath} {ty : σ.Ty}
    (h : st.referencePath root path ty = true) :
    path.subscripts.all st.readsVal = true ∧ ∃ ver nm k t s target, st.rootVer root = some ver ∧
      st.node? ver = some ⟨nm, .ver k, t⟩ ∧ pathTy σ t path = some s ∧ σ.referent ty = some target ∧
      σ.sameTy s target = true := by
  unfold State.referencePath State.versionType at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases hv : st.rootVer root with
  | none => rw [hv] at h2; cases h2
  | some ver =>
    rw [hv] at h2
    have h3 : (match st.node? ver with
      | some ⟨_, .ver _, t⟩ => pathTy σ t path
      | _ => none).any (fun s => (σ.referent ty).any (σ.sameTy s)) = true := h2
    cases hn : st.node? ver with
    | none => rw [hn] at h3; cases h3
    | some n =>
      obtain ⟨nm, kind, t⟩ := n
      rw [hn] at h3
      cases kind with
      | val _ => cases h3
      | ver k =>
        dsimp only at h3
        cases hs : pathTy σ t path with
        | none => rw [hs] at h3; cases h3
        | some s =>
          rw [hs] at h3
          cases hr : σ.referent ty with
          | none => rw [hr] at h3; cases h3
          | some target =>
            rw [hr] at h3
            exact ⟨ver, nm, k, t, s, target, rfl, hn, hs, rfl, h3⟩

/-- The state with the reference a formation makes. -/
def withRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (ver : String) : State σ :=
  st.addValue name
    (.ref [{ cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }]) ty

theorem form_none_eq {st : State σ} {name root : String} {path : SPath} {ty : σ.Ty} {ver : String}
    (hv : st.rootVer root = some ver) :
    st.perform (.form name root path ty none) = withRef st name root path ty ver := by
  show st.formRef name root path ty none = _
  unfold State.formRef
  rw [hv]
  rfl

theorem form_some_eq {st : State σ} {name root : String} {path : SPath} {ty : σ.Ty} {ver : String} {e : Term}
    (hv : st.rootVer root = some ver) :
    st.perform (.form name root path ty (some e)) =
      (((withRef st name root path ty ver).readPlace (st.formationTarget name) root path).measureRead
        (((withRef st name root path ty ver).readPlace (st.formationTarget name) root path).unused
          ("length " ++ name)) (st.formationTarget name) "len").addFact s!"{name}:formation" []
        (.rel (.cmp .eq (.name (((withRef st name root path ty ver).readPlace (st.formationTarget name)
          root path).unused ("length " ++ name))) e)) .formation := by
  show st.formRef name root path ty (some e) = _
  unfold State.formRef
  rw [hv]
  rfl

theorem form_none_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.form name root path ty none).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.form name root path ty none)) :
    ∃ u, CoversUnder σ (st.perform (.form name root path ty none)) a' u ∧
      ActOutput st (.form name root path ty none) v u := by
  obtain ⟨rfl, hn, _⟩ := htk
  have hf' : ((st.fresh name && st.referencePath root path ty) && (true && st.passedKept root)) = true := hf
  simp only [Bool.and_eq_true] at hf'
  obtain ⟨⟨hfr, hrp⟩, _⟩ := hf'
  obtain ⟨_, ver, _, _, _, _, _, hv, _⟩ := referencePath_spec hrp
  have hp := form_none_eq (name := name) (path := path) (ty := ty) hv
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp] at hw' ⊢
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

/-- A node of a state is the node its name finds, where a state whose names
are distinct has every node of the first. -/
theorem node?_of_sub {S T : State σ} (hsub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (hT : noRepeat (T.nodes.map (·.name)) = true) {n : SNode σ} (hn : n ∈ S.nodes) : S.node? n.name = some n := by
  cases h : S.node? n.name with
  | none =>
    have h1 := has_of_mem hn
    unfold State.has at h1
    rw [h] at h1
    cases h1
  | some m =>
    have hm : m ∈ S.nodes := List.mem_of_find?_eq_some h
    have hname : m.name = n.name := name_of_node? h
    have h1 := node?_of_mem hT (hsub m hm)
    have h2 := node?_of_mem hT (hsub n hn)
    rw [hname, h2] at h1
    exact h1.symm

/-- A formation with an extent, by its steps: the reference (`w1`), the
read of its target (`s1`), the target's measured length (`M`) and the fact
that the length is the extent (`T`). -/
theorem formed_covers (hl : StateLaws σ) {st w1 s1 M T : State σ} {a : ArrivalAt σ} {v : SValuation}
    {name sel len id : String} {ty : σ.Ty} {svr : SVal} {e : Term} (hw : st.WellFormed = true)
    (hw' : T.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) (h1 : Kept st w1)
    (h1f : ∀ f ∈ w1.facts, f ∈ st.facts ∨ f.stated ∈ typeFacts σ name ty)
    (hr : (⟨name, .val svr, ty⟩ : SNode σ) ∈ w1.nodes) (h2 : ReadSpec w1 sel s1)
    (h3 : MeasureSpec s1 len sel "len" M true)
    (h4 : T = M.addFact id [] (.rel (.cmp .eq (.name len) e)) .formation)
    {nx : SNode σ} (hnx : nx ∈ s1.nodes) (hname : nx.name = s1.canon sel) {svx : SVal} (hkx : nx.kind = .val svx)
    (hrc : (contentIn (evalAll σ v T) name).isSome = true)
    (hlc : (contentIn (evalAll σ v T) len).isSome = true)
    (he : ∀ wx z, contentIn (evalAll σ v T) nx.name = some (.owned wx) → σ.measure nx.ty "len" wx = some z →
      σ.typed wx nx.ty = true ∧ evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a.entry a.store a.history) e = some (.int z))
    (hc : CoversUnder σ st a v) : CoversUnder σ T a v := by
  have hTn : T.nodes = M.nodes := by rw [h4, addFact_nodes]
  have hMT : ∀ n ∈ M.nodes, n ∈ T.nodes := fun n hn => by rw [hTn]; exact hn
  have hsT : ∀ n ∈ s1.nodes, n ∈ T.nodes := fun n hn => hMT n (h3.sub n hn)
  have hdist := (wf_parts hw').1
  have hxT := hsT nx hnx
  have htyx : s1.tyOf (s1.canon sel) = some nx.ty := by
    rw [← hname]
    unfold State.tyOf
    rw [node?_of_sub hsT hdist hnx]
    rfl
  have hm : (⟨len, .val (.measure nx.name "len"), σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
    rw [hname]
    exact hMT _ (h3.made _ htyx)
  have htyT : T.tyOf nx.name = some nx.ty := tyOf_of_mem hdist hxT
  obtain ⟨wx, ty', z, hx, hty', hz, hh⟩ := measure_content hw' hm hlc
  rw [htyT] at hty'
  cases hty'
  have hxs : (contentIn (evalAll σ v T) nx.name).isSome = true := by rw [hx]; rfl
  have hk : Kept st T := by
    rw [h4]
    exact ((h1.trans h2.kept).trans h3.kept).trans (addFact_kept _ _ _ _ _ _)
  refine kept_covers hw hw' hsub hk (fun f hf => ?_) hc
  rw [h4] at hf
  rcases addFact_mem M id [] _ _ none hf with hf | hf
  · rcases h3.facts f hf with hf | ⟨ty2, hty2, hf⟩
    · rcases h2.facts f hf with hf | ⟨n, hn, ⟨sv, hkn⟩, hnn, hf⟩
      · rcases h1f f hf with hf | hf
        · exact Or.inl hf
        · exact Or.inr (typeFact_true hl hw' a (hsT _ (h2.sub _ hr)) rfl hrc hf)
      · refine Or.inr (typeFact_true hl hw' a (hsT n hn) hkn ?_ hf)
        rw [hnn, ← hname]
        exact hxs
    · rw [htyx] at hty2
      cases hty2
      rw [← hname] at hf
      right
      rcases hf with type | ⟨r, mem, stated, src⟩
      · exact typeFact_true hl hw' a hm rfl hlc type
      refine linked_facts_true hl hw' a hxT hkx htyT hm hlc ?_ mem stated src
      intro c content
      rw [hx] at content
      cases content
      exact (he wx z hx hz).1
  · subst hf
    refine Or.inr (relFact_true rfl (by simp) (evalRel_eq (z := z) ?_ (he wx z hx hz).2))
    exact evalVal_node hw' hm rfl hh a.entry a.store a.history

theorem form_some_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} {ty : σ.Ty} {e : Term} (hw : st.WellFormed = true)
    (hf : (Act.form name root path ty (some e)).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.form name root path ty (some e))) :
    ∃ u, CoversUnder σ (st.perform (.form name root path ty (some e))) a' u ∧
      ActOutput st (.form name root path ty (some e)) v u := by
  obtain ⟨rfl, hn, _, hext, hind, _⟩ := htk
  have hf' : ((st.fresh name && st.referencePath root path ty) &&
      (st.termReadsValues e && st.passedKept root)) = true := hf
  simp only [Bool.and_eq_true] at hf'
  obtain ⟨⟨hfr, hrp⟩, hev, hkept⟩ := hf'
  obtain ⟨hidx, ver, nm, kver, t, s, target, hv, hnode, hpt, href, hsame⟩ := referencePath_spec hrp
  have hst : s = target := hl.same_ty _ _ hsame
  subst hst
  have hhas := (fresh_parts hfr).1
  have hverH : st.has ver = true := has_of_node? hnode
  have hwT := perform_wf hT hl hw hf
  have hf0 : (Act.form name root path ty none).formedIn st = true := by
    show ((st.fresh name && st.referencePath root path ty) && (true && st.passedKept root)) = true
    rw [hfr, hrp, hkept]
    rfl
  have hw1 := (perform_wf hT hl hw hf0).2
  rw [form_none_eq hv] at hw1
  have hsub1 : ∀ n ∈ st.nodes, n ∈ (withRef st name root path ty ver).nodes := (addValue_keeps st name _ ty).1
  have hk1 : Kept st (withRef st name root path ty ver) := addValue_kept st name _ ty (fresh_ne_entry hfr)
  obtain ⟨hs1, hs2, hs3⟩ : st.formationTarget name ∉ [name] ∧ st.has (st.formationTarget name) = false ∧
      st.aliases.lookup (st.formationTarget name) = none := unused_apart st ("target " ++ name) [name]
  have hsel : (withRef st name root path ty ver).has (st.formationTarget name) = false := by
    cases h : (withRef st name root path ty ver).has (st.formationTarget name) with
    | false => rfl
    | true =>
      rcases addValue_has h with h | h
      · exact absurd (List.mem_singleton.2 h) hs1
      · rw [hs2] at h
        cases h
  have hsal : (withRef st name root path ty ver).aliases.lookup (st.formationTarget name) = none := by
    unfold withRef
    rw [addValue_aliases]
    exact hs3
  have hr1 := readable_of_wf hw1
  have hv1 : (withRef st name root path ty ver).rootVer root = some ver := by
    unfold withRef
    rw [addValue_rootVer]
    exact hv
  have hty1 : ((withRef st name root path ty ver).tyOf ver).bind (fun t => pathTy σ t path) = some s := by
    rw [tyOf_cases hw hw1 hsub1 (Or.inl hverH)]
    unfold State.tyOf
    rw [hnode]
    exact hpt
  have hcan : (withRef st name root path ty ver).canon = st.canon := by
    funext y
    exact addValue_canon st name _ ty y
  have hsubs : ∀ y ∈ path.subscripts, st.has (st.canon y) = true :=
    fun y hy => has_of_isVal (List.all_eq_true.1 hidx y hy)
  have hsubs' : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true := by
    intro y hy
    rw [subscripts_canonical] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact hsubs z hz
  have hvrc : st.versionRead root (path.canonical st.canon) = st.versionRead root path :=
    versionRead_congr rfl fun y hy => positionMatches_congr (by rw [canon_of_has hw (hsubs y hy)])
  have hvr1 : (withRef st name root path ty ver).versionRead root path = st.versionRead root path := by
    rw [← hvrc]
    refine (versionRead_congr (hk1.formal? root).symm fun y hy => positionMatches_congr ?_).symm
    obtain ⟨m, hm, hmn⟩ := node_of_has (hsubs y hy)
    rw [canon_of_has hw (hsubs y hy), hcan, ← hmn, node?_of_mem (wf_parts hw).1 hm,
      node?_of_mem (wf_parts hw1).1 (hsub1 m hm)]
  have hpr1 : (withRef st name root path ty ver).projectionOf root = st.projectionOf root := by
    unfold State.projectionOf
    rw [hk1.formal? root]
  have hsrc1 : ∀ ref, (withRef st name root path ty ver).rangeSource root ref = st.rangeSource root ref := by
    intro ref
    unfold State.rangeSource
    rw [hcan, hpr1]
  have hspec1 := readPlace_spec hl hr1 hsel hsal (target_ne_entry st name) root path
  obtain ⟨nx, hnx, hxname, hxty, ⟨svx, hkx⟩, hxread⟩ := readPlace_found hl hr1 hsel hsal hv1 hty1
  obtain ⟨svr, hrT⟩ : ∃ svr, (⟨name, .val svr, ty⟩ : SNode σ) ∈ (withRef st name root path ty ver).nodes := by
    unfold withRef
    rw [addValue_new_nodes st name _ ty hhas]
    exact ⟨_, List.mem_cons_self⟩
  have hf1 : ∀ f ∈ (withRef st name root path ty ver).facts, f ∈ st.facts ∨ f.stated ∈ typeFacts σ name ty := by
    intro f hm
    rcases addValue_facts_mem st name _ ty hm with h | ⟨_, _, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hperf := form_some_eq (name := name) (path := path) (ty := ty) (e := e) hv
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hw' := hwT.2
  have hsub := hwT.1.1.1
  unfold NewNodesTaken at hn
  generalize st.perform (.form name root path ty (some e)) = T at hn hw' hsub hperf ⊢
  generalize withRef st name root path ty ver = w1 at *
  generalize w1.readPlace (st.formationTarget name) root path = s1 at *
  obtain ⟨_, hl2, _⟩ := unused_apart s1 ("length " ++ name) []
  have hspec2 := measureRead_spec s1 (s1.unused ("length " ++ name)) (st.formationTarget name) "len" hl2
    (length_ne_entry s1 name)
  generalize s1.unused ("length " ++ name) = len at *
  generalize s1.measureRead len (st.formationTarget name) "len" = M at *
  have hTn : T.nodes = M.nodes := by rw [hperf, addFact_nodes]
  have hTa : T.aliases = M.aliases := by rw [hperf, addFact_aliases]
  have hsT : ∀ n ∈ s1.nodes, n ∈ T.nodes := fun n hm => by rw [hTn]; exact hspec2.sub n hm
  have hdist := (wf_parts hw').1
  have htyx : s1.tyOf (s1.canon (st.formationTarget name)) = some nx.ty := by
    rw [← hxname]
    unfold State.tyOf
    rw [node?_of_sub hsT hdist hnx]
    rfl
  have hlenT : (⟨len, .val (.measure (s1.canon (st.formationTarget name)) "len"), σ.int 64 false⟩ : SNode σ) ∈
      T.nodes := by
    rw [hTn]
    exact hspec2.made _ htyx
  have hlenH : st.has len = false := by
    cases h : st.has len with
    | false => rfl
    | true =>
      rw [has_of_sub (fun n hm => hspec1.sub n (hsub1 n hm)) h] at hl2
      cases hl2
  refine formed_covers hl hw hw' hsub hk1 hf1 hrT hspec1 hspec2 hperf hnx hxname hkx
    (hn _ (hsT _ (hspec1.sub _ hrT)) hhas).1 (hn _ hlenT hlenH).1 (fun wx z hx hz => ?_) hc
  obtain ⟨target, q, w, k, htarget, hplace, hformal, hget, typed, hmeasure, heval⟩ := extentAt_spec hext
  rw [href] at htarget
  cases htarget
  have hty0 : st.tyOf ver = some t := by
    unfold State.tyOf
    rw [hnode]
    rfl
  have hwx : wx = w := by
    suffices h : ownedAt a'.store q = some wx by
      have h1 : ownedAt a'.store q = some w := by
        unfold ownedAt
        rw [hget]
      exact Option.some.inj (h.symm.trans h1)
    rcases hxread with ⟨hr, hxn, hxk⟩ | ⟨hr, ⟨hpr, hread⟩ | ⟨ref, hpr, hxk⟩⟩
    · rw [hvr1] at hr
      have h1 := val_content hw' (hsT nx hnx) hxk hx
      rw [own_content v _ _ hxk, hxn] at h1
      rw [hr] at hind
      have hfs : (st.formal? root).isSome = true := by
        cases hfm : st.formal? root with
        | none => rw [versionRead_none path hfm] at hr; cases hr
        | some _ => rfl
      have h2 := independentRead_own (show independentRead σ st v a' (st.formationTarget name) root path = true from hind)
      rw [hformal hfs, h1] at h2
      have h3 : a'.store.get? q = some (.owned wx) := h2.symm
      unfold ownedAt
      rw [h3]
    · rw [hpr1] at hpr
      rw [hcan] at hread
      have hver : path.canonical st.canon ≠ [] → (contentValue (evalAll σ v T) ver).isSome = true := by
        intro hp
        have h2 := hplace
        rw [placeUnder_eq, hv] at h2
        cases hpl : v.place root with
        | none => rw [hpl] at h2; cases h2
        | some p0 =>
          rw [hpl] at h2
          dsimp only at h2
          rw [hpr] at h2
          dsimp only at h2
          rw [ite_eq_right (by simpa using hp)] at h2
          unfold contentValue
          rw [content_cases v hw hw' hsub (Or.inl hverH)]
          cases hcv : contentIn (evalAll σ v st) ver with
          | none => rw [hcv] at h2; cases h2
          | some h => cases h with
            | owned w => rfl
            | _ => rw [hcv] at h2; cases h2
      have h1 := holdsRead_content hl hw' (hsT nx hnx) (holdsRead_sub hsT hread) hver hx
      rw [readContent_sub v hw hw' hsub hverH hsubs'] at h1
      exact version_read hl hw hc hv hty0 (hvrc.trans (hvr1.symm.trans hr)) (fun y hy => canon_of_has hw (hsubs' y hy)) hpr
        hplace h1
    · rw [hpr1] at hpr
      rw [hcan, hsrc1] at hxk
      exact slot_read hl hw hw' hsub hc hv hverH hty0 (hvrc.trans (hvr1.symm.trans hr)) hsubs' hpr hplace
        (hsT nx hnx) hxk hx
  subst hwx
  refine ⟨by rw [hxty]; exact typed, ?_⟩
  rw [hxty, hmeasure] at hz
  cases hz
  exact evalVal_sub v hw hw' hsub hev a'.entry a'.store a'.history heval

/-! ### A range reference's formation -/

theorem rangeAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root : String} {path : SPath}
    {ty : σ.Ty} {selector : Capture} {extent : Term}
    (h : rangeAt σ st v a name root path ty selector extent = true) :
    ∃ (n : Nat) (h : Held), v.own name = some h ∧ derefStep h .len = some (.inr n) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat n) := by
  unfold rangeAt at h
  dsimp only [Id.run, pure, bind] at h
  repeat' first
    | (cases h; done)
    | split at h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, sameHeld_eq h.1.2, by assumption, h.2⟩

theorem sliceAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name ref lo hi : String} {mode : RangeMode}
    {ty : σ.Ty} {extent : Term} (h : sliceAt σ st v a name ref mode lo hi ty extent = true) :
    ∃ (n : Nat) (h : Held), v.own name = some h ∧ derefStep h .len = some (.inr n) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat n) := by
  unfold sliceAt at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, _, sameHeld_eq h.1.2, rfl, h.2⟩
  · cases h

theorem mapEntriesAt_spec {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name map set : String} {ty : σ.Ty}
    {extent : Term} (h : mapEntriesAt σ st v a name map set ty extent = true) :
    ∃ (n : Nat) (h : Held), v.own name = some h ∧ derefStep h .len = some (.inr n) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) extent =
        some (Int.ofNat n) := by
  obtain ⟨_, p, _, _, _, keys, _, _, _, _, _, _, _, own, number⟩ := mapEntriesAt_parts h
  exact ⟨(keys.keys.map p.entry).length, _, own, rfl, by rw [List.length_map]; exact number⟩

/-- What a reference value to a run of elements holds is the state's own
value of its name. -/
theorem ranged_content {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {name : String}
    {ts : List RefTarget} {ty : σ.Ty} (hm : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ T.nodes)
    (hb : ∀ t ∈ ts, t.capture.isRun = true) {h : Held} (hc : contentIn (evalAll σ v T) name = some h) :
    v.own name = some h := by
  have h1 := val_content hw hm rfl hc
  unfold nodeContent at h1
  dsimp only at h1
  split at h1
  · next u hu =>
    unfold RefTarget.given at h1
    rw [ite_eq_left (hb u (List.mem_of_find?_eq_some hu))] at h1
    split at h1
    · next b es ks ho =>
      split at h1
      · rw [ho]
        exact h1
      · cases h1
    · cases h1
  · cases h1

/-- The content of a length is the number of elements the reference's value
holds. -/
theorem extent_content {T : State σ} (hw : T.WellFormed = true) {v : SValuation} {name ref : String} {ty : σ.Ty}
    (hm : (⟨name, .val (.extent ref), ty⟩ : SNode σ) ∈ T.nodes) {h0 : Held}
    (hc : contentIn (evalAll σ v T) name = some h0) :
    ∃ h k, contentIn (evalAll σ v T) ref = some h ∧ derefStep h .len = some (.inr k) ∧
      h0 = .owned (.int 64 false (Int.ofNat k)) := by
  have h1 := val_content hw hm rfl hc
  unfold nodeContent at h1
  dsimp only at h1
  cases hr : contentIn (evalAll σ v T) ref with
  | none =>
    rw [hr] at h1
    cases h1
  | some h =>
    rw [hr] at h1
    dsimp only [bind, Option.bind, pure] at h1
    split at h1
    · next k hk => exact ⟨h, k, rfl, hk, (Option.some.inj h1).symm⟩
    · cases h1

/-- A run's reference value, its length and the fact of its formation keep a
covered arrival covered, where the reference value holds what the valuation
gives it and its length is the extent. -/
theorem formRun_covered (hl : StateLaws σ) {st T : State σ} {a : ArrivalAt σ} {v : SValuation} {name len : String}
    {ts : List RefTarget} {ty : σ.Ty} {e : Term} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) (hfr : st.fresh name = true) (hfl : st.fresh len = true)
    (hne : name ≠ len) (hev : st.termReadsValues e = true) (hrun : ∀ t ∈ ts, t.capture.isRun = true)
    (hp : T = ((st.addValue name (.ref ts) ty).addValue len (.extent name) (σ.int 64 false)).addFact
      s!"{name}:formation" [] (.rel (.cmp .eq (.name len) e)) .formation)
    (hn : ∀ n ∈ T.nodes, st.has n.name = false → (contentIn (evalAll σ v T) n.name).isSome = true)
    (hat : ∃ (n : Nat) (h : Held), v.own name = some h ∧ derefStep h .len = some (.inr n) ∧
      evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) e = some (Int.ofNat n))
    (hc : CoversUnder σ st a v) : CoversUnder σ T a v := by
  have hlen1 : (st.addValue name (.ref ts) ty).has len = false := by
    cases h : (st.addValue name (.ref ts) ty).has len with
    | false => rfl
    | true =>
      rcases addValue_has h with h | h
      · exact absurd h.symm hne
      · rw [(fresh_parts hfl).1] at h
        cases h
  have hTn : T.nodes = ⟨len, .val (.extent name), σ.int 64 false⟩ :: ⟨name, .val (.ref ts), ty⟩ :: st.nodes := by
    rw [hp, addFact_nodes, addValue_new_nodes _ _ _ _ hlen1, addValue_new_nodes _ _ _ _ (fresh_parts hfr).1]
  have hnT : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [hTn]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hlT : (⟨len, .val (.extent name), σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
    rw [hTn]
    exact List.mem_cons_self
  have hnc := hn _ hnT (fresh_parts hfr).1
  have hlc := hn _ hlT (fresh_parts hfl).1
  have hk : Kept st T := by
    rw [hp]
    exact ((addValue_kept st name (.ref ts) ty (fresh_ne_entry hfr)).trans
      (addValue_kept _ len (.extent name) (σ.int 64 false) (fresh_ne_entry hfl))).trans (addFact_kept _ _ _ _ _ _)
  refine kept_covers hw hw' hsub hk (fun f hm => ?_) hc
  rw [hp] at hm
  rcases addFact_mem _ _ [] _ _ none hm with hm | hm
  · rcases addValue_facts_mem _ _ _ _ hm with hm | ⟨_, _, _, hm⟩
    · rcases addValue_facts_mem _ _ _ _ hm with hm | ⟨_, _, _, hm⟩
      · exact Or.inl hm
      · exact Or.inr (typeFact_true hl hw' a hnT rfl hnc hm)
    · exact Or.inr (typeFact_true hl hw' a hlT rfl hlc hm)
  · subst hm
    obtain ⟨n, hr, hown, hlen, heval⟩ := hat
    obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 hlc
    obtain ⟨h1, k, hc1, hk1, rfl⟩ := extent_content hw' hlT hh0
    have hcont := ranged_content hw' hnT hrun hc1
    rw [hown] at hcont
    cases hcont
    rw [hlen] at hk1
    cases hk1
    refine Or.inr (relFact_true rfl (by simp) (evalRel_eq (z := Int.ofNat n) ?_
      (evalVal_sub v hw hw' hsub hev a.entry a.store a.history heval)))
    exact evalVal_node hw' hlT rfl hh0 a.entry a.store a.history

theorem formRange_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (hw : st.WellFormed = true) (hf : (Act.formRange name len root path ty sel e).formedIn st = true)
    (hc : CoversUnder σ st a v) (htk : ActTaken σ st v a a' (.formRange name len root path ty sel e)) :
    ∃ u, CoversUnder σ (st.perform (.formRange name len root path ty sel e)) a' u ∧
      ActOutput st (.formRange name len root path ty sel e) v u := by
  obtain ⟨rfl, hn, hrange, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hrun : (sel.canonical st.canon).isRun = true := by
    have h := hf'.2.2
    cases sel <;> first
      | (cases h; done)
      | rfl
  have hwT := perform_wf hT hl hw hf
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  cases hv : st.rootVer root with
  | none =>
    have hp : st.perform (.formRange name len root path ty sel e) = st := by
      show st.formRange name len root path ty sel (st.canonTerm e) = st
      unfold State.formRange
      rw [hv]
    rw [hp]
    exact hc
  | some ver =>
    refine formRun_covered
      (ts := [⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon, st.projectionOf root, none, false, false⟩]) (ty := ty) hl hw hwT.2 hwT.1.1.1 hf'.1.1.1.1.1.1 hf'.1.1.1.1.1.2
      (bne_iff_ne.1 hf'.1.1.1.1.2) hf'.1.2 (fun t ht => ?_) ?_ (fun n hm h => (hn n hm h).1) (rangeAt_spec hrange) hc
    · rw [List.mem_singleton.1 ht]
      exact hrun
    · show st.formRange name len root path ty sel (st.canonTerm e) = _
      unfold State.formRange
      rw [hv]

/-- A run taken of the run, or of the place, a reference value refers to. -/
theorem slice_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (hw : st.WellFormed = true) (hf : (Act.slice name len ref mode lo hi ty e).formedIn st = true)
    (hc : CoversUnder σ st a v) (htk : ActTaken σ st v a a' (.slice name len ref mode lo hi ty e)) :
    ∃ u, CoversUnder σ (st.perform (.slice name len ref mode lo hi ty e)) a' u ∧
      ActOutput st (.slice name len ref mode lo hi ty e) v u := by
  obtain ⟨rfl, hn, hslice, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, h6⟩, _⟩, _⟩, _⟩ := hf'
  have hwT := perform_wf hT hl hw hf
  refine ⟨v, formRun_covered (ts := (st.targetsOf st.nodes.length ref).filterMap
      (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi))) hl hw hwT.2 hwT.1.1.1 h1 h2
    (bne_iff_ne.1 h3) h6 (fun t ht => ?_) rfl (fun n hm h => (hn n hm h).1) (sliceAt_spec hslice) hc,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.1 ht
  unfold State.sliceTarget at hu
  obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.1 hu
  rfl

/-- The entries a key set selects in a map. -/
theorem entries_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name len map set : String} {ty : σ.Ty} {e : Term}
    (hw : st.WellFormed = true) (hf : (Act.entries name len map set ty e).formedIn st = true)
    (hc : CoversUnder σ st a v) (htk : ActTaken σ st v a a' (.entries name len map set ty e)) :
    ∃ u, CoversUnder σ (st.perform (.entries name len map set ty e)) a' u ∧
      ActOutput st (.entries name len map set ty e) v u := by
  obtain ⟨rfl, hn, selects⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hf'
  have hwT := perform_wf hT hl hw hf
  refine ⟨v, formRun_covered (ts := (st.targetsOf st.nodes.length map).filterMap
      (st.entriesTarget (st.canon map) (st.canon set))) hl hw hwT.2 hwT.1.1.1 h1 h2
    (bne_iff_ne.1 h3) h6 (fun t ht => ?_) rfl (fun n hm h => (hn n hm h).1) (mapEntriesAt_spec selects) hc,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.1 ht
  unfold State.entriesTarget at hu
  obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.1 hu
  rfl

/-! ### A reference to a place below another's -/

theorem refPart_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath} {ty : σ.Ty} (hw : st.WellFormed = true)
    (hf : (Act.refPart name ref path ty).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.refPart name ref path ty)) :
    ∃ u, CoversUnder σ (st.perform (.refPart name ref path ty)) a' u ∧
      ActOutput st (.refPart name ref path ty) v u := by
  obtain ⟨rfl, hn, _⟩ := htk
  have hf' := hf
  simp only [Act.formedIn, Bool.and_eq_true] at hf'
  have hfr : st.fresh name = true := hf'.1.1.1.1.1
  obtain ⟨sv, hp⟩ : ∃ sv, st.perform (.refPart name ref path ty) = st.addValue name sv ty := ⟨_, rfl⟩
  have hw' := (perform_wf hT hl hw hf).2
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [hp] at hw' ⊢
  exact addValue_covers hl hw hw' hfr (addValue_taken hp (fresh_parts hfr).1 hn) hc

/-! ### A constant's read -/

theorem constVersion_made (k : String) : State.madeByTransfer (State.constVersion k) = true := by
  have h : (State.constVersion k).startsWith "K " = true := by
    rw [State.constVersion, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  unfold State.madeByTransfer
  simp [h]

theorem constVersion_ne_entry (k y : String) : State.constVersion k ≠ entryVerName y := by
  intro he
  have h1 : (State.constVersion k).toList = (entryVerName y).toList := congrArg String.toList he
  have h2 : "K ".toList = ['K', ' '] := by decide
  have h3 : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  rw [State.constVersion, entryVerName, String.toList_append, String.toList_append, h2, h3] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

theorem constantFormed_spec {st : State σ} {k : String} (h : st.constantFormed k = true) :
    ∃ ty folded, σ.constant k = some (ty, folded) ∧ st.aliases.lookup (State.constVersion k) = none ∧
      st.has (entryVerName (State.constRootName k)) = false ∧
      (∀ ver, st.rootVer (State.constRootName k) = some ver → ver = State.constVersion k) ∧
      ((st.node? (State.constVersion k) = none ∧ st.rootVer (State.constRootName k) = none) ∨
        ∃ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ ∧ σ.sameTy t ty = true) := by
  unfold State.constantFormed at h
  dsimp only at h
  cases hk : σ.constant k with
  | none => rw [hk] at h; cases h
  | some p =>
    obtain ⟨ty, folded⟩ := p
    rw [hk] at h
    have h' : (((st.aliases.lookup (State.constVersion k)).isNone &&
        !st.has (entryVerName (State.constRootName k))) &&
        (st.rootVer (State.constRootName k)).all (· == State.constVersion k) &&
        (match st.node? (State.constVersion k) with
        | none => (st.rootVer (State.constRootName k)).isNone
        | some ⟨_, .ver .base, actual⟩ => σ.sameTy actual ty
        | _ => false)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    refine ⟨ty, folded, rfl, lookup_none_of_isNone h1, by simpa using h2, fun ver hv => ?_, ?_⟩
    · rw [hv] at h3
      exact beq_iff_eq.1 h3
    · cases hn : st.node? (State.constVersion k) with
      | none =>
        rw [hn] at h4
        exact Or.inl ⟨rfl, lookup_none_of_isNone h4⟩
      | some n =>
        obtain ⟨nm, kind, t⟩ := n
        rw [hn] at h4
        cases kind with
        | val _ => cases h4
        | ver u =>
          cases u with
          | base => exact Or.inr ⟨nm, t, rfl, h4⟩
          | _ => cases h4

/-- The state in which a constant's root is placed. -/
structure ConstSpec (st : State σ) (k : String) (ty : σ.Ty) (S : State σ) : Prop where
  node : (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) ∈ S.nodes
  sub : ∀ n ∈ st.nodes, n ∈ S.nodes
  nodes : ∀ n ∈ S.nodes, n ∈ st.nodes ∨ n = ⟨State.constVersion k, .ver .base, ty⟩
  distinct : noRepeat (S.nodes.map (·.name)) = true
  root : S.rootVer (State.constRootName k) = some (State.constVersion k)
  roots : ∀ q ∈ S.roots, q ∈ st.roots ∨ q = (State.constRootName k, State.constVersion k)
  aliases : S.aliases = st.aliases
  known : S.known = st.known
  names : S.names = st.names
  joins : S.joins = st.joins
  facts : S.facts = st.facts

theorem constRoot_spec (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {k : String} {ty : σ.Ty}
    {folded : Option Int} (hk : σ.constant k = some (ty, folded))
    (hroot : ∀ ver, st.rootVer (State.constRootName k) = some ver → ver = State.constVersion k)
    (hnode : (st.node? (State.constVersion k) = none ∧ st.rootVer (State.constRootName k) = none) ∨
      ∃ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ ∧ σ.sameTy t ty = true) :
    ConstSpec st k ty (st.constRoot k) := by
  have hold : ∀ nm t, st.node? (State.constVersion k) = some ⟨nm, .ver .base, t⟩ → σ.sameTy t ty = true →
      (⟨State.constVersion k, .ver .base, ty⟩ : SNode σ) ∈ st.nodes := by
    intro nm t h1 h2
    have h3 : nm = State.constVersion k := name_of_node? h1
    have h4 := List.mem_of_find?_eq_some h1
    rw [h3, hl.same_ty _ _ h2] at h4
    exact h4
  cases hv : st.rootVer (State.constRootName k) with
  | some ver =>
    have he : st.constRoot k = st := by
      unfold State.constRoot
      dsimp only
      rw [hv, hk]
    rw [he]
    have h1 := hroot ver hv
    subst h1
    rcases hnode with ⟨_, h⟩ | ⟨nm, t, h1, h2⟩
    · rw [hv] at h
      cases h
    · exact ⟨hold nm t h1 h2, fun _ hn => hn, fun n hn => Or.inl hn, (wf_parts hw).1, hv,
        fun q hq => Or.inl hq, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    have he : st.constRoot k =
        (st.addNode (State.constVersion k) (.ver .base) ty).setRoot (State.constRootName k) (State.constVersion k) := by
      unfold State.constRoot
      dsimp only
      rw [hv, hk]
    rw [he]
    have hroots : ∀ q ∈ ((st.addNode (State.constVersion k) (.ver .base) ty).setRoot (State.constRootName k)
        (State.constVersion k)).roots, q ∈ st.roots ∨ q = (State.constRootName k, State.constVersion k) := by
      intro q hq
      have hq' : q ∈ (State.constRootName k, State.constVersion k) ::
        (st.addNode (State.constVersion k) (.ver .base) ty).roots.filter (·.1 != State.constRootName k) := hq
      rcases List.mem_cons.1 hq' with h | h
      · exact Or.inr h
      · have h1 := (List.mem_filter.1 h).1
        rw [addNode_roots] at h1
        exact Or.inl h1
    have hknown : (st.addNode (State.constVersion k) (.ver .base) ty).known = st.known ∧
        (st.addNode (State.constVersion k) (.ver .base) ty).names = st.names := by
      unfold State.addNode
      split <;> exact ⟨rfl, rfl⟩
    rcases hnode with ⟨h, _⟩ | ⟨nm, t, h1, h2⟩
    · have hhas : st.has (State.constVersion k) = false := by
        unfold State.has
        rw [h]
        rfl
      have hnodes := addNode_nodes st (State.constVersion k) (.ver .base) ty hhas
      refine ⟨?_, addNode_keeps _ _ _ _, fun n hn => ?_, ?_, setRoot_rootVer_self _ _ _, hroots,
        addNode_aliases _ _ _ _, hknown.1, hknown.2, addNode_joins _ _ _ _, addNode_facts _ _ _ _⟩
      · rw [setRoot_nodes, hnodes]
        exact List.mem_cons_self
      · rw [setRoot_nodes, hnodes] at hn
        rcases List.mem_cons.1 hn with hn | hn
        · exact Or.inr hn
        · exact Or.inl hn
      · rw [setRoot_nodes, hnodes]
        show (!(st.nodes.map (·.name)).contains (State.constVersion k) && noRepeat (st.nodes.map (·.name))) = true
        rw [(wf_parts hw).1]
        cases hcon : (st.nodes.map (·.name)).contains (State.constVersion k) with
        | false => rfl
        | true =>
          obtain ⟨n, hn, hname⟩ := List.mem_map.1 (List.contains_iff_mem.1 hcon)
          have h1 := has_of_mem hn
          rw [show n.name = State.constVersion k from hname, hhas] at h1
          cases h1
    · have hnodes : (st.addNode (State.constVersion k) (.ver .base) ty).nodes = st.nodes := by
        rw [addNode_of_has _ _ _ _ (has_of_node? h1)]
      refine ⟨?_, addNode_keeps _ _ _ _, fun n hn => ?_, ?_, setRoot_rootVer_self _ _ _, hroots,
        addNode_aliases _ _ _ _, hknown.1, hknown.2, addNode_joins _ _ _ _, addNode_facts _ _ _ _⟩
      · rw [setRoot_nodes, hnodes]
        exact hold nm t h1 h2
      · rw [setRoot_nodes, hnodes] at hn
        exact Or.inl hn
      · rw [setRoot_nodes, hnodes]
        exact (wf_parts hw).1

/-- What the bounds of a constant add to the state of its read. -/
structure BoundSpec (k name : String) (S T : State σ) : Prop where
  nodes : T.nodes = S.nodes
  aliases : T.aliases = S.aliases
  kept : Kept S T
  facts : ∀ f ∈ T.facts, f ∈ S.facts ∨ ∃ lo hi, σ.constBounds k = some (lo, hi) ∧ f.source = .constant ∧
    (f.stated = .rel (.cmp .le (.lit 128 true lo) (.name (S.canon name))) ∨
      f.stated = .rel (.cmp .le (.name (S.canon name)) (.lit 128 true hi)))

theorem constRead_spec (st : State σ) (name k : String) :
    BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) []) (st.constRead name k) := by
  unfold State.constRead
  dsimp only
  split
  · next lo hi hb =>
    refine ⟨by rw [addFact_nodes, addFact_nodes], by rw [addFact_aliases, addFact_aliases],
      (addFact_kept _ _ _ _ _ _).trans (addFact_kept _ _ _ _ _ _), fun f hf => ?_⟩
    rcases addFact_mem _ _ [] _ _ none hf with hf | hf
    · rcases addFact_mem _ _ [] _ _ none hf with hf | hf
      · exact Or.inl hf
      · subst hf
        exact Or.inr ⟨lo, hi, hb, rfl, Or.inl rfl⟩
    · subst hf
      exact Or.inr ⟨lo, hi, hb, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Kept.refl _, fun _ h => Or.inl h⟩

theorem constant_covered (hT : TransfersExtend) (hl : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ}
    {v : SValuation} {name k : String} (hw : st.WellFormed = true)
    (hf : (Act.constant name k : Act σ).formedIn st = true) (hc : CoversUnder σ st a v)
    (htk : ActTaken σ st v a a' (.constant name k)) :
    ∃ u, CoversUnder σ (st.perform (.constant name k)) a' u ∧ ActOutput st (.constant name k) v u := by
  obtain ⟨rfl, _, p, w, tyk, folded, hplace, hget, hbase, hk, htyped, hfold⟩ := htk
  have hf' : (st.fresh name && st.constantFormed k) = true := hf
  rw [Bool.and_eq_true] at hf'
  obtain ⟨hfr, hcf⟩ := hf'
  obtain ⟨ty, folded', hk', hal, hentry, hroot, hnode⟩ := constantFormed_spec hcf
  rw [hk] at hk'
  cases hk'
  have hS := constRoot_spec hl hw hk hroot hnode
  have hwT := perform_wf hT hl hw hf
  have hw' := hwT.2
  have hsub := hwT.1.1.1
  have hB : BoundSpec k name ((st.constRoot k).readInto name (State.constRootName k) [])
    (st.perform (.constant name k)) := constRead_spec st name k
  refine ⟨v, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  generalize st.perform (.constant name k) = T at hw' hsub hB ⊢
  generalize st.constRoot k = S at hS hB
  have hformal : S.formal? (State.constRootName k) = none := by
    unfold State.formal?
    rw [hS.known, hS.names]
    split
    · rfl
    · cases hd : st.known.lookup (State.constRootName k) with
      | none => rfl
      | some d =>
        have h1 := (wf_known hw _ (mem_of_lookup _ hd)).1
        have h2 : st.has (entryVerName (State.constRootName k)) = true := by
          unfold State.isVer at h1
          unfold State.has
          cases hn : st.node? (entryVerName (State.constRootName k)) with
          | none =>
            rw [show st.node? (entryVerName (State.constRootName k, d).1) = none from hn] at h1
            cases h1
          | some _ => rfl
        rw [hentry] at h2
        cases h2
  have hread : S.readInto name (State.constRootName k) [] = S.readVer name (State.constVersion k) [] := by
    have hpr : S.projectionOf (State.constRootName k) = none := by
      unfold State.projectionOf
      rw [hformal]
      rfl
    unfold State.readInto
    rw [hS.root]
    dsimp only
    rw [hpr]
  rw [hread] at hB
  have hnameV : name ≠ State.constVersion k := by
    intro he
    have h1 := (fresh_parts hfr).2.2.1
    rw [he, constVersion_made] at h1
    cases h1
  have hShas : S.has name = false := by
    cases h : S.has name with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hname⟩ := node_of_has h
      rcases hS.nodes n hn with h1 | h1
      · have h2 := has_of_mem h1
        rw [hname, (fresh_parts hfr).1] at h2
        cases h2
      · rw [h1] at hname
        exact absurd hname.symm hnameV
  have hSal : S.aliases.lookup name = none := by
    rw [hS.aliases]
    exact fresh_alias hfr
  have hSr : Readable S := by
    refine ⟨fun n hn => ?_, fun ver nm y t h => ?_, hS.distinct⟩
    · rw [canon_of_aliases hS.aliases]
      rcases hS.nodes n hn with h1 | h1
      · exact wf_canon hw n h1
      · subst h1
        unfold State.canon
        rw [hal]
        rfl
    · rcases hS.nodes _ (List.mem_of_find?_eq_some h) with h1 | h1
      · obtain ⟨n, hn, h2, h3⟩ := wf_value hw h1
        exact ⟨n, hS.sub n hn, h2, h3⟩
      · cases h1
  have hne := fresh_ne_entry hfr
  have hR := readVer_spec hl hSr hShas hSal hne (State.constVersion k) []
  have hty : (S.tyOf (State.constVersion k)).bind
      (fun t => pathTy σ t (SPath.canonical [] S.canon)) = some tyk := by
    rw [tyOf_of_mem hS.distinct hS.node]
    rfl
  obtain ⟨nx, hnx, hxname, hxty, ⟨svx, hkx⟩, hxread⟩ := readVer_found hl hSr hShas hSal hty
  generalize S.readVer name (State.constVersion k) [] = R at *
  have hRT : ∀ n ∈ R.nodes, n ∈ T.nodes := fun n hn => by rw [hB.nodes]; exact hn
  have hvT := hRT _ (hR.sub _ hS.node)
  have hver : contentIn (evalAll σ v T) (State.constVersion k) = some (.owned w) := by
    have h1 := node_content hw' v hvT
    have h2 : evalNode σ v (evalAll σ v T) T.tyOf ⟨State.constVersion k, .ver .base, tyk⟩ =
      (v.base (State.constVersion k)).map Held.owned := rfl
    rw [h2, hbase] at h1
    exact h1
  have hx : contentIn (evalAll σ v T) nx.name = some (.owned w) := by
    rcases hxread.whole_cases rfl with h | ⟨m, hm, hmn, hmk⟩
    · rw [node_content hw' v (hRT nx hnx), evalNode_val h]
      have h1 : nodeContent σ v (evalAll σ v T) T.tyOf nx = some (.owned w) := by
        obtain ⟨nm, kind, t⟩ := nx
        cases h
        exact hver
      rw [h1]
      refine filter_some_of ?_
      rw [hxty]
      exact inTypeRange_of_typedHeld htyped
    · have h1 := node?_of_mem (wf_parts hw').1 (hRT m hm)
      have h2 := node?_of_mem (wf_parts hw').1 hvT
      rw [hmn] at h1
      have h3 : some m = some (⟨State.constVersion k, .ver .base, tyk⟩ : SNode σ) := h1.symm.trans h2
      cases h3
      cases hmk
  have hentryT : ∀ x, T.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x h
    obtain ⟨n, hn, hname⟩ := node_of_has (hR.kept.entry x (hB.kept.entry x h))
    rcases hS.nodes n hn with h1 | h1
    · rw [← hname]
      exact has_of_mem h1
    · rw [h1] at hname
      exact absurd hname (constVersion_ne_entry k x)
  have hknown : T.known = st.known := (hB.kept.known.trans hR.kept.known).trans hS.known
  have hnames : T.names = st.names := (hB.kept.names.trans hR.kept.names).trans hS.names
  refine coversUnder_grow hw hw' hsub ((hB.kept.joins.trans hR.kept.joins).trans hS.joins) (fun q hq => ?_)
    (fun f hf => ?_) hc
  · rw [hB.kept.roots, hR.kept.roots] at hq
    rcases hS.roots q hq with h | h
    · obtain ⟨p', hp', hag⟩ := hc.2.2.2.1 q h
      exact ⟨p', hp', rootAgreement_grow v hw hw' hsub hentryT (formal?_of_eq hknown hnames q.1) h hag⟩
    · subst h
      refine ⟨p, hplace, ?_⟩
      have hformalT : T.formal? (State.constRootName k) = none := by
        rw [hB.kept.formal?, hR.kept.formal?]
        exact hformal
      unfold RootAgreement
      dsimp only
      rw [hformalT]
      refine ⟨by rw [hget, hver], fun h ty' h1 h2 => ?_, fun h => ?_⟩
      · rw [hget] at h1
        cases h1
        rw [tyOf_of_mem (wf_parts hw').1 hvT] at h2
        cases h2
        exact htyped
      · rw [hentryT _ h] at hentry
        cases hentry
  · have hxs : (contentIn (evalAll σ v T) nx.name).isSome = true := by rw [hx]; rfl
    rcases hB.facts f hf with h | ⟨lo, hi, hb, hsrc, h⟩
    · rcases hR.facts f h with h | ⟨n, hn, ⟨sv, hkn⟩, hnn, h⟩
      · rw [hS.facts] at h
        exact Or.inl h
      · refine Or.inr (typeFact_true hl hw' a' (hRT n hn) hkn ?_ h)
        rw [hnn, ← hxname]
        exact hxs
    · obtain ⟨ty', z, hk2, hlo, hhi⟩ := hl.const_bounds k lo hi hb
      rw [hk] at hk2
      cases hk2
      obtain ⟨b, sg, hwz⟩ := hfold z rfl
      subst hwz
      have hval := evalVal_node hw' (hRT nx hnx) hkx hx a'.entry a'.store a'.history
      have hval' : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
        (.name nx.name) = some (.int z) := hval
      rw [← hxname] at h
      rcases h with h | h
      · refine Or.inr (relFact_true h (by rw [hsrc]; decide) ?_)
        have hlit : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
          (.lit 128 true lo) = some (.int lo) := by simp [evalVal]
        simp [evalRel, hlit, hval', Cmp.eval, hlo]
      · refine Or.inr (relFact_true h (by rw [hsrc]; decide) ?_)
        have hlit : evalVal σ.toRelSetting (frameOf σ T (evalAll σ v T) a'.entry a'.store a'.history)
          (.lit 128 true hi) = some (.int hi) := by simp [evalVal]
        simp [evalRel, hlit, hval', Cmp.eval, hhi]

/-- The acts that make values keep a covered arrival covered, from the
statement that every transfer extends the state it is applied to. -/
theorem valueActsCovered (hT : TransfersExtend) : ValueActsCovered := by
  intro σ st a a' v act hl hw hf hc hact htk
  rcases hact with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, e, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact lit_covered hT hl hw hf hc htk
  · exact read_covered hT hl hw hf hc htk
  · exact readThrough_covered hT hl hw hf hc htk
  · exact row_covered hT hl hw hf hc htk
  · exact measureThrough_covered hT hl hw hf hc htk
  · exact constant_covered hT hl hw hf hc htk
  · exact own_covered hT hl hw hf hc htk
  · cases e with
    | none => exact form_none_covered hT hl hw hf hc htk
    | some e => exact form_some_covered hT hl hw hf hc htk
  · exact formRange_covered hT hl hw hf hc htk
  · exact refPart_covered hT hl hw hf hc htk
  · exact construct_covered hT hl hw hf hc htk
  · exact measureAt_covered hT hl hw hf hc htk
  · exact lengthOf_covered hT hl hw hf hc htk
  · exact slice_covered hT hl hw hf hc htk
  · exact entries_covered hT hl hw hf hc htk

/-- A name stands for a value of its type where the node it names holds one. -/
theorem named_typed {T : State σ} {v : SValuation} {name : String} {m : SNode σ} {h : Held}
    (next : T.WellFormed = true) (mem : m ∈ T.nodes) (called : m.name = T.canon name)
    (holds : contentIn (evalAll σ v T) m.name = some h) (fits : typedHeld σ h m.ty = true) : ValueTyped T v name := by
  intro x t content type
  rw [← called] at content type
  rw [tyOf_of_mem (wf_parts next).1 mem] at type
  cases type
  cases holds.symm.trans content
  exact fits

theorem named_owned (laws : StateLaws σ) {T : State σ} {v : SValuation} {name : String} {m : SNode σ} {u : Owned}
    (next : T.WellFormed = true) (mem : m ∈ T.nodes) (called : m.name = T.canon name)
    (holds : contentIn (evalAll σ v T) m.name = some (.owned u)) (fits : σ.typed u m.ty = true) :
    ValueTyped T v name := by
  refine named_typed next mem called holds ?_
  unfold typedHeld
  rw [Bool.and_eq_true]
  exact ⟨inTypeRange_of_typed laws fits, fits⟩

end ValueActs
end StateProof
end Kernel
