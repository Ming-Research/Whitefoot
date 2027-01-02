module

public import Whitefoot.BindingJudgment
public import Whitefoot.DescribeProof.EntryWay
public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.HeldReferences.Next
public import Whitefoot.StateProof.Compose
public import Whitefoot.StateProof.Components

/-!
# The state at a binding's call covers an entry of the formal (FN-4, REL-6, #2267)

REL-6 judges a binding in the state of the formal's entry, with each parameter
read once as an argument of the actual. Where an activation would enter the
formal at an arrival (`BindingArrival`), that state covers the arrival, and each
argument stands for what the store holds of its parameter (`called_covers`). The
state has written nothing yet, so its version of each referent is what the store
holds there, and not only alike at the places the formal reads (`called_exact`).
-/

@[expose] public section


namespace Kernel.BoundActual

open StateProof StateProof.Extend StateProof.Growing DescribeProof

variable {σ : StateSetting}

/-- The name `x` stands for the value `h` in the state, a value of its type. -/
structure Stands (st : State σ) (v : SValuation) (x : String) (h : Held) : Prop where
  content : contentIn (evalAll σ v st) (st.canon x) = some h
  value : st.isVal (st.canon x) = true
  typed : TypeHolds st x h

/-- A formed read of a whole root finds a version of it. -/
theorem read_root {st : State σ} {name root : String} (formed : (Act.read name root [] : Act σ).formedIn st = true) :
    st.fresh name = true ∧ ∃ ver, st.rootVer root = some ver := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, capture⟩, _⟩ := formed
  refine ⟨fresh, ?_⟩
  cases at_ : st.rootVer root with
  | none =>
    unfold State.capturePath State.versionType at capture
    rw [at_] at capture
    simp at capture
  | some ver => exact ⟨ver, rfl⟩

/-- A name of a value stands for the same one after the read of another. -/
theorem canon_step (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root : String}
    (formed : (Act.read name root [] : Act σ).formedIn st = true) {x : String} (has : st.has (st.canon x) = true) :
    (st.perform (.read name root [])).canon x = st.canon x := by
  obtain ⟨new, alias_, made, _⟩ := fresh_parts (read_root formed).1
  have alias_ := Option.isNone_iff_eq_none.1 alias_
  have other : x ≠ name := by
    intro same
    rw [same, ValueActs.canon_unaliased alias_, new] at has
    cases has
  have named := ValueActs.readPlace_named laws (ValueActs.readable_of_wf wf) new alias_ (ne_entry_of_made made) root []
  show (st.readPlace name root []).canon x = _
  unfold State.canon
  rw [named.aliases x other]

/-- A name keeps its value over the read of another. -/
theorem Stands.step (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {name root : String}
    (formed : (Act.read name root [] : Act σ).formedIn st = true) {u w : SValuation} (keeps : KeepsInputs st u w)
    {x : String} {h : Held} (stands : Stands st u x h) : Stands (st.perform (.read name root [])) w x h := by
  have quiet := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have has := StateProof.has_of_isVal stands.value
  have same := canon_step laws wf formed has
  obtain ⟨t, type, typed⟩ := stands.typed
  refine ⟨?_, ?_, t, ?_, typed⟩
  · rw [same, HeldReferences.content_kept wf (wellFormed_iff.2 quiet.2) quiet.1.adds.nodes keeps has]
    exact stands.content
  · rw [same]
    exact quiet.1.adds.kept.isVal stands.value
  · rw [same]
    exact quiet.1.adds.kept.tyOf t type

/-- Reads of whole roots of the function's own, one after another, keep the
arrival covered, and each name stands for what the store holds. -/
theorem reads_stand (laws : StateLaws σ) {a : ArrivalAt σ} : ∀ (xs : List (String × String)) {st : State σ} {v : SValuation},
    st.WellFormed = true → st.actsFormed (xs.map fun x => .read x.1 x.2 []) = true → CoversUnder σ st a v →
    (∀ x ∈ xs, st.formal? x.2 = none ∧ holderValid a x.2 = true ∧
      ∃ p h, a.place x.2 = some p ∧ a.store.get? p = some h) →
    ∃ w, CoversUnder σ (st.applyAll (xs.map fun x => .read x.1 x.2 [])) a w ∧
      QuietWF st (st.applyAll (xs.map fun x => .read x.1 x.2 [])) ∧
      (∀ x h, Stands st v x h → Stands (st.applyAll (xs.map fun x => .read x.1 x.2 [])) w x h) ∧
      ∀ x ∈ xs, ∀ p h, a.place x.2 = some p → a.store.get? p = some h →
        Stands (st.applyAll (xs.map fun x => .read x.1 x.2 [])) w x.1 h
  | [], st, v, wf, _, covers, _ =>
    ⟨v, covers, ⟨Quiet.refl st, wellFormed_iff.1 wf⟩, fun _ _ h => h, fun _ h => nomatch h⟩
  | (name, root) :: xs, st, v, wf, formed, covers, there => by
    have formed : ((Act.read name root [] : Act σ).formedIn st &&
        (st.perform (.read name root [])).actsFormed (xs.map fun x => .read x.1 x.2 [])) = true := formed
    obtain ⟨first, others⟩ := Bool.and_eq_true_iff.1 formed
    obtain ⟨own, valid, p, h, place, held⟩ := there (name, root) List.mem_cons_self
    obtain ⟨_, ver, at_⟩ := read_root first
    have one := whole_named laws wf first own at_ covers place held valid
    obtain ⟨u, covered, keeps, output⟩ := sourceFactsHold σ st a a v (.read name root []) laws wf first covers
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) one.taken
    have quiet := perform_quiet laws (wellFormed_iff.1 wf) _ first rfl
    have here : Stands (st.perform (.read name root [])) u name h :=
      ⟨(output _ one.value).symm.trans one.content, one.value, one.typed⟩
    obtain ⟨w, covers', quiet', old, new⟩ := reads_stand laws xs (wellFormed_iff.2 quiet.2) others covered
      fun x mem => by
        rw [quiet.1.formal? x.2]
        exact there x (List.mem_cons_of_mem _ mem)
    refine ⟨w, covers', quiet.trans quiet', fun x h stands => old x h (stands.step laws wf first keeps), ?_⟩
    intro x mem q k at' got
    rcases List.mem_cons.1 mem with rfl | mem
    · obtain rfl : p = q := Option.some.inj (place.symm.trans at')
      obtain rfl : h = k := Option.some.inj (held.symm.trans got)
      exact old _ _ here
    · exact new x mem q k at' got

theorem pair_formal {b : BoundActual σ} {p : String × σ.Ty × Bool} {y : String} {i : Nat}
    (mem : ((p, y), i) ∈ b.pairs) : p ∈ b.formal.params := by
  have listed : (b.formal.params.zip b.declared.params)[i]? = some (p, y) := List.mk_mem_zipIdx_iff_getElem?.1 mem
  exact (List.of_mem_zip (List.mem_of_getElem? listed)).1

/-- The state at the call covers an arrival at the formal's entry, and each
argument stands for what the store holds of its parameter. -/
theorem called_covers (laws : StateLaws σ) {b : BoundActual σ}
    (acts : (stateAtEntry σ b.formal).actsFormed b.acts = true) {a : ArrivalAt σ}
    (arrival : BindingArrival σ b.formal a) :
    ∃ v, CoversUnder σ b.called a v ∧ QuietWF (entryRoots σ b.formal) b.called ∧
      ∀ p y i, ((p, y), i) ∈ b.pairs → ∀ q h, a.place p.1 = some q → a.store.get? q = some h →
        Stands b.called v (b.argument i) h := by
  have formed := arrival.1
  have quiet := raw_entry_state laws formed
  obtain ⟨v, covers⟩ := entryWith_covered transfersExtend readMapMeans valuesForCovered laws arrival
  have reads : b.acts = (b.pairs.map fun x => (b.argument x.2, x.1.1.1)).map fun x => Act.read x.1 x.2 [] := by
    unfold BoundActual.acts
    rw [List.map_map]
    exact List.map_congr_left fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => rfl
  unfold BoundActual.called
  rw [reads] at acts ⊢
  obtain ⟨w, covered, more, _, stand⟩ := reads_stand laws _ (wellFormed_iff.2 quiet.2) acts covers fun x mem => by
    obtain ⟨⟨⟨⟨y, ty, isRef⟩, other⟩, i⟩, listed, rfl⟩ := List.mem_map.1 mem
    have param := pair_formal listed
    obtain ⟨p, h, place, held, _, owned, valid⟩ := arrival.2.2.2.1 y ty isRef param
    refine ⟨?_, ?_, p, h, place, held⟩
    · rw [quiet.1.formal?]
      exact formal?_of_name (entryRoots_names_param formed param)
    · show holderValid a y = true
      unfold holderValid
      rw [place, Option.all_some, held, Option.all_some]
      cases isRef with
      | false =>
        obtain ⟨u, rfl⟩ := owned rfl
        rfl
      | true => rw [(valid rfl).1, Bool.or_true]
  refine ⟨w, covered, quiet.trans more, fun p y i mem q h place held => ?_⟩
  exact stand (b.argument i, p.1) (List.mem_map.2 ⟨((p, y), i), mem, rfl⟩) q h place held

/-- No version of a referent differs from the store before the call: each is the
entry's own. -/
theorem called_exact {b : BoundActual σ} (quiet : QuietWF (entryRoots σ b.formal) b.called)
    (formed : b.formal.formed = true) {a : ArrivalAt σ} (fresh : a.entry = a.store) {v : SValuation}
    {r ver : String} (root : (r, ver) ∈ b.called.roots) {d : FormalReads} {p : Place} {c : Held} {ty : σ.Ty}
    (parts : Iterations.FormalParts b.called d (evalAll σ v b.called) a.entry a.store r ver p c ty) :
    contentValue (evalAll σ v b.called) ver = captureContents a.store c := by
  rw [quiet.1.roots] at root
  rw [(entryRoots_root_mem formed root).1, parts.snapshot, fresh]

end Kernel.BoundActual
