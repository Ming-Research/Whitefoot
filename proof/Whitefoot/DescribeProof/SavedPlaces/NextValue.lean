module

public import Whitefoot.DescribeProof.SavedPlaces.EnteringVersion
public import Whitefoot.DescribeProof.SavedPlaces.StoreView

/-! # The version computed for an owned root on a back edge [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderSummary StateProof.Iterations

variable {σ : StateSetting}

/-- A partial header version can retain the old node when the list
is empty. Otherwise the header node takes its listed parts from the
arrival. Both cases give the same overlay expression. -/
theorem partial_value {S : State σ} {w : SValuation} {old name : String}
    {pj : Bool} {ty : σ.Ty} {cs : List ChangedPlace} {o x : Owned}
    (wf : S.WellFormed = true) (typed : S.tyOf old = some ty)
    (start : contentValue (evalAll σ w S) old = some o)
    (partial_ : cs.any ChangedPlace.whole = false)
    (made : (name = old ∧ cs = []) ∨
      ((⟨name, .ver (.header old cs pj), ty⟩ : SNode σ) ∈ S.nodes ∧ w.own name = some (.owned x))) :
    contentValue (evalAll σ w S) name = some (headerOverlay σ pj o x ty cs) := by
  rcases made with ⟨rfl, rfl⟩ | ⟨node, own⟩
  · exact start
  · rw [Writes.contentValue_eq, header_over wf w node (by simp [partial_]) start typed own]
    rfl

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation} {r old now : String} {ty : σ.Ty}

theorem owned_input_unsummed (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (input : I = E ∨ I ∈ nexts) (cover : CoversUnder σ I a v)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (last : I.rootVer r = some now) (current : I.tyOf now = some ty)
    {x : Owned} (value : contentValue (evalAll σ v I) now = some x) :
    h.summaries.any (·.1 == r) = false := by
  refine List.any_eq_false.2 ?_
  rintro ⟨s, ls⟩ mem eq
  have same : s = r := beq_iff_eq.1 eq
  subst s
  have ok := headerFormed_of formed
  have formal : I.formal? r = none := by
    have known : I.known = E.known := by
      rcases input with rfl | next
      · rfl
      · exact (headerParts_of laws formed).known I next
    rw [formal?_known wi, known, ← formal?_known wf]
    exact (ok.typed r ls mem).2
  have base := ordinary_base cover last formal current (w := x) (by rw [value]; exact List.mem_cons_self)
  have proj : I.projectionOf r = none := by unfold State.projectionOf; rw [formal]; rfl
  rw [proj] at base
  have actual : σ.typed x ty = true := base x rfl
  have ref := ok.referent r ls mem
  rw [HeaderBinder.type_of_version (Extend.wellFormed_iff.1 wf) first typed, Option.bind_some] at ref
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ref
  rw [laws.referent_no_value ty u x hu] at actual
  cases actual

theorem owned_unsummed (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (cover : CoversUnder σ I a v)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (last : I.rootVer r = some now) (current : I.tyOf now = some ty)
    {x : Owned} (value : contentValue (evalAll σ v I) now = some x) :
    h.summaries.any (·.1 == r) = false :=
  owned_input_unsummed laws wf wi formed (.inr next) cover first typed last current value

/-- A partial write may leave the version node unchanged when the
write list is empty. Both forms compute the same overlay. -/
theorem next_value (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (inputs : HeaderInputs σ E h a v w)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (unsummed : h.summaries.any (·.1 == r) = false) (uncounted : h.counted.map (·.root) ≠ some r)
    {bv : String} (base : (headerBases E h).rootVer r = some bv)
    (summed : (headerSummaries E h).rootVer r = some bv) :
    let z := contentValue (evalAll σ w (headerSummaries E h)) bv
    z = ownedOf (rootContent I a r) ∨
      (h.takesPart r = true ∧ ∀ o x, contentValue (evalAll σ v E) old = some o →
        rootContent I a r = some (.owned x) →
        z = some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) := by
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have ws := ext.2.1
  have sub := ext.1.1.1
  have has := has_of_tyOf typed
  have oldType := (tyOf_cases wf ws sub (.inl has)).trans typed
  have agree : rootContent I a r = rootContent E a r := by
    unfold rootContent
    rw [formal?_known wi, formal?_known wf, (headerParts_of laws formed).known I next]
  have cases_ := base_cases laws wf formed inputs first typed base (fun _ => summed)
  dsimp only
  cases whole : (h.placesOf r).any ChangedPlace.whole with
  | true =>
    left
    rcases cases_ with ⟨_, alt⟩ | ⟨own, node⟩
    · rw [alt.resolve_left (by simp [unsummed])] at whole
      cases whole
    · rw [Writes.contentValue_eq, header_own ws w node whole, own, agree]
  | false =>
    right
    refine ⟨?_, fun o x start held => ?_⟩
    · unfold HeaderInfo.takesPart
      rw [unsummed, bne_iff_ne.2 uncounted]
      simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      intro c hc both
      obtain ⟨eq, all⟩ := Bool.and_eq_true_iff.1 both
      exact List.any_eq_false.1 whole c.2 (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, eq⟩, rfl⟩) all
    · have carried : contentValue (evalAll σ w (headerSummaries E h)) old = some o := by
        unfold contentValue at start ⊢
        rw [FormsProof.content_carried wf ws sub inputs.1 has]
        exact start
      apply partial_value ws oldType carried whole
      rcases cases_ with ⟨same, alt⟩ | ⟨own, node⟩
      · exact .inl ⟨same, alt.resolve_left (by simp [unsummed])⟩
      · exact .inr ⟨node, own.trans (agree.symm.trans held)⟩

end Kernel.DescribeProof.SavedPlaces
