module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges
public import Whitefoot.DescribeProof.Returns.ObservationEdits
public import Whitefoot.DescribeProof.Returns.ObservationOverlay
public import Whitefoot.DescribeProof.Returns.BeforeCall

/-!
# Reading a partial loop overlay at a protected cut

The incoming comparison supplies shapes for ordinary references.
For a range, the entering valuation supplies the original slot count.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {cuts : CutFamily} {σ : StateSetting} {row : List RowEntry} {r : String} {d : FormalReads}
  {a prior : ArrivalAt σ} {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {v initial : SValuation} {ev prev : String} {c : Held} {ty : σ.Ty} {o x y : Owned}

/-- The parameter's capture in the entering valuation fixes the size
of a projection even when it is no longer observed as a whole. -/
private theorem entering_count (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (entry : CoversUnder σ entering prior initial) (keeps : KeepsInputs entering initial v)
    (formal : entering.formal? r = some d) (first : entering.rootVer r = some ev)
    (cap : contentIn (evalAll σ v entering) d.capture = some c)
    (old : contentValue (evalAll σ v entering) ev = some o)
    (base : RunBase) (es ks : List Place) (eq : c = .range base es ks) : o.partCount = es.length := by
  have mem : (r, ev) ∈ entering.roots := mem_of_lookup _ first
  obtain ⟨_, _, agree⟩ := entry.2.2.2.1 (r, ev) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨saved, _, F⟩ := formalParts_of laws agree
  have kept : ∀ z, entering.has z = true →
      contentIn (evalAll σ v entering) z = contentIn (evalAll σ initial entering) z :=
    fun _ has => content_carried wf wf (fun _ h => h) keeps has
  rw [kept _ (has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2)] at cap
  obtain ⟨w, value, size⟩ := F.count base es ks ((Option.some.inj (F.capture.symm.trans cap)).trans eq)
  unfold contentValue at old
  rw [kept _ (has_of_isVer (wf_rootVer wf (r, ev) mem))] at old
  cases value.symm.trans old
  exact size

theorem CutsAgree.header (laws : StateLaws σ)
    (wf : entering.WellFormed = true) (wi : input.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts)
    (entry : CoversUnder σ entering prior initial) (keeps : KeepsInputs entering initial v)
    (cover : CoversUnder σ input a v) (formal : entering.formal? r = some d)
    (part : h.takesPart r = true) (first : entering.rootVer r = some ev)
    (last : input.rootVer r = some prev) (type : entering.tyOf ev = some ty)
    (cap : contentIn (evalAll σ v entering) d.capture = some c)
    (old : contentValue (evalAll σ v entering) ev = some o)
    (now : contentValue (evalAll σ v input) prev = some y)
    (actual : captureContents a.store c = some x)
    (agree : CutsAgree cuts row a.store r d c (some y)) :
    CutsAgree cuts row a.store r d c
      (some (headerOverlay σ d.mode.isSome o x ty (h.placesOf r))) := by
  let m := headerOverlay σ d.mode.isSome o x ty (h.placesOf r)
  have mix : Mix o x m := headerOverlay_mix (σ := σ) d.mode.isSome o x ty (h.placesOf r)
  have either : o = y ∨ input ∈ nexts := by
    rcases edge with eq | next
    · subst input
      rw [Option.some.inj (last.symm.trans first)] at now
      exact .inl (Option.some.inj (old.symm.trans now))
    exact .inr next
  intro tracked e protected_ param
  obtain ⟨value, shapes⟩ := agree tracked e protected_ param
  cases c with
  | owned => cases actual
  | ref base ks =>
    have path : CutPath e (.ref base ks) e.path.below (base.below e.path.below) := ⟨rfl, rfl⟩
    have along : ReadAlong (some y) (some x) e.path.below := by
      rw [← actual]
      exact ⟨value.below path (List.prefix_refl _),
        value.shapes path (shapes base ks rfl) (List.prefix_refl _)⟩
    have result : ReadAlong (some m) (some x) e.path.below := by
      rcases either with rfl | next
      · exact along.mixed mix
      have change := backedge_differs laws wf wi formed kept next cover part first last type old now
      rw [projection_mode formal] at change
      obtain ⟨takes, room⟩ := overlay_takes laws (backedge_listed kept next part first last).1 d.mode.isSome o x ty
      exact along.overlay change (overlay_differs _ _ _ _ _) takes room mix
    rw [← actual] at result
    constructor
    · intro q z atCut
      obtain ⟨rfl, rfl⟩ := atCut
      exact result.1.trans (agrees_entry _ e _ _ _ path)
    · intro _ _ eq p pre _
      cases eq
      exact result.2 p pre
  | range base es ks =>
    refine ⟨?_, by intro _ _ eq; cases eq⟩
    intro q z path
    have right := agrees_entry a.store e (.range base es ks) q z path
    rw [actual] at right
    change x.at? q = ownedAt a.store z at right
    rcases either with rfl | next
    · exact (mix.at_same ((value q z path).trans right.symm)).trans (value q z path)
    have size := entering_count laws wf entry keeps formal first cap old base es ks rfl
    obtain ⟨left, reached⟩ := projected_reaches ⟨base, es, ks, rfl, size⟩ actual mix path
    have change := backedge_differs laws wf wi formed kept next cover part first last type old now
    rw [projection_mode formal] at change
    obtain ⟨takes, room⟩ := overlay_takes laws (backedge_listed kept next part first last).1 d.mode.isSome o x ty
    exact value.header_cut path right (named_closed _ _ _) change (overlay_differs _ _ _ _ _) takes room mix left reached

end Kernel.ReferentVersions
