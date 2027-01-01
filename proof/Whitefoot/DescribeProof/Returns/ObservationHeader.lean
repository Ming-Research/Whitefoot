module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges
public import Whitefoot.DescribeProof.Returns.ObservationEdits
public import Whitefoot.DescribeProof.Returns.ObservationOverlay
public import Whitefoot.DescribeProof.Returns.BeforeCall

/-!
# Reading a partial loop overlay at a protected cut

The incoming comparison supplies nodes for ordinary references.
For a range, the entering valuation supplies the original slot count.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {cuts : CutFamily} {σ : StateSetting} {row : List RowEntry} {r : String} {d : FormalReads}
  {a prior : ArrivalAt σ} {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {v initial : SValuation} {ev prev : String} {c : Held} {ty : σ.Ty} {o x y : Owned}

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
    have before : ComparedAt a.store e (.ref base ks) (some y) := by
      refine ⟨value, ?_⟩
      rintro q z ⟨rfl, rfl⟩
      exact shapes base ks rfl
    have result : ComparedAt a.store e (.ref base ks) (some m) := by
      rcases either with rfl | next
      · exact before.initial_overlay actual mix
      have change := backedge_differs laws wf wi formed kept next cover part first last type old now
      rw [projection_mode formal] at change
      obtain ⟨takes, room⟩ := overlay_matched laws (backedge_listed kept next part first last).1 d.mode.isSome o x ty
      exact before.overlay actual (named_closed _ _ _) change (overlay_differs _ _ _ _ _) takes room mix
    refine ⟨result.values, ?_⟩
    intro p keys eq
    cases eq
    exact result.nodes e.path.below (base.below e.path.below) ⟨rfl, rfl⟩
  | range base es ks =>
    refine ⟨?_, by intro _ _ eq; cases eq⟩
    intro q z path
    have right := agrees_entry a.store e (.range base es ks) q z path
    rw [actual] at right
    change x.at? q = ownedAt a.store z at right
    rcases either with rfl | next
    · exact (mix.at_same ((value q z path).trans right.symm)).trans (value q z path)
    have size := entering_count laws wf entry keeps formal first cap old base es ks rfl
    obtain ⟨left, _⟩ := projected_reaches ⟨base, es, ks, rfl, size⟩ actual mix path
    have change := backedge_differs laws wf wi formed kept next cover part first last type old now
    rw [projection_mode formal] at change
    obtain ⟨takes, room⟩ := overlay_matched laws (backedge_listed kept next part first last).1 d.mode.isSome o x ty
    have same : y.at? q = x.at? q := (value q z path).trans right.symm
    obtain ⟨_, i, rfl, _⟩ := path
    exact (ordinal_overlay (named_closed _ _ _) change (overlay_differs _ _ _ _ _)
      takes room mix left same).trans right

end Kernel.ReferentVersions
