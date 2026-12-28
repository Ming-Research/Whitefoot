import Whitefoot.StateProof.OperandViews
import Whitefoot.StateProof.ReadKey
import Whitefoot.StateProof.ExitView

/-!
# The targets of a reference a view binds (part L8)

A view binds a reference of its state by a name of its own (`OperandView`). The
version that name has takes the paths the reference takes in the state
(`OperandView.targets`), and each of them leads in the view to the place it
leads to in the state (`targetAt_same`). So where the state selects one source
of the reference, the view selects it of the bound name
(`OperandView.selectedSource`).
-/

namespace Kernel

open StateProof StateProof.Growing ExitProof

variable {σ : StateSetting}

/-- A path leads in one state to what it leads to in another, where the two
agree on the path's root and on the contents of what the path reads. -/
theorem targetAt_same {t s : State σ} {v v' : SValuation} {S : Store} {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (at_ : targetAt σ t v S tg h ty = true)
    (place : (t.rootVer tg.root).isSome = true → v'.place tg.root = v.place tg.root)
    (root : (t.rootVer tg.root).isSome = true → s.rootVer tg.root = t.rootVer tg.root)
    (isVer : ∀ ver, t.isVer ver = true → s.isVer ver = true)
    (types : ∀ y, t.has y = true → s.tyOf y = t.tyOf y) (canon : s.canon "" = t.canon "")
    (projection : (t.rootVer tg.root).isSome = true → s.projectionOf tg.root = t.projectionOf tg.root)
    (captured : ∀ c, t.projectionOf tg.root = some c → t.has c = true)
    (reads : ∀ y ∈ tg.path.subscripts ++ tg.capture.operands, t.has y = true)
    (contents : ∀ y, t.has y = true → contentIn (evalAll σ v' s) y = contentIn (evalAll σ v t) y) :
    targetAt σ s v' S tg h ty = true := by
  obtain ⟨p, ver, baseTy, hp, hr, hv, hty, -⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v t)
    (tyOf := t.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have there : (t.rootVer tg.root).isSome = true := by rw [hr]; rfl
  have hp' : v'.place tg.root = some p := (place there).trans hp
  have hr' : s.rootVer tg.root = some ver := (root there).trans hr
  have hv' := isVer ver hv
  have hver : t.has ver = true := by
    obtain ⟨n, hn, -⟩ := Option.map_eq_some_iff.1 (show (t.node? ver).map (·.ty) = some baseTy from hty)
    unfold State.has
    rw [hn]
    rfl
  have hty' : s.tyOf ver = some baseTy := (types ver hver).trans hty
  have hproj := projection there
  have hsrc : s.rangeSource tg.root "" = t.rangeSource tg.root "" := by
    unfold State.rangeSource
    rw [canon, hproj]
  have hpar : parentIn (evalAll σ v' s) (t.projectionOf tg.root) p =
      parentIn (evalAll σ v t) (t.projectionOf tg.root) p := by
    cases hc : t.projectionOf tg.root with
    | none => rfl
    | some c => exact contents c (captured c hc)
  have index : ∀ y, t.has y = true → contentIndex (evalAll σ v' s) y = contentIndex (evalAll σ v t) y := by
    intro y hy
    unfold contentIndex contentValue
    rw [contents y hy]
  have hsel : ∀ (T : σ.Ty) (H : Held), selectedPlace σ S (contentIndex (evalAll σ v' s)) T H tg.path =
      selectedPlace σ S (contentIndex (evalAll σ v t)) T H tg.path := fun T H =>
    selectedPlace_congr fun y hy => index y (reads y (List.mem_append_left _ hy))
  have projected : (t.projectionOf tg.root).bind (contentIn (evalAll σ v' s)) =
      (t.projectionOf tg.root).bind (contentIn (evalAll σ v t)) := by
    cases hc : t.projectionOf tg.root with
    | none => rfl
    | some c => exact contents c (captured c hc)
  have version : contentValue (evalAll σ v' s) ver = contentValue (evalAll σ v t) ver := by
    unfold contentValue
    rw [contents ver hver]
  have same : targetAt σ s v' S tg h ty = targetAt σ t v S tg h ty := by
    unfold targetAt
    simp only [hp, hp', hr, hr', hv, hv', hty, hty', hproj, hsrc, hpar, hsel, projected, version]
    cases hc : tg.capture with
    | element par below =>
      have held : t.has par = true := reads par (List.mem_append_right _ (by
        rw [hc]
        exact List.mem_append_right _ List.mem_cons_self))
      have hbelow : ∀ (T : σ.Ty) (H : Held), selectedPlace σ S (contentIndex (evalAll σ v' s)) T H below =
          selectedPlace σ S (contentIndex (evalAll σ v t)) T H below := fun T H =>
        selectedPlace_congr fun y hy => index y (reads y (List.mem_append_right _ (by
          rw [hc]
          exact List.mem_append_left _ hy)))
      simp only [types par held, contents par held, hbelow]
    | _ => rfl
  rw [same]
  exact at_

section View

variable {st V : State σ} {bs : List (String × String)}

theorem OperandView.node? (h : OperandView st V bs) (hw : st.WellFormed = true) {y : String} (hy : st.has y = true) :
    V.node? y = st.node? y := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hy
  obtain ⟨N, hN, _⟩ := h.nodes
  rw [node?_of_mem h.distinct (grow_sub hN n hn), node?_of_mem (wf_parts hw).1 hn]

/-- The version of a bound reference takes the reference's paths. -/
theorem OperandView.targets (h : OperandView st V bs) (hw : st.WellFormed = true) {ver y : String} {ty : σ.Ty}
    (bound : (⟨ver, .ver (.value y), ty⟩ : SNode σ) ∈ V.nodes) (hy : st.has y = true) :
    V.targetsOf V.nodes.length ver = st.targetsOf st.nodes.length y := by
  have one : V.targetsOf V.nodes.length ver = V.targetsOf V.nodes.length y :=
    ReadKey.targetsOf_node_of h.unaliased h.distinct h.older bound
  have self : st.canon y = y := canon_of_has hw hy
  obtain ⟨N, hN, _⟩ := h.nodes
  refine one.trans (targets_grow hw (fun z hz => h.node? hw hz) (fun z hz => ?_) ?_ ?_ (h.canon y))
  · rw [h.canon]
    exact canon_of_has hw hz
  · rw [hN, List.length_append]
    exact Nat.le_add_left _ _
  · rw [self]
    exact hy

theorem OperandView.readsTarget (h : OperandView st V bs) (hw : st.WellFormed = true) {ver y : String} {ty : σ.Ty}
    (bound : (⟨ver, .ver (.value y), ty⟩ : SNode σ) ∈ V.nodes) (hy : st.has y = true) :
    V.readsTarget ver = st.readsTarget y := by
  unfold State.readsTarget State.singleTarget State.hasAlternatives
  rw [h.targets hw bound hy]

/-- What a path of a reference reads are nodes of its state. -/
theorem target_reads (hw : st.WellFormed = true) {y : String} {tg : RefTarget}
    (hm : tg ∈ st.targetsOf st.nodes.length y) : ∀ z ∈ tg.path.subscripts ++ tg.operands, st.has z = true := by
  obtain ⟨k, hk, reads⟩ := targets_node (t := st) (holds := fun _ => true) st.nodes.length y tg hm
  intro z hz
  obtain ⟨m, hm, rfl⟩ := readsOlder_mem _ (wf_parts hw).2.1 k hk z (reads z hz)
  exact has_of_mem hm

/-- Where the state selects one source of a reference, the view selects it of
the name that binds the reference. -/
theorem OperandView.selectedSource (h : OperandView st V bs) (hw : st.WellFormed = true) {v : SValuation}
    {ver y : String} {t : σ.Ty} (bound : (⟨ver, .ver (.value y), t⟩ : SNode σ) ∈ V.nodes) (hy : st.has y = true)
    {S : Store} {hd : Held} {ty : σ.Ty} (there : SelectedSource σ st v S y hd ty) :
    SelectedSource σ V (viewValuation st V v) S ver hd ty := by
  obtain ⟨tg, only, at_⟩ := there
  have contents : ∀ z, st.has z = true → contentIn (viewContents σ st V v) z = contentIn (evalAll σ v st) z :=
    fun z hz => h.content hw v hz
  have selected : ∀ u ∈ st.targetsOf st.nodes.length y,
      u.selected (viewValuation st V v) (viewContents σ st V v) = u.selected v (evalAll σ v st) := by
    intro u hu
    unfold RefTarget.selected SValuation.holds
    rw [choiceHolds_congr u.choice fun x hx =>
      contents x (target_reads hw hu x (List.mem_append_right _ (List.mem_append_right _ hx)))]
    rfl
  have hm : tg ∈ st.targetsOf st.nodes.length y := by
    have here : tg ∈ (st.targetsOf st.nodes.length y).filter (RefTarget.selected v (evalAll σ v st)) := by
      rw [only]
      exact List.mem_singleton.2 rfl
    exact (List.mem_filter.1 here).1
  refine ⟨tg, ?_, ?_⟩
  · rw [h.targets hw bound hy, List.filter_congr selected]
    exact only
  · refine targetAt_same at_ (fun is => ?_) (fun is => h.kept _ is) (fun z hz => ?_) (fun z hz => h.tyOf hw hz)
      (h.canon "") (fun is => ?_) (fun c hc => ?_) (fun z hz => ?_) contents
    · exact view_place fun no => by
        rw [Option.isNone_iff_eq_none.1 no.2] at is
        cases is
    · have hz' : st.has z = true := by
        unfold State.isVer at hz
        unfold State.has
        cases hn : st.node? z with
        | none => rw [hn] at hz; cases hz
        | some _ => rfl
      unfold State.isVer at hz ⊢
      rw [h.node? hw hz']
      exact hz
    · unfold State.projectionOf
      rw [h.formal? is]
    · obtain ⟨d, hd, _, rfl⟩ := projection_formal hc
      exact has_of_isVal (wf_known hw _ (known_of_formal hd)).2
    · refine target_reads hw hm z ?_
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hz))

end View

end Kernel
