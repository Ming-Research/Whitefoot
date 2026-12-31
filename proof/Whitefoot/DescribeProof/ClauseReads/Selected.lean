module

public import Whitefoot.StateProof.Header.Invariants
public import Whitefoot.StateProof.Selections

/-!
# The target a reference selects in two states that share it (part L8)

A loop's header, the batches of its invariants and a next-header input all
have the nodes of the state the loop is entered from. A reference none of them
binds again has there the version it has in that state, so the paths of that
version are the same in each (`targets_in`), and where each path's root has a
version of one type in two of them, the reference selects one target in both
(`selected_move`): `targetAt` reads of a state the type of that version, the
captures of its formals and what the nodes on the path hold.
-/

@[expose] public section


namespace Kernel
namespace ClauseReads

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting}

/-- A list without repetition is no longer than one that has its members. -/
theorem length_le_of_nodup {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, hn, hs => by
    obtain ⟨a, b, hm⟩ := List.append_of_mem (hs x List.mem_cons_self)
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    have h := length_le_of_nodup (m := a ++ b) hn fun y hy => by
      have h1 := hs y (List.mem_cons_of_mem _ hy)
      rw [hm] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.1 h1 with h1 | h1
        · rw [h1] at hy
          exact absurd hy hx
        · exact List.mem_append_right _ h1
    rw [hm]
    simp only [List.length_append, List.length_cons] at h ⊢
    omega

/-- A version of a state has the paths it has there in every state that has
the state's nodes. -/
theorem targets_in {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {x : String} (hx : S.has x = true) :
    T.targetsOf T.nodes.length x = S.targetsOf S.nodes.length x := by
  have cS : S.canon x = x := canon_of_has wS hx
  have cT : ∀ y, S.has y = true → T.canon y = y := fun y hy => canon_of_has wT (has_of_sub sub hy)
  refine targets_grow wS (fun y hy => node?_cases wS wT sub (Or.inl hy)) cT ?_ (by rw [cS]; exact hx)
    ((cT x hx).trans cS.symm)
  have h := length_le_of_nodup (l := S.nodes.map (·.name)) (m := T.nodes.map (·.name))
    (noRepeat_iff.1 (wellFormed_iff.1 wS).nodup) fun y hy => by
      obtain ⟨n, hn, e⟩ := List.mem_map.1 hy
      exact List.mem_map.2 ⟨n, sub n hn, e⟩
  simpa only [List.length_map] using h

theorem readsTarget_in {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {x : String} (hx : S.has x = true) : T.readsTarget x = S.readsTarget x := by
  unfold State.readsTarget State.singleTarget State.hasAlternatives
  rw [targets_in wS wT sub hx]

/-- What `targetAt` reads of a state and a valuation. -/
theorem targetAt_same {A B : State σ} {u w : SValuation} {s : Store} {t : RefTarget} {h : Held} {ty b : σ.Ty}
    {k k' : String} (place : w.place t.root = u.place t.root) (hk : A.rootVer t.root = some k)
    (hk' : B.rootVer t.root = some k') (vk : A.isVer k = true) (vk' : B.isVer k' = true) (tk : A.tyOf k = some b)
    (tk' : B.tyOf k' = some b) (proj : B.projectionOf t.root = A.projectionOf t.root)
    (parent : ∀ c, A.projectionOf t.root = some c → contentIn (evalAll σ w B) c = contentIn (evalAll σ u A) c)
    (path : ∀ y ∈ t.path.subscripts, contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y)
    (taken : ∀ y ∈ t.capture.operands,
      contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y ∧ B.tyOf y = A.tyOf y) :
    targetAt σ B w s t h ty = targetAt σ A u s t h ty := by
  have idx : ∀ y, contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y →
      contentIndex (evalAll σ w B) y = contentIndex (evalAll σ u A) y := by
    intro y e
    unfold contentIndex contentValue
    rw [e]
  have hpar : ∀ p, parentIn (evalAll σ w B) (A.projectionOf t.root) p =
      parentIn (evalAll σ u A) (A.projectionOf t.root) p := by
    intro p
    cases hc : A.projectionOf t.root with
    | none => rfl
    | some c => exact parent c hc
  have hsel : ∀ (ty : σ.Ty) (g : Held), selectedPlace σ s (contentIndex (evalAll σ w B)) ty g t.path =
      selectedPlace σ s (contentIndex (evalAll σ u A)) ty g t.path :=
    fun _ _ => selectedPlace_congr fun y hy => idx y (path y hy)
  have hver : ∀ x g q, (B.rangeSource t.root "").versionPath x g q =
      (A.rangeSource t.root "").versionPath x g q := by
    intro x g q
    simp only [RangeSource.versionPath, State.rangeSource, proj]
  have projected : (A.projectionOf t.root).bind (contentIn (evalAll σ w B)) =
      (A.projectionOf t.root).bind (contentIn (evalAll σ u A)) := by
    cases hc : A.projectionOf t.root with
    | none => rfl
    | some c => exact parent c hc
  unfold targetAt
  dsimp only [Id.run, pure, bind]
  cases hc : t.capture with
  | element source below =>
    rw [hc] at taken
    have h1 := taken source (List.mem_append_right _ List.mem_cons_self)
    have h2 : ∀ (ty : σ.Ty) (g : Held), selectedPlace σ s (contentIndex (evalAll σ w B)) ty g below =
        selectedPlace σ s (contentIndex (evalAll σ u A)) ty g below :=
      fun _ _ => selectedPlace_congr fun y hy => idx y (taken y (List.mem_append_left _ hy)).1
    simp only [place, hk, hk', vk, vk', tk, tk', proj, hpar, hsel, hver, h1.1, h1.2, h2, projected]
    simp only [RangeSource.number, RangeSource.stored, State.rangeSource, proj]
    rfl
  | _ => simp only [place, hk, hk', vk, vk', tk, tk', proj, hpar, hsel, hver]

/-- What a target and a reference to it read of a state and a valuation is one in two:
the version of its root has one type in both, and what the path and the capture name has
one content and one type. -/
structure TargetAlike (A B : State σ) (u w : SValuation) (t : RefTarget) : Prop where
  place : w.place t.root = u.place t.root
  ver : ∃ k k' b, A.rootVer t.root = some k ∧ B.rootVer t.root = some k' ∧ A.isVer k = true ∧ B.isVer k' = true ∧
    A.tyOf k = some b ∧ B.tyOf k' = some b
  formal : B.formal? t.root = A.formal? t.root
  parent : ∀ c, A.projectionOf t.root = some c → contentIn (evalAll σ w B) c = contentIn (evalAll σ u A) c
  path : ∀ y ∈ t.path.subscripts, contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y
  taken : ∀ y ∈ t.capture.operands, contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y ∧ B.tyOf y = A.tyOf y
  passed : ∀ c, t.projection = some c → contentIn (evalAll σ w B) c = contentIn (evalAll σ u A) c

/-- What is left of a place's path below the place the target's path names is one in both. -/
theorem TargetAlike.past_ {A B : State σ} {u w : SValuation} {t : RefTarget} (h : TargetAlike A B u w t) (q : Place) :
    t.past σ (contentIndex (evalAll σ w B)) (w.place t.root) (t.projection.bind (contentIn (evalAll σ w B)))
        ((B.rootVer t.root).bind B.tyOf) q =
      t.past σ (contentIndex (evalAll σ u A)) (u.place t.root) (t.projection.bind (contentIn (evalAll σ u A)))
        ((A.rootVer t.root).bind A.tyOf) q := by
  have parent : t.projection.bind (contentIn (evalAll σ w B)) = t.projection.bind (contentIn (evalAll σ u A)) := by
    cases c : t.projection with
    | none => rfl
    | some c' => exact h.passed c' c
  have idx : ∀ x ∈ t.path.subscripts, contentIndex (evalAll σ w B) x = contentIndex (evalAll σ u A) x := by
    intro x mem
    unfold contentIndex contentValue
    rw [h.path x mem]
  have types : (B.rootVer t.root).bind B.tyOf = (A.rootVer t.root).bind A.tyOf := by
    obtain ⟨k, k', b, hk, hk', _, _, tk, tk'⟩ := h.ver
    rw [hk, hk', Option.bind_some, Option.bind_some, tk, tk']
  rw [h.place, types, parent, past_congr t idx]

theorem TargetAlike.proj {A B : State σ} {u w : SValuation} {t : RefTarget} (h : TargetAlike A B u w t) :
    B.projectionOf t.root = A.projectionOf t.root := by
  unfold State.projectionOf
  rw [h.formal]

theorem TargetAlike.at_ {A B : State σ} {u w : SValuation} {t : RefTarget} (alike : TargetAlike A B u w t) (s : Store)
    (h : Held) (ty : σ.Ty) : targetAt σ B w s t h ty = targetAt σ A u s t h ty := by
  obtain ⟨k, k', b, hk, hk', vk, vk', tk, tk'⟩ := alike.ver
  exact targetAt_same alike.place hk hk' vk vk' tk tk' alike.proj alike.parent alike.path alike.taken

theorem content_shared {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes) {u w : SValuation}
    (keeps : KeepsInputs S u w) {y : String} (hy : S.has y = true) :
    contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y := by
  obtain ⟨n, hn, e⟩ := node_of_has hy
  rw [← e, content_sub w wS wB sB n hn, content_sub u wS wA sA n hn]
  exact (keeps n hn).symm

/-- A target of names of a state is selected alike in two states that share it. -/
theorem selected_alike {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) {x : RefTarget} (ok : TargetOk S x) :
    x.selected w (evalAll σ w B) = x.selected u (evalAll σ u A) := by
  have e1 : w.holds x.cond = u.holds x.cond := holds_of_took x.cond fun c _ => by rw [took]
  have e2 : choiceHolds (evalAll σ w B) x.choice = choiceHolds (evalAll σ u A) x.choice := by
    cases hc : x.choice with
    | none => rfl
    | some c =>
      have hm : S.has c = true := ok.operands c (List.mem_append_right _ (by
        rw [hc]
        exact List.mem_singleton.2 rfl))
      show (contentIn (evalAll σ w B) c).isSome = (contentIn (evalAll σ u A) c).isSome
      rw [content_shared wS wA wB sA sB keeps hm]
  unfold RefTarget.selected
  rw [e1, e2]

/-- A target of names of a state is read alike in two states that share it. -/
theorem target_alike {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (kA : ∀ r, A.formal? r = S.formal? r) (kB : ∀ r, B.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) {t : RefTarget} (okt : TargetOk S t)
    (place : (A.rootVer t.root).isSome = true → w.place t.root = u.place t.root)
    (roots : ∀ k ty, A.rootVer t.root = some k → A.tyOf k = some ty →
      ∃ k', B.rootVer t.root = some k' ∧ B.tyOf k' = some ty) {s : Store} {h : Held} {ty : σ.Ty}
    (hat : targetAt σ A u s t h ty = true) : TargetAlike A B u w t := by
  have cont : ∀ y, S.has y = true → contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y := fun _ hy =>
    content_shared wS wA wB sA sB keeps hy
  have types : ∀ y, S.has y = true → B.tyOf y = A.tyOf y := fun y hy =>
    (tyOf_cases wS wB sB (Or.inl hy)).trans (tyOf_cases wS wA sA (Or.inl hy)).symm
  obtain ⟨p, k, b, _, hk, vk, tk, _⟩ := sourceAt_of_targetAt (v' := u) (memo := evalAll σ u A) (tyOf := A.tyOf)
    hat (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨k', hk', tk'⟩ := roots k b hk tk
  refine ⟨place (by rw [hk]; rfl), ⟨k, k', b, hk, hk', vk, wf_rootVer wB _ (mem_of_lookup _ hk'), tk, tk'⟩, (kB _).trans (kA _).symm,
    fun c hc => cont c ?_, fun y hy => cont y (okt.path y hy), fun y hy => ?_, ?_⟩
  · unfold State.projectionOf at hc
    rw [kA] at hc
    cases hd : S.formal? t.root with
    | none => simp [hd] at hc
    | some d =>
      have hvl := (wf_known wS _ (known_of_formal hd)).2
      rw [hd] at hc
      have guarded : ∀ (b : Bool) (x : String),
          (guard (b = true) >>= fun _ => pure x : Option String) = some c → x = c := by
        intro b x h
        cases b with
        | false => cases (show (none : Option String) = some c from h)
        | true => exact Option.some.inj h
      have hdc : d.capture = c := guarded d.mode.isSome d.capture hc
      rw [← hdc]
      exact has_of_isVal hvl
  · have hy' := okt.operands y (List.mem_append_left _ (List.mem_append_left _ hy))
    exact ⟨cont y hy', types y hy'⟩
  · intro c hc
    exact cont c (okt.operands c (List.mem_append_left _ (List.mem_append_right _ (by
      rw [hc]
      exact List.mem_singleton.2 rfl))))

/-- The one target a reference selects in a state is the one it selects in another, where
both have the nodes of a third, its version there among them, each of its paths' roots
has a version of one type in both, and the valuations hold the third's values alike. -/
theorem target_move {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (kA : ∀ r, A.formal? r = S.formal? r) (kB : ∀ r, B.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) {t : RefTarget}
    (place : (A.rootVer t.root).isSome = true → w.place t.root = u.place t.root) {ver : String} (hv : S.has ver = true)
    (roots : ∀ k ty, A.rootVer t.root = some k → A.tyOf k = some ty →
      ∃ k', B.rootVer t.root = some k' ∧ B.tyOf k' = some ty) {s : Store} {h : Held} {ty : σ.Ty}
    (hf : (A.targetsOf A.nodes.length ver).filter (RefTarget.selected u (evalAll σ u A)) = [t])
    (hat : targetAt σ A u s t h ty = true) :
    (B.targetsOf B.nodes.length ver).filter (RefTarget.selected w (evalAll σ w B)) = [t] ∧ TargetAlike A B u w t := by
  have tA := targets_in wS wA sA hv
  have tB := targets_in wS wB sB hv
  rw [tA] at hf
  have ok := targetsOf_ok (wellFormed_iff.1 wS) S.nodes.length ver
  have h0 : t ∈ (S.targetsOf S.nodes.length ver).filter (RefTarget.selected u (evalAll σ u A)) := by
    rw [hf]
    exact List.mem_singleton.2 rfl
  refine ⟨?_, target_alike wS wA wB sA sB kA kB keeps (ok t (List.mem_filter.1 h0).1) place roots hat⟩
  rw [tB]
  exact Eq.trans (List.filter_congr fun x hx => selected_alike wS wA wB sA sB keeps took (ok x hx)) hf

/-- `target_move` as `SelectedSource` says it. -/
theorem selected_move {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (kA : A.known = S.known) (kB : B.known = S.known) {u w : SValuation} (keeps : KeepsInputs S u w)
    (took : w.took = u.took) (place : w.place = u.place) {ver : String} (hv : S.has ver = true)
    (roots : ∀ t ∈ S.targetsOf S.nodes.length ver, ∀ k ty, A.rootVer t.root = some k → A.tyOf k = some ty →
      ∃ k', B.rootVer t.root = some k' ∧ B.tyOf k' = some ty) {s : Store} {h : Held} {ty : σ.Ty}
    (selected : SelectedSource σ A u s ver h ty) : SelectedSource σ B w s ver h ty := by
  obtain ⟨t, hf, hat⟩ := selected
  have among : t ∈ S.targetsOf S.nodes.length ver := by
    rw [← targets_in wS wA sA hv]
    have h0 : t ∈ (A.targetsOf A.nodes.length ver).filter (RefTarget.selected u (evalAll σ u A)) := by
      rw [hf]
      exact List.mem_singleton.2 rfl
    exact (List.mem_filter.1 h0).1
  have formals : ∀ {C : State σ}, C.WellFormed = true → C.known = S.known → ∀ r, C.formal? r = S.formal? r := by
    intro C wC kC r
    rw [Iterations.formal?_known wC, Iterations.formal?_known wS, kC]
  obtain ⟨one, alike⟩ := target_move wS wA wB sA sB (formals wA kA) (formals wB kB) keeps took (fun _ => by rw [place]) hv
    (roots t among) hf hat
  exact ⟨t, one, (alike.at_ s h ty).trans hat⟩

end ClauseReads
end Kernel
