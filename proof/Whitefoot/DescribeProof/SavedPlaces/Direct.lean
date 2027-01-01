module

public import Whitefoot.DescribeProof.SavedPlaces.Projected
public import Whitefoot.DescribeProof.SavedPlaces.TakenPart

/-!
# A reference to a path of a root [REF-1]

A path of a root is walked in the store. Where the root's version is another content,
it has values of the same kinds on the way (`tagsAlike`), so the steps read in the
store name the place in both. A range's path starts with an index into its entry capture.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.Iterations StateProof.ValueActs
open StateProof.HeaderPlaces StateProof.NamedPlaces StateProof.SavedInput HeldReferences ReferencesSelect

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a : ArrivalAt σ}

/-- What a root's paths start from: the root's place, or the captured run. -/
def Starts (S : State σ) (v : SValuation) (root : String) (g : Held) : Prop :=
  (S.projectionOf root = none ∧ ∃ p ks, v.place root = some p ∧ g = .ref p ks) ∨
    ∃ c b es ks, S.projectionOf root = some c ∧ contentIn (evalAll σ v S) c = some g ∧ g = .range b es ks

/-- The number of parts a version of a captured run has is the run's. -/
theorem version_count (laws : StateLaws σ) (cover : CoversUnder σ S a v) {root c ev : String} {b : RunBase}
    {es ks : List Place} (proj : S.projectionOf root = some c) (ver : S.rootVer root = some ev)
    (content : contentIn (evalAll σ v S) c = some (.range b es ks)) :
    ∃ y, contentValue (evalAll σ v S) ev = some y ∧ y.partCount = es.length := by
  obtain ⟨d, formal, _, rfl⟩ := projection_formal proj
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨h, t, parts⟩ := formalParts_of laws agree
  exact parts.count b es ks (Option.some.inj (parts.capture.symm.trans content))

/-- The store's walk along a path of a root. Each part on the way is there, so a version
with values of the same kinds on the way has the same steps, and it is not walked. -/
theorem direct_walk (laws : StateLaws σ) (cover : CoversUnder σ S a v) (caps : Captured S v a)
    {root ev : String} {path : SPath} {u el : σ.Ty} {g : Held} {p : Place} (ver : S.rootVer root = some ev)
    (start : Starts S v root g)
    (sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) u g path = some p)
    (there : ReferentThere σ a.store u g) (value : S.projectionOf root = none →
      ∃ y, contentValue (evalAll σ v S) ev = some y) (typed : pathTy σ u path = some el) :
    ∃ q, LandsFrom (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p q ∧
      TagSteps σ (S.projectionOf root).isSome u path (tagsTo (ownedOf (rootContent S a root)) q) el ∧
      PartsAbove (ownedOf (rootContent S a root)) q ∧ (ownedOf (rootContent S a root)).isSome = true ∧
      (contentValue (evalAll σ v S) ev).isSome = true := by
  have view := root_storeView cover caps ver
  obtain ⟨p0, mem, way, rest, r, el0, e, eq, cut, starts, heldTy, typedWay, typedAll, along, stands⟩ :=
    store_part laws sel there
  obtain rfl : el = e := Option.some.inj (typed.symm.trans typedAll)
  have whole := present_of_there there p0 mem
  rcases start with ⟨proj, b, ks, place, rfl⟩ | ⟨c, b, es, ks, proj, content, rfl⟩
  · obtain rfl : p0 = b := List.mem_singleton.1 mem
    obtain rfl : way = [] := starts
    obtain rfl : u = el0 := Option.some.inj typedWay
    obtain rfl : path = rest := cut
    have view : ownedOf (rootContent S a root) = ownedAt a.store p0 := by
      rw [view, proj]
      show (v.place root).bind (ownedAt a.store) = _
      rw [place, Option.bind_some]
    obtain ⟨y, hy⟩ := value proj
    rw [view, hy, proj]
    exact ⟨r, ⟨p0, place, eq⟩, wildParts_tags path false _ u (r, el) along, stands.parents, whole, rfl⟩
  · obtain ⟨i, rfl⟩ := starts
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (show p0 ∈ es from mem)
    have inside : k < es.length := (List.getElem?_eq_some_iff.1 hk).1
    have element : σ.element u = some el0 := heldTy
    have parent : (S.projectionOf root).bind (contentIn (evalAll σ v S)) = some (.range b es ks) := by
      rw [proj]
      exact content
    have lands : LandsFrom (S.projectionOf root) (v.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p0 [k] := by
      rw [parent, proj]
      exact ⟨b, es, ks, k, p0, [], rfl, hk, rfl, by rw [List.append_nil]⟩
    obtain rfl : path = .index i :: rest := cut
    have store : ownedOf (rootContent S a root) = some (projectRange a.store es) := by
      rw [view, parent, proj]
      rfl
    have landed := landed_content lands a.store
    rw [← view, store, Option.bind_some] at landed
    have inside : k < (projectRange a.store es).partCount := by rw [projectRange_count]; exact inside
    obtain ⟨y, hy, _⟩ := version_count laws cover proj ver content
    rw [← landed] at along stands
    refine ⟨[k] ++ r, by rw [eq]; exact lands.append r, ?_, ?_, by rw [store]; rfl, by rw [hy]; rfl⟩
    · rw [store, proj]
      exact wildParts_tags _ true _ u ([k] ++ r, el) (wild_index inside element along)
    · rw [store]
      exact ((stands_part inside).join stands).parents

/-- A path that gives a place in a version that is no captured run's is walked in a value. -/
theorem given_value {t : RefTarget} {name : String} {p : Place} {ty : σ.Ty} {h : Held} (plain : t.capture = .plain)
    (own : t.projection = none) (at_ : v.place t.root = some p) (typed : S.tyOf t.ver = some ty)
    (given : t.given σ v (evalAll σ v S) S.tyOf name = some h) : ∃ y, contentValue (evalAll σ v S) t.ver = some y := by
  have hpl : (Capture.plain != .plain) = false := rfl
  simp only [RefTarget.given, plain, plain_isRun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, own, at_, typed]
    at given
  cases hw : contentValue (evalAll σ v S) t.ver with
  | none => simp [hw] at given
  | some x => exact ⟨x, rfl⟩

/-- What a referent root's paths start from is its parameter's capture. -/
theorem formal_starts (cover : CoversUnder σ S a v) (caps : Captured S v a) {root ev : String} {d : FormalReads} {g : Held}
    (ver : S.rootVer root = some ev) (formal : S.formal? root = some d) (captured : a.capture d = some g) :
    Starts S v root g := by
  have mem := mem_of_lookup _ ver
  obtain ⟨p, h, ty, place, content, _, typed⟩ := formal_captured cover mem formal
  obtain rfl : g = h := Option.some.inj (captured.symm.trans ((caps root ev d mem formal).symm.trans content))
  have place : v.place root = some p := by rw [cover.2.1]; exact place
  have proj := projection_of_formal formal
  cases mode : d.mode with
  | none =>
    rw [mode] at proj typed
    cases g with
    | owned _ => cases typed
    | range _ _ _ => simp [captureTyped] at typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain rfl := typed.1.2
      exact .inl ⟨proj, p, ks, place, rfl⟩
  | some m =>
    rw [mode] at proj typed
    cases g with
    | owned _ => cases typed
    | ref _ _ => simp [captureTyped] at typed
    | range b es ks => exact .inr ⟨d.capture, b, es, ks, proj, content, rfl⟩

theorem form_names (laws : StateLaws σ) (params : FormalTypes S) (name root : String) (path : SPath) (ty : σ.Ty)
    (extent : Option Term) : NamesAct S (.form name root path ty extent) := by
  intro made wf formed _ _ a b v w cover lasts was taken output after _ _
  have same := quiet_same (by rfl) taken
  subst b
  have wf' := wellFormed_iff.1 wf
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨fresh, pathOk⟩, reads, kept⟩ := formed'
  obtain ⟨sub, ver, _, _, baseTy, s, target, hr, hnode, hs, refers, same⟩ := referencePath_spec pathOk
  obtain rfl := laws.same_ty _ _ same
  have hty : S.tyOf ver = some baseTy := tyOf_of_node? hnode
  have typed : pathTy σ baseTy (path.canonical S.canon) = some s := by rw [pathTy_canonical]; exact hs
  obtain ⟨_, _, valid, extent_, _, _, tagged, _⟩ := id taken
  let tg : RefTarget := ⟨[], root, ver, path.canonical S.canon, .plain, S.projectionOf root, none, false, false, false⟩
  have added := formRef_added laws wf' (fresh_name fresh) pathOk (extent := extent) (fun e eq => by
    subst eq
    exact termReads_ok reads) hr
  have mem := added.2.1.adds.nodes _ (by
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self : (⟨name, .val (.ref [tg]), ty⟩ : SNode σ) ∈ _)
  have mem : (⟨name, .val (.ref [tg]), ty⟩ : SNode σ) ∈ (S.perform (.form name root path ty extent)).nodes := mem
  obtain ⟨q, wt⟩ := perform_quiet laws wf' _ formed rfl
  have wt := wt.wellFormed
  refine was.named.formed laws wf formed rfl cover lasts taken output after (name := name) rfl
    (node?_of_mem (wf_parts wt).1 mem) (fun x hx => ?_) ?_
  · rw [List.mem_singleton.1 hx]
    exact rootTarget_ok (selector := .plain) wf' hr sub rfl
  intro t ht _ g given
  obtain rfl : t = tg := List.mem_singleton.1 ht
  obtain ⟨_, al, _⟩ := lasts
  obtain ⟨p, _, _, at_, _, _⟩ := root_spots wf cover al hr hty valid kept
  have place : v.place root = some p := by rw [cover.2.1]; exact at_
  have value : S.projectionOf root = none → ∃ y, contentValue (evalAll σ v S) ver = some y := fun none_ =>
    given_value (t := tg) rfl none_ place hty given
  obtain ⟨z, ks, rfl, led, walked⟩ : ∃ z ks, g = .ref z ks ∧
      (S.formal? root = none ∨ placeUnder σ S v root path = some z) ∧ ∃ q1,
      LandsFrom (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) z q1 ∧
        TagSteps σ (S.projectionOf root).isSome baseTy (path.canonical S.canon)
          (tagsTo (ownedOf (rootContent S a root)) q1) s ∧
        PartsAbove (ownedOf (rootContent S a root)) q1 ∧ (ownedOf (rootContent S a root)).isSome = true ∧
        (contentValue (evalAll σ v S) ver).isSome = true := by
    cases formal : S.formal? root with
    | none =>
      have proj : S.projectionOf root = none := by
        unfold State.projectionOf
        rw [formal]
        rfl
      obtain ⟨z, ks, eq, ⟨x, get⟩, sel⟩ := given_ordinary (t := tg) cover rfl formal proj hr at_ hty given
      exact ⟨z, ks, eq, .inl rfl, direct_walk laws cover was.captured hr (.inl ⟨proj, p, ks, place, rfl⟩) (sel ks)
        ⟨x, ownedAt_some get, OwnWriteTyped.held_typed cover (mem_of_lookup _ hr) formal at_ hty _ get⟩ value typed⟩
    | some d =>
      have isFormal : (S.formal? root).isSome = true := by rw [formal]; rfl
      obtain ⟨z, under, form⟩ : ∃ z, placeUnder σ S v root path = some z ∧ formalPlace σ S v a root path = some z := by
        cases extent with
        | none =>
          have both : (leadsAlike σ S v a root path &&
            ((S.formal? root).isNone || (placeUnder σ S v root path).isSome)) = true := extent_
          rw [Bool.and_eq_true, formal] at both
          obtain ⟨alike, there⟩ := both
          have there : (placeUnder σ S v root path).isSome = true := by simpa using there
          have alike : placeUnder σ S v root path = formalPlace σ S v a root path := by
            unfold leadsAlike at alike
            rw [formal] at alike
            simpa using alike
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 there
          exact ⟨z, hz, alike.symm.trans hz⟩
        | some e =>
          obtain ⟨_, z, _, _, _, under, form, _⟩ := extentAt_spec extent_
          exact ⟨z, under, form isFormal⟩
      obtain ⟨ks, eq⟩ := given_place (t := tg) wf rfl rfl hr under given
      obtain ⟨g1, captured, there⟩ := typed_capture wf cover al params was.typed.1 hr formal hty valid kept
      simp only [formalPlace, formal, hr, hty, captured, Option.bind_eq_bind, Option.bind_some] at form
      exact ⟨z, ks, eq, .inr under, direct_walk laws cover was.captured hr (formal_starts cover was.captured hr formal captured)
        form there value typed⟩
  obtain ⟨q1, lands, walk, parents, stored, whole⟩ := walked
  have tags : tagsAlike σ S v a root (some (.ref z [])) = true := by
    rcases led with none_ | under
    · unfold tagsAlike
      rw [none_]
      rfl
    · rw [under] at tagged
      exact tagged
  refine ⟨NamedReference.after wf wt q output.1 (after.2.1.trans cover.2.1.symm) (root := root) hr ?_,
    sourced_place fun _ _ no => by cases (show Capture.plain = _ from no)⟩
  rw [hty, tyOf_of_mem (wf_parts wt).1 mem]
  refine NamesHeld.direct (t := tg) (q := q1) (el := s) ?_ refers (capture_apart laws cover hr) lands
    (List.mem_cons_of_mem _ List.mem_cons_self) walk parents
    (agree_of stored whole (kinds_alike laws cover hr tags List.mem_cons_self lands))
  have loc := locations_direct wt (has_of_mem mem) (t := tg) (by
    rw [ReadKey.targetsOf_node wt mem]
    exact List.mem_cons_self) rfl (fun _ eq => by cases eq)
  rw [rootLoc_one _ rfl] at loc
  have same : runLoc (directLoc tg) tg.capture.steps tg.capture.mode? = directLoc tg := by
    simp [runLoc, directLoc, tg, Capture.steps, Capture.mode?]
  rw [same] at loc
  exact loc

end Kernel.DescribeProof.SavedPlaces
