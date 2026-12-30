import Whitefoot.DescribeProof.SavedPlaces.Paths

/-!
# A reference to a part of what another refers to [REF-1, REF-4]

The parent has a name for each place it holds, and the walk to the part starts at one
of them. `part_facts` says of each kind of the parent's target which place the new
target gives, of which type, and that the walk below the parent's place is the same in
the version as in the store. No binding of the parent is needed after that.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open StateProof.NamedPlaces StateProof.SavedInput HeldReferences ClauseReads ReferencesSelect

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a : ArrivalAt σ}

/-- What a version of the root has on the way from a place held by `g` to `p`, for a
path whose walk in the store ends there. -/
def SameWalk (S : State σ) (v : SValuation) (root : String) (p : Place) (path : SPath) (g : Held) (ty : σ.Ty) : Prop :=
  ∀ way rest el, path = way ++ rest → StartsAt g way → pathTy σ ty way = some el →
    ∀ (p0 : Place) (q r : Path) (e : σ.Ty) (o : Option Owned) (y : Owned) ev, S.rootVer root = some ev →
      contentValue (evalAll σ v S) ev = some y →
      LandsFrom (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p0 q →
      p = p0.below r → (r, e) ∈ wildParts σ false o el rest →
      (r, e) ∈ wildParts σ false (y.at? q) el rest ∧ Stands (y.at? q) r

theorem part_facts (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v) {name ref : String}
    {path : SPath} {ty tr ty0 : σ.Ty} {tg t : RefTarget} {g g' : Held} {p : Place} (isRef : S.readsVal ref = true)
    (mem : tg ∈ S.targetsOf S.nodes.length ref)
    (formed : ((S.partTarget (S.canon ref) path tg).any fun part => S.placeFormed part ty) = true)
    (isPart : S.partTarget (S.canon ref) (path.canonical S.canon) tg = some t)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) (typed0 : S.tyOf (S.canon ref) = some tr)
    (refers : σ.referent tr = some ty0) {A : Place → σ.Ty → Prop} (settled : HeldReferences.Settled σ S v a.store A tg g ty0)
    (through : throughPlace σ S v a.store ref tg path = some p)
    (given : t.given σ v (evalAll σ v S) S.tyOf name = some g') :
    (∃ ks, g' = .ref p ks) ∧ (∃ s, σ.referent ty = some s ∧ pathTy σ ty0 (path.canonical S.canon) = some s) ∧
      SameWalk S v tg.root p (path.canonical S.canon) g ty0 := by
  have canon : S.canon (S.canon ref) = S.canon ref := canon_of_has wf (has_of_isVal isRef)
  have source : (S.tyOf (S.canon ref)).bind σ.referent = some ty0 := by rw [typed0, Option.bind_some, refers]
  have at_ := Writes.throughPlace_at through
  have reached : selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty0 g (path.canonical S.canon) = some p := by
    obtain ⟨g1, tr1, ty1, content1, typed1, refers1, sel⟩ := through_parts through
    obtain rfl := Option.some.inj (content.symm.trans content1)
    obtain rfl := Option.some.inj (typed0.symm.trans typed1)
    obtain rfl := Option.some.inj (refers.symm.trans refers1)
    exact sel
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1 formed
  unfold State.partTarget at isRaw isPart
  obtain ⟨_, hrRaw, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  obtain ⟨b, ver, baseTy, parent, hp, hr, _, hty, hparent, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  obtain ⟨_, hr1, eq⟩ := Option.map_eq_some_iff.1 isPart
  obtain rfl := Option.some.inj (hr.symm.trans hr1)
  obtain rfl := Option.some.inj (hr.symm.trans hrRaw)
  cases cap : tg.capture with
  | plain =>
    rw [cap] at eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨q0, ks0, rfl⟩ := one_place settled.at_ (by rw [cap]; rfl)
    have own : tg.projection = S.projectionOf tg.root := by
      rcases settled.fixed.proj with ⟨⟨m, formal⟩, _⟩ | own
      · rw [cap] at formal
        cases formal
      · exact own
    have at_ : placeAtPath σ S v tg.root (tg.path ++ path.canonical S.canon) = some p := by
      rcases at_ with ⟨_, at_⟩ | ⟨ne, _⟩
      · exact at_
      · rw [cap] at ne
        cases ne
    obtain ⟨base, sel⟩ : pathTy σ baseTy tg.path = some ty0 ∧
        selectedPlace σ a.store (contentIndex (evalAll σ v S)) baseTy parent tg.path = some q0 := by
      rcases way with ⟨_, typed1, sel⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, elem, _⟩
      · exact ⟨sameTy_some laws typed1, sel⟩
      · rw [cap] at saved
        cases saved
      · rw [cap] at elem
        cases elem
    refine ⟨given_place (t := { tg with ver := ver, path := tg.path ++ path.canonical S.canon, capture := .plain })
      wf rfl own hr at_ given, ?_, ?_⟩
    · have ok : S.referencePath tg.root (tg.path ++ path) ty = true := by
        unfold State.placeFormed at placed
        dsimp only at placed
        exact placed
      obtain ⟨_, ver1, _, _, base1, s, target, hr1, hnode, hs, hreferent, same⟩ := referencePath_spec ok
      obtain rfl := Option.some.inj (hr.symm.trans hr1)
      obtain rfl := Option.some.inj (hty.symm.trans (tyOf_of_node? hnode))
      obtain rfl := laws.same_ty _ _ same
      rw [RootTypes.pathTy_append, base] at hs
      exact ⟨_, hreferent, by rw [pathTy_canonical]; exact hs⟩
    · intro w1 rest el cut starts typedWay p0 q r e o y ev hev value lands eq other
      obtain rfl := Option.some.inj (hr.symm.trans hev)
      obtain rfl : w1 = [] := starts
      have kind : ty0 = el := Option.some.inj typedWay
      rw [← kind] at other ⊢
      have cut : path.canonical S.canon = rest := cut
      rw [cut] at at_
      by_cases empty : rest = []
      · rw [empty] at other ⊢
        exact walk_end other
      cases proj : S.projectionOf tg.root with
      | none => exact root_walk proj at_ empty hty base hr value lands eq other
      | some c =>
        obtain ⟨canonC, typeC⟩ := capture_type laws wf cover proj hr
        unfold placeAtPath at at_
        simp only [hp, hr, proj] at at_
        obtain ⟨⟨_, q1⟩, addr, same⟩ := Option.map_eq_some_iff.1 at_
        cases same
        rw [proj] at hparent
        exact address_walk laws cover addr (by rw [canonC]; exact hparent) (by rw [canonC, typeC]; exact hty) base
          (selected_starts sel) hr value lands eq other
  | element par below =>
    rw [cap] at eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨q0, ks0, rfl⟩ := one_place settled.at_ (by rw [cap]; rfl)
    have own : tg.projection = S.projectionOf tg.root := by
      rcases settled.fixed.proj with ⟨⟨m, formal⟩, _⟩ | own
      · rw [cap] at formal
        cases formal
      · exact own
    obtain ⟨q1, addr⟩ : ∃ q1, rangeAddress σ S v (S.rangeSource tg.root par) (below ++ path.canonical S.canon) =
        some (p, q1) := by
      rcases at_ with ⟨plain, _⟩ | ⟨_, _, q1, at_⟩
      · rw [cap] at plain
        cases plain
      · rw [cap] at at_
        exact ⟨q1, at_⟩
    have hasPar : S.has par = true := (targetsOf_ok (wellFormed_iff.1 wf) S.nodes.length ref tg mem).operands par (by
      unfold RefTarget.operands
      rw [cap]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
    have canonPar := canon_of_has wf hasPar
    obtain ⟨sourceTy, g1, hrt, held, base, sel⟩ : ∃ sourceTy g1, (S.tyOf par).bind σ.referent = some sourceTy ∧
        contentIn (evalAll σ v S) par = some g1 ∧ pathTy σ sourceTy below = some ty0 ∧
        selectedPlace σ a.store (contentIndex (evalAll σ v S)) sourceTy g1 below = some q0 := by
      rcases way with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨par', way', sourceTy, g1, elem, hrt, held, typed1, sel, _⟩
      · rw [cap] at plain
        cases plain
      · rw [cap] at saved
        cases saved
      · rw [cap] at elem
        obtain ⟨rfl, rfl⟩ := Capture.element.inj elem
        exact ⟨sourceTy, g1, hrt, held, sameTy_some laws typed1, sel⟩
    refine ⟨given_part (t := { tg with ver := ver, capture := .element par (below ++ path.canonical S.canon) }) rfl own hr
      canonPar addr given, ?_, ?_⟩
    · unfold State.placeFormed at placed
      dsimp only at placed
      rw [Bool.and_eq_true] at placed
      obtain ⟨s, full, one⟩ := (Option.any_eq_true _ _).1
        (element_typed placed.2 rfl hrt (selected_joined laws sel base reached))
      obtain ⟨s', hreferent, same⟩ := (Option.any_eq_true _ _).1 one
      obtain rfl := laws.same_ty _ _ same
      rw [RootTypes.pathTy_append, base] at full
      exact ⟨_, hreferent, by rw [pathTy_canonical]; exact full⟩
    · intro w1 rest el cut starts typedWay p0 q r e o y ev hev value lands eq other
      obtain rfl := Option.some.inj (hr.symm.trans hev)
      obtain rfl : w1 = [] := starts
      have kind : ty0 = el := Option.some.inj typedWay
      rw [← kind] at other ⊢
      have cut : path.canonical S.canon = rest := cut
      rw [cut] at addr
      exact address_walk laws cover addr (by rw [canonPar]; exact held) (by rw [canonPar]; exact hrt) base
        (selected_starts sel) hr value lands eq other
  | _ =>
    rw [cap] at eq eqRaw
    dsimp only at eq eqRaw
    subst eq eqRaw
    obtain ⟨q1, addr⟩ : ∃ q1, rangeAddress σ S v (S.rangeSource tg.root (S.canon ref)) (path.canonical S.canon) =
        some (p, q1) := by
      rcases at_ with ⟨plain, _⟩ | ⟨_, _, q1, at_⟩
      · rw [cap] at plain
        simp at plain
      · rw [cap] at at_
        exact ⟨q1, at_⟩
    refine ⟨given_part (t := { tg with
          ver := ver, capture := .element (S.canon ref) (path.canonical S.canon), projection := S.projectionOf tg.root,
          entriesLength := _ })
        rfl rfl hr canon addr given, ?_, ?_⟩
    · unfold State.placeFormed at placed
      dsimp only at placed
      rw [Bool.and_eq_true] at placed
      obtain ⟨s, full, one⟩ := (Option.any_eq_true _ _).1
        (element_typed placed.2 rfl source (selected_written laws reached))
      obtain ⟨s', hreferent, same⟩ := (Option.any_eq_true _ _).1 one
      obtain rfl := laws.same_ty _ _ same
      exact ⟨_, hreferent, by rw [pathTy_canonical]; exact full⟩
    · intro w1 rest el cut starts typedWay p0 q r e o y ev hev value lands eq other
      rw [cut] at addr
      refine address_walk laws cover addr (by rw [canon]; exact content) (by rw [canon]; exact source) typedWay ?_ hev
        value lands eq other
      rintro rfl _ _ _ rfl
      obtain ⟨_, none_⟩ := starts
      cases none_

/-- A name formed over the contents before a quiet act is one after it: the act adds
nodes and changes no content. -/
theorem NamedReference.after {T : State σ} (wf : S.WellFormed = true) (wt : T.WellFormed = true) (quiet : Quiet S T)
    (keeps : KeepsInputs S v w) (place : w.place = v.place) {x root ev : String} {g : Held} {locs : List HeaderLoc}
    (ver : S.rootVer root = some ev)
    (names : NamesHeld σ locs root (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (T.tyOf x) g
      [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a root)]) : NamedReference T w a x root g locs := by
  have he : S.has ev = true := has_of_isVer (wf_rootVer wf (root, ev) (mem_of_lookup _ ver))
  have content : ∀ {z}, S.has z = true → contentIn (evalAll σ w T) z = contentIn (evalAll σ v S) z :=
    fun h => content_kept wf wt quiet.adds.nodes keeps h
  have proj : T.projectionOf root = S.projectionOf root := by
    unfold State.projectionOf
    rw [quiet.formal?]
  have parent : (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ v S)) := by
    cases hp : S.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      exact content (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)
  have store : rootContent T a root = rootContent S a root := by
    unfold rootContent
    rw [quiet.formal?]
  refine ⟨ev, (quiet.rootVer root).trans ver, ?_⟩
  rw [proj, congrFun place root, parent, tyOf_cases wf wt quiet.adds.nodes (.inl he), store]
  unfold contentValue at names ⊢
  rw [content he]
  exact names

theorem refPart_names (laws : StateLaws σ) (name ref : String) (path : SPath) (ty : σ.Ty) :
    NamesAct S (.refPart name ref path ty) := by
  intro made wf formed ordinary kept a b v w cover lasts was taken output after _ _
  have same := quiet_same (by rfl) taken
  subst b
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, known⟩, each⟩ := ok
  have hasC : S.has (S.canon ref) = true := has_of_isVal isRef
  have canon : S.canon (S.canon ref) = S.canon ref := canon_of_has wf hasC
  obtain ⟨q, wt⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have wt := wt.wellFormed
  have mem : (⟨name, .val (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))), ty⟩ : SNode σ) ∈
        (S.perform (.refPart name ref path ty)).nodes := by
    show _ ∈ (S.addValue name (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (path.canonical S.canon)))) ty).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  have node := node?_of_mem (wf_parts wt).1 mem
  obtain ⟨_, _, valid, tg, p, one, place, _, tagged, _⟩ := id taken
  have among : tg ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
      rw [one]; exact List.mem_cons_self)).1
  obtain ⟨writable, part_⟩ := (ordinary : PartOrdinary S ref path) tg among
  -- The part is no length of selected entries, so its place is one a write would have.
  have through := readPlace_through canon writable part_ (fun run empty => by
    have starts := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each tg among)).1
    subst empty
    rw [run] at starts
    cases ty_ : (S.tyOf (S.canon ref)).bind σ.referent <;>
      simp [ty_, State.offsetHeld, State.startsAtOffset, StateSetting.entriesLength] at starts) place
  have source := was.named.divided laws wf kept lasts (ref := ref) List.mem_cons_self valid
  obtain ⟨A, al, follows⟩ := lasts
  have tracked := HeldReferences.divided laws wf kept cover al (fun x hx => (follows x hx).2) (ref := ref) List.mem_cons_self
    (referenceValid_held valid)
  have known' : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ canon]
    exact known
  refine was.named.formed laws wf formed rfl cover ⟨A, al, follows⟩ taken output after (name := name) rfl node
    (partTarget_ok (wellFormed_iff.1 wf) isRef sub) ?_
  intro t ht sel g' given
  obtain ⟨g, tr, ty0, content, typed0, refers, selected⟩ := through_parts through
  obtain ⟨tg', memT, one', settled⟩ := tracked_target wf isRef known tracked content typed0 refers
  obtain rfl : tg = tg' := (List.cons.inj (one.symm.trans one')).1
  -- The target chosen of the new reference extends the one the parent selects.
  obtain ⟨u, hu, isPart⟩ := List.mem_filterMap.1 ht
  have alike : t.selected v (evalAll σ v S) = u.selected v (evalAll σ v S) := by
    have e := isPart
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  have hit : u ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) :=
    List.mem_filter.2 ⟨hu, alike.symm.trans sel⟩
  rw [one] at hit
  obtain rfl : u = tg := List.mem_singleton.1 hit
  have refer : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true := by
    rw [typed0, Option.bind_some, refers]
    rfl
  have there : ReferentThere σ a.store ty0 g := by
    rcases kept.divides ref List.mem_cons_self refer with held | mem
    · exact typed_holder laws wf cover al was.typed.1 (referenceValid_held valid held) held g tr ty0 content typed0
        refers known'
    · exact was.typed.2 _ mem g tr ty0 content typed0 refers known'
  have formedOne := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each _ memT)).2
  obtain ⟨⟨ks, rfl⟩, ⟨s, refersNew, typeNew⟩, walks⟩ :=
    part_facts laws wf cover isRef memT formedOne isPart content typed0 refers settled through given
  obtain ⟨p0, mem0, way, rest, r, el, e, eq, cut, starts, heldTy, typedWay, typedAll, along, stands⟩ :=
    store_part laws selected there
  obtain rfl : s = e := Option.some.inj (typeNew.symm.trans typedAll)
  rw [← targetsOf_canon _ canon] at one
  have root : t.root = u.root := by
    have e := isPart
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  have parent := source known' refer _ one g content
  have took := after.1.trans cover.1.symm
  have part : Sourced (S.perform (.refPart name ref path ty)) w a t (.ref p ks) :=
    (Sourced.part hasC content parent.2 parent.1 isPart ⟨p0, mem0, by rw [eq]; exact covers_append p0 r⟩).quiet
      wf wt q output.1 (after.2.1.trans cover.2.1.symm)
  obtain ⟨ev, ver, names⟩ := parent.1
  refine ⟨?_, part⟩
  rw [root, eq]
  refine NamedReference.after wf wt q output.1 (after.2.1.trans cover.2.1.symm) ver ?_
  refine NamesHeld.child (way := path.canonical S.canon) (rest := rest) (e := s) (number := t.entriesLength) ?_ names mem0 ?_
    (capture_apart laws cover ver) ?_ ?_ fun q1 lands => tags_alike laws cover ver (tagged through) List.mem_cons_self
      (by rw [eq]; exact lands.append r)
  · intro d hd eq
    have hd : d ∈ (S.perform (.refPart name ref path ty)).locationsOf u (S.canon ref) := by
      rw [Locations.locations_in u wf wt q.adds.nodes hasC]
      exact hd
    refine part_location wt (has_of_mem mem) (has_of_sub q.adds.nodes hasC)
      ((selected_shared wf wt q.adds.nodes output.1 took hasC).trans one) ?_ isPart hd eq
    rw [ReadKey.targetsOf_node wt mem]
    exact ht
  · cases g with
    | range _ _ _ =>
      obtain ⟨i, rfl⟩ := starts
      exact ⟨i, cut⟩
    | _ =>
      obtain rfl : way = [] := starts
      exact cut
  · rw [tyOf_of_mem (wf_parts wt).1 mem]
    exact refersNew
  · intro q1 el1 lands old y hy
    have kind : el1 = el := by
      refine Option.some.inj (old.symm.trans (Eq.trans ?_ heldTy))
      cases g <;> simp [placeType, heldType, typed0, refers]
    rw [kind]
    have flag : ((S.projectionOf u.root).isSome && q1.isEmpty) = false := by
      cases proj : S.projectionOf u.root with
      | none => rfl
      | some _ =>
        rw [proj] at lands
        obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := lands
        rfl
    rw [flag]
    rcases List.mem_cons.1 hy with now | actual
    · exact walks way rest el cut starts typedWay p0 q1 r s _ y ev ver now.symm lands eq along
    · have view := landed_content lands a.store
      rw [← root_storeView cover was.captured ver, ← List.mem_singleton.1 actual, Option.bind_some] at view
      rw [view]
      exact ⟨along, stands⟩

end Kernel.DescribeProof.SavedPlaces
