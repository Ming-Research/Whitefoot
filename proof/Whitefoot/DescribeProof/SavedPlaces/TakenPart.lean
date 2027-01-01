module

public import Whitefoot.DescribeProof.SavedPlaces.Paths
public import Whitefoot.DescribeProof.SavedPlaces.Slice
public import Whitefoot.DescribeProof.HeldReferences.NumberLocal

/-!
# A reference to a part of what another refers to [REF-1, REF-4]

The parent has a name for each place it holds, and the walk to the part starts at one
of them. `part_facts` says of each kind of the parent's target which place the new
target gives, of which type, and that the walk below the parent's place is the same in
the version as in the store. No binding of the parent is needed after that.
-/

@[expose] public section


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

/-- Copying an ordinary reference with an empty path can also succeed
through the number lookup. Its type and place are unchanged. -/
theorem alias_facts (laws : StateLaws σ) {ref name : String} {ty tr el : σ.Ty}
    {tg t : RefTarget} {p : Place} {ks : List Place} {g' : Held}
    (formed : ((S.partTarget (S.canon ref) [] tg).any fun part => S.placeFormed part ty) = true)
    (isPart : S.partTarget (S.canon ref) [] tg = some t)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some (.ref p ks))
    (typed : S.tyOf (S.canon ref) = some tr) (refers : σ.referent tr = some el)
    {A : Place → σ.Ty → Prop} (settled : HeldReferences.Settled σ S v a.store A tg (.ref p ks) el)
    (ne : tg.capture ≠ .plain) (nil : tg.capture.below = [])
    (given : t.given σ v (evalAll σ v S) S.tyOf name = some g') :
    (∃ zs, g' = .ref p zs) ∧ σ.referent ty = some el := by
  rw [isPart, Option.any_some] at formed
  unfold State.partTarget at isPart
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp isPart
  obtain ⟨_, _, _, _, _, _, _, _, _, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have get : ∀ {par keys} (source : (S.tyOf par).bind σ.referent = some el)
      (val : contentIn (evalAll σ v S) par = some (.ref p keys)), t.capture = .element par [] →
      (∃ zs, g' = .ref p zs) ∧ σ.referent ty = some el := by
    intro par keys source val cap
    refine ⟨given_same laws cap val given, ?_⟩
    unfold State.placeFormed at formed
    rw [cap] at formed
    have sel : selectedPlace σ a.store (contentIndex (evalAll σ v S)) el (.ref p keys) [] = some p := rfl
    have checked := element_typed (Bool.and_eq_true_iff.mp formed).2 cap source
      (selected_written (f := S.canon) laws sel)
    obtain ⟨_, _, h⟩ := (Option.any_eq_true _ _).mp checked
    obtain ⟨e, ref, _⟩ := (Option.any_eq_true _ _).mp h
    exact ref.trans (any_typed laws checked ref).symm
  rcases way with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨par, below, base, g, cap, source, old, same, first, _⟩
  · exact absurd plain ne
  · apply get (by rw [typed, Option.bind_some, refers]) content
    cases cap : tg.capture <;> rw [cap] at saved eq <;> try cases saved
    all_goals subst t; rfl
  · rw [cap] at nil eq
    change below = [] at nil
    subst below
    obtain rfl : base = el := Option.some.inj (sameTy_some laws same)
    cases g with
    | owned | range => cases first
    | ref q keys =>
      obtain rfl : q = p := Option.some.inj first
      subst t
      exact get source old rfl

/-- No path goes on below a number. -/
theorem number_path (laws : StateLaws σ) {path : SPath} {s : σ.Ty} (type : pathTy σ (σ.int 64 false) path = some s) :
    path = [] := by
  cases path with
  | nil => rfl
  | cons step rest =>
    cases step <;> simp [pathTy, laws.int_no_field, laws.int_no_payload, laws.int_no_element] at type

/-- What is borrowed again whole from a length is a length. -/
theorem part_unwritable {tg t : RefTarget} {ref : String} (isPart : S.partTarget ref [] tg = some t)
    (unwritten : tg.writable = false) (other : tg.capture ≠ .plain) : t.writable = false ∧ t.capture ≠ .plain := by
  unfold State.partTarget at isPart
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp isPart
  have unwritten : (!tg.entriesLength && !tg.lengths) = false := unwritten
  cases cap : tg.capture with
  | plain => exact absurd cap other
  | element => exact ⟨unwritten, by simp⟩
  | _ =>
    refine ⟨?_, by simp⟩
    change (!(tg.entriesLength && true || _) && !tg.lengths) = false
    revert unwritten
    cases tg.entriesLength <;> cases tg.lengths <;> simp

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
  have valid := taken.2.2.1
  have source := was.named.divided laws wf kept lasts (ref := ref) List.mem_cons_self valid
  obtain ⟨A, al, follows⟩ := lasts
  have track := numbers_divided laws wf kept cover al (fun x hx => (follows x hx).2) (ref := ref) List.mem_cons_self
    (referenceValid_held valid)
  have known' : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ canon]
    exact known
  have scalar : (let T := S.perform (.refPart name ref path ty)
      TracksNumber T v a.store A (T.canon name) ∨
        ((∃ h, contentIn (evalAll σ v T) (T.canon name) = some h) ∧ TracksLocal σ T v a.store A (T.canon name))) →
      NamedWith (S.perform (.refPart name ref path ty)) w a (madeNext S made (.refPart name ref path ty)) := by
    intro number
    refine was.named.quiet laws wf formed rfl cover ⟨A, al, follows⟩ taken output after ?_
    intro x hx
    obtain rfl : name = x := Option.some.inj hx
    intro known refTy t one g value
    obtain ⟨el, some_⟩ := Option.isSome_iff_exists.mp refTy
    obtain ⟨tr, type, refer⟩ := Option.bind_eq_some_iff.mp some_
    obtain ⟨z, chose, mark, other, q, ks, rfl, hit⟩ : ∃ z,
        ((S.perform (.refPart name ref path ty)).targetsOf (S.perform (.refPart name ref path ty)).nodes.length
          ((S.perform (.refPart name ref path ty)).canon name)).filter
            (RefTarget.selected w (evalAll σ w (S.perform (.refPart name ref path ty)))) = [z] ∧
        z.entriesLength = true ∧ z.capture ≠ .plain ∧ ∃ q ks, g = .ref q ks ∧
          targetAt σ (S.perform (.refPart name ref path ty)) w a.store z (.ref q ks) el = true := by
      rcases number with number | here
      · obtain ⟨_, _, _, actual, sel⟩ := number_part_moved laws wf formed cover taken output after number
        obtain rfl := Option.some.inj (value.symm.trans actual)
        obtain ⟨⟨z, chose, mark, other, hit⟩, _⟩ := sel tr el type refer known
        exact ⟨z, chose, mark, other, _, _, rfl, hit⟩
      · obtain ⟨z, chose, was⟩ := local_part_moved laws wf formed cover taken output after here g tr el value type
          refer known
        obtain ⟨q, ks, rfl⟩ := was.ref
        exact ⟨z, chose, was.mark, was.other, q, ks, rfl, was.hit⟩
    obtain rfl := List.singleton_inj.mp (one.symm.trans chose)
    obtain ⟨rfl, word, eq, bound, _⟩ := length_word laws mark other hit
    exact .inr ⟨by simp [RefTarget.writable, mark], other, by rw [type, Option.bind_some, refer], word, eq.symm, bound⟩
  rcases track with ⟨tracked, runs⟩ | number | here
  case inr.inl => exact scalar (.inl (taken_alias_tracks laws wf cover formed taken number))
  case inr.inr => exact scalar (.inr (taken_alias_local laws wf cover formed taken here))
  rcases part_origin laws wf formed cover taken tracked runs with ⟨tg, p, one, origin⟩ | number
  case inr => exact scalar (.inl number)
  refine was.named.formed_case laws wf formed rfl cover ⟨A, al, follows⟩ taken output after (name := name) rfl node
    (partTarget_ok (wellFormed_iff.1 wf) isRef sub) ?_
  intro t ht sel g' given
  have facts : ∃ g tr ty0, contentIn (evalAll σ v S) (S.canon ref) = some g ∧
      S.tyOf (S.canon ref) = some tr ∧ σ.referent tr = some ty0 ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v S)) ty0 g (path.canonical S.canon) = some p := by
    rcases origin with through | ⟨rfl, _, _, ks, tr, el, content, typed, refers⟩
    · exact through_parts through
    exact ⟨_, _, _, content, typed, refers, rfl⟩
  obtain ⟨g, tr, ty0, content, typed0, refers, selected⟩ := facts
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
  have facts : (∃ ks, g' = .ref p ks) ∧
      (∃ s, σ.referent ty = some s ∧ pathTy σ ty0 (path.canonical S.canon) = some s) ∧
      SameWalk S v u.root p (path.canonical S.canon) g ty0 := by
    rcases origin with through | ⟨rfl, ne, nil, zs, _, _, val, type, ref⟩
    · exact part_facts laws wf cover isRef memT formedOne isPart content typed0 refers settled through given
    obtain rfl := Option.some.inj (content.symm.trans val)
    have h := alias_facts laws formedOne isPart content typed0 refers settled ne nil given
    refine ⟨h.1, ⟨_, h.2, rfl⟩, ?_⟩
    intro way rest el cut _ _ p0 q r e o y ev _ _ _ _ other
    obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp cut.symm
    simp only [wildParts, List.mem_singleton, Prod.mk.injEq] at other
    rw [other.1]
    rw [other.2]
    exact ⟨List.mem_cons_self, stands_nil _⟩
  obtain ⟨⟨ks, rfl⟩, ⟨s, refersNew, typeNew⟩, walks⟩ := facts
  obtain ⟨p0, mem0, way, rest, r, el, e, eq, cut, starts, heldTy, typedWay, typedAll, along, stands⟩ :=
    store_part laws selected there
  obtain rfl : s = e := Option.some.inj (typeNew.symm.trans typedAll)
  rw [← targetsOf_canon _ canon] at one
  have root : t.root = u.root := by
    have e := isPart
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  rcases source known' refer _ one g content with parent | ⟨unwritten, other, refty, word, rfl, bound⟩
  case inr =>
    rw [typed0, Option.bind_some, refers] at refty
    obtain rfl := Option.some.inj refty
    have nil := number_path laws typeNew
    rw [nil] at selected typeNew isPart
    obtain rfl : word.place = p := Option.some.inj selected
    obtain ⟨unwritten, other⟩ := part_unwritable isPart unwritten other
    obtain rfl : σ.int 64 false = s := Option.some.inj typeNew
    exact .inr ⟨unwritten, other, by rw [tyOf_of_mem (wf_parts wt).1 mem]; exact refersNew,
      { word with keys := ks }, rfl, bound⟩
  have took := after.1.trans cover.1.symm
  have part : Sourced (S.perform (.refPart name ref path ty)) w a t (.ref p ks) :=
    (Sourced.part hasC content parent.2 parent.1 isPart ⟨p0, mem0, by rw [eq]; exact covers_append p0 r⟩).quiet
      wf wt q output.1 (after.2.1.trans cover.2.1.symm)
  obtain ⟨ev, ver, names⟩ := parent.1
  refine .inl ⟨?_, part⟩
  rw [root, eq]
  refine NamedReference.after wf wt q output.1 (after.2.1.trans cover.2.1.symm) ver ?_
  refine NamesHeld.child (way := path.canonical S.canon) (rest := rest) (e := s) (number := t.entriesLength) ?_ names mem0 ?_
    (capture_apart laws cover ver) ?_ ?_ fun q1 lands => by
      rcases origin with through | ⟨rfl, _, _, _, _, _, val, _⟩
      · obtain ⟨_, _, _, _, _, sel0, place, _, tagged, _⟩ := taken
        obtain rfl := List.singleton_inj.mp (sel0.symm.trans (by rw [targetsOf_canon _ canon] at one; exact one))
        unfold throughReadPlace at place
        rw [through] at place
        cases place
        exact tags_alike laws cover ver (tagged through) List.mem_cons_self (by rw [eq]; exact lands.append r)
      obtain rfl := Option.some.inj (content.symm.trans val)
      obtain rfl : p0 = p := List.mem_singleton.mp mem0
      obtain ⟨_, _, _, _, q2, _, _, _, path2, _, _, tags, _⟩ := names p0 mem0
      rw [← lands_path (capture_apart laws cover ver) (versionPath_lands path2)
        (show LandsFrom _ _ _ p0 (q1 ++ r) from by rw [eq]; exact lands.append r)]
      exact tags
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
