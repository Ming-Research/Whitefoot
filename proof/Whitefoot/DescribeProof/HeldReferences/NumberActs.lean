module

public import Whitefoot.DescribeProof.HeldReferences.NumberTaken

/-! # Reading and borrowing a scalar on an edge -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {u w : SValuation}
  {A : Place → σ.Ty → Prop} {x : String}

theorem TracksEither.same (was : TracksEither S u a.store A x) (wf : S.WellFormed = true)
    (well : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots)
    (formal : ∀ r, T.formal? r = S.formal? r) (keeps : KeepsInputs S u w)
    (took : w.took = u.took) (place : w.place = u.place) (has : S.has x = true) :
    TracksEither T w a.store A x := by
  refine was.extend wf well sub formal keeps took (fun _ _ => by rw [place]) has ?_
  intro tg _ _ _ _ k ty hk ht
  refine ⟨k, ?_, ?_⟩
  · unfold State.rootVer
    rw [roots]
    exact hk
  · rw [tyOf_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
    exact ht

theorem numbers_quiet (laws : StateLaws σ) (wf : S.WellFormed = true) {act : Act σ}
    (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (after : CoversUnder σ (S.perform act) b w) :
    AliveNumbers (S.perform act) w b A ∧
    ∀ y, S.has y = true → TracksEither S u a.store A y → TracksEither (S.perform act) w b.store A y := by
  have eq := quiet_same quiet taken
  subst b
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) act formed quiet
  have took : w.took = u.took := by rw [after.1, cover.1]
  have place : w.place = u.place := by rw [after.2.1, cover.2.1]
  have move : ∀ y, S.has y = true → TracksEither S u a.store A y → TracksEither (S.perform act) w a.store A y :=
    fun _ has was => was.same (a := a) wf well.wellFormed q.adds.nodes q.roots q.formal? output.1 took place has
  exact ⟨aliveWith_same wf well.wellFormed q.adds.nodes q.roots q.formal? output.1 took place cover al
    (fun _ => Inactive.either) move, move⟩

def NumberFollows (T : State σ) (w : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) : Prop :=
  (T.has x = true ∧ Present σ T w x) ∧ TracksEither T w s A x

theorem numbers_read (laws : StateLaws σ) (wf : S.WellFormed = true) {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (taken : ActTaken σ S u a b (.read name root path)) (output : ActOutput S (.read name root path) u w)
    (after : CoversUnder σ (S.perform (.read name root path)) b w) :
    let T := S.perform (.read name root path)
    NumberFollows T w b.store A (T.canon name) := by
  let T := S.perform (.read name root path)
  obtain ⟨⟨has, isVal⟩, origin⟩ := read_origin laws wf formed cover al taken output
  refine ⟨⟨has, fun _ _ _ _ => ?_⟩, ?_⟩
  · rw [← output.2 _ isVal]
    exact taken.2.2.2.2.2.1
  by_cases active : ∃ h t ty, contentIn (evalAll σ w T) (T.canon name) = some h ∧
      T.tyOf (T.canon name) = some t ∧ σ.referent t = some ty ∧ T.placesKnown (T.canon name) = true
  case neg => exact Inactive.either fun h t ty hc ht hr hk => (active ⟨h, t, ty, hc, ht, hr, hk⟩).elim
  obtain ⟨h, t, ty, hc, ht, hr, hk⟩ := active
  obtain ⟨ver, p, hv, hp, valid, value, typeV, knownV, targets⟩ := origin h t ty hc ht hr hk
  have hasV := has_of_isVer (root_isVer (wellFormed_iff.mp wf) hv)
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have old := (numbers_quiet laws wf formed rfl cover al taken output after).2 ver hasV
    (al.held root ver p (mem_of_lookup _ hv) hp valid)
  exact old.copy targets (hk.trans ((known_in wf well.wellFormed q.adds.nodes hasV).trans knownV).symm)
    (ht.trans ((tyOf_cases wf well.wellFormed q.adds.nodes (.inl hasV)).trans typeV).symm)
    (hc.trans ((content_kept wf well.wellFormed q.adds.nodes output.1 hasV).trans value).symm)

theorem TracksNumber.typed {s : Store} (track : TracksNumber S u s A x) (laws : StateLaws σ) :
    TypedName S u s x := by
  obtain ⟨q, ks, value, number⟩ := track
  intro h t ty hc ht hr hk
  obtain rfl := Option.some.inj (hc.symm.trans value)
  exact ((number t ty ht hr hk).1.facts laws).2.2

theorem TracksNumber.output {s : Store} (track : TracksNumber S u s A x)
    (wf : S.WellFormed = true) (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : w.place = u.place) (has : S.has x = true) : TracksNumber S w s A x := by
  obtain ⟨q, ks, value, number⟩ := track
  refine ⟨q, ks, (content_kept wf wf (fun _ h => h) keeps has).trans value, fun t ty ht hr hk => ?_⟩
  obtain ⟨⟨tg, one, mark, other, hit⟩, counted⟩ := number t ty ht hr hk
  obtain ⟨next, alike⟩ := target_move wf wf wf (fun _ h => h) (fun _ h => h) (fun _ => rfl) (fun _ => rfl)
    keeps took (fun _ => by rw [place]) has (fun k _ hv ht => ⟨k, hv, ht⟩) one hit
  refine ⟨⟨tg, next, mark, other, (alike.at_ _ _ _).trans hit⟩, fun y mem => ?_⟩
  rw [next, List.mem_singleton] at mem
  subst y
  have was := counted tg (by rw [one]; exact List.mem_cons_self)
  exact ⟨was.1.move alike, was.2⟩

/-- The reference a borrow makes is one of the next state's, which its output keeps. -/
theorem part_keeps (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b (.refPart name ref path ty))
    (output : ActOutput S (.refPart name ref path ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path ty)) b w) {h : Held}
    (content : let T := S.perform (.refPart name ref path ty)
               contentIn (evalAll σ u T) (T.canon name) = some h) :
    let T := S.perform (.refPart name ref path ty)
    T.WellFormed = true ∧ T.has (T.canon name) = true ∧ KeepsInputs T u w ∧ w.took = u.took ∧ w.place = u.place := by
  have same := taken.1
  subst b
  let T := S.perform (.refPart name ref path ty)
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.mp wf) _ formed rfl
  have now := well.wellFormed
  have keeps : KeepsInputs T u w := by
    intro n mem
    rcases addValue_mem mem with old | rfl
    · rw [content_sub u wf now q.adds.nodes _ old, content_sub w wf now q.adds.nodes _ old]
      exact output.1 _ old
    · exact output.2 _ (isVal_iff.mpr ⟨_, _, node?_of_mem (wf_parts now).1 mem, rfl⟩)
  have has : T.has (T.canon name) = true := by
    cases has : T.has (T.canon name) with
    | true => rfl
    | false =>
      have content : contentIn (evalAll σ u T) (T.canon name) = some h := content
      rw [contentIn_of_not_has has] at content
      cases content
  exact ⟨now, has, keeps, by rw [after.1, cover.1], by rw [after.2.1, cover.2.1]⟩

theorem number_part_moved (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b (.refPart name ref path ty))
    (output : ActOutput S (.refPart name ref path ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path ty)) b w)
    (track : let T := S.perform (.refPart name ref path ty)
             TracksNumber T u b.store A (T.canon name)) :
    let T := S.perform (.refPart name ref path ty)
    T.has (T.canon name) = true ∧ TracksNumber T w b.store A (T.canon name) := by
  obtain ⟨_, _, hc, _⟩ := id track
  obtain ⟨now, has, keeps, took, place⟩ := part_keeps laws wf formed cover taken output after hc
  exact ⟨has, track.output now keeps took place has⟩

theorem number_part_output (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b (.refPart name ref path ty))
    (output : ActOutput S (.refPart name ref path ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path ty)) b w)
    (track : let T := S.perform (.refPart name ref path ty)
             TracksNumber T u b.store A (T.canon name)) :
    let T := S.perform (.refPart name ref path ty)
    NumberFollows T w b.store A (T.canon name) ∧ TypedName T w b.store (T.canon name) := by
  obtain ⟨has, tracked⟩ := number_part_moved laws wf formed cover taken output after track
  refine ⟨⟨⟨has, ?_⟩, .inr (.inl tracked)⟩, tracked.typed laws⟩
  obtain ⟨_, _, hc, _⟩ := tracked
  intro _ _ _ _
  rw [hc]
  rfl

theorem numbers_borrow (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name ref : String} {ty : σ.Ty} {tg : RefTarget} {m : Place} {es ks : List Place}
    (formed : (Act.refPart name ref [.field "len"] ty : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (taken : ActTaken σ S u a b (.refPart name ref [.field "len"] ty))
    (output : ActOutput S (.refPart name ref [.field "len"] ty) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref [.field "len"] ty)) b w)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    (run : tg.capture.isRun = true)
    (held : contentIn (evalAll σ u S) (S.canon ref) = some (.range ⟨m, none⟩ es ks))
    (place : u.place tg.root = some m) (base : (S.rootVer tg.root).bind S.tyOf =
      (S.tyOf (S.canon ref)).bind σ.referent)
    {c : String} (proj : S.projectionOf tg.root = some c)
    (parent : contentIn (evalAll σ u S) c = some (.range ⟨m, none⟩ es ks))
    (path : tg.path = []) (separate : ∀ y ∈ es, y.overlaps (m.below [Layout.lengths, es.length]) = false)
    (beside : Wordlike σ b.store A (m.below [Layout.lengths])) :
    let T := S.perform (.refPart name ref [.field "len"] ty)
    AliveNumbers T w b A ∧ NumberFollows T w b.store A (T.canon name) ∧ TypedName T w b.store (T.canon name) := by
  obtain ⟨_, _, _, track⟩ := taken_projected_tracks laws wf formed taken one run held place base proj parent path separate beside
  exact ⟨(numbers_quiet laws wf formed rfl cover al taken output after).1,
    number_part_output laws wf formed cover taken output after track⟩

theorem TracksNumber.off (laws : StateLaws σ) (cover : CoversUnder σ S a u)
    {r : Root} (away : Away S a r) (agree : AgreeOff r a.store b.store)
    {B : Place → σ.Ty → Prop} (sub : ∀ y ty, y.root ≠ r → B y ty → A y ty)
    (track : TracksNumber S u a.store A x) : TracksNumber S u b.store B x := by
  obtain ⟨q, ks, value, number⟩ := track
  refine ⟨q, ks, value, fun t ty ht hr hk => ?_⟩
  obtain ⟨sel, counted⟩ := number t ty ht hr hk
  have same : Shared (coverPlaces σ S u a) a.store b.store := by
    apply shared_of_get
    intro y mem
    exact (agree y (Others.cover_roots (Z := (· ≠ r)) cover away y mem)).symm
  refine ⟨sel.wait laws cover same ?_, fun tg mem => ⟨(counted tg mem).1, fun z eq => ?_⟩⟩
  case refine_2 =>
    obtain ⟨_, _, _, _, hit⟩ := sel
    have off := away_held cover away hit q (.inr List.mem_cons_self)
    have root : z.map.root = q.root := by change z.place.root = q.root; rw [(Held.ref.inj eq).1]
    exact wordlike_off agree sub (fun h => off (root.symm.trans h)) ((counted tg mem).2 z eq)
  intro tg one _ _ _ _ _ _ word eq z at_ inside
  obtain ⟨old, selected, _, _, hit⟩ := sel
  have off := away_held cover away hit q (.inr List.mem_cons_self)
  have root : word.map.root = q.root := by change word.place.root = q.root; rw [(Held.ref.inj eq).1]
  rw [agree.owned (show (word.map.below [Layout.lengths]).root ≠ r from (fun eq => off (root.symm.trans eq)))]
  unfold Place.below
  rw [ownedAt_suffix, at_, Option.bind_some]
  exact Kernel.WaysKept.MapPaths.inMap_iff.mp inside

theorem opening_numbers (laws : StateLaws σ) : OpeningRules (σ := σ) TracksEither := by
  refine ⟨Inactive.either, ?_, ?_, ?_⟩
  · intro T w s B x y old
    exact old.copy
  · intro T w s B x old h t ty hc ht hr hk
    exact (old.selected laws hc ht hr hk).1
  intro S T u w a b A p ty changed wf well sub formals keeps took place entry cover away agree opened stay z has track
  rcases track with ⟨ordinary, runs⟩ | number | here
  · have old : TracksEither S u b.store (With p ty A) z := by
      refine .inl ⟨?_, runs.change ?_⟩
      · intro h t el value typed ref known
        obtain ⟨tg, one, settled⟩ := ordinary _ _ _ value typed ref known
        exact ⟨tg, one, settled_off agree (fun y ty ne => with_kept opened ne)
          (away_held cover away settled.at_) settled⟩
      · intro m es ks eq t el typed ref known safe
        obtain ⟨tg, one, settled⟩ := ordinary _ _ _ eq typed ref known
        exact safe.off (away_held cover away settled.at_ m (.inl List.mem_cons_self)) agree
          (fun _ _ off => (with_kept opened off).1)
    refine old.extend wf well sub formals keeps took place has ?_
    intro tg _ _ _ _ k t hk ht
    refine ⟨k, stay _ _ hk, ?_⟩
    rw [tyOf_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
    exact ht
  rotate_left
  · have old : TracksEither S u b.store (With p ty A) z := .inr (.inr (here.map fun _ _ _ _ was =>
      was.off laws cover agree (fun y ty ne => with_kept opened ne) (away_held cover away was.hit)))
    refine old.extend wf well sub formals keeps took place has ?_
    intro tg _ _ _ _ k t hk ht
    refine ⟨k, stay _ _ hk, ?_⟩
    rw [tyOf_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
    exact ht
  have here : TracksEither S u b.store (With p ty A) z :=
    .inr (.inl (number.off (b := b) laws cover away agree (fun _ _ off => (with_kept opened off).1)))
  refine here.extend wf well sub formals keeps took place has ?_
  intro tg _ _ _ _ k t hk ht
  refine ⟨k, stay _ _ hk, ?_⟩
  rw [tyOf_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ hk))))]
  exact ht


theorem numbers_ref (laws : StateLaws σ) (wf : S.WellFormed = true)
    (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A) {ref : String}
    (valid : heldReferenceValid S a u ref = true) (held : S.holdersOf ref ≠ []) :
    TracksEither S u a.store A (S.canon ref) := by
  obtain ⟨⟨r, ver⟩, mem, p, at_, still, same⟩ := heldReferenceValid_source valid held
  dsimp only at at_
  obtain ⟨root, targets, places, types⟩ := holder_link_of_plain laws wf al.plain mem
  cases formal : S.formal? r with
  | some d =>
    apply Inactive.either
    intro h t ty content typed ref' known
    rw [types] at typed
    rw [places, al.clean r ver t root (.inl (by rw [formal]; rfl)) typed (by rw [ref']; rfl)] at known
    cases known
  | none =>
    exact (al.held r ver p root at_ still).copy targets places types
      ((sameHeld_eq same).symm.trans (ordinary_held cover root formal at_).1)

theorem numbers_divided (laws : StateLaws σ) (wf : S.WellFormed = true) {made : List String} {act : Act σ}
    (kept : ActKept S made act) (cover : CoversUnder σ S a u) (al : AliveNumbers S u a A)
    (tracked : ∀ x ∈ made, TracksEither S u a.store A x) {ref : String}
    (divides : ref ∈ act.divides) (valid : S.holdersOf ref ≠ [] → heldReferenceValid S a u ref = true) :
    TracksEither S u a.store A (S.canon ref) := by
  by_cases has : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true
  · rcases kept.divides ref divides has with held | mem
    · exact numbers_ref laws wf cover al (valid held) held
    · exact tracked _ mem
  · apply Inactive.either
    intro h t ty _ typed refers _
    exact (has (by rw [typed, Option.bind_some, refers]; rfl)).elim

theorem TracksEither.ordinary {s : Store} (was : TracksEither S u s A x)
    (no : ∀ tg, (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)) = [tg] →
      tg.entriesLength = false) : Tracked σ S u s A x := by
  rcases was with good | ⟨q, ks, _, number⟩ | here
  · exact good.1
  rotate_left
  · intro h t ty content typed refers known
    obtain ⟨tg, one, was⟩ := here h t ty content typed refers known
    cases was.mark.symm.trans (no tg one)
  intro h t ty _ typed refers known
  obtain ⟨⟨tg, one, length, _⟩, _⟩ := number t ty typed refers known
  cases length.symm.trans (no tg one)

theorem TracksEither.reached {s : Store} (was : TracksEither S u s A x) (laws : StateLaws σ) :
    TracksEither S u s (Reached σ s A) x := by
  rcases was with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · exact .inl ⟨tracked_reached ordinary, runs.change fun _ _ _ _ _ _ _ _ _ safe => safe.reached laws⟩
  rotate_left
  · exact .inr (.inr (here.map fun _ _ _ _ was => was.more (fun _ _ => reached_mem) fun _ _ at_ => at_))
  refine .inr (.inl ⟨q, ks, value, fun t ty ht hr hk => ?_⟩)
  obtain ⟨sel, beside⟩ := number t ty ht hr hk
  refine ⟨sel, fun tg mem => ⟨(beside tg mem).1, fun z eq => ?_⟩⟩
  rintro y ty ⟨p, tp, ⟨v, tv, here, first⟩, second⟩
  exact (beside tg mem).2 z eq y ty ⟨v, tv, here, ledFrom_trans first second⟩

end Kernel.DescribeProof.HeldReferences
