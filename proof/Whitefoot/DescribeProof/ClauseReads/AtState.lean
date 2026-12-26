import Whitefoot.ClauseReadStatements
import Whitefoot.DescribeProof.ClauseReads.Entry
import Whitefoot.DescribeProof.ClauseReads.FormedUses

/-!
# What an invariant reads is there in a state that covers the arrival (part L8)

An invariant's relation is judged formed over the names of a state
(`State.placeCtx`, `formationRejections`), so each read it makes begins at one
of those names or at a named constant, and each through a reference at a name
of a reference's type (`judged_uses`). Where a state covers an arrival at which
the roots of those names are live (`RootLive`), each use is available in the
point frame (`available_at`), and each read of a root holds a value
(`held_at`). With the target the state selects for each reference it reads
through, that is `ReadSources` (`sources_at`).
-/

namespace Kernel
namespace ClauseReads

open StateProof ClauseRoots
open StateProof.Extend (wellFormed_iff)
open StateProof.HeaderInvariants (point_lookup point_none root_typed readAt_name_some stated_name_read)

variable {σ : StateSetting}

theorem none_or_some {α : Type} (o : Option α) : o = none ∨ ∃ x, o = some x := by
  cases o with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, rfl⟩

/-! ## The names a relation is judged over -/

/-- A state gives a name a root with a version of the type. -/
def Named (st : State σ) (x : String) (ty : σ.Ty) : Prop :=
  ∃ r ver, st.names.lookup x = some r ∧ st.rootVer r = some ver ∧ st.tyOf ver = some ty

/-- A name an invariant may read in a state: one the state gives a version, or
a named constant. -/
def StateName (st : State σ) (x : String) : Prop :=
  (∃ ty, Named st x ty) ∨ (σ.constant x).isSome = true

/-- A name an invariant may read through in a state: one of a reference's
type. -/
def StateReference (st : State σ) (x : String) : Prop :=
  ∃ ty, Named st x ty ∧ (σ.referent ty).isSome = true

/-- The places an invariant is written at. -/
def InvariantPlace (k : PlaceKind) : Prop := k = .headerInvariant ∨ k = .localInvariant

theorem named_live {st : State σ} {s : Stated} {x : String} {ty : σ.Ty} (h : (x, ty) ∈ (st.placeCtx s).live) :
    Named st x ty := by
  unfold State.placeCtx at h
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 h
  rcases none_or_some (st.names.lookup y) with h1 | ⟨r, h1⟩
  · simp [h1] at hy
  rcases none_or_some (st.rootVer r) with h2 | ⟨ver, h2⟩
  · simp [h1, h2] at hy
  rcases none_or_some (st.tyOf ver) with h3 | ⟨t, h3⟩
  · simp [h1, h2, h3] at hy
  simp only [h1, h2, h3, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy
  obtain ⟨hx, ht⟩ := hy
  subst hx
  subst ht
  exact ⟨r, ver, h1, h2, h3⟩

private theorem rootTy_state (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {st : State σ}
    {s : Stated} {k : PlaceKind} (at' : InvariantPlace k) {x : String} {ty : σ.Ty}
    (h : (st.placeCtx s).rootTy k [] x = some ty) :
    StateName st x ∧ ((σ.referent ty).isSome = true → StateReference st x) := by
  rcases rootTy_source h with h | ⟨c, hc⟩
  · have live : (x, ty) ∈ (st.placeCtx s).live := by
      obtain ⟨kd, hk, hq⟩ := List.mem_flatMap.1 h
      have hk' : kd = .parameter ∨ kd = .live ∨ kd = .counted := by
        rcases at' with rfl | rfl
        · simpa [PlaceKind.row] using hk
        · have h2 : kd = .parameter ∨ kd = .live := by simpa [PlaceKind.row] using hk
          exact h2.imp_right Or.inl
      rcases hk' with rfl | rfl | rfl
      · exact absurd hq (by simp [PlaceCtx.ofKind, State.placeCtx])
      · exact hq
      · exact absurd hq (by simp [PlaceCtx.ofKind, State.placeCtx])
    have named := named_live live
    exact ⟨Or.inl ⟨ty, named⟩, fun href => ⟨ty, named, href⟩⟩
  · refine ⟨Or.inr (by rw [hc]; rfl), fun href => ?_⟩
    rw [plain x ty c hc] at href
    cases href

/-- The uses and the reads of a relation judged formed in a state in which no
bound variable of it has a name's name (`State.shadowed`). -/
theorem judged_uses (laws : StateLaws σ)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {st : State σ} {s : Stated}
    {k : PlaceKind} (at' : InvariantPlace k) (formed : statedFailure σ.toRelSetting (st.placeCtx s) k s = none)
    {scope : List String} (clear : st.shadowed s scope = []) :
    (∀ u ∈ s.readUses, ClauseRoots.Plain u ∧ RootUse (StateName st) (StateReference st) u ∧ u.root ∈ s.names) ∧
      ∀ r ∈ s.rootReads, ∃ u ∈ s.readUses, ClauseRoots.ReadsAt r u := by
  have hk : (k != .postcondition) = true := by rcases at' with rfl | rfl <;> rfl
  refine formed_uses (Ok := fun _ => True) (RelSubst.statedOver_of_formed hk (fun _ _ _ => Or.inr trivial) s formed)
    (rooted_of_formed laws (fun x ty h => rootTy_state plain at' h) formed) ?_
  rintro c rfl b hb name
  have h : b.var ∈ st.shadowed (.range c) scope := by
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨b, hb, rfl⟩, ?_⟩
    rcases name with ⟨ty, r, ver, h1, h2, h3⟩ | hc
    · simp [h1, h2, h3]
    · simp [hc]
  rw [clear] at h
  cases h

/-! ## A use in a point frame -/

/-- What a point frame binds a name to is what the store holds at the place of
the root the state gives it, at the type the state gives it. -/
theorem point_entry {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {y : String} {e : RootEntry σ.toRelSetting}
    (h : (pointFrame σ st v a).lookup y = some e) :
    ∃ r ver p, st.names.lookup y = some r ∧ st.rootVer r = some ver ∧ st.tyOf ver = some e.ty ∧
      a.place r = some p ∧ a.store.get? p = some e.held := by
  rcases none_or_some (st.names.lookup y) with hn | ⟨r, hn⟩
  · rw [point_none (Or.inl hn)] at h
    cases h
  rcases none_or_some (st.rootVer r) with hv | ⟨ver, hv⟩
  · rw [point_none (Or.inr ⟨r, hn, hv⟩)] at h
    cases h
  obtain ⟨ty, ht⟩ := root_typed (wellFormed_iff.1 wf) hv
  obtain ⟨p, hp, _, hl⟩ := point_lookup covers hn hv ht
  rw [hl] at h
  rcases none_or_some (a.store.get? p) with hg | ⟨hd, hg⟩
  · rw [hg] at h
    cases h
  · rw [hg] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨r, ver, p, hn, hv, ht, hp, hg⟩

/-- A read at the point through a valid reference whose referent is there. -/
theorem available_there (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {f : RelFrame σ.toRelSetting} {u : ReadUse} (sel : u.selection = some false) {e : RootEntry σ.toRelSetting}
    {ty : σ.Ty} (root : f.lookup u.root = some e) (valid : σ.refValid f.history e.root = true)
    (referent : σ.referent e.ty = some ty) (there : ReferentThere σ f.now ty e.held) (counted : e.held.counted) :
    u.available σ f := by
  obtain ⟨name, eroot, held, ety⟩ := e
  obtain ⟨w, cap, there⟩ := there
  cases held with
  | owned _ => exact False.elim there
  | ref p ks => exact available_place laws sel root valid referent rfl cap (typed_of_typedHeld there)
  | range b es ks =>
    obtain ⟨distinct, covered, el, element, each⟩ := there
    refine available_range laws sel root valid referent rfl distinct covered element (fun p hp => ?_)
      (count_held counts laws counted)
    obtain ⟨w, hw, typed⟩ := each p hp
    exact ⟨w, hw, typed_of_typedHeld typed⟩

/-- Each use of a name the state has is available in the point frame of a
state that covers the arrival, where the name's root is live. -/
theorem available_at (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true) {u : ReadUse}
    (plain : ClauseRoots.Plain u) (use : RootUse (StateName st) (StateReference st) u)
    (live : ∀ r, st.names.lookup u.root = some r → RootLive σ st a r u.selection.isSome) :
    u.available σ (pointFrame σ st v a) := by
  rcases none_or_some u.selection with sel | ⟨atEntry, sel⟩
  · unfold ReadUse.available
    rw [sel]
    refine ⟨holds_root rfl ?_, fun e he noRef => ?_⟩
    · rcases none_or_some ((pointFrame σ st v a).lookup u.root) with hl | ⟨e, he⟩
      · rcases use.1 with ⟨ty, r, ver, hn, hv, ht⟩ | hc
        · exfalso
          obtain ⟨p, hp, _, hlk⟩ := point_lookup covers hn hv ht
          obtain ⟨p', hd, hp', hg, _⟩ := live r hn
          cases hp.symm.trans hp'
          rw [hl, hg] at hlk
          simp at hlk
        · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hc
          exact Or.inr ⟨ty, k, hk, stand _ hc⟩
      · exact Or.inl ⟨e, he⟩
    · obtain ⟨r, ver, p, hn, hv, ht, hp, hg⟩ := point_entry wf covers he
      obtain ⟨p', hd, hp', hg', owned, _⟩ := live r hn
      cases hp.symm.trans hp'
      obtain ⟨w, hw⟩ := owned ver e.ty hv ht noRef
      exact ⟨w, (Option.some.inj (hg.symm.trans hg')).trans hw⟩
  · have now : atEntry = false := by
      cases atEntry with
      | false => rfl
      | true => exact absurd sel plain.2
    subst now
    obtain ⟨ty, ⟨r, ver, hn, hv, ht⟩, _⟩ := use.2 (by rw [sel]; rfl)
    obtain ⟨p, hd, hp, hg, _, through⟩ := live r hn
    obtain ⟨valid, counted, ver', ty', rty, hv', ht', referent, there⟩ := through (by rw [sel]; rfl)
    cases hv.symm.trans hv'
    cases ht.symm.trans ht'
    obtain ⟨p', hp', _, hl⟩ := point_lookup covers hn hv ht
    cases hp.symm.trans hp'
    rw [hg] at hl
    simp only [Option.map_some] at hl
    exact available_there laws counts sel hl valid referent there counted

/-! ## The reads of a list of invariants -/

/-- The uses of invariants, and where their reads of roots come from: what
`judged_uses` gives of each of them. -/
def UsesIn (st : State σ) (ss : List Stated) : Prop :=
  ∀ s ∈ ss, (∀ u ∈ s.readUses, ClauseRoots.Plain u ∧ RootUse (StateName st) (StateReference st) u ∧ u.root ∈ s.names) ∧
    ∀ r ∈ s.rootReads, ∃ u ∈ s.readUses, ClauseRoots.ReadsAt r u

/-- What a use of a name available in a frame says of a read of the name. -/
theorem name_held {f : RelFrame σ.toRelSetting} (bound : f.bound = []) {u : ReadUse} (h : u.available σ f) :
    readHolds σ.toRelSetting f (.name u.root) = true := by
  unfold ReadUse.available at h
  rcases none_or_some u.selection with sel | ⟨atEntry, sel⟩
  · rw [sel] at h
    exact h.1
  · rw [sel] at h
    obtain ⟨e, _, _, he, _⟩ := h
    exact holds_root bound (Or.inl ⟨e, he⟩)

/-- What a use through a name available in a frame says of a read of the
name's referent. -/
theorem referent_held {f : RelFrame σ.toRelSetting} (bound : f.bound = []) {u : ReadUse}
    (sel : u.selection = some false) (h : u.available σ f) :
    readHolds σ.toRelSetting f (.deref (.name u.root)) = true := by
  unfold ReadUse.available at h
  rw [sel] at h
  obtain ⟨⟨name, eroot, held, ety⟩, ty, w, he, valid, referent, cap, _⟩ := h
  have valid : σ.refValid f.history eroot = true := valid
  have referent : σ.referent ety = some ty := referent
  have hn := readAt_name_some bound he false
  unfold readHolds
  rw [rel_readAt_deref, hn]
  cases held with
  | owned _ => cases cap
  | ref p ks =>
    have hs : (f.now.get? p).isSome = true := by
      rw [ownedAt_get (show ownedAt f.now p = some w from cap)]
      rfl
    simp [stepDeref, valid, referent, derefStep, hs]
  | range b es ks => simp [stepDeref, valid, referent, derefStep]

theorem mem_valueReads {st : State σ} {xs : List String} {t : Term} (h : t ∈ st.valueReads xs) :
    ∃ x ∈ xs, t = .name x := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  refine ⟨x, hx, ?_⟩
  split at h
  · split at h
    · exact List.mem_singleton.1 h
    · cases h
  · cases h

/-- Each read of a root the invariants make, and each name they read, holds a
value in a frame in which their uses are available. -/
theorem held_at {st T : State σ} {f : RelFrame σ.toRelSetting} (bound : f.bound = []) {ss : List Stated}
    (uses : UsesIn st ss) (available : ∀ u ∈ ss.flatMap Stated.readUses, u.available σ f) :
    frameReads σ f (T.readsFor ss) = true := by
  refine List.all_eq_true.2 fun t ht => ?_
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨x, hx, rfl⟩ := mem_valueReads ht
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
    obtain ⟨r, hr, e⟩ := stated_name_read hx
    obtain ⟨u, hu, at'⟩ := (uses s hs).2 r hr
    have hroot : u.root = x := by
      rcases at' with rfl | ⟨rfl, _⟩ <;> exact Option.some.inj e
    rw [← hroot]
    exact name_held bound (available u (List.mem_flatMap.2 ⟨s, hs, hu⟩))
  · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, at'⟩ := (uses s hs).2 t hr
    have ready := available u (List.mem_flatMap.2 ⟨s, hs, hu⟩)
    rcases at' with rfl | ⟨rfl, sel⟩
    · exact name_held bound ready
    · exact referent_held bound sel ready

/-- What a list of invariants asks of the roots it reads at an arrival, in the
state it is read in: each is live, and each reference it reads through whose
target the state records selects the place the store holds in it. -/
structure RootsReady (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ss : List Stated) : Prop where
  live : ∀ s ∈ ss, ∀ u ∈ s.readUses, ∀ r, st.names.lookup u.root = some r → RootLive σ st a r u.selection.isSome
  selected : ∀ s ∈ ss, ∀ u ∈ s.readUses, u.selection = some false → ∀ r ver ty rty p h,
    st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
    st.tyOf ver = some ty → σ.referent ty = some rty → a.place r = some p → a.store.get? p = some h →
    σ.refValid a.history p.root = true → SelectedSource σ st v a.store ver h rty

/-- The reads of a list of invariants have their sources in a state that covers
the arrival, and hold values. -/
theorem sources_at (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (kept : ConstantsKept σ.toRelSetting a.entry a.store) {ss : List Stated} (uses : UsesIn st ss)
    (ready : RootsReady st a v ss) :
    ReadSources σ st v a (ss.flatMap Stated.readUses) ∧
      frameReads σ (pointFrame σ st v a) (st.readsFor ss) = true := by
  have available : ∀ u ∈ ss.flatMap Stated.readUses, u.available σ (pointFrame σ st v a) := by
    intro u hu
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨plain, use, _⟩ := (uses s hs).1 u hu
    exact available_at laws counts wf covers stand plain use (ready.live s hs u hu)
  refine ⟨?_, held_at rfl uses available⟩
  intro u hu
  refine ⟨kept, available u hu, fun atEntry sel r ver hn hv reads => ?_⟩
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  have now : atEntry = false := by
    cases atEntry with
    | false => rfl
    | true => exact absurd sel ((uses s hs).1 u hu).1.2
  subst now
  obtain ⟨p, hd, hp, hg, _, through⟩ := ready.live s hs u hu r hn
  obtain ⟨valid, _, ver', ty, rty, hv', ht, referent, _⟩ := through (by rw [sel]; rfl)
  cases hv.symm.trans hv'
  obtain ⟨p', hp', _, hl⟩ := point_lookup covers hn hv ht
  cases hp.symm.trans hp'
  rw [hg] at hl
  simp only [Option.map_some] at hl
  exact ⟨_, rty, hl, referent,
    ready.selected s hs u hu sel r ver ty rty p hd hn hv reads ht referent hp hg valid⟩

end ClauseReads
end Kernel
