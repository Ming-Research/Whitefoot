module

public import Whitefoot.DescribeProof.Expressions.ExchangeBinding
public import Whitefoot.DescribeProof.HeldReferences.Apart
public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.DescribeProof.Expressions.ReadsFound
public import Whitefoot.DescribeProof.HeldReferences.Resolved
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# Path starts after the second operand consumes a binding [OP-11]

The physical root of the eventual read survives. Rebuild only the
start used for a particular path, allowing other bindings to disappear.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ} {act : ActId}

/-- Keep the binding that supplies a path start. A run may supply
any of its slots, including a sibling of the eventual read. -/
theorem exchange_retain_spot (laws : StateLaws σ) (wf : S.WellFormed = true)
    (once : RootsMade.OneEach S) {bs : List (Act σ)} (formed : S.actsFormed bs = true)
    (args : Formed.ArgumentActs bs) {prior out : SValuation → Prop}
    (taken : ActsTaken σ S bs a b prior out) (given : out w)
    (cv : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A)
    {q : Place} (r ver : String) (p : Place) (mem : (r, ver) ∈ S.roots)
    (hp : a.place r = some p) (live : σ.refValid a.history p.root = true)
    (h : Held) (el : σ.Ty) (val : contentIn (evalAll σ v S) ver = some h)
    (type : (S.tyOf ver).bind σ.referent = some el) (known : S.placesKnown ver = true)
    (u : Place × σ.Ty) (hu : u ∈ h.typedPlaces el) (root : u.1.root = q.root)
    (moves : ∀ x k y, Act.write x [] .consumed k ∈ bs → a.place x = some y →
      q.root ≠ y.root ∧ (∃ z, a.store.root? y.root = some (.owned (.int 64 false z))) ∧
      ∀ t ∈ h.selectors, t.root ≠ y.root) :
    (r, ver) ∈ (S.applyAll bs).roots ∧ σ.refValid b.history p.root = true := by
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.1 type
  have ordinary : S.formal? r = none := by
    cases formal : S.formal? r with
    | none => rfl
    | some d =>
      rw [al.clean r ver tr mem (.inl (by rw [formal]; rfl)) typed (by rw [refers]; rfl)] at known
      cases known
  have stored := (ordinary_held cv mem ordinary hp).1.trans val
  have ref : h.targets.isSome = true := by
    cases h with
    | owned _ => cases hu
    | ref | range => rfl
  obtain ⟨_, _, target⟩ := ((al.held r ver p mem hp live).selected laws val typed refers known).1
  have spare : PassedLive.Spared h a bs := by
    intro x k y used pos
    obtain ⟨away, _, keys⟩ := moves x k y used pos
    refine exchange_consume_protected (places_held hu) ?_ (fun eq => away (root.symm.trans eq))
      keys
    intro base es ks eq z hz
    subst h
    obtain ⟨_, _, _, _, run⟩ := targetAt_run target
    exact (covers_iff.1 (run.each z hz).1).1
  have version := once.listed_ver mem
  obtain ⟨_, _, valid, kept⟩ := PassedLive.holder_kept laws (r := r) (wellFormed_iff.1 wf)
    formed args taken ⟨w, given⟩ (by rw [version]; rfl) hp stored ref live spare (fun x k y used pos => by
      obtain ⟨_, integer⟩ := (moves x k y used pos).2.1
      exact exchange_index_not_holder integer stored ref)
  exact ⟨mem_of_lookup _ (kept.trans version), valid⟩

/-- Only a binding contributing a path to the selected root needs to
retain its version and validity. Ordinary roots can change version. -/
theorem exchange_spot_after (after : AfterTaken act S T a.store b.store v w)
    (placed : b.place = a.place) {root : RefTarget} {u : Place × σ.Ty}
    (spot : u ∈ rootSpots σ S v a root)
    (retain : ∀ r ver p, (r, ver) ∈ S.roots → a.place r = some p → σ.refValid a.history p.root = true →
      ∀ g ty, contentIn (evalAll σ v S) ver = some g → (S.tyOf ver).bind σ.referent = some ty →
      S.placesKnown ver = true → u ∈ g.typedPlaces ty →
      (r, ver) ∈ T.roots ∧ σ.refValid b.history p.root = true) :
    u ∈ rootSpots σ T w b root := by
  have carry := after.carried
  unfold rootSpots versionSpots at spot ⊢
  rcases List.mem_append.1 spot with own | binding
  · apply List.mem_append_left
    cases typed : (S.rootVer root.root).bind S.tyOf with
    | none => simp [typed] at own
    | some ty =>
      obtain ⟨ver, hv, ht⟩ := Option.bind_eq_some_iff.1 typed
      obtain ⟨ver', hv', ht'⟩ := after.typed root.root ver ty hv ht
      have now : (T.rootVer root.root).bind T.tyOf = some ty := Option.bind_eq_some_iff.2 ⟨ver', hv', ht'⟩
      rw [HeaderArrived.formal_known carry.before carry.after carry.known, placed, now, ← typed]
      exact own
  · obtain ⟨⟨r, ver⟩, mem, atRoot⟩ := List.mem_flatMap.1 binding
    dsimp only at atRoot
    split at atRoot
    · next g ty t content typed one =>
      split at atRoot
      · next ok =>
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
        obtain ⟨p, hp, live⟩ := (Option.any_eq_true _ _).1 ok.1.1.1
        obtain ⟨kept, valid⟩ := retain r ver p mem hp live g ty content typed ok.1.1.2 atRoot
        have has_ := has_of_isVer (wf_rootVer carry.before (r, ver) mem)
        have canon : S.has (S.canon ver) = true := by rw [canon_of_has carry.before has_]; exact has_
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(r, ver), kept, ?_⟩)
        dsimp only
        rw [carry.content has_, carry.type has_, filter_carried carry (.inl has_) canon,
          content, typed, one]
        dsimp only
        rw [ite_eq_left (by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, placed,
            known_in carry.before carry.after carry.adds.nodes has_]
          exact ⟨⟨⟨(Option.any_eq_true _ _).2 ⟨p, hp, valid⟩, ok.1.1.2⟩, ok.1.2⟩, ok.2⟩)]
        exact atRoot
      · cases atRoot
    · cases atRoot

/-- Every slot of the selected run shares the root of the read.
This also covers a saved reference to just one place. -/
theorem exchange_typed_root {g : Held} {ty : σ.Ty} {t : RefTarget}
    {idx : String → Option Int} {path : SPath} {q : Place}
    (target : targetAt σ S v a.store t g ty = true)
    (selected : selectedPlace σ a.store idx ty g path = some q)
    {x : Place × σ.Ty} (mem : x ∈ g.typedPlaces ty) : x.1.root = q.root := by
  have held := places_held mem
  obtain ⟨e, shape, above⟩ := selected_below selected
  rw [(covers_iff.1 above).1]
  rcases shape with ⟨ks, rfl⟩ | ⟨base, es, ks, rfl, inside⟩
  · exact congrArg Place.root (List.mem_singleton.1 (show x.1 ∈ [e] from held))
  · obtain ⟨_, _, _, _, run⟩ := targetAt_run target
    exact (covers_iff.1 (run.each x.1 held).1).1.trans (covers_iff.1 (run.each e inside).1).1.symm

/-- Transport the paths from the earlier temporary, using the surviving
read root for occupancy and a contributing binding for each indirect start. -/
theorem exchange_temporary_paths (after : AfterTaken act S T a.store b.store v w)
    (before : CoversUnder σ S a v) (later : CoversUnder σ T b w)
    {ref : String} {g : Held} {tr ty : σ.Ty} {t : RefTarget} {q : Place}
    {idx : String → Option Int} {path : SPath}
    (temp : TemporaryResolves σ S v a ref) (empty : S.holdersOf ref = [])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr) (refers : σ.referent tr = some ty)
    (one : (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [t])
    (selected : selectedPlace σ a.store idx ty g path = some q)
    (there : (b.store.root? q.root).isSome = true)
    (retain : ∀ r ver p, (r, ver) ∈ S.roots → a.place r = some p → σ.refValid a.history p.root = true →
      ∀ h el, contentIn (evalAll σ v S) ver = some h → (S.tyOf ver).bind σ.referent = some el →
      S.placesKnown ver = true → ∀ u ∈ h.typedPlaces el, u.1.root = q.root →
      (r, ver) ∈ T.roots ∧ σ.refValid b.history p.root = true) :
    ∀ x ∈ g.typedPlaces ty, (ownedAt b.store x.1).isSome = true ∧
      ∃ u ∈ rootSpots σ T w b t, LedFrom σ b.store u.1 u.2 x.1 x.2 := by
  obtain ⟨tg, only, target, _, paths⟩ := temp empty g tr ty content typed refers
  rw [filter_carried after.carried (known_of_content content) (has_of_tyOf typed), only] at one
  cases one
  have placed := later.2.1.symm.trans (after.carried.place.trans before.2.1)
  intro x hx
  have root := exchange_typed_root (a := a) target selected hx
  obtain ⟨value, u, spot, way⟩ := paths x hx
  have present : (ownedAt b.store x.1).isSome = true := by
    rw [owned_emptied after.store (p := x.1) (by rw [root]; exact there)]
    exact value
  refine ⟨present, u, exchange_spot_after after placed spot ?_, led_emptied after.store way present⟩
  intro r ver p mem hp live h el val type known hu
  refine retain r ver p mem hp live h el val type known u hu ?_
  obtain ⟨d, eq, _⟩ := way
  rw [eq] at root
  exact root

end Kernel.DescribeProof
