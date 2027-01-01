module

public import Whitefoot.DescribeProof.HeldReferences.Spots
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows
public import Whitefoot.DescribeProof.ReferentVersions.ObservedEdits

/-!
# What the parameters a row writes refer to (#2263)

The places an activation was given for the parameters its row writes
(`WrittenSpot`) hold values of their types as long as the activation runs, since
no write of another parameter ends one. The version a state has of a parameter
does not say so of the store, which it is compared with only where a clause or
the row reads. So this goes by the store: steps of types lead from each such
place to each one below it (`Aligned`), and a write leaves the part of the row
it is at with a value of its type, as the state after it says of the store. A
place above that part is then typed again, and one strictly below it belongs to
no other written parameter. The part itself may be an element of another's range,
where the row names only that range's length.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.Growing DescribeProof.FormalsApart
open DescribeProof.HeldReferences (Aligned Reached aligned_put aligned_leads covers_comparable)
open DescribeProof.ReferencesSelect (tagsAt_owned)

variable {σ : StateSetting} {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {y : Owned}

/-! ## A write to a store -/

/-- Each place of a set holds a value of the type beside it. -/
def SpotsHeld (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) : Prop :=
  ∀ x tx, A x tx → ∃ w, ownedAt s x = some w ∧ σ.typed w tx = true

theorem SpotsHeld.kept (held : SpotsHeld σ s A) (same : ∀ x tx, A x tx → ownedAt t x = ownedAt s x) :
    SpotsHeld σ t A := by
  intro x tx hx
  rw [same x tx hx]
  exact held x tx hx

theorem content_put {x : Place} {q : Path} (put : s.put ⟨x.root, x.path ++ q⟩ (some (.owned y)) = some t) :
    Put q (some y) (ownedAt s x) (ownedAt t x) := by
  rw [ownedAt_eq, ownedAt_eq]
  exact written_put (store_written put)

theorem content_apart {x : Place} {h : Option Held} (put : s.put p h = some t) (off : p.overlaps x = false) :
    ownedAt t x = ownedAt s x := by
  rw [ownedAt_eq, ownedAt_eq, get?_put_apart put off]

/-- A write within a part `E` that steps of types lead to from places of the set leaves
them typed, where the part is typed after it and lies strictly above none of them. -/
theorem spots_put (laws : StateLaws σ) (aligned : Aligned σ s A) (held : SpotsHeld σ s A) {E : Place} {te : σ.Ty}
    (way : Reached σ s A E te) (over : E.covers p = true) (put : s.put p (some (.owned y)) = some t)
    (present : (ownedAt s p).isSome = true)
    (part : (ownedAt t E).all (fun w => typedHeld σ (.owned w) te) = true)
    (only : ∀ x tx, A x tx → E.covers x = true → x = E) : Aligned σ t A ∧ SpotsHeld σ t A := by
  constructor
  · refine aligned_put aligned put fun x tx hx cov => ?_
    obtain rfl := only x tx hx (ov_covers_trans over cov)
    exact Kernel.covers_antisymm cov over
  intro x tx hx
  obtain ⟨w, now, typed⟩ := held x tx hx
  by_cases c : x.covers E = true
  · obtain ⟨r, rfl, leads⟩ := aligned_leads laws aligned hx way c
    obtain ⟨tail, rfl⟩ := StateProof.covers_split over
    have place : (⟨(x.below r).root, (x.below r).path ++ tail⟩ : Place) = ⟨x.root, x.path ++ (r ++ tail)⟩ := by
      simp [Place.below, List.append_assoc]
    rw [place] at put present
    have written : Put (r ++ tail) (some y) (ownedAt s x) (ownedAt t x) := content_put put
    have all := put_typed laws (ty := tx) (t := te) (r := r) (s := tail) (y := y) (w := ownedAt s x)
      (w' := ownedAt t x) (by rw [now]; rw [tagsAt_owned now] at leads; exact leads) written
      (by
        intro empty _
        rw [empty, List.append_nil, ownedAt_suffix] at present
        exact present)
      (by
        unfold PartTyped
        rw [← ownedAt_suffix]
        exact part)
      (by
        intro b eq
        cases Option.some.inj (now.symm.trans eq)
        exact typed)
    have there : ∃ b, ownedAt t x = some b := by
      rcases written with ⟨_, eq⟩ | ⟨_, b, _, eq, _⟩
      · exact ⟨y, eq⟩
      · exact ⟨b, eq⟩
    obtain ⟨b, eq⟩ := there
    exact ⟨b, eq, all b eq⟩
  have off : p.overlaps x = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with under | above
    · have eq := only x tx hx (ov_covers_trans over under)
      exact c (by rw [eq]; exact ov_covers_refl E)
    · rcases covers_comparable above over with yes | under
      · exact c yes
      · have eq := only x tx hx under
        exact c (by rw [eq]; exact ov_covers_refl E)
  exact ⟨w, (content_apart put off).trans now, typed⟩

/-! ## A write to one element of a run -/

theorem slots_put : ∀ {es : List Place} {i : Nat} {q : Place}, es[i]? = some q →
    (∀ j z, es[j]? = some z → j ≠ i → ownedAt t z = ownedAt s z) →
    (projectSlots s es).set? i (ownedAt t q) = some (projectSlots t es)
  | [], _, _, h, _ => by simp at h
  | e :: es, 0, q, h, same => by
    obtain rfl : e = q := by simpa using h
    have rest : es.map (ownedAt t) = es.map (ownedAt s) := List.map_congr_left fun z mem => by
      obtain ⟨j, at_⟩ := List.mem_iff_getElem?.1 mem
      exact same (j + 1) z (by simpa using at_) (Nat.succ_ne_zero j)
    unfold projectSlots
    rw [List.map_cons, List.map_cons, rest]
    cases ownedAt s e <;> cases ownedAt t e <;> simp [Parts.ofList, Parts.set?]
  | e :: es, i + 1, q, h, same => by
    have ih := slots_put (es := es) (i := i) (q := q) (by simpa using h)
      (fun j z at_ ne => same (j + 1) z (by simpa using at_) (fun eq => ne (Nat.succ.inj eq)))
    have head := same 0 e rfl (Nat.succ_ne_zero i).symm
    unfold projectSlots at ih ⊢
    rw [List.map_cons, List.map_cons, head]
    cases ownedAt s e <;> simp [Parts.ofList, Parts.set?, ih]

/-- The content a run selects after a write at or below one of its elements. -/
theorem range_put {es : List Place} (apart : placesApart es = true) {i : Nat} {q : Place} {rest : Path}
    (at_ : es[i]? = some q) (put : s.put ⟨q.root, q.path ++ rest⟩ (some (.owned y)) = some t) :
    (projectRange s es).setAt (i :: rest) (some y) = some (projectRange t es) := by
  have slots := slots_put (s := s) (t := t) at_ fun j z hj ne =>
    content_apart put (ov_apart_of_covers (placesApart_get apart at_ hj (Ne.symm ne)) (covers_append q rest)
      (ov_covers_refl z))
  have one : (projectRange s es).setAt [i] (ownedAt t q) = some (projectRange t es) := by
    unfold projectRange
    rw [WinFacts.setAt_single, slots]
    rfl
  rcases content_put put with ⟨empty, now⟩ | ⟨a, b, was, now, ne, set⟩
  · rw [now] at one
    rw [empty]
    exact one
  · obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [now] at one
    exact setAt_join (by rw [projectRange_get, at_]; exact was) set one

/-! ## The places a row writes under -/

/-- The places the references passed for the parameters a row writes select, as the
activation was given them, each with the type of what it holds. `T` gives the type of
what each parameter refers to. The elements of a range are among them also where the row
names only its length. -/
def WrittenSpot (σ : StateSetting) (row : List RowEntry) (known : List (String × FormalReads)) (entry : Store)
    (act : ActId) (T : String → σ.Ty → Prop) (x : Place) (tx : σ.Ty) : Prop :=
  ∃ r d ty c, known.lookup r = some d ∧ T r ty ∧
    entry.root? (.binding act (entryName d.parameter)) = some c ∧
    (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter) ∧
    (x, tx) ∈ c.typedPlaces ty

theorem typed_held {c : Held} {ty tx : σ.Ty} {x : Place} (mem : (x, tx) ∈ c.typedPlaces ty) : x ∈ heldPlaces c := by
  cases c with
  | owned => cases mem
  | ref q ks =>
    cases List.mem_singleton.1 mem
    exact List.mem_cons_self
  | range b es ks =>
    obtain ⟨_, _, inside⟩ := List.mem_flatMap.1 mem
    obtain ⟨_, at_, eq⟩ := List.mem_map.1 inside
    cases eq
    exact at_

theorem range_spot {b : RunBase} {es ks : List Place} {ty el : σ.Ty} {x : Place} (elem : σ.element ty = some el)
    (mem : x ∈ es) : (x, el) ∈ (Held.range b es ks).typedPlaces ty :=
  List.mem_flatMap.2 ⟨el, by rw [elem]; exact List.mem_cons_self, List.mem_map.2 ⟨x, mem, rfl⟩⟩

/-- An entry of a parameter that is no range selects a place at or below the one it was
given. -/
theorem entry_below {act : ActId} {e : RowEntry} {q : Place} {ks : List Place}
    (saved : s.root? (.binding act (entryName e.path.param)) = some (.ref q ks)) :
    ∃ z, UnderEntry s act e z ∧ q.covers z = true := by
  refine ⟨q.below e.path.below, ⟨_, ?_, ov_covers_refl _⟩, ov_covers_below q _⟩
  rw [saved, heldRowPlaces_ref]
  exact List.mem_cons_self

/-- What lies under an entry of a parameter lies at or below a place it was given. -/
theorem under_held {act : ActId} {e : RowEntry} {h : Held} {x : Place}
    (saved : s.root? (.binding act (entryName e.path.param)) = some h) (under : UnderEntry s act e x) :
    ∃ q ∈ heldPlaces h, q.covers x = true := by
  obtain ⟨E, mem, over⟩ := under
  rw [saved] at mem
  cases h with
  | owned => simp at mem
  | ref q ks =>
    rw [heldRowPlaces_ref, List.mem_singleton] at mem
    rw [mem] at over
    exact ⟨q, List.mem_cons_self, ov_covers_trans (ov_covers_below q _) over⟩
  | range b es ks =>
    rw [heldRowPlaces_range] at mem
    split at mem
    · exact ⟨E, mem, over⟩
    · cases mem

section Edits

variable {α : Type} {st U : State σ} {a b : ArrivalAt σ} {v u : SValuation} {known : List (String × FormalReads)}
  {body : Body α} {act : ActId} {T : String → σ.Ty → Prop} {wk : WriteKind} {root : String} {c : Option Held}

/-- A written parameter's place below a place the row writes under one parameter is one
that parameter was given, or is that place itself, an element of another's range. -/
theorem RowStart.owns (S : RowStart known body act st a) {d : FormalReads} {h : Held} {e : RowEntry} {E : Place}
    (formal : known.lookup root = some d) (saved : a.entry.root? (.binding act (entryName d.parameter)) = some h)
    (he : e ∈ body.row) (cat : e.cat = .writes) (param : e.path.param = d.parameter)
    (under : UnderEntry a.entry act e E) {x : Place} {tx : σ.Ty}
    (spot : WrittenSpot σ body.row known a.entry act T x tx) (below : E.covers x = true) :
    x ∈ heldPlaces h ∨ E = x := by
  obtain ⟨r, d', _, h', found, _, saved', ⟨f, hf, _, param'⟩, mem⟩ := spot
  by_cases eq : r = root
  · subst eq
    cases Option.some.inj (formal.symm.trans found)
    cases Option.some.inj (saved.symm.trans saved')
    exact .inl (typed_held mem)
  have named : ∀ r d, known.lookup r = some d → r = referentName d.parameter := fun r d found =>
    S.separate.named r d (by rw [S.knows]; exact found)
  have ne : f.path.param ≠ e.path.param := by
    intro same
    refine eq ((named r d' found).trans (Eq.trans ?_ (named root d formal).symm))
    rw [← param', same, param]
  have savedAt : a.entry.root? (.binding act (entryName f.path.param)) = some h' := by
    rw [param']
    exact saved'
  have held := typed_held mem
  cases h' with
  | owned => cases held
  | ref q ks =>
    obtain ⟨z, under', over⟩ := entry_below savedAt
    rw [List.mem_singleton.1 held] at below
    have apart := S.apart e he cat f hf ne E z under under'
    unfold Place.overlaps at apart
    rw [ov_covers_trans below over, Bool.true_or] at apart
    cases apart
  | range base es ks => exact .inr (S.elements e he cat f hf ne E under base es ks savedAt x held below)

/-- **A write of the activation keeps what its written parameters refer to.** -/
theorem Edit.spots (edit : Edit st U a b u wk root p c) (laws : StateLaws σ) (S : RowStart known body act st a)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v) (after : CoversUnder σ U b u)
    (keeps : KeepsInputs st v u) (selected : RowsSelected σ st body.row)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true)
    (types : ∀ r d old ty, st.formal? r = some d → st.rootVer r = some old → st.tyOf old = some ty → T r ty)
    (filled : (st.formal? root).isSome = true → (∃ y, c = some (.owned y)) ∧ (ownedAt a.store p).isSome = true)
    (aligned : Aligned σ a.store (WrittenSpot σ body.row known a.entry act T))
    (held : SpotsHeld σ a.store (WrittenSpot σ body.row known a.entry act T)) :
    Aligned σ b.store (WrittenSpot σ body.row known a.entry act T) ∧
      SpotsHeld σ b.store (WrittenSpot σ body.row known a.entry act T) := by
  have well := S.wf.wellFormed
  obtain ⟨old, ty, p0, q, W⟩ := edit.wrote
  cases dest : st.formal? root with
  | none =>
    have lands := W.lands
    unfold Lands at lands
    rw [show st.projectionOf root = none by simp [State.projectionOf, dest]] at lands
    have under : p0.covers p = true := by
      dsimp only at lands
      rw [lands]
      exact covers_append p0 q
    have off : ∀ x tx, WrittenSpot σ body.row known a.entry act T x tx → p.overlaps x = false := by
      rintro x tx ⟨r, d, _, c, found, _, saved, _, mem⟩
      have formal : st.formal? r = some d := by
        rw [Iterations.formal?_known well r, S.knows, found]
      obtain ⟨ver, version⟩ := Option.isSome_iff_exists.mp (versions r d formal)
      have cap := (S.saved r d found).symm.trans saved
      have apart := S.separate.beside laws well cover rooted root old (mem_of_lookup _ W.rootVer) dest W.plain p0 W.place
        (r, ver) (mem_of_lookup _ version) d formal c cap x (typed_held mem)
      exact ov_apart_of_covers apart under (ov_covers_refl x)
    refine ⟨aligned_put aligned edit.put fun x tx hx cov => ?_,
      held.kept fun x tx hx => content_apart edit.put (off x tx hx)⟩
    have no := off x tx hx
    unfold Place.overlaps at no
    rw [cov, Bool.true_or] at no
    cases no
  | some d =>
    obtain ⟨⟨y, rfl⟩, present⟩ := filled (by rw [dest]; rfl)
    have memo := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps
    have now := FollowsProof.coversUnder_same memo (after.1.trans (edit.same.2.2.1.trans cover.1.symm))
      (after.2.1.trans (edit.same.2.1.trans cover.2.1.symm)) cover
    have hmem := mem_of_lookup _ W.rootVer
    obtain ⟨p1, hp1, agree⟩ := now.2.2.2.1 (root, old) hmem
    dsimp only at hp1 agree
    unfold RootAgreement at agree
    rw [dest] at agree
    obtain ⟨h, ty', F⟩ := Iterations.formalParts_of laws agree
    obtain rfl : ty' = ty := Option.some.inj (F.verTy.symm.trans W.oldTy)
    obtain ⟨hcap, hidx⟩ := StateProof.CallWrites.formal_frame now rooted hmem dest F
    have saved := (S.saved root d (S.formal dest)).trans hcap
    have mode := capture_mode F.held
    -- The part of the row the write is at, and the row's entry over it.
    obtain ⟨row, listed, ordinary, part, inside, terminal, E, physical, above⟩ :=
      attributed_selection (step := true) dest hcap W.rootVer F.verTy edit.attributed
    have plain : row.measured = false := by simpa using ordinary
    obtain ⟨e, he, cat, param, cut⟩ :=
      (S.rows laws selected cover rooted).1.writes root d old _ h dest W.rootVer F.verTy hcap row listed plain
    have savedAt : a.entry.root? (.binding act (entryName e.path.param)) = some h := by
      rw [param]
      exact saved
    have under : UnderEntry a.entry act e E :=
      under_entry (idx := fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) (w := captureContents a.store h)
        savedAt cut inside terminal physical (ov_covers_refl E)
    have mine : ∀ x tx, (x, tx) ∈ h.typedPlaces ty' → WrittenSpot σ body.row known a.entry act T x tx :=
      fun x tx mem => ⟨root, d, ty', h, S.formal dest, types root d old ty' dest W.rootVer F.verTy, saved,
        ⟨e, he, cat, param⟩, mem⟩
    have only : ∀ x tx, WrittenSpot σ body.row known a.entry act T x tx → E.covers x = true →
        x ∈ heldPlaces h ∨ E = x :=
      fun _ _ spot below => S.owns (S.formal dest) saved he cat param under spot below
    -- What the state after the write says of that part of the store.
    have region : row.region (frozenIndex st a.entry (evalAll σ u st) d) ∈
        d.regions σ (frozenIndex st a.entry (evalAll σ u st) d) false := by
      unfold FormalReads.regions
      dsimp only
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨row, ?_, rfl⟩))
      exact List.mem_append_right _ listed
    rw [hidx] at inside
    have inside : part ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x))
        (row.region (frozenIndex st a.entry (evalAll σ u st) d)) [] ty' (captureContents a.store h) (isRange h) := inside
    have shown : ∀ x' ∈ observePath σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x))
        (row.region (frozenIndex st a.entry (evalAll σ u st) d)) [] ty' (captureContents b.store h) (isRange h),
        x'.typed = true := by
      have dest' : U.formal? root = some d := (formal?_of_eq W.rooted.known W.rooted.names root).trans dest
      obtain ⟨new, found⟩ := Option.isSome_iff_exists.mp (W.keeps root (by rw [W.rootVer]; rfl))
      obtain ⟨p2, _, agree'⟩ := after.2.2.2.1 (root, new) (mem_of_lookup _ found)
      dsimp only at agree'
      unfold RootAgreement at agree'
      rw [dest'] at agree'
      obtain ⟨h', ty2, F'⟩ := Iterations.formalParts_of laws agree'
      obtain rfl : ty2 = ty' :=
        Option.some.inj (F'.verTy.symm.trans (W.mine (root, new) (mem_of_lookup _ found) rfl).1)
      have has := has_of_isVal (wf_known well (root, d) (known_of_formal dest)).2
      obtain rfl : h' = h := Option.some.inj
        (F'.capture.symm.trans ((W.same.content _ has).trans F.capture))
      have params := parameters_held now rooted hmem dest
      have index : frozenIndex U b.entry (evalAll σ u U) d = frozenIndex st a.entry (evalAll σ u st) d := by
        rw [edit.same.1]
        exact frozenIndex_eq (st := U) (st' := st) (d := d) a.entry fun x hx =>
          ⟨W.same.types _ (params x (List.mem_cons_of_mem _ hx)).1,
            W.same.content _ (params x (List.mem_cons_of_mem _ hx)).1⟩
      have listed' := region
      rw [← index] at listed'
      have all := (region_agrees listed' F'.agree F'.typed).2
      rw [index, ← mode] at all
      exact all
    have free := region_unmeasured plain (frozenIndex st a.entry (evalAll σ u st) d)
    cases h with
    | owned => cases F.held
    | ref z0 ks =>
      have inside : part ∈ observePath σ _ _ [] ty' (ownedAt a.store z0) false := inside
      have shown : ∀ x' ∈ observePath σ _ _ [] ty' (ownedAt b.store z0) false, x'.typed = true := shown
      obtain ⟨r, t, at_, leads, back⟩ := terminal_shown laws _ _ [] ty' _ free part inside terminal
      rw [List.nil_append] at at_
      have place : (⟨z0.root, z0.path ++ part.path⟩ : Place) = E := Option.some.inj physical
      rw [at_] at place
      subst place
      obtain ⟨tail, rfl⟩ := StateProof.covers_split above
      have put := edit.put
      rw [show (⟨(⟨z0.root, z0.path ++ r⟩ : Place).root, (⟨z0.root, z0.path ++ r⟩ : Place).path ++ tail⟩ : Place) =
        ⟨z0.root, z0.path ++ (r ++ tail)⟩ by simp [List.append_assoc]] at put
      have typed := back tail _ _ (content_put put) shown
      have spot := mine z0 ty' List.mem_cons_self
      obtain ⟨w, content, _⟩ := held z0 ty' spot
      rw [content] at leads
      refine spots_put laws aligned held (E := ⟨z0.root, z0.path ++ r⟩) (te := t)
        ⟨z0, ty', spot, r, rfl, by rw [tagsAt_owned content]; exact leads⟩ above edit.put present ?_ ?_
      · unfold PartTyped at typed
        rw [← ownedAt_suffix] at typed
        exact typed
      · intro x tx hx below
        rcases only x tx hx below with held | eq
        · cases List.mem_singleton.1 held
          exact Kernel.covers_antisymm (covers_append z0 r) below
        · exact eq.symm
    | range z0 es ks =>
      have distinct : placesApart es = true := by
        have held := F.held
        simp only [captureTyped, Bool.and_eq_true] at held
        exact held.1.1.2
      obtain ⟨el, elem⟩ : ∃ el, σ.element ty' = some el := by
        have held := F.held
        simp only [captureTyped, Bool.and_eq_true] at held
        obtain ⟨el, elem, _⟩ := (Option.any_eq_true _ _).mp held.2
        exact ⟨el, elem⟩
      have inside : part ∈ observePath σ _ _ [] ty' (some (projectRange a.store es)) true := inside
      have shown : ∀ x' ∈ observePath σ _ _ [] ty' (some (projectRange b.store es)) true, x'.typed = true := shown
      obtain ⟨n, r, t, at_, leads, back⟩ := range_shown laws _ elem (projectRange a.store es) _ free part inside terminal
      unfold physicalObservation at physical
      rw [at_] at physical
      obtain ⟨en, slot, place⟩ := Option.map_eq_some_iff.1
        (show es[n]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some E from physical)
      have place : (⟨en.root, en.path ++ r⟩ : Place) = E := place
      subst place
      obtain ⟨tail, rfl⟩ := StateProof.covers_split above
      have put := edit.put
      rw [show (⟨(⟨en.root, en.path ++ r⟩ : Place).root, (⟨en.root, en.path ++ r⟩ : Place).path ++ tail⟩ : Place) =
        ⟨en.root, en.path ++ (r ++ tail)⟩ by simp [List.append_assoc]] at put
      have typed := back tail _ _ (range_put distinct slot put) shown
      have spot := mine en el (range_spot elem (List.mem_of_getElem? slot))
      obtain ⟨w, content, _⟩ := held en el spot
      rw [projectRange_get, slot, Option.bind_some, content] at leads
      refine spots_put laws aligned held (E := ⟨en.root, en.path ++ r⟩) (te := t)
        ⟨en, el, spot, r, rfl, by rw [tagsAt_owned content]; exact leads⟩ above edit.put present ?_ ?_
      · unfold PartTyped at typed
        rw [projectRange_get, slot, Option.bind_some, ← ownedAt_suffix] at typed
        exact typed
      · intro x tx hx below
        rcases only x tx hx below with held | eq
        case inr => exact eq.symm
        obtain ⟨j, at'⟩ := List.mem_iff_getElem?.1 held
        by_cases same : j = n
        · subst same
          cases Option.some.inj (slot.symm.trans at')
          exact Kernel.covers_antisymm (covers_append en r) below
        have apart := placesApart_get distinct slot at' (Ne.symm same)
        unfold Place.overlaps at apart
        rw [ov_covers_trans (covers_append en r) below, Bool.true_or] at apart
        cases apart

end Edits

end Kernel.ReferentVersions
