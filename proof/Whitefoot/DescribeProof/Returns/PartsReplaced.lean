module

public import Whitefoot.ConcurrencyProof.SerialMemberStart
public import Whitefoot.DescribeProof.OwnWriteTyped

/-!
# Several parts of a store's values are replaced [TYPE-2]

A call leaves each argument it writes through a value of its type. The roots
above the arguments are put together from what the caller's store held and those
values. The two stores have values of the same shape above each argument, so the
steps of types that led to it lead to it still (`Part`), and the parts are
replaced one after another (`replaced`).

- `ordinary_typed`: a binding holds a value of its type afterwards.
- `formal_typed`: a parameter's referent shows typed parts afterwards. What the
  call writes through other roots may lie in the referent where the state does not
  observe it, so only the parts written through this root are replaced, and the
  observations are carried over to the store after the call.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.WholeTyped StateProof.CallWrites OwnWriteTyped ReferencesSelect

variable {σ : StateSetting} {s t : Store} {q : Place}

/-! ## Values of the same shape -/

/-- Two stores hold values of the same shape at a place, or neither holds one. -/
def SameShape (s t : Store) (q : Place) : Prop := (s.get? q).map Held.shape = (t.get? q).map Held.shape

theorem SameShape.ordinary (h : SameShape s t q) :
    ordinaryNode (ownedAt s q) = ordinaryNode (ownedAt t q) := by
  have project (x : Option Held) : ordinaryNode (ownedOf x) =
      (match x.map Held.shape with | some (.map _) => false | _ => true) := by
    cases x with
    | none => rfl
    | some v =>
      cases v with
      | owned w => cases w <;> rfl
      | _ => rfl
  unfold SameShape at h
  rw [ownedAt_eq, ownedAt_eq, project, project, h]

private theorem tag_shape (x : Option Held) : (ownedOf x).bind Owned.tag? =
    match x.map Held.shape with
    | some (.agg _ t _) => some t
    | _ => none := by
  cases x with
  | none => rfl
  | some h =>
    cases h with
    | owned v => cases v <;> rfl
    | _ => rfl

private theorem owned_shape (x : Option Held) : (ownedOf x).map Owned.shape =
    match x.map Held.shape with
    | some (.agg h t n) => some (some (h, t, n))
    | some (.map _) => some none
    | some (.whole (.owned _)) => some none
    | _ => none := by
  cases x with
  | none => rfl
  | some h =>
    cases h with
    | owned v => cases v <;> rfl
    | _ => rfl

private theorem admits_shape (x : Option Held) (i : Int) : lengthAdmits (ownedOf x) i =
    match x.map Held.shape with
    | some (.whole (.owned v)) => lengthAdmits (some v) i
    | _ => false := by
  cases x with
  | none => rfl
  | some h =>
    cases h with
    | owned v => cases v <;> rfl
    | _ => rfl

theorem SameShape.tag (h : SameShape s t q) : tagAt s q = tagAt t q := by
  unfold SameShape at h
  unfold tagAt
  rw [ownedAt_eq, ownedAt_eq, tag_shape, tag_shape, h]

theorem SameShape.shape (h : SameShape s t q) : (ownedAt s q).map Owned.shape = (ownedAt t q).map Owned.shape := by
  unfold SameShape at h
  rw [ownedAt_eq, ownedAt_eq, owned_shape, owned_shape, h]

theorem SameShape.admits (h : SameShape s t q) (i : Int) :
    lengthAdmits (ownedAt s q) i = lengthAdmits (ownedAt t q) i := by
  unfold SameShape at h
  rw [ownedAt_eq, ownedAt_eq, admits_shape, admits_shape, h]

theorem SameShape.owned (h : SameShape s t q) {a : Owned} (there : t.get? q = some (.owned a)) :
    ∃ b, s.get? q = some (.owned b) := by
  have some_ : (ownedAt s q).isSome = true := by
    have here : ownedAt t q = some a := by
      rw [ownedAt_eq, there]
      rfl
    have eq := congrArg Option.isSome h.shape
    rw [here] at eq
    simpa using eq
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 some_
  exact ⟨b, owned_of_some ((ownedAt_eq s q).symm.trans hb)⟩

private theorem overlaps_iff {a b : Place} : a.overlaps b = true ↔ a.covers b = true ∨ b.covers a = true := by
  unfold Place.overlaps
  exact Bool.or_eq_true_iff

/-- Two places that both cover a third overlap. -/
theorem meets {a b z : Place} (one : a.covers z = true) (two : b.covers z = true) : a.overlaps b = true := by
  cases meet : a.overlaps b with
  | true => rfl
  | false =>
    have self : z.overlaps z = true := overlaps_iff.2 (.inl (covers_self z))
    exact absurd ((ov_apart_of_covers meet one two).symm.trans self) Bool.false_ne_true

/-! ## The parts replaced -/

/-- A part of the store `s` to be replaced by what `t` holds there: a value of the part's
type. The values above it have the same shape in both. -/
structure Part (s t : Store) (x : Place × σ.Ty) : Prop where
  before : ∃ a, s.get? x.1 = some (.owned a)
  after : ∃ a, t.get? x.1 = some (.owned a) ∧ σ.typed a x.2 = true
  above : ∀ q : Place, q.covers x.1 = true → x.1.covers q = false → SameShape s t q

/-- `s'` is the store `s` with each part of `xs` replaced by what `t` holds there. -/
structure Replaced (s t s' : Store) (xs : List (Place × σ.Ty)) : Prop where
  under : ∀ x ∈ xs, ∀ q, x.1.covers q = true → s'.get? q = t.get? q
  beside : ∀ q, (∀ x ∈ xs, x.1.covers q = false) → SameShape s' s q
  typed : ∀ (u : Place) (ty : σ.Ty) (a : Owned), ownedAt s u = some a → σ.typed a ty = true →
    (∀ x ∈ xs, x.1.overlaps u = true → ∃ q, x.1 = u.below q ∧ TypeLeads σ (tagsAt s u) ty q x.2) →
    ∃ b, ownedAt s' u = some b ∧ σ.typed b ty = true

/-- A value can be put where another store holds it below values of the same shape. -/
private theorem put_part {p : Place} {a : Owned} (before : s.get? p = some (.owned a))
    (above : ∀ q : Place, q.covers p = true → p.covers q = false → SameShape s t q) :
    ∃ s', s.put p (t.get? p) = some s' := by
  -- A put reads no list of active frames, so take one that has the binding's.
  let s₁ : Store := { s with acts := match p.root with | .binding act _ => [act] | _ => [] }
  have live : s₁.rootExists p.root = true := by
    unfold s₁
    cases p.root <;> simp [Store.rootExists]
  have same : ∀ q, s₁.get? q = s.get? q := fun q => FrameStep.get?_of_root rfl
  have exists_ := (rel_placeExists_of_root live ((same p).trans before)).1
  have entry : s₁.selectsEntry p = t.selectsEntry p := by
    unfold Store.selectsEntry
    by_cases bare : p.path = []
    · simp only [bare, List.isEmpty_nil, ↓reduceIte]
    · have ne : p.path.isEmpty = false := by simpa using bare
      simp only [ne, Bool.false_eq_true, ↓reduceIte]
      refine StorePut.keyedRead_of_shape ?_
      rw [same]
      refine above _ (StorePut.parentCovers p) (Bool.eq_false_iff.2 fun over => bare ?_)
      have short := (covers_iff.1 over).2.length_le
      rw [List.length_dropLast] at short
      exact List.length_eq_zero_iff.1 (by omega)
  obtain ⟨u, put⟩ := Option.isSome_iff_exists.1 (SerialMemberStart.put_held exists_ entry)
  obtain ⟨_, _, done⟩ := SerialJoins.put_like (b := s) (a := s₁) rfl put
  exact ⟨_, done⟩

theorem replaced (laws : StateLaws σ) {t : Store} : ∀ (xs : List (Place × σ.Ty)) {s : Store},
    (∀ x ∈ xs, Part s t x) → ∃ s', Replaced s t s' xs
  | [], s, _ => ⟨s, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, fun _ _ a at_ typed _ => ⟨a, at_, typed⟩⟩
  | x :: xs, s, parts => by
    have tail : ∀ y ∈ xs, Part s t y := fun y hy => parts y (List.mem_cons_of_mem _ hy)
    have head := parts x List.mem_cons_self
    obtain ⟨a, before⟩ := head.before
    obtain ⟨b, after, typed⟩ := head.after
    obtain ⟨s₁, put⟩ := put_part before head.above
    have under : ∀ q, x.1.covers q = true → s₁.get? q = t.get? q := by
      intro q over
      obtain ⟨root, d, path⟩ := covers_iff.1 over
      have eq : q = ⟨x.1.root, x.1.path ++ d⟩ := by rw [path, ← root]
      have same := StorePut.below_of (p := x.1) (p' := x.1) (get?_put_self put) d
      rw [← eq] at same
      exact same
    have off : ∀ q, x.1.covers q = false → SameShape s₁ s q :=
      fun q out => PlaceFrame.put_held put fun hit => Bool.false_ne_true (out.symm.trans hit)
    have above : ∀ y ∈ xs, ∀ q : Place, q.covers y.1 = true → y.1.covers q = false → SameShape s₁ t q := by
      intro y hy q over strict
      cases hit : x.1.covers q with
      | true => exact congrArg (Option.map Held.shape) (under q hit)
      | false => exact (off q hit).trans ((tail y hy).above q over strict)
    have rest : ∀ y ∈ xs, Part s₁ t y := by
      intro y hy
      refine ⟨?_, (tail y hy).after, above y hy⟩
      cases hit : x.1.covers y.1 with
      | true =>
        obtain ⟨c, there, _⟩ := (tail y hy).after
        exact ⟨c, (under _ hit).trans there⟩
      | false =>
        obtain ⟨c, there⟩ := (tail y hy).before
        exact (off _ hit).owned there
    obtain ⟨s', ih⟩ := replaced laws xs rest
    refine ⟨s', ?_, ?_, ?_⟩
    · intro y hy q over
      by_cases hit : ∃ z ∈ xs, z.1.covers q = true
      · obtain ⟨z, hz, over⟩ := hit
        exact ih.under z hz q over
      rcases List.mem_cons.1 hy with eq | hy
      · rw [eq] at over
        refine PlaceFrame.lookup_of_shapes fun r below => ?_
        by_cases hit : ∃ z ∈ xs, z.1.covers r = true
        · obtain ⟨z, hz, over⟩ := hit
          exact congrArg (Option.map Held.shape) (ih.under z hz r over)
        · exact (ih.beside r fun z hz => Bool.eq_false_iff.2 fun e => hit ⟨z, hz, e⟩).trans
            (congrArg (Option.map Held.shape) (under r (ov_covers_trans over below)))
      · exact absurd ⟨y, hy, over⟩ hit
    · intro q out
      exact (ih.beside q fun z hz => out z (List.mem_cons_of_mem _ hz)).trans (off q (out x List.mem_cons_self))
    · intro u ty w at_ fit leads
      have more : ∀ y ∈ xs, y.1.overlaps u = true →
          ∃ q, y.1 = u.below q ∧ TypeLeads σ (tagsAt s₁ u) ty q y.2 := by
        intro y hy meet
        obtain ⟨q, eq, way⟩ := leads y (List.mem_cons_of_mem _ hy) meet
        refine ⟨q, eq, leads_congr way fun d pre ne => ?_⟩
        have over : (u.below d).covers y.1 = true := by
          rw [eq]
          exact covers_iff.2 ⟨rfl, (List.prefix_append_right_inj u.path).2 pre⟩
        have strict : y.1.covers (u.below d) = false := by
          refine Bool.eq_false_iff.2 fun back => ne ?_
          rw [eq] at back
          have pre' : q <+: d := (List.prefix_append_right_inj u.path).1 (covers_iff.1 back).2
          exact pre.eq_of_length (Nat.le_antisymm pre.length_le pre'.length_le)
        have same : SameShape s₁ s (u.below d) := (above y hy _ over strict).trans ((tail y hy).above _ over strict).symm
        exact same.tag
      cases meet : x.1.overlaps u with
      | false => exact ih.typed u ty w ((ownedAt_put put meet).trans at_) fit more
      | true =>
        obtain ⟨q, eq, way⟩ := leads x List.mem_cons_self meet
        have there : (ownedAt s (u.below q)).isSome = true := by
          rw [← eq, ownedAt_eq, before]
          rfl
        have put : s.put (u.below q) (some (.owned b)) = some s₁ := by
          rw [← eq, ← after]
          exact put
        obtain ⟨w', now, typed'⟩ := put_typed laws put at_ fit there way (typedHeld_of_typed laws typed) ⟨b, rfl⟩
        exact ih.typed u ty w' (by rw [ownedAt_eq, now]; rfl) typed' more

/-- Choose a part above each written place of one root. -/
theorem parts_over {written : List (String × Place)} {r : String} {P : Place × σ.Ty → Prop}
    (each : ∀ w ∈ written, w.1 = r → ∃ x, P x ∧ x.1.covers w.2 = true) :
    ∃ xs : List (Place × σ.Ty), (∀ x ∈ xs, P x) ∧ ∀ w ∈ written, w.1 = r → ∃ x ∈ xs, x.1.covers w.2 = true := by
  induction written with
  | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | cons w ws ih =>
    obtain ⟨xs, all, over⟩ := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    by_cases mine : w.1 = r
    · obtain ⟨x, hx, cover⟩ := each w List.mem_cons_self mine
      refine ⟨x :: xs, fun y hy => ?_, fun y hy eq => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact all y hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, cover⟩
        · obtain ⟨z, hz, cover⟩ := over y hy eq
          exact ⟨z, List.mem_cons_of_mem _ hz, cover⟩
    · refine ⟨xs, all, fun y hy eq => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd eq mine
      · exact over y hy eq

/-! ## A binding -/

variable {st : State σ} {a a' : ArrivalAt σ} {r ver : String} {ty : σ.Ty} {written : List (String × Place)}
  {xs : List (Place × σ.Ty)}

/-- A binding holds a value of its type after a call where it did before, the parts the call
wrote in it hold values of their types, and steps of types lead to those parts. -/
theorem ordinary_typed (laws : StateLaws σ) {p : Place} (none_ : st.formal? r = none) (hp : a.place r = some p)
    (hty : st.tyOf ver = some ty) (place : a'.place = a.place)
    (before : ∀ c, a.store.get? p = some c → typedHeld σ c ty = true) (parts : ∀ x ∈ xs, Part a.store a'.store x)
    (led : ∀ x ∈ xs, ∃ q, x.1 = p.below q ∧ TypeLeads σ (tagsAt a.store p) ty q x.2)
    (over : ∀ w ∈ written, w.2.overlaps p = true → ∃ x ∈ xs, x.1.covers w.2 = true)
    (quiet : ∀ z, (∀ w ∈ written, w.2.covers z = false) → SameShape a.store a'.store z) : RootTyped st a' r ver := by
  unfold RootTyped
  rw [none_]
  intro p' h ty' hp' hg hty'
  rw [place, hp] at hp'
  obtain rfl := Option.some.inj hp'
  obtain rfl := Option.some.inj (hty.symm.trans hty')
  obtain ⟨s', new⟩ := replaced laws xs parts
  have now : s'.get? p = a'.store.get? p := by
    refine PlaceFrame.lookup_of_shapes fun z below => ?_
    by_cases hit : ∃ x ∈ xs, x.1.covers z = true
    · obtain ⟨x, hx, cover⟩ := hit
      exact congrArg (Option.map Held.shape) (new.under x hx z cover)
    · refine (new.beside z fun x hx => Bool.eq_false_iff.2 fun e => hit ⟨x, hx, e⟩).trans
        (quiet z fun w hw => Bool.eq_false_iff.2 fun cover => hit ?_)
      obtain ⟨x, hx, above⟩ := over w hw (meets cover below)
      exact ⟨x, hx, ov_covers_trans above cover⟩
  cases old : ownedAt a.store p with
  | some w =>
    have get := owned_of_some ((ownedAt_eq a.store p).symm.trans old)
    obtain ⟨b, at_, typed⟩ := new.typed p ty w old (typed_of_typedHeld (before _ get)) fun x hx _ => led x hx
    rw [ownedAt_eq, now, hg] at at_
    obtain rfl := Option.some.inj (owned_of_some at_)
    exact typedHeld_of_typed laws typed
  | none =>
    have empty : ∀ x, x ∉ xs := by
      intro x hx
      obtain ⟨q, eq, _⟩ := led x hx
      obtain ⟨c, there⟩ := (parts x hx).before
      have some_ : ownedAt a.store ⟨p.root, p.path ++ q⟩ = some c := by
        rw [show (⟨p.root, p.path ++ q⟩ : Place) = x.1 from eq.symm, ownedAt_eq, there]
        rfl
      rw [ownedAt_suffix, old] at some_
      cases some_
    have same : s'.get? p = a.store.get? p :=
      PlaceFrame.lookup_of_shapes fun z _ => new.beside z fun x hx => absurd hx (empty x)
    exact before h (same.symm.trans (now.trans hg))

/-! ## A parameter's referent -/

/-- The places a captured reference selects are apart, so one that meets another is it. -/
private theorem same_selected {c : Held} {mode : Option RangeMode} {entry : Store} {p : Place}
    (cap : captureTyped σ ty mode entry p c = true) {u u' : Place × σ.Ty} (hu : u ∈ c.typedPlaces ty)
    (hu' : u' ∈ c.typedPlaces ty) (meet : u'.1.overlaps u.1 = true) : u' = u := by
  cases c with
  | owned x => exact (List.not_mem_nil (show u ∈ ([] : List (Place × σ.Ty)) from hu)).elim
  | ref z ks => exact (List.mem_singleton.1 hu').trans (List.mem_singleton.1 hu).symm
  | range b es ks =>
    have apart : placesApart es = true := by
      simp only [captureTyped, Bool.and_eq_true] at cap
      exact cap.1.1.2
    obtain ⟨el, hel, mem⟩ := List.mem_flatMap.1 hu
    obtain ⟨el', hel', mem'⟩ := List.mem_flatMap.1 hu'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 mem'
    rw [Option.mem_toList] at hel hel'
    obtain rfl := Option.some.inj (hel.symm.trans hel')
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he'
    by_cases eq : j = i
    · subst eq
      rw [Option.some.inj (hi.symm.trans hj)]
    · exact absurd ((placesApart_get apart hj hi eq).symm.trans meet) Bool.false_ne_true

/-- Of values that have their types, a region of a parameter shows typed parts, whatever
they were before. -/
private theorem shown_typed (laws : StateLaws σ) {c : Held} {idx : String → Option Int} {o : ObservationPath}
    (there : ReferentThere σ s ty c)
    (still : ∀ u ∈ c.typedPlaces ty, ∀ w, ownedAt s u.1 = some w → σ.typed w u.2 = true →
      ∃ b, ownedAt t u.1 = some b ∧ σ.typed b u.2 = true)
    (sel : Selecting σ idx o ty)
    (before : ∀ x ∈ observePath σ idx o [] ty (captureContents s c) (isRange c), x.typed = true) :
    ∀ x ∈ observePath σ idx o [] ty (captureContents t c) (isRange c),
      (captureContents t c).all (·.unmapped x.path) = true ∧ x.typed = true := by
  obtain ⟨w, content, there⟩ := there
  cases c with
  | owned x => exact nomatch (show (none : Option Owned) = some w from content)
  | ref z ks =>
    obtain ⟨w', at_, typed⟩ := still (z, ty) (List.mem_singleton.2 rfl) w content (typed_of_typedHeld there)
    have now : captureContents t (.ref z ks) = some w' := at_
    rw [now]
    intro y hy
    refine ⟨OrdinaryParents.whole laws _ w' o [] ty w' rfl (by simp [Owned.at?]) typed y hy, ?_⟩
    exact whole_typed laws _ o [] ty (some w') sel (fun _ e => by cases e; exact typed) (fun e => nomatch e) y hy
  | range b es ks =>
    obtain ⟨_, _, el, he, each⟩ := there
    have elems : ∀ i < (projectRange t es).partCount,
        ∃ x, (projectRange t es).at? [i] = some x ∧ σ.typed x el = true := by
      intro i hi
      rw [projectRange_count] at hi
      rw [projectRange_get, List.getElem?_eq_getElem hi, Option.bind_some]
      obtain ⟨x, at_, typed⟩ := each es[i] (List.getElem_mem hi)
      refine still (es[i], el) (List.mem_flatMap.2 ⟨el, ?_, List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩⟩) x at_
        (typed_of_typedHeld typed)
      rw [he]
      exact List.mem_singleton.2 rfl
    intro y hy
    exact ⟨OrdinaryParents.projected laws _ (o := o) he (b := projectRange t es) elems
        (by simp [projectRange]) y hy,
      run_typed laws _ he (a := projectRange s es) (b := projectRange t es)
        (by rw [projectRange_count, projectRange_count]) elems sel before y hy⟩

/-- An observed part is alike in two stores that agree at the places it reads. -/
private theorem alike_of_same {c : Held} {part : ObservedPart} {z : Place} (hz : placeOf c part.path = some z)
    (up : ∀ y, y <+: part.path → (part.lookup.isSome = true → y ≠ part.path) → ∀ z', placeOf c y = some z' →
      (ownedAt s z').map Owned.shape = (ownedAt t z').map Owned.shape)
    (value : part.lookup = none → part.prefixOnly = false → ownedAt s z = ownedAt t z)
    (length : ∀ i b, part.lookup = some (i, b) → lengthAdmits (ownedAt s z) i = lengthAdmits (ownedAt t z) i) :
    Alike (captureContents s c) (captureContents t c) part := by
  refine ⟨fun y hy hn => ?_, fun hl hp => ?_, fun i b hl => ?_⟩
  · cases hx : placeOf c y with
    | none => exact shape_placeless s t hx
    | some z' =>
      unfold Kernel.shapeAt
      rw [content_placeOf s hx, content_placeOf t hx]
      exact up y hy hn z' hx
  · rw [content_placeOf s hz, content_placeOf t hz]
    exact value hl hp
  · rw [content_placeOf s hz, content_placeOf t hz]
    exact length i b hl

/-- What the state observes of a parameter's referent is typed after a call where it was
before: the parts written through this root hold values of their types, and the places
written through others lie apart from what is observed. -/
theorem formal_typed (laws : StateLaws σ) {d : FormalReads} {c : Held} {entry : Store} {p : Place}
    (hd : st.formal? r = some d) (mem : (r, ver) ∈ st.roots) (cap : a.capture d = some c)
    (hty : st.tyOf ver = some ty) (same : a.sameBut a') (captured : captureTyped σ ty d.mode entry p c = true)
    (before : RootTyped st a r ver) (there : ReferentThere σ a.store ty c)
    (sel : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false,
      Selecting σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o ty)
    (parts : ∀ x ∈ xs, Part a.store a'.store x)
    (led : ∀ x ∈ xs, ∃ u ∈ c.typedPlaces ty, ∃ q, x.1 = u.1.below q ∧ TypeLeads σ (tagsAt a.store u.1) u.2 q x.2)
    (over : ∀ w ∈ written, w.1 = r → ∃ x ∈ xs, x.1.covers w.2 = true)
    (quiet : ∀ z, (∀ w ∈ written, w.2.covers z = false) → SameShape a.store a'.store z)
    (separate : ∀ x ∈ written, ∀ y ∈ written, y.2.covers x.2 = true → y.1 = x.1)
    (kept : lookupsKept st a a' written = true)
    (apart : ∀ w ∈ written, w.1 ≠ r → PhysicalApart st a' w.1 w.2) : RootTyped st a' r ver := by
  have cap' : a'.capture d = some c := by
    unfold ArrivalAt.capture at cap ⊢
    rw [same.1, same.2.1]
    exact cap
  have inputs : a'.inputs d = a.inputs d := by
    unfold ArrivalAt.inputs
    rw [same.1, same.2.1]
  obtain ⟨s', new⟩ := replaced laws xs parts
  -- The two stores differ only where the call wrote through another root.
  have near : ∀ z, (∀ w ∈ written, w.1 ≠ r → w.2.covers z = false) → SameShape s' a'.store z := by
    intro z off
    by_cases hit : ∃ x ∈ xs, x.1.covers z = true
    · obtain ⟨x, hx, cover⟩ := hit
      exact congrArg (Option.map Held.shape) (new.under x hx z cover)
    · refine (new.beside z fun x hx => Bool.eq_false_iff.2 fun e => hit ⟨x, hx, e⟩).trans (quiet z fun w hw => ?_)
      by_cases mine : w.1 = r
      · refine Bool.eq_false_iff.2 fun cover => hit ?_
        obtain ⟨x, hx, above⟩ := over w hw mine
        exact ⟨x, hx, ov_covers_trans above cover⟩
      · exact off w hw mine
  have still : ∀ u ∈ c.typedPlaces ty, ∀ w, ownedAt a.store u.1 = some w → σ.typed w u.2 = true →
      ∃ b, ownedAt s' u.1 = some b ∧ σ.typed b u.2 = true := by
    intro u hu w at_ fit
    refine new.typed u.1 u.2 w at_ fit fun x hx meet => ?_
    obtain ⟨u', hu', q, eq, way⟩ := led x hx
    have one : u' = u := by
      refine same_selected captured hu hu' ?_
      rw [eq] at meet
      rcases overlaps_iff.1 meet with over | over
      · exact overlaps_iff.2 (.inl (ov_covers_trans (below_covers u'.1 q) over))
      · exact meets (below_covers u'.1 q) over
    subst one
    exact ⟨q, eq, way⟩
  unfold RootTyped at before ⊢
  rw [hd] at before ⊢
  dsimp only at before ⊢
  obtain ⟨c₁, ty₁, cap₁, hty₁, _, before⟩ := before
  obtain rfl := Option.some.inj (cap.symm.trans cap₁)
  obtain rfl := Option.some.inj (hty.symm.trans hty₁)
  refine ⟨c, ty, cap', hty, ?_⟩
  suffices all : ∀ y ∈ observed st d (a'.inputs d) a'.entry ty (captureContents a'.store c),
      (captureContents a'.store c).all (·.unmapped y.path) = true ∧ y.typed = true from
    ⟨ordinaryParents_iff.mpr fun ps mem y hy => (all y (List.mem_flatten.mpr ⟨ps, mem, hy⟩)).1,
      fun y hy => (all y hy).2⟩
  intro y hy
  rw [inputs, same.1] at hy
  unfold observed observedEach at hy before
  obtain ⟨ps, hps, hy⟩ := List.mem_flatten.1 hy
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hps
  have mode : isRange c = d.mode.isSome := capture_mode captured
  have eq := region_alike laws captured (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o
    (A := captureContents a'.store c) (B := captureContents s' c) (fun b es ks he => by
      subst he
      exact ⟨_, _, rfl, rfl, by
        show some (false, 0, (projectSlots a'.store es).length) = some (false, 0, (projectSlots s' es).length)
        rw [projectSlots_length, projectSlots_length], rfl, projectRange_count _ _⟩) fun part hpart z hz => by
      have seen : part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store c) :=
        List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hpart⟩
      cases hl : part.lookup with
      | none =>
        have away : ∀ w ∈ written, w.1 ≠ r → PartApart w.2 z part := by
          intro w hw ne
          refine (apart w hw ne).formal mem ne hd cap' hty part ?_ z hz hl
          rw [inputs, same.1]
          exact seen
        refine alike_of_same hz (fun y hy _ z' hx => ?_) (fun _ whole => ?_) fun i b e => ?_
        · refine (near z' fun w hw ne => Bool.eq_false_iff.2 fun cover => ?_).shape.symm
          exact Bool.false_ne_true ((partApart_covers (away w hw ne)).symm.trans
            (ov_covers_trans cover (placeOf_mono hx hz hy)))
        · rw [ownedAt_eq, ownedAt_eq]
          refine congrArg ownedOf (PlaceFrame.lookup_of_shapes fun z' below => ?_)
          refine (near z' fun w hw ne => Bool.eq_false_iff.2 fun cover => ?_).symm
          exact Bool.false_ne_true ((partApart_overlaps (away w hw ne) whole).symm.trans (meets cover below))
        · rw [hl] at e
          cases e
      | some k =>
        have looked : part.lookup.isSome = true := by
          rw [hl]
          rfl
        rcases lookup_kept kept mem hd cap hty seen hz looked with ⟨y, hy, cover⟩ | ⟨alike, _⟩
        · -- The length is written through this root.
          have up : ∀ z', z'.covers z = true → SameShape s' a'.store z' := by
            intro z' above
            refine near z' fun w hw ne => Bool.eq_false_iff.2 fun over => ne ?_
            rcases overlaps_iff.1 (meets (ov_covers_trans over above) cover) with h | h
            · exact separate (r, y) hy w hw h
            · exact (separate w hw (r, y) hy h).symm
          refine alike_of_same hz (fun y hy _ z' hx => (up z' (placeOf_mono hx hz hy)).shape.symm) (fun e => ?_)
            fun i _ _ => ((up z (covers_self z)).admits i).symm
          rw [hl] at e
          cases e
        · -- No length the call wrote changes what is looked up.
          refine alike_of_same hz (fun y hy hn z' hx => ?_) (fun e => ?_) fun i b e => ?_
          · by_cases hit : ∃ x ∈ xs, x.1.covers z' = true
            · obtain ⟨x, hx, cover⟩ := hit
              rw [ownedAt_eq, ownedAt_eq, new.under x hx z' cover]
            · have old := alike.1 y hy hn
              unfold Kernel.shapeAt at old
              rw [content_placeOf a.store hx, content_placeOf a'.store hx] at old
              exact old.symm.trans (new.beside z' fun x hx => Bool.eq_false_iff.2 fun e => hit ⟨x, hx, e⟩).shape.symm
          · rw [hl] at e
            cases e
          · by_cases hit : ∃ x ∈ xs, x.1.covers z = true
            · obtain ⟨x, hx, cover⟩ := hit
              rw [ownedAt_eq, ownedAt_eq, new.under x hx z cover]
            · have old := alike.2.2 i b e
              rw [content_placeOf a.store hz, content_placeOf a'.store hz] at old
              exact old.symm.trans
                ((new.beside z fun x hx => Bool.eq_false_iff.2 fun e => hit ⟨x, hx, e⟩).admits i).symm
  have parents : ordinaryParents (captureContents a'.store c) [[y]] =
      ordinaryParents (captureContents s' c) [[y]] := by
    refine ordinaryParents_store fun ps hp item hi z hz q cov ne => ?_
    obtain rfl := List.mem_singleton.mp hp
    have ident : item = y := List.mem_singleton.mp hi
    subst item
    rw [physical_placeOf] at hz
    have seen : y ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store c) :=
      List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hy⟩
    cases hl : y.lookup with
    | none =>
      refine (near q fun w hw diff => Bool.eq_false_iff.mpr fun over => ?_).ordinary.symm
      have away := (apart w hw diff).formal mem diff hd cap' hty y
        (by rw [inputs, same.1]; exact seen) z hz hl
      exact Bool.false_ne_true ((partApart_covers away).symm.trans (ov_covers_trans over cov))
    | some k =>
      rcases lookup_kept kept mem hd cap hty seen hz (by rw [hl]; rfl) with ⟨u, hu, cover⟩ | lookup
      · refine (near q fun w hw diff => Bool.eq_false_iff.mpr fun over => diff ?_).ordinary.symm
        rcases overlaps_iff.1 (meets (ov_covers_trans over cov) cover) with h | h
        · exact separate (r, u) hu w hw h
        · exact (separate w hw (r, u) hu h).symm
      · by_cases hit : ∃ x ∈ xs, x.1.covers q = true
        · obtain ⟨x, hx, hq⟩ := hit
          rw [ownedAt_eq, ownedAt_eq, new.under x hx q hq]
        exact (lookupParents_iff.mp lookup.2 q cov ne).trans
          (new.beside q fun x hx => Bool.eq_false_iff.mpr fun e => hit ⟨x, hx, e⟩).ordinary.symm
  have one (a : Option Owned) : ordinaryParents a [[y]] = a.all (·.unmapped y.path) := by
    cases a <;> simp [ordinaryParents]
  rw [one, one] at parents
  rw [parents]
  rw [← eq, ← mode] at hy
  refine shown_typed laws there still (sel o ho) (fun x hx => ?_) y hy
  rw [mode] at hx
  exact before x (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hx⟩)

end Kernel.DescribeProof.Returns
