module

public import Whitefoot.StateProof.Header.Observed
public import Whitefoot.DescribeProof.Returns.Physical
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.StateCallsAgree
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Untouched
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Extend.Call

/-! # Resolution of ordinary writes and conversion to row places -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)} {x : String × RowRegion} {s : Store}

/-- Agreement on the places observed in the physical capture transfers
its successful resolution, including a successful empty list, to the version. -/
theorem places_of_alike (laws : StateLaws σ) {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (typed : captureTyped σ ty mode s p h = true) (row : RowRegion) (idx : String → Option Int)
    {actual target : Owned} {ps : List Place}
    (physical : row.places σ idx ty h (some actual) = some ps)
    (count : ∀ b es ks, h = .range b es ks → actual.shape = target.shape ∧
      actual.shape.isSome = true ∧ actual.partCount = es.length)
    (alike : ∀ part ∈ row.parts σ idx ty (some actual) mode.isSome,
      ∀ z, physicalObservation h part = some z → Alike (some actual) (some target) part) :
    row.places σ idx ty h (some target) = some ps := by
  have parts : row.parts σ idx ty (some target) mode.isSome = row.parts σ idx ty (some actual) mode.isSome :=
    region_alike laws typed idx (row.region fun t => match t with | .name x => idx x | _ => none)
      (A := some actual) (B := some target)
      (fun b es ks eq => ⟨actual, target, rfl, rfl, count b es ks eq⟩)
      (fun part mem z at_ => alike part mem z ((physical_placeOf h part).trans at_))
  rw [← Writes.capture_mode typed] at parts
  rw [← physical]
  unfold RowRegion.places
  cases h <;> dsimp only [Writes.isRange] at parts ⊢ <;> rw [parts]

/-- Transfer the room for the last slot from the physical aggregate to
the version. There need not yet be a value in the slot. -/
theorem writes_alike {version stored : Owned} {q : Path}
    (physical : StateProof.CallWrites.Takes stored stored q)
    (shapes : ∀ y : Path, y <+: q → y ≠ q → shapeAt (some version) y = shapeAt (some stored) y) :
    writesAlike version stored q = true := by
  refine StateProof.CallWrites.Takes.alike ⟨fun y hy ne => ?_, fun ne => ?_⟩
  · rw [shapes y hy ne]
    exact physical.above y hy ne
  obtain ⟨p, i, rfl⟩ := snoc_of_ne ne
  have shorter : p ≠ p ++ [i] := by
    intro eq
    have := congrArg List.length eq
    simp at this
  have same := shapes p (List.prefix_append _ _) shorter
  have agg := (physical.above p (List.prefix_append _ _) shorter).2
  obtain ⟨a, found, slot⟩ := (setAt_isSome p stored i none).mp (physical.part ne)
  rw [shapeAt_some, found, Option.map_some] at agg
  rw [shapeAt_some, shapeAt_some, found, Option.map_some] at same
  obtain ⟨b, at_, shape⟩ := Option.map_eq_some_iff.mp same
  exact (setAt_isSome p version i none).mpr ⟨b, at_, setAt_shaped shape.symm agg slot⟩

private theorem checked {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := by
  simp [guard, h]

/-- Assemble the physical and version lookups of a row. Use the
captured positions for both, including when the selection is empty. -/
theorem resolve_write {t : RefTarget} {h : Held} {ty : σ.Ty} {w stored target : Owned} {ps : List Place}
    (only : chosenTargets st v x = [t])
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (ver : (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some w)
    (data : (st.rangeSource t.root x.1).stored (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) s = some stored)
    (select : (st.rangeSource t.root x.1).selected (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) h w = some target)
    (places :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty h (captureContents s h) = some ps ∧ x.2.places σ idx ty h (some target) = some ps)
    (within : heldWithin σ st v t x.1 = true)
    (room : ∀ z ∈ ps, ∃ q, pathOf st v t.root x.1 z = some q ∧ StateProof.CallWrites.Takes stored stored q ∧
      ∀ y : Path, y <+: q → y ≠ q → shapeAt (some w) y = shapeAt (some stored) y) :
    rowPlaces σ st v s x.1 t x.2 = some ps := by
  have mem : t ∈ chosenTargets st v x := by rw [only]; exact List.mem_cons_self
  have chosen := (List.mem_filter.mp mem).2
  have ok : (ps.all fun z => (pathOf st v t.root x.1 z).any (writesAlike w stored)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨q, at_, physical, shapes⟩ := room z hz
    rw [at_]
    exact writes_alike physical shapes
  unfold rowPlaces
  dsimp only
  refine Option.bind_eq_some_iff.mpr ⟨(), checked chosen, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨h, held, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨ty, type, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨w, ver, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨stored, data, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨target, select, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨ps, places.1, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(), checked places.2, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(), checked ok, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨(), checked within, rfl⟩

/-- A write below the capture uses the shape of each ancestor of the
capture and then the path selected by the row. The last slot may be
empty, including when it is the next slot of a window. -/
theorem takes_through {w a : Owned} {r tail : Path} (part : w.at? r = some a)
    (above : ∀ y : Path, y <+: r → y ≠ r → (shapeAt (some w) y).join.isSome = true)
    (below : StateProof.CallWrites.Takes a a tail) : StateProof.CallWrites.Takes w w (r ++ tail) := by
  constructor
  · intro y hy ne
    refine ⟨rfl, ?_⟩
    by_cases under : r <+: y
    · obtain ⟨u, rfl⟩ := under
      have sub := (List.prefix_append_right_inj r).1 hy
      have present := (below.above u sub (fun eq => ne (by rw [eq]))).2
      rw [shapeAt_some, rel_at?_append, part]
      exact present
    · exact above y ((List.prefix_or_prefix_of_prefix hy (List.prefix_append r tail)).resolve_right under)
        (fun eq => under (by rw [eq]; exact List.prefix_refl _))
  · intro ne
    by_cases empty : tail = []
    · subst tail
      rw [List.append_nil] at ne ⊢
      exact setAt_of_at ne part
    exact setAt_below part (below.part empty)

/-- A strict ancestor with a descendant is either an aggregate or a
map. In version coordinates the location check excludes the latter. -/
theorem shapes_of_unmapped {w a : Owned} {r : Path}
    (part : w.at? r = some a) (clear : w.unmapped r = true) :
    ∀ y : Path, y <+: r → y ≠ r → (shapeAt (some w) y).join.isSome = true := by
  rintro y ⟨tail, rfl⟩ ne
  cases tail with
  | nil => exact absurd (List.append_nil y).symm ne
  | cons i rest =>
    have notMap := unmapped_iff.mp clear y (i :: rest) rfl (List.cons_ne_nil _ _)
    rw [rel_at?_append] at part
    obtain ⟨b, found, step⟩ := Option.bind_eq_some_iff.mp part
    rw [shapeAt_some, found]
    cases b with
    | agg => rfl
    | keyed m => exact absurd found (notMap m)
    | _ => cases step

theorem within_unmapped {src : RangeSource} {p : Place} {h : Held} {r : Path}
    {base : Option Place} {parent : Option Held} {ty refTy : Option σ.Ty} {w : Owned}
    (locs : src.locs ≠ []) (member : p ∈ heldPlaces h) (path : src.versionPath base parent p = some r)
    (within : src.within σ base parent (some h) refTy ty (some w) = true) :
    w.unmapped r = true := by
  have nonempty : src.locs.isEmpty = false := by
    cases h : src.locs with
    | nil => exact absurd h locs
    | cons => rfl
  rw [RangeSource.within, nonempty, Bool.false_or, Option.any_some] at within
  have check := (Bool.and_eq_true_iff.1 (List.all_eq_true.mp within p member)).2
  rw [path] at check
  exact check

/-- Recover the typed root and the actual walk even when the argument
has no saved locations. -/
theorem plain_walk {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {q : Place} {ks : List Place} {actual : Owned}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (plain : t.capture = .plain) (target : targetAt σ st v a.store t (.ref q ks) ty = true)
    (here : ownedAt a.store q = some actual) :
    ∃ p ver baseTy w r el, v.place t.root = some p ∧ st.rootVer t.root = some ver ∧
      st.projectionOf t.root = none ∧ ownedAt a.store p = some w ∧ q = ⟨p.root, p.path ++ r⟩ ∧
      walkPath σ (contentIndex (evalAll σ v st)) w baseTy t.path = some (r, el) ∧
      w.at? r = some actual ∧ contentValue (evalAll σ v st) ver = some w ∧ σ.typed w baseTy = true := by
  obtain ⟨p, ver, baseTy, hp, root, _, tp, src⟩ := sourceAt_of_targetAt
    (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf) target
    (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have proj : st.projectionOf t.root = none := by
    unfold State.projectionOf
    rw [ordinary]
    rfl
  have selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) baseTy (.ref p) t.path = some q := by
    rcases src with ⟨_, _, parent, par, sel⟩ | ⟨saved, _⟩ | ⟨_, other, _⟩ | ⟨_, _, _, _, elem, _⟩
    · rw [proj, parentIn] at par
      cases par
      exact sel
    · rw [plain] at saved
      cases saved
    · exact absurd plain other
    · rw [plain] at elem
      cases elem
  obtain ⟨w, r, _, stored, rfl, walk, part⟩ := selected_ref selected here
  obtain ⟨b, hb, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
  change a.place t.root = some b at hb
  rw [← cover.2.1, hp] at hb
  cases hb
  change RootAgreement st _ _ _ t.root ver p at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  have value : contentValue (evalAll σ v st) ver = some w := by
    unfold contentValue
    rw [← agree.1]
    exact stored
  have typed := agree.2.1 _ _ (ownedAt_get stored) tp
  exact ⟨p, ver, baseTy, w, r, _, hp, root, proj, stored, rfl, walk, part, value,
    (Bool.and_eq_true_iff.mp typed).2⟩

private theorem ref_parts {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {q p : Place} {ks ps : List Place} {actual w : Owned} {ver : String} {r : Path}
    (hp : v.place t.root = some p) (root : st.rootVer t.root = some ver)
    (projection : (st.rangeSource t.root x.1).projection = none)
    (stored : ownedAt a.store p = some w) (value : contentValue (evalAll σ v st) ver = some w)
    (loc : q = ⟨p.root, p.path ++ r⟩) (part : w.at? r = some actual) (clear : w.unmapped r = true)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.ref q ks) (some actual) = some ps)
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true)
    (below : ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes actual actual tail) :
    WriteParts st v a.store x t (.ref q ks) ty actual := by
  subst q
  have shapes := shapes_of_unmapped part clear
  refine ⟨w, w, actual, ps, ?_, ?_, ?_, physical, physical, within, ?_⟩
  · rw [root]
    exact value
  · rw [RangeSource.stored, projection, hp]
    exact stored
  · rw [RangeSource.selected, hp, versionPath_plain projection]
    exact part
  · intro z hz
    obtain ⟨tail, rfl, takes⟩ := below z hz
    refine ⟨r ++ tail, ?_, takes_through part shapes takes, fun _ _ _ => rfl⟩
    change pathOf st v t.root x.1 ⟨p.root, (p.path ++ r) ++ tail⟩ = some (r ++ tail)
    rw [List.append_assoc, pathOf, hp, versionPath_plain projection]

/-- For a plain capture from an ordinary root, the physical walk
also selects the version's value. Only the physical row needs to be
resolved, even if the argument points inside the root. -/
theorem WriteParts.plain {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {q : Place} {ks : List Place} {actual : Owned} {ps : List Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.ref q ks))
    (plain : t.capture = .plain) (target : targetAt σ st v a.store t (.ref q ks) ty = true)
    (here : ownedAt a.store q = some actual)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.ref q ks) (some actual) = some ps)
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true)
    (above : (st.writeSource (st.locationsOf t) t.root x.1).locs = [] → t.path ≠ [] →
      ∀ p w r, v.place t.root = some p → ownedAt a.store p = some w → q = ⟨p.root, p.path ++ r⟩ → w.unmapped r = true)
    (below : ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes actual actual tail) :
    WriteParts st v a.store x t (.ref q ks) ty actual := by
  obtain ⟨p, ver, _, w, r, _, hp, root, proj, stored, rfl, walk, part, value, _⟩ :=
    plain_walk cover ordinary plain target here
  have projection : (st.rangeSource t.root x.1).projection = none := proj
  have clear : w.unmapped r = true := by
    by_cases empty : t.path = []
    · rw [empty, walkPath] at walk
      cases walk
      rfl
    let src := st.writeSource (st.locationsOf t) t.root x.1
    by_cases noLoc : src.locs = []
    · exact above noLoc empty p w r hp stored rfl
    have ok := within noLoc
    change contentIn (evalAll σ v st) src.ref = _ at held
    dsimp only [heldWithin] at ok
    replace ok := (Bool.and_eq_true_iff.1 ok).2
    rw [root, Option.any_some, hp, value] at ok
    change src.within σ (some p) _ (contentIn (evalAll σ v st) src.ref) _ _ (some w) = true at ok
    rw [held] at ok
    exact within_unmapped (h := .ref _ ks) noLoc List.mem_cons_self (versionPath_plain (src := src) proj p _ r) ok
  exact ref_parts hp root projection stored value rfl part clear physical within below

/-- A named reference supplies its own version path, including when
the capture was saved or selected from a range. -/
theorem WriteParts.ref_ordinary {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {q : Place} {ks : List Place} {actual : Owned} {ps : List Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.ref q ks))
    (here : ownedAt a.store q = some actual)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.ref q ks) (some actual) = some ps)
    (locs : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (within : heldWithin σ st v t x.1 = true)
    (below : ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes actual actual tail) :
    WriteParts st v a.store x t (.ref q ks) ty actual := by
  let src := st.writeSource (st.locationsOf t) t.root x.1
  have proj : src.projection = none := by
    change st.projectionOf t.root = none
    unfold State.projectionOf
    rw [ordinary]
    rfl
  have ok := within
  dsimp only [heldWithin] at ok
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨ver, root, check⟩ := (Option.any_eq_true _ _).1 ok
  obtain ⟨p, hp, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
  change a.place t.root = some p at hp
  rw [← cover.2.1] at hp
  change RootAgreement st _ _ _ t.root ver p at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  change src.within σ (v.place t.root) _ (contentIn (evalAll σ v st) src.ref) _ _
    (contentValue (evalAll σ v st) ver) = true at check
  change contentIn (evalAll σ v st) src.ref = _ at held
  rw [hp, held] at check
  have nonempty : src.locs.isEmpty = false := by
    cases h : src.locs with
    | nil => exact absurd h locs
    | cons => rfl
  have path : ∃ r, q = ⟨p.root, p.path ++ r⟩ := by
    rw [RangeSource.within, nonempty, Bool.false_or, Option.any_some] at check
    have one := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check q List.mem_cons_self)).1
    obtain ⟨_, _, named⟩ := List.any_eq_true.mp one
    have placed := (Bool.and_eq_true_iff.mp named).2
    unfold RangeSource.placed at placed
    cases h : src.versionPath (some p) (src.projection.bind (contentIn (evalAll σ v st))) q with
    | none => rw [h] at placed; cases placed
    | some r =>
      have lands := versionPath_lands h
      rw [proj] at lands
      obtain ⟨_, same, loc⟩ := lands
      cases same
      exact ⟨r, loc⟩
  obtain ⟨r, rfl⟩ := path
  obtain ⟨w, stored, part⟩ := Option.bind_eq_some_iff.mp ((ownedAt_suffix a.store p r).symm.trans here)
  have value : contentValue (evalAll σ v st) ver = some w := by
    unfold contentValue
    rw [← agree.1]
    exact stored
  rw [value] at check
  have clear := within_unmapped (src := src) (h := .ref _ ks) locs List.mem_cons_self
    (versionPath_plain (src := src) proj p _ r) check
  exact ref_parts hp root proj stored value rfl part clear physical (fun _ => within) below

/-- Strip the ordinal of the temporary projection. In particular, if a
slot under the element is vacant, its replacement succeeds in the element. -/
theorem takes_element {w a : Owned} {i : Nat} {tail : Path}
    (part : w.at? [i] = some a) (takes : StateProof.CallWrites.Takes w w (i :: tail)) : StateProof.CallWrites.Takes a a tail := by
  constructor
  · intro y pre ne
    have h := (takes.above ([i] ++ y) ((List.prefix_append_right_inj [i]).2 pre)
      (fun eq => ne (List.cons.inj eq).2)).2
    rw [shapeAt_some, rel_at?_append, part] at h
    exact ⟨rfl, h⟩
  · intro ne
    cases tail with
    | nil => exact absurd rfl ne
    | cons k ks =>
      obtain ⟨_, set⟩ := Option.isSome_iff_exists.mp (takes.part (List.cons_ne_nil _ _))
      obtain ⟨_, child, here, changed, _⟩ := StateProof.setAt_cons set
      cases Option.some.inj (part.symm.trans here)
      exact Option.isSome_iff_exists.mpr ⟨child, changed⟩

/-- A range with no projection still requires its base to be stored,
even when it captures no elements. -/
theorem range_base {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {b : RunBase} {es ks : List Place}
    (proj : st.projectionOf t.root = none)
    (target : targetAt σ st v a.store t (.range b es ks) ty = true) :
    ∃ p ver w, v.place t.root = some p ∧ st.rootVer t.root = some ver ∧
      ownedAt a.store p = some w ∧ ∀ q ∈ es, ∃ r, q = ⟨p.root, p.path ++ r⟩ := by
  obtain ⟨p, ver, baseTy, hp, root, _, _, src⟩ := sourceAt_of_targetAt
    (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf) target
    (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨_, _, _, parent, par, ⟨q, known, covers⟩, held, each⟩ := src
  obtain ⟨u, found⟩ := held (.inr proj)
  rw [proj, parentIn] at par
  cases par
  obtain ⟨m, eq⟩ := covers_split covers
  rw [eq] at found
  obtain ⟨_, here, _⟩ := Option.bind_eq_some_iff.mp ((ownedAt_suffix a.store q m).symm.trans found)
  obtain ⟨w, r, _, stored, _, _, _⟩ := selected_ref known.selected here
  refine ⟨p, ver, w, hp, root, stored, ?_⟩
  intro z hz
  have inside := (each z hz).2 ""
  rw [proj] at inside
  obtain ⟨path, ok⟩ := Option.isSome_iff_exists.mp inside
  obtain ⟨_, same, loc⟩ := versionPath_lands ok
  cases same
  exact ⟨path, loc⟩

/-- An ordinary root has the store's value at evaluation. Find that
value even for an empty range, using the base of the capture. -/
private theorem range_root {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {b : RunBase} {es ks : List Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (target : targetAt σ st v a.store t (.range b es ks) ty = true) :
    ∃ p ver w, v.place t.root = some p ∧ st.rootVer t.root = some ver ∧
      st.projectionOf t.root = none ∧ ownedAt a.store p = some w ∧
      contentValue (evalAll σ v st) ver = some w ∧
      ∀ q ∈ es, ∃ r, q = ⟨p.root, p.path ++ r⟩ := by
  have proj : st.projectionOf t.root = none := by
    unfold State.projectionOf
    rw [ordinary]
    rfl
  obtain ⟨p, ver, w, hp, root, stored, each⟩ := range_base (a := a) proj target
  obtain ⟨base, hb, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
  change a.place t.root = some base at hb
  rw [← cover.2.1, hp] at hb
  cases hb
  change RootAgreement st _ _ _ t.root ver p at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  refine ⟨p, ver, w, hp, root, proj, stored, ?_, each⟩
  · unfold contentValue
    rw [← agree.1]
    exact stored

/-- Rebase a successful physical selection into the version of an
ordinary root. The original element lookup fixes the offset for a reslice. -/
theorem WriteParts.range_guarded {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {b : RunBase} {es ks ps : List Place} {mode : Option RangeMode} {base : Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.range b es ks))
    (target : targetAt σ st v a.store t (.range b es ks) ty = true)
    (typed : captureTyped σ ty mode a.store base (.range b es ks) = true)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.range b es ks) (some (projectRange a.store es)) = some ps)
    (locs : ∀ q ∈ es, (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true)
    (below : ∀ z ∈ ps, ∃ (i : Nat) (p : Place) (tail : Path), es[i]? = some p ∧ z = p.below tail ∧
      StateProof.CallWrites.Takes (projectRange a.store es) (projectRange a.store es) (i :: tail)) :
    WriteParts st v a.store x t (.range b es ks) ty (projectRange a.store es) := by
  obtain ⟨p, ver, w, hp, root, proj, stored, value, each⟩ := range_root cover ordinary target
  have projection : (st.rangeSource t.root x.1).projection = none := proj
  refine ⟨w, w, projectRange a.store es, ps, ?_, ?_, ?_, physical, physical, within, ?_⟩
  · rw [root]
    exact value
  · rw [RangeSource.stored, projection, hp]
    exact stored
  · rw [RangeSource.selected, hp]
    apply contents_of
    intro i q atIndex
    obtain ⟨r, rfl⟩ := each q (List.mem_of_getElem? atIndex)
    exact ⟨r, versionPath_plain projection p _ r, (PlacesAgree.owned_below stored r).symm⟩
  intro z hz
  obtain ⟨i, q, tail, atIndex, rfl, takes⟩ := below z hz
  have member : q ∈ es := List.mem_of_getElem? atIndex
  obtain ⟨child, found⟩ := EntryFrame.captured_present typed q member
  have here : ownedAt a.store q = some child := by simp only [ownedAt, found]
  have part : (projectRange a.store es).at? [i] = some child := by
    rw [PlacesAgree.run_part, atIndex, Option.bind_some, here]
  have nonempty := locs q member
  obtain ⟨r, rfl⟩ := each q member
  have atRoot := (PlacesAgree.owned_below stored r).symm.trans here
  let src := st.writeSource (st.locationsOf t) t.root x.1
  change contentIn (evalAll σ v st) src.ref = _ at held
  specialize within nonempty
  dsimp only [heldWithin] at within
  replace within := (Bool.and_eq_true_iff.mp within).2
  rw [root, Option.any_some, hp, value] at within
  change src.within σ (some p) _ (contentIn (evalAll σ v st) src.ref) _ _ (some w) = true at within
  rw [held] at within
  have clear := within_unmapped (src := src) (h := .range b es ks) nonempty member
    (versionPath_plain (src := src) proj p _ r) within
  refine ⟨r ++ tail, ?_, takes_through atRoot (shapes_of_unmapped atRoot clear)
    (takes_element part takes), fun _ _ _ => rfl⟩
  change pathOf st v t.root x.1 ⟨p.root, (p.path ++ r) ++ tail⟩ = some (r ++ tail)
  rw [List.append_assoc, pathOf, hp, versionPath_plain projection]

theorem WriteParts.range_ordinary {a : ArrivalAt σ} {t : RefTarget} {ty : σ.Ty}
    {b : RunBase} {es ks ps : List Place} {mode : Option RangeMode} {base : Place}
    (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.range b es ks))
    (target : targetAt σ st v a.store t (.range b es ks) ty = true)
    (typed : captureTyped σ ty mode a.store base (.range b es ks) = true)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ v st) z)).lookup y).join
      x.2.places σ idx ty (.range b es ks) (some (projectRange a.store es)) = some ps)
    (locs : ∀ q ∈ es, (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (within : heldWithin σ st v t x.1 = true)
    (below : ∀ z ∈ ps, ∃ (i : Nat) (p : Place) (tail : Path), es[i]? = some p ∧ z = p.below tail ∧
      StateProof.CallWrites.Takes (projectRange a.store es) (projectRange a.store es) (i :: tail)) :
    WriteParts st v a.store x t (.range b es ks) ty (projectRange a.store es) :=
  WriteParts.range_guarded cover ordinary held target typed physical locs (fun _ => within) below

/-- Writing the entire referent needs no layout or index evidence.
The capture check already types the only terminal observation. -/
theorem whole_places {q p : Place} {ks : List Place} {ty : σ.Ty} {mode : Option RangeMode}
    {actual : Owned} (idx : String → Option Int)
    (typed : captureTyped σ ty mode s p (.ref q ks) = true)
    (here : captureContents s (.ref q ks) = some actual) :
    RowRegion.places σ { path := [] } idx ty (.ref q ks) (some actual) = some [q] := by
  rw [captureTyped, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
  obtain ⟨⟨_, eq⟩, good⟩ := typed
  subst p
  change ownedAt s q = some actual at here
  rw [here, Option.any_some] at good
  have parts : RowRegion.parts σ { path := [] } idx ty (some actual) false =
      [{ path := [], value := some actual }] := by
    change observePath σ idx [] [] ty (some actual) false = _
    rw [observe_nil, Option.all_some, good]
  unfold RowRegion.places
  dsimp only
  rw [parts]
  change some [Place.mk q.root (q.path ++ [])] = some [q]
  rw [List.append_nil]

theorem ResolveParts.written {a : ArrivalAt σ} {p : Place} {mode : Option RangeMode}
    {t : RefTarget} {ty : σ.Ty} {h : Held} {actual : Owned}
    (parts : ResolveParts st v a.store x t h ty actual) (laws : StateLaws σ)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (cover : CoversUnder σ st a v) (target : targetAt σ st v a.store t h ty = true)
    (typed : captureTyped σ ty mode a.store p h = true) (here : captureContents a.store h = some actual) :
    WriteParts st v a.store x t h ty actual := by
  unfold ResolveParts at parts
  cases h with
  | ref q ks =>
    cases ordinary : st.formal? t.root with
    | some d => rw [ordinary] at parts; exact parts
    | none =>
      rw [ordinary] at parts
      cases plain : t.capture <;> rw [plain] at parts
      case plain =>
        obtain ⟨above, within, rest⟩ := parts
        by_cases whole : x.2 = { path := [] }
        · refine WriteParts.plain (ps := [q]) cover ordinary held plain target here ?_ within above ?_
          · rw [whole]
            exact whole_places _ typed here
          · intro z hz
            obtain rfl := List.mem_singleton.mp hz
            exact ⟨[], by simp, StateProof.CallWrites.Takes.whole _ _⟩
        have valid : typedHeld σ (.owned actual) ty = true := by
          rw [captureTyped, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at typed
          obtain ⟨⟨_, eq⟩, good⟩ := typed
          change ownedAt a.store q = some actual at here
          rw [eq, here, Option.any_some] at good
          exact good
        obtain ⟨ps, physical, below⟩ := (rest whole).places laws valid q ks
        exact WriteParts.plain cover ordinary held plain target here physical within above below
      all_goals exact parts
  | _ => exact parts

/-- A call writes through no reference to the length of selected entries. -/
theorem written_ordinary (formed : info.formedIn st = true) (mem : x ∈ callWrites σ info st.canon)
    {t : RefTarget} (only : chosenTargets st v x = [t]) : t.entriesLength = false := by
  obtain ⟨w, hw, act⟩ := List.mem_filterMap.mp mem
  have target : t ∈ st.targetsOf st.nodes.length x.1 :=
    (List.mem_filter.mp (show t ∈ chosenTargets st v x by rw [only]; exact List.mem_cons_self)).1
  obtain ⟨ref, row⟩ := x
  unfold CallInfo.formedIn at formed
  rw [Bool.and_eq_true] at formed
  have h := formed.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, writes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h := List.all_eq_true.1 writes w hw
  rw [act, Option.any_some] at h
  obtain ⟨_, _, each⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 h).2
  have writable := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 each).2 t target)).1
  simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 writable).1

theorem WriteParts.resolve {t : RefTarget} {h : Held} {ty : σ.Ty} {actual : Owned}
    (parts : WriteParts st v s x t h ty actual) (ordinary : t.entriesLength = false)
    (only : chosenTargets st v x = [t])
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (captured : captureContents s h = some actual) :
    ∃ ps, rowPlaces σ st v s x.1 t x.2 = some ps := by
  obtain ⟨w, stored, target, ps, ver, data, sel, physical, symbolic, within, room⟩ := parts
  refine ⟨ps, resolve_write only held type ver data sel ⟨?_, symbolic⟩ ?_ room⟩
  · rw [captured]
    exact physical
  by_cases empty : (st.writeSource (st.locationsOf t) t.root x.1).locs = []
  · obtain ⟨root, found, _⟩ := Option.bind_eq_some_iff.mp ver
    simp only [heldWithin, ordinary, Bool.not_false, Bool.true_and, found, Option.any_some, RangeSource.within, empty, List.isEmpty_nil, Bool.true_or]
  exact within empty

end Kernel.DescribeProof.Returns
