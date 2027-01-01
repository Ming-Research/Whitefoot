module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.StateProof.Alike
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateProof.Writes

/-!
# The versions follow the store after a write (part L8, #2010)

`versionsFollow` compares, at every path, the version of each reference
parameter's referent with what the store holds there (`follow_iff`). A write at
the place `p` changes the store's side at the paths whose places `p` covers and
at none other (`node_kept`). The root it is attributed to takes the same value
at the same path of its version (`follow_own`). For another parameter's
referent these paths are the ones `versionsFollow` admits, since a place the
written root's reference refers to covers `p` (`follow_other`). A write at a
root the state observes no referent at changes none (`Beside`). So nothing here
asks that the write be apart from what another root reads. A declared binding is
apart from every referent (`FreshPlacement`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace FollowsProof

open AlikeProof Growing Extend Writes
open FormsProof (versionsFollow_eq)
open Iterations (FormalParts formalParts_of)

variable {σ : StateSetting}

/-! ## One comparison at every path -/

/-- What `versionsFollow` compares of a version's content and the store's: both
or neither are there and they are alike, or all of it is admitted. -/
def contentsFollow (free : Path → Bool) : Option Owned → Option Owned → Bool
  | some x, some y => ownedAlike free x y
  | none, none => true
  | _, _ => free []

/-- The node a content has at a path, where it has one. -/
abbrev nodeAt (w : Option Owned) (q : Path) : Option Owned := (w.bind (·.at? q)).map Owned.node

theorem nodeAt_nil (w : Option Owned) : nodeAt w [] = w.map Owned.node := by
  unfold nodeAt
  rw [bind_at_nil]

theorem follow_iff {free : Path → Bool} {x y : Option Owned} : contentsFollow free x y = true ↔
    ∀ q, (∃ r, r <+: q ∧ free r = true) ∨ nodeAt x q = nodeAt y q := by
  have mixed : ∀ {x y : Option Owned}, x.map Owned.node ≠ y.map Owned.node →
      (free [] = true ↔ ∀ q, (∃ r, r <+: q ∧ free r = true) ∨ nodeAt x q = nodeAt y q) := by
    intro x y ne
    constructor
    · exact fun h q => .inl ⟨[], List.nil_prefix, h⟩
    · intro h
      rcases h [] with ⟨r, above, f⟩ | same
      · rw [List.prefix_nil.1 above] at f
        exact f
      · rw [nodeAt_nil, nodeAt_nil] at same
        exact absurd same ne
  cases x with
  | none =>
    cases y with
    | none => exact ⟨fun _ _ => .inr rfl, fun _ => rfl⟩
    | some y => exact mixed (by simp)
  | some x =>
    cases y with
    | none => exact mixed (by simp)
    | some y => exact ownedAlike_iff

theorem follow_mono {free free' : Path → Bool} (more : ∀ q, free q = true → free' q = true) {x y : Option Owned}
    (h : contentsFollow free x y = true) : contentsFollow free' x y = true :=
  follow_iff.2 fun q => (follow_iff.1 h q).imp (fun ⟨r, above, f⟩ => ⟨r, above, more r f⟩) id

/-! ## What the store holds of a reference's referent -/

/-- A put changes the node at a place only where it covers the place. -/
theorem node_put {s t : Store} {p z : Place} {h : Option Held} (put : s.put p h = some t) (out : p.covers z = false) :
    (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node := by
  cases over : z.covers p with
  | false =>
    have apart : p.overlaps z = false := by
      unfold Place.overlaps
      rw [out, over]
      rfl
    unfold ownedAt
    rw [get?_put_apart put apart]
  | true =>
    obtain ⟨r, rfl⟩ := covers_split over
    rw [ownedAt_eq, ownedAt_eq]
    rcases store_written put with ⟨rfl, _⟩ | ⟨w, w', ne, old, new, set⟩
    · rw [List.append_nil] at out
      exact absurd ((covers_self z).symm.trans out) (by decide)
    · obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
      have old : s.get? z = some (.owned w) := old
      have new : t.get? z = some (.owned w') := new
      rw [old, new]
      show some w'.node = some w.node
      rw [setAt_node set]

/-- What the store holds of a referent at a path is what it holds at the place
the path selects. A path that selects no element of a run holds nothing. -/
theorem contents_at (s : Store) {c : Held} {q : Path} (h : (∃ p ks, c = .ref p ks) ∨ q ≠ []) :
    (captureContents s c).bind (·.at? q) = (c.placeBelow q).bind (ownedAt s) := by
  cases c with
  | owned w => cases q <;> rfl
  | ref p ks =>
    show (ownedAt s p).bind _ = ownedAt s ⟨p.root, p.path ++ q⟩
    rw [ownedAt_suffix]
  | range b es ks =>
    cases q with
    | nil => exact absurd rfl (h.resolve_left fun ⟨_, _, e⟩ => nomatch e)
    | cons i q =>
      show (projectRange s es).at? (i :: q) = _
      rw [projectRange_at]
      simp only [Held.placeBelow]
      cases es[i]? <;> rfl

/-- A referent keeps its node wherever the corresponding place does.
The top node of a range depends only on the number of elements. -/
theorem node_of_place {s t : Store} {c : Held} {q : Path}
    (same : ∀ z, c.placeBelow q = some z → (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node) :
    nodeAt (captureContents t c) q = nodeAt (captureContents s c) q := by
  by_cases direct : (∃ p ks, c = .ref p ks) ∨ q ≠ []
  · unfold nodeAt
    rw [contents_at t direct, contents_at s direct]
    cases at_ : c.placeBelow q with
    | none => rfl
    | some z => exact same z at_
  · obtain ⟨own, whole⟩ := not_or.1 direct
    obtain rfl : q = [] := Classical.not_not.1 whole
    cases c with
    | owned w => rfl
    | ref p ks => exact (own ⟨p, ks, rfl⟩).elim
    | range b es ks =>
      rw [nodeAt_nil, nodeAt_nil]
      show some (Owned.node (.agg false 0 (projectSlots t es))) = some (Owned.node (.agg false 0 (projectSlots s es)))
      simp only [Owned.node, projectSlots_length]

/-- A put changes what the store holds of a referent only at paths whose places
it covers. -/
theorem node_kept {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t) (c : Held) {q : Path}
    (out : ∀ z, c.placeBelow q = some z → p.covers z = false) :
    nodeAt (captureContents t c) q = nodeAt (captureContents s c) q := by
  exact node_of_place fun z at_ => node_put put (out z at_)

/-- A place a path selects in a referent lies in a place of it. -/
theorem placeBelow_held {c : Held} {q : Path} {z : Place} (h : c.placeBelow q = some z) :
    ∃ e ∈ heldPlaces c, e.covers z = true := by
  cases c with
  | owned w => cases q <;> cases h
  | ref p ks =>
    have h : (⟨p.root, p.path ++ q⟩ : Place) = z := Option.some.inj h
    subst h
    exact ⟨p, List.mem_cons_self, covers_append p q⟩
  | range b es ks =>
    cases q with
    | nil => cases h
    | cons i q =>
      obtain ⟨e, at_, h⟩ := Option.map_eq_some_iff.1 (show es[i]?.map _ = some z from h)
      subst h
      exact ⟨e, List.mem_of_getElem? at_, covers_append e q⟩

/-- So does a place an effect of a row names. -/
theorem physical_held {c : Held} {part : ObservedPart} {z : Place} (h : physicalObservation c part = some z) :
    ∃ e ∈ heldPlaces c, e.covers z = true := by
  cases c with
  | owned w =>
    unfold physicalObservation at h
    cases path : part.path <;> rw [path] at h <;> cases h
  | ref p ks =>
    have h : (⟨p.root, p.path ++ part.path⟩ : Place) = z := Option.some.inj h
    subst h
    exact ⟨p, List.mem_cons_self, covers_append p _⟩
  | range b es ks =>
    unfold physicalObservation at h
    cases path : part.path with
    | nil =>
      rw [path] at h
      cases h
    | cons i q =>
      rw [path] at h
      obtain ⟨e, at_, h⟩ := Option.map_eq_some_iff.1 h
      subst h
      exact ⟨e, List.mem_of_getElem? at_, covers_append e q⟩

/-! ## A write in one referent -/

theorem covers_trans {x y z : Place} (h : x.covers y = true) (h' : y.covers z = true) : x.covers z = true := by
  obtain ⟨h1, h2⟩ := covers_iff.1 h
  obtain ⟨h3, h4⟩ := covers_iff.1 h'
  exact covers_iff.2 ⟨h3.trans h1, h2.trans h4⟩

/-- A put in the store alone keeps the comparison where the paths at which it
changes the referent are admitted. -/
theorem follow_other {free : Path → Bool} {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t)
    {c : Held} {x : Option Owned} (admitted : ∀ q z, c.placeBelow q = some z → p.covers z = true → free q = true)
    (before : contentsFollow free x (captureContents s c) = true) :
    contentsFollow free x (captureContents t c) = true := by
  refine follow_iff.2 fun q => ?_
  by_cases inside : ∃ z, c.placeBelow q = some z ∧ p.covers z = true
  · obtain ⟨z, at_, cov⟩ := inside
    exact .inl ⟨q, List.prefix_refl q, admitted q z at_ cov⟩
  · rw [node_kept put c fun z at_ => Bool.eq_false_iff.2 fun cov => inside ⟨z, at_, cov⟩]
    exact follow_iff.1 before q

/-- The part a value was put at holds it, and the nodes at the paths not below
are as before. -/
theorem put_at {q : Path} {y x x' : Option Owned} (h : Put q y x x') :
    x'.bind (·.at? q) = y ∧ ∀ r, ¬ q <+: r → nodeAt x' r = nodeAt x r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, ne, set⟩
  · exact ⟨bind_at_nil _, fun r out => absurd List.nil_prefix out⟩
  · refine ⟨?_, fun r out => setAt_node_beside set out⟩
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
    exact (setAt_reads rest i a b y set).1

/-- A value put at the same path of the version and, at the place the path
selects, of the store keeps the comparison. -/
theorem follow_own {free : Path → Bool} {s t : Store} {p : Place} {h : Option Held} (put : s.put p h = some t)
    {c : Held} {x x' : Option Owned} {q : Path} (at_ : c.placeBelow q = some p)
    (only : ∀ r z, c.placeBelow r = some z → p.covers z = true → q <+: r) (version : Put q (ownedOf h) x x')
    (before : contentsFollow free x (captureContents s c) = true) :
    contentsFollow free x' (captureContents t c) = true := by
  obtain ⟨here, beside⟩ := put_at version
  have direct : (∃ p ks, c = .ref p ks) ∨ q ≠ [] := by
    cases c with
    | owned w => cases q <;> cases at_
    | ref p ks => exact .inl ⟨p, ks, rfl⟩
    | range b es ks =>
      refine .inr fun e => ?_
      subst e
      cases at_
  have there : (captureContents t c).bind (·.at? q) = ownedOf h := by
    rw [contents_at t direct, at_]
    show ownedAt t p = _
    rw [ownedAt_eq, get?_put_self put]
  have append : ∀ (w : Option Owned) (r : Path), w.bind (·.at? (q ++ r)) = (w.bind (·.at? q)).bind (·.at? r) := by
    intro w r
    cases w with
    | none => rfl
    | some w => exact rel_at?_append w q r
  refine follow_iff.2 fun r => ?_
  by_cases below : q <+: r
  · obtain ⟨r, rfl⟩ := below
    refine .inr ?_
    unfold nodeAt
    rw [append, append, here, there]
  · rw [beside r below, node_kept put c fun z found => Bool.eq_false_iff.2 fun cov => below (only r z found cov)]
    exact follow_iff.1 before r

/-! ## The root a write is attributed to -/

/-- The path that leads to the written place in a referent's version selects
the place, and every path whose place the write covers is at or below it. -/
theorem lands_below {st : State σ} {memo : List (String × Option Held)} {root : String} {d : FormalReads}
    (formal : st.formal? root = some d) {p0 p : Place} {q : Path} (lands : Lands st memo p0 root p q) {c : Held}
    (capture : contentIn memo d.capture = some c) {ty : σ.Ty} {entry : Store}
    (held : captureTyped σ ty d.mode entry p0 c = true) :
    c.placeBelow q = some p ∧ ∀ r z, c.placeBelow r = some z → p.covers z = true → q <+: r := by
  unfold Lands at lands
  rw [projection_of_formal formal] at lands
  have mode := capture_mode held
  cases c with
  | owned w => cases held
  | ref b ks =>
    have none_ : d.mode.isSome = false := mode.symm
    rw [none_] at lands
    simp only [Bool.false_eq_true, ↓reduceIte] at lands
    have same : p0 = b := by
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at held
      exact held.1.2
    subst same
    subst lands
    refine ⟨rfl, fun r z at_ cov => ?_⟩
    have at_ : (⟨p0.root, p0.path ++ r⟩ : Place) = z := Option.some.inj at_
    subst at_
    exact (List.prefix_append_right_inj p0.path).1 (covers_iff.1 cov).2
  | range b es ks =>
    have some_ : d.mode.isSome = true := mode.symm
    rw [some_] at lands
    simp only [↓reduceIte] at lands
    obtain ⟨b', es', ks', i, e, tail, range, found, rfl, rfl⟩ := lands
    rw [capture] at range
    cases range
    have apart : placesApart es = true := by
      simp only [captureTyped, Bool.and_eq_true] at held
      exact held.1.1.2
    refine ⟨?_, fun r z at_ cov => ?_⟩
    · show es[i]?.map _ = _
      rw [found]
      rfl
    · cases r with
      | nil => cases at_
      | cons j r =>
        obtain ⟨e', found', at_⟩ := Option.map_eq_some_iff.1 (show es[j]?.map _ = some z from at_)
        subst at_
        by_cases same : i = j
        · subst same
          rw [found] at found'
          cases found'
          exact List.cons_prefix_cons.2 ⟨rfl, (List.prefix_append_right_inj e.path).1 (covers_iff.1 cov).2⟩
        · have both := overlaps_of_common (covers_trans (covers_append e tail) cov) (covers_append e' r)
          rw [placesApart_get apart found found' same] at both
          cases both

/-- A formal root writes something of its own where a write is attributed to
it, and a place of its referent covers the written one. -/
theorem attributed_held {st : State σ} {a : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (rooted : st.formalsRooted = true) {root old : String}
    (rootVer : st.rootVer root = some old) {d : FormalReads} (formal : st.formal? root = some d) {c : Held}
    (capture : contentIn (evalAll σ u st) d.capture = some c) (laws : StateLaws σ) {p : Place}
    (attributed : attributedWrite st a root p true = true) :
    d.writes.isEmpty = false ∧ ∃ e ∈ heldPlaces c, e.covers p = true := by
  have mem := mem_of_lookup _ rootVer
  obtain ⟨p0, _, agree⟩ := hc.2.2.2.1 (root, old) mem
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨c', ty, F⟩ := formalParts_of laws agree
  have same : c' = c := Option.some.inj (F.capture.symm.trans capture)
  subst same
  have held := parameters_held hc rooted mem formal
  have cap : a.capture d = some c' := (held d.parameter List.mem_cons_self).2.trans F.parameter
  have index : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry (evalAll σ u st) d :=
    frozenIndex_eq (st := st) (st' := st) (d := d) a.entry fun x hx => ⟨rfl,
      StateProof.inputs_content (fun y hy => (held y (List.mem_cons_of_mem _ hy)).2) x hx⟩
  constructor
  · cases some_ : d.writes with
    | cons _ _ => rfl
    | nil =>
      unfold attributedWrite at attributed
      simp [formal, cap, rootVer, F.verTy, some_] at attributed
  · obtain ⟨_, _, _, part, _, _, _, z, at_, cov⟩ :=
      attributed_part formal cap rootVer F.verTy index (capture_mode F.held) attributed
    obtain ⟨e, mem, above⟩ := physical_held at_
    exact ⟨e, mem, covers_trans above cov⟩

/-! ## The versions after a write -/

/-- The paths of a referent that `versionsFollow` admits. -/
def admits (captures : List (String × FormalReads × Held)) (r : String) (c : Held) (q : Path) : Bool :=
  (c.placeBelow q).any fun p => (captures.flatMap fun (r', d', h') =>
    if r' == r || d'.writes.isEmpty then [] else heldPlaces h').any (·.covers p)

theorem admits_iff {captures : List (String × FormalReads × Held)} {r : String} {c : Held} {q : Path} :
    admits captures r c q = true ↔ ∃ z, c.placeBelow q = some z ∧ ∃ x ∈ captures, x.1 ≠ r ∧ x.2.1.writes.isEmpty = false ∧
      ∃ e ∈ heldPlaces x.2.2, e.covers z = true := by
  unfold admits
  cases at_ : c.placeBelow q with
  | none => simp
  | some z =>
    constructor
    · intro h
      obtain ⟨e, mem, cov⟩ := List.any_eq_true.1 h
      obtain ⟨⟨r', d', h'⟩, there, mem⟩ := List.mem_flatMap.1 mem
      dsimp only at mem
      cases skip : (r' == r || d'.writes.isEmpty) with
      | true =>
        rw [ite_eq_left skip] at mem
        cases mem
      | false =>
        rw [ite_eq_right fun h => by rw [skip] at h; cases h] at mem
        obtain ⟨ne, writes⟩ := Bool.or_eq_false_iff.1 skip
        exact ⟨z, rfl, _, there, by simpa using ne, writes, e, mem, cov⟩
    · rintro ⟨z', same, ⟨r', d', h'⟩, there, ne, writes, e, mem, cov⟩
      cases same
      refine List.any_eq_true.2 ⟨e, List.mem_flatMap.2 ⟨_, there, ?_⟩, cov⟩
      have skip : (r' == r || d'.writes.isEmpty) = false := Bool.or_eq_false_iff.2 ⟨by simpa using ne, writes⟩
      dsimp only
      rw [ite_eq_right fun h => by rw [skip] at h; cases h]
      exact mem

theorem rootFollows_formal {st : State σ} {a : ArrivalAt σ} {memo : List (String × Option Held)}
    {captures : List (String × FormalReads × Held)} {r ver : String} {d : FormalReads}
    (formal : st.formal? r = some d) {c : Held} (capture : contentIn memo d.capture = some c) :
    rootFollows σ st a memo captures r ver =
      contentsFollow (admits captures r c) (contentValue memo ver) (captureContents a.store c) := by
  unfold rootFollows
  rw [formal]
  dsimp only
  rw [capture]
  dsimp only
  cases contentValue memo ver <;> cases captureContents a.store c <;> rfl

/-- A root of the function's own follows the store where the state covers the
arrival. -/
theorem rootFollows_own {st : State σ} {a : ArrivalAt σ} {u : SValuation} (hc : CoversUnder σ st a u)
    {captures : List (String × FormalReads × Held)} {r ver : String} (mem : (r, ver) ∈ st.roots)
    (own : st.formal? r = none) : rootFollows σ st a (evalAll σ u st) captures r ver = true := by
  obtain ⟨p, at_, agree⟩ := hc.2.2.2.1 (r, ver) mem
  have at_ : a.place r = some p := at_
  unfold RootAgreement at agree
  rw [own] at agree
  dsimp only at agree
  obtain ⟨now, typed, entry⟩ := agree
  have sameHeld_refl : ∀ x : Option Held, sameHeld x x = true := fun x => by
    cases x with
    | none => rfl
    | some h => cases h <;> simp [sameHeld, Held.same]
  have typedNil : ∀ (h : Option Held) (ty : Option σ.Ty) (m : String),
      (∀ x t, h = some x → ty = some t → typedHeld σ x t = true) → typedProblem σ h ty m = [] := by
    intro h ty m ok
    unfold typedProblem
    split
    · next x t => simp [problemUnless, ok x t rfl rfl]
    · rfl
  unfold rootFollows
  rw [own]
  dsimp only
  unfold rootProblems placedRootProblems
  rw [at_]
  dsimp only
  rw [own]
  dsimp only
  unfold ordinaryRootProblems
  rw [now, sameHeld_refl, ← now, typedNil _ _ _ typed]
  cases there : st.has (entryVerName r) with
  | false => rfl
  | true =>
    obtain ⟨then_, typed'⟩ := entry there
    rw [then_, sameHeld_refl, ← then_, typedNil _ _ _ typed']
    rfl

/-- The captures a state has, a later one with the same parameters has, where
it keeps the roots and the contents. -/
theorem captures_kept {st S : State σ} {u : SValuation} (hw : st.WellFormed = true) (same : Same st S u u)
    (formals : ∀ r, (st.rootVer r).isSome = true → S.formal? r = st.formal? r)
    (keeps : ∀ r, (st.rootVer r).isSome = true → (S.rootVer r).isSome = true) :
    ∀ x ∈ capturesOf st (evalAll σ u st), x ∈ capturesOf S (evalAll σ u S) := by
  intro x mem
  obtain ⟨⟨r, ver⟩, there, made⟩ := List.mem_filterMap.1 mem
  obtain ⟨d, formal, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨c, capture, rfl⟩ := Option.map_eq_some_iff.1 made
  have some_ := ExitProof.lookup_isSome_of_mem there
  obtain ⟨ver', now⟩ := Option.isSome_iff_exists.1 (keeps r some_)
  refine List.mem_filterMap.2 ⟨(r, ver'), mem_of_lookup _ now, ?_⟩
  have known : st.has d.capture = true := has_of_isVal (wf_known hw (r, d) (known_of_formal formal)).2
  simp only [formals r some_, formal, Option.bind_some, same.content _ known, capture, Option.map_some]

/-- Whether a place is apart from every place the reference parameters were
given to refer to, whatever the state observes of them. -/
def OutsideReferents (st : State σ) (a : ArrivalAt σ) (p : Place) : Prop :=
  ∀ r ∈ st.roots, ∀ d, st.formal? r.1 = some d → ∀ c, a.capture d = some c → ∀ e ∈ heldPlaces c, p.overlaps e = false

/-- Whether each root the state observes no referent at is apart from every
place the reference parameters were given to refer to. A binding of the
activation is: what a caller passes lies outside the activation. -/
def Beside (st : State σ) (a : ArrivalAt σ) : Prop :=
  ∀ r ver, (r, ver) ∈ st.roots → st.formal? r = none → ∀ p, a.place r = some p → OutsideReferents st a p

/-- The versions follow the store after a write under a valuation that covers
the arrival it leaves, where they did before it. -/
theorem follows_wrote (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation} {root old : String}
    {ty : σ.Ty} {p0 p : Place} {q : Path} {h : Option Held} (W : Wrote st S a u root old ty p0 p q h)
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a u) (rooted : st.formalsRooted = true)
    (put : a.store.put p h = some a'.store) (attributed : attributedWrite st a root p true = true)
    (beside : Beside st a)
    (after : CoversUnder σ S a' u) (before : versionsFollow σ st u a = true) : versionsFollow σ S u a' = true := by
  have under : st.formal? root = none → p0.covers p = true := by
    intro own
    have lands := W.lands
    unfold Lands at lands
    rw [show st.projectionOf root = none by simp [State.projectionOf, own]] at lands
    dsimp only at lands
    rw [lands]
    exact covers_append p0 q
  have formals : ∀ r, S.formal? r = st.formal? r := formal?_of_eq W.rooted.known W.rooted.names
  have kept := captures_kept hw W.same (fun r _ => formals r) W.keeps
  rw [versionsFollow_eq] at before ⊢
  refine List.all_eq_true.2 fun ⟨r, ver⟩ mem => ?_
  cases formal : S.formal? r with
  | none => exact rootFollows_own after mem formal
  | some d =>
    have formal' : st.formal? r = some d := (formals r).symm.trans formal
    have captured : st.has d.capture = true := has_of_isVal (wf_known hw (r, d) (known_of_formal formal')).2
    have some_ : ∃ o, (r, o) ∈ st.roots ∧ (r = root → o = old) ∧ (r ≠ root →
        contentIn (evalAll σ u S) ver = contentIn (evalAll σ u st) o) := by
      by_cases e : r = root
      · subst e
        exact ⟨old, mem_of_lookup _ W.rootVer, fun _ => rfl, fun ne => absurd rfl ne⟩
      · obtain ⟨o, there, content, _⟩ := W.others (r, ver) mem e
        refine ⟨o, there, fun e' => absurd e' e, fun _ => content.trans ?_⟩
        exact W.same.content o (has_of_isVer ((wellFormed_iff.1 hw).rootsVer _ there))
    obtain ⟨o, there, isOld, other⟩ := some_
    have was := List.all_eq_true.1 before (r, o) there
    obtain ⟨p1, at_, agree⟩ := hc.2.2.2.1 (r, o) there
    have at_ : a.place r = some p1 := at_
    unfold RootAgreement at agree
    rw [formal'] at agree
    dsimp only at agree
    obtain ⟨c, ty', F⟩ := formalParts_of laws agree
    have capture : contentIn (evalAll σ u S) d.capture = some c := (W.same.content _ captured).trans F.capture
    dsimp only at was ⊢
    rw [rootFollows_formal formal' F.capture] at was
    rw [rootFollows_formal formal capture]
    have more : ∀ q, admits (capturesOf st (evalAll σ u st)) r c q = true →
        admits (capturesOf S (evalAll σ u S)) r c q = true := by
      intro q h
      obtain ⟨z, at_, x, mem, rest⟩ := admits_iff.1 h
      exact admits_iff.2 ⟨z, at_, x, kept x mem, rest⟩
    refine follow_mono more ?_
    by_cases e : r = root
    · subst e
      rw [W.place] at at_
      cases at_
      obtain ⟨below, only⟩ := lands_below formal' W.lands F.capture F.held
      rw [isOld rfl] at was
      refine follow_own put below only ?_ was
      rw [contentValue_eq, contentValue_eq]
      exact written_put (W.mine (r, ver) mem rfl).2
    · have content : contentValue (evalAll σ u S) ver = contentValue (evalAll σ u st) o := by
        rw [contentValue_eq, contentValue_eq, other e]
      rw [content]
      refine follow_other put (fun q z at_ cov => ?_) was
      obtain ⟨e', inside, above⟩ := placeBelow_held at_
      cases target : st.formal? root with
      | none =>
        have cap : a.capture d = some c :=
          (parameters_held hc rooted there formal' d.parameter List.mem_cons_self).2.trans F.parameter
        have apart := beside root old (mem_of_lookup _ W.rootVer) target p0 W.place (r, o) there d formal' c cap e' inside
        rw [overlaps_of_common (covers_trans (under target) cov) above] at apart
        cases apart
      | some d0 =>
        have placed := mem_of_lookup _ W.rootVer
        obtain ⟨_, _, agree0⟩ := hc.2.2.2.1 (root, old) placed
        unfold RootAgreement at agree0
        rw [target] at agree0
        dsimp only at agree0
        obtain ⟨c0, _, F0⟩ := formalParts_of laws agree0
        obtain ⟨writes, z0, mem0, cov0⟩ := attributed_held hc rooted W.rootVer target F0.capture laws attributed
        refine admits_iff.2 ⟨z, at_, (root, d0, c0), ?_, fun same => e same.symm, writes, z0, mem0,
          covers_trans cov0 cov⟩
        refine List.mem_filterMap.2 ⟨(root, old), placed, ?_⟩
        simp only [target, Option.bind_some, F0.capture, Option.map_some]

/-! ## Any valuation an act leaves -/

private theorem memo_ext {v w : SValuation} {T : String → Option σ.Ty} : ∀ (ns : List (SNode σ)),
    noRepeat (ns.map (·.name)) = true →
    (∀ n ∈ ns, contentIn (foldMemo σ v T ns) n.name = contentIn (foldMemo σ w T ns) n.name) →
      foldMemo σ v T ns = foldMemo σ w T ns
  | [], _, _ => rfl
  | n :: ns, once, h => by
    obtain ⟨out, once⟩ := noRepeat_cons (show noRepeat (n.name :: ns.map (·.name)) = true from once)
    have self : ∀ (x : Option Held) (l : List (String × Option Held)), contentIn ((n.name, x) :: l) n.name = x := by
      intro x l
      simp [contentIn]
    have rest := memo_ext (v := v) (w := w) (T := T) ns once fun m mem => by
      have here := h m (List.mem_cons_of_mem _ mem)
      have other : (m.name == n.name) = false := by
        have ne : m.name ≠ n.name := fun e => out (by rw [← e]; exact List.mem_map_of_mem mem)
        simpa using ne
      rw [foldMemo_cons, foldMemo_cons] at here
      simpa only [contentIn, List.lookup_cons, other] using here
    have head := h n List.mem_cons_self
    rw [foldMemo_cons, foldMemo_cons, self, self] at head
    rw [foldMemo_cons, foldMemo_cons, head, rest]

/-- Two valuations that give each node of a state one content evaluate it
alike. -/
theorem evalAll_kept {st : State σ} (wf : WF st) {v u : SValuation} (keeps : KeepsInputs st v u) :
    evalAll σ u st = evalAll σ v st :=
  memo_ext st.nodes wf.nodup fun n mem => (keeps n mem).symm

/-- Coverage reads of a valuation the contents it gives, the inputs the joins
took and the places of the roots. -/
theorem coversUnder_same {st : State σ} {a : ArrivalAt σ} {v u : SValuation} (he : evalAll σ u st = evalAll σ v st)
    (took : u.took = v.took) (place : u.place = v.place) (h : CoversUnder σ st a v) : CoversUnder σ st a u := by
  obtain ⟨b, o, t, p⟩ := v
  obtain ⟨b', o', t', p'⟩ := u
  obtain rfl : t' = t := took
  obtain rfl : p' = p := place
  obtain ⟨ht, hp, hc, hr, hf⟩ := h
  refine ⟨ht, hp, hc, ?_, ?_⟩
  · rw [he]
    exact hr
  · intro fact hm ha
    rw [he]
    exact hf fact hm ha

theorem versionsFollow_val {st : State σ} {a : ArrivalAt σ} {v u : SValuation}
    (he : evalAll σ u st = evalAll σ v st) (h : versionsFollow σ st v a = true) : versionsFollow σ st u a = true := by
  rw [versionsFollow_eq] at h ⊢
  rw [he]
  exact h

variable {st : State σ} {a a' : ArrivalAt σ} {v u : SValuation} {root ver ref : String} {place : SPath} {w : WriteKind}

theorem follows_write (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (formed : (Act.write root place w ver).formedIn st = true) (known : w ≠ .effect)
    (taken : ActTaken σ st v a a' (.write root place w ver)) (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.write root place w ver)) a' u)
    (beside : Beside st a)
    (before : versionsFollow σ st v a = true) :
    versionsFollow σ (st.perform (.write root place w ver)) u a' = true := by
  obtain ⟨p, c, _, hp, hg, hput, hsame, hattr, _, _, _⟩ := taken
  have he := evalAll_kept (wellFormed_iff.1 hw) keeps
  have hpl : u.place = v.place := after.2.1.trans (hsame.2.1.trans hc.2.1.symm)
  have hcu := coversUnder_same he (after.1.trans (hsame.2.2.1.trans hc.1.symm)) hpl hc
  have rooted : st.formalsRooted = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2
  obtain ⟨_, _, _, _, W⟩ := write_wrote laws hw hcu formed he hpl hp hg (fun e => absurd e known) hput
  exact follows_wrote laws W hw hcu rooted hput hattr beside after (versionsFollow_val he before)

private theorem follows_edit (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (formed : (Act.through ref place w ver).formedIn st = true) (known : w ≠ .effect)
    {t : RefTarget} {p : Place} {c : Option Held}
    (hone : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (hp : throughPlace σ st v a.store ref t place = some p)
    (hg : WriteGives st (evalAll σ v st) c w) (hput : a.store.put p c = some a'.store)
    (hsame : a.sameBut a') (hattr : attributedWrite st a t.root p true = true)
    (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.through ref place w ver)) a' u)
    (beside : Beside st a)
    (before : versionsFollow σ st v a = true) :
    versionsFollow σ (st.perform (.through ref place w ver)) u a' = true := by
  have mem : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
    rw [hone]
    exact List.mem_singleton.2 rfl
  have hsel := (List.mem_filter.mp mem).2
  have he := evalAll_kept (wellFormed_iff.1 hw) keeps
  have hpl : u.place = v.place := after.2.1.trans (hsame.2.1.trans hc.2.1.symm)
  have htook : u.took = v.took := after.1.trans (hsame.2.2.1.trans hc.1.symm)
  have hholds : u.holds = v.holds := by
    funext c
    unfold SValuation.holds
    rw [htook]
  have hcu := coversUnder_same he htook hpl hc
  have rooted : st.formalsRooted = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  obtain ⟨pre, post, hts, hno⟩ := selected_split hone
  obtain ⟨_, _, _, _, W⟩ := through_wrote hw hcu formed hts hsel hno he hpl hholds hp hg (fun e => absurd e known) hput
  exact follows_wrote laws W hw hcu rooted hput hattr beside after
    (versionsFollow_val he before)

theorem follows_through (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v)
    (formed : (Act.through ref place w ver).formedIn st = true) (known : w ≠ .effect)
    (taken : ActTaken σ st v a a' (.through ref place w ver)) (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.through ref place w ver)) a' u)
    (beside : Beside st a)
    (before : versionsFollow σ st v a = true) :
    versionsFollow σ (st.perform (.through ref place w ver)) u a' = true := by
  obtain ⟨t, p, c, _, _, hone, _, hp, hg, hput, hsame, hattr, _, _, _⟩ := taken
  exact follows_edit laws hw hc formed known hone hp hg hput hsame hattr keeps after beside before

/-- The pending write updates the referent versions using the selected
target in the intermediate store. The predecessor of a known output
is extracted under the very same cut as for an ordinary output. -/
theorem follows_finish {s : ExchangeOrigin.Site σ} {mid out} (pending : ExchangeOrigin.Pending s mid out)
    {last : ExchangeOrigin.Cut σ} (laws : StateLaws σ) (wf : pending.cut.st.WellFormed = true)
    (formed : s.last.formedIn pending.cut.st = true) (beside : Beside pending.cut.st mid)
    (run : ExchangeOrigin.Runs pending.cut [.finish s] last)
    (before : ∀ z, out z → CoversUnder σ pending.cut.st mid z → versionsFollow σ pending.cut.st z mid = true)
    (input : last.admits u) (after : CoversUnder σ (pending.cut.st.perform s.last) last.arrival u) :
    versionsFollow σ (pending.cut.st.perform s.last) u last.arrival = true := by
  obtain ⟨z, batch, hz, cover, fresh, write, output⟩ := run.from_one input
  simp only [ExchangeOrigin.Instruction.taken] at write
  obtain ⟨t, only, address, attributed, _⟩ := write.address
  have supplied := coversUnder_supply batch fresh cover
  have was := versionsFollow_val (evalAll_supply z pending.cut.st batch fresh) (before z hz cover)
  exact follows_edit (ref := s.ref) (place := s.right.path) (ver := s.name ++ " second written")
    (w := .value (s.name ++ " operand 0")) laws wf supplied formed (by intro bad; cases bad)
    only address write.saved write.put write.kept attributed output.1 after beside was

/-- A declared binding's place is under no referent, so the store holds at each
what it held, and each version is as it was. -/
theorem follows_declare (laws : StateLaws σ) (hw : st.WellFormed = true) (hc : CoversUnder σ st a v) {x y : String}
    (formed : (Act.declare x root y ver : Act σ).formedIn st = true)
    (taken : ActTaken σ st v a a' (.declare x root y ver)) (keeps : KeepsInputs st v u)
    (after : CoversUnder σ (st.perform (.declare x root y ver)) a' u) (before : versionsFollow σ st v a = true) :
    versionsFollow σ (st.perform (.declare x root y ver)) u a' = true := by
  have hS := (perform_addsWF laws (wellFormed_iff.1 hw) _ formed).2
  obtain ⟨p, _, hput, _, _, _, _, hfresh, _, _⟩ := taken
  obtain ⟨ty, _, hnodes, hroots, _, _, hknown, hnames⟩ := declare_state formed
  have hno : st.rootVer root = none := by
    have formed : (st.fresh ver && st.placementFresh root && st.readsVal y) = true := formed
    simp only [Bool.and_eq_true] at formed
    exact (placementFresh_parts formed.1.2).1
  have he := evalAll_kept (wellFormed_iff.1 hw) keeps
  have before := versionsFollow_val he before
  obtain ⟨S, hS0⟩ : ∃ S, S = st.perform (.declare x root y ver) := ⟨_, rfl⟩
  rw [← hS0] at hS hnodes hroots hknown hnames after ⊢
  have same := Same.of_kept hw hS.wellFormed (fun n mem => by rw [hnodes]; exact List.mem_cons_of_mem _ mem) u
  have formals : ∀ r, r ≠ root → S.formal? r = st.formal? r := fun r ne => declared_formal? hknown hnames ne
  have rooted : ∀ r, (st.rootVer r).isSome = true → r ≠ root := by
    rintro r some_ rfl
    rw [hno] at some_
    cases some_
  have kept := captures_kept hw same (fun r some_ => formals r (rooted r some_)) fun r some_ => by
    have other : (r == root) = false := by simpa using rooted r some_
    show (S.roots.lookup r).isSome = true
    rw [hroots, List.lookup_cons, other]
    dsimp only
    rw [lookup_filter_ne root r (rooted r some_)]
    exact some_
  rw [versionsFollow_eq] at before ⊢
  refine List.all_eq_true.2 fun ⟨r, ver'⟩ mem => ?_
  cases formal : S.formal? r with
  | none => exact rootFollows_own after mem formal
  | some d =>
    have ne : r ≠ root := by
      rintro rfl
      rw [formal?_eq, hnames] at formal
      simp at formal
    have there : (r, ver') ∈ st.roots := by
      rw [hroots] at mem
      rcases List.mem_cons.1 mem with e | mem
      · exact absurd (congrArg Prod.fst e) ne
      · exact (List.mem_filter.1 mem).1
    have formal' : st.formal? r = some d := (formals r ne).symm.trans formal
    have captured : st.has d.capture = true := has_of_isVal (wf_known hw (r, d) (known_of_formal formal')).2
    have was := List.all_eq_true.1 before (r, ver') there
    obtain ⟨p1, at_, agree⟩ := hc.2.2.2.1 (r, ver') there
    have at_ : a.place r = some p1 := at_
    unfold RootAgreement at agree
    rw [formal'] at agree
    dsimp only at agree
    obtain ⟨c, ty', F⟩ := formalParts_of laws agree
    have capture' : contentIn (evalAll σ u st) d.capture = some c := by
      rw [he]
      exact F.capture
    have capture : contentIn (evalAll σ u S) d.capture = some c := (same.content _ captured).trans capture'
    dsimp only at was ⊢
    rw [rootFollows_formal formal' capture'] at was
    rw [rootFollows_formal formal capture,
      same.value (has_of_isVer ((wellFormed_iff.1 hw).rootsVer _ there)),
      captureContents_same (fun z cov => get?_put_apart hput (apart_of_covers (hfresh (r, ver') there p1 at_) cov))
        F.held]
    refine follow_mono (fun q h => ?_) was
    obtain ⟨z, at_, x, mem, rest⟩ := admits_iff.1 h
    exact admits_iff.2 ⟨z, at_, x, kept x mem, rest⟩

end FollowsProof
end StateProof
end Kernel
