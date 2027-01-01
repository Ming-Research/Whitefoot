module

public import Whitefoot.StateProof.Header.LocationNames
public import Whitefoot.StateProof.Header.Observed
public import Whitefoot.StateProof.Alike

/-!
# One place a header's location names (REF-1, STATE-5, #2195, #2257)

`HeaderLoc.names` asks whether a location's steps lead along a path of a
content. This file follows one such path.

- `kindAt`: what a step reads of the value it starts in: an aggregate's tag, or
  that the value is a map's table.
- `HasKinds`: each value above a place is there and has the kind a list says. A list
  fixes this for several contents at once.
- `StepsAlong`: the steps a location stands for lead along such a list and then
  along `s`, whatever the values on `s` are. So `s` may lead to a slot with no
  value, or to the entry of a key the map does not store. Below a known prefix
  the steps after it (`T`) are given, so that two contents can be said to name a
  place alike.
- `StepsAlong.names`: the location names the place in each content that has the list.
- `StepsAlong.takes`: a location that takes in the one a place is named by names it.
- `StepsAlong.append`, `StepsAlong.solid`: the parts of what a location names are named by
  the locations `State.locationsIn` gives them.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace NamedPlaces

open HeaderPlaces

variable {σ : StateSetting}

/-! ## What a step reads of a value -/

/-- The kind of the value a content has at a path. -/
def kindAt (c : Option Owned) (r : Path) : Option PartsKind := (c.bind fun w => w.at? r).bind Owned.kind?

theorem kindAt_nil (c : Option Owned) : kindAt c [] = c.bind Owned.kind? := by
  unfold kindAt
  rw [Writes.bind_at_nil]

theorem kindAt_append (c : Option Owned) (p r : Path) :
    kindAt c (p ++ r) = kindAt (c.bind fun w => w.at? p) r := by
  unfold kindAt
  rw [bind_at_append]

theorem kindAt_of_at {a b : Option Owned} {p q : Path} (h : (a.bind fun w => w.at? p) = b.bind fun w => w.at? q) :
    kindAt a p = kindAt b q := congrArg (·.bind Owned.kind?) h

/-- A value that has a part has a kind. -/
theorem kind_of_part {w : Owned} {i : Nat} {s : Path} (h : (w.at? (i :: s)).isSome = true) : w.kind?.isSome = true := by
  cases w with
  | agg => rfl
  | keyed => rfl
  | _ => simp [Owned.at?] at h

/-- The kinds of `b` at the values above the place are those of `a`. -/
def KindsKept (a b : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s → kindAt b r = kindAt a r

theorem KindsKept.refl (a : Option Owned) (q : Path) : KindsKept a a q := fun _ _ _ _ => rfl

theorem KindsKept.symm {a b : Option Owned} {q : Path} (h : KindsKept a b q) : KindsKept b a q :=
  fun r i s eq => (h r i s eq).symm

theorem KindsKept.trans {a b c : Option Owned} {q : Path} (h : KindsKept a b q) (h' : KindsKept b c q) :
    KindsKept a c q :=
  fun r i s eq => (h' r i s eq).trans (h r i s eq)

theorem KindsKept.nil (a b : Option Owned) : KindsKept a b [] := by
  intro r i s eq
  cases r <;> cases eq

theorem KindsKept.above {a b : Option Owned} {p q : Path} (h : KindsKept a b (p ++ q)) : KindsKept a b p :=
  fun r i s eq => h r i (s ++ q) (by rw [eq, List.append_assoc, List.cons_append])

/-- Each value above the place has parts, so a step can go on from it. -/
def PartsAbove (c : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s → (kindAt c r).isSome = true

theorem PartsAbove.nil (c : Option Owned) : PartsAbove c [] := by
  intro r i s eq
  cases r <;> cases eq

theorem PartsAbove.above {c : Option Owned} {p q : Path} (h : PartsAbove c (p ++ q)) : PartsAbove c p :=
  fun r i s eq => h r i (s ++ q) (by rw [eq, List.append_assoc, List.cons_append])

theorem PartsAbove.kept {a b : Option Owned} {q : Path} (h : PartsAbove a q) (same : KindsKept a b q) : PartsAbove b q :=
  fun r i s eq => by rw [same r i s eq]; exact h r i s eq

theorem PartsAbove.join {c : Option Owned} {p q : Path} (h : PartsAbove c p)
    (h' : PartsAbove (c.bind fun a => a.at? p) q) : PartsAbove c (p ++ q) := by
  intro r i s eq
  rcases List.append_eq_append_iff.1 eq with ⟨m, rfl, rfl⟩ | ⟨m, rfl, eq'⟩
  · rw [kindAt_append]
    exact h' m i s rfl
  · cases m with
    | nil =>
      have first := h' [] i s eq'.symm
      rw [← kindAt_append, List.append_nil] at first
      rw [List.append_nil] at first
      exact first
    | cons j m =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq'
      exact h r i m rfl

/-- A content that holds a value at a place has parents above it. -/
theorem parents_of_some {c : Option Owned} {q : Path} (h : (c.bind fun w => w.at? q).isSome = true) :
    PartsAbove c q := by
  intro r i s eq
  rw [eq, bind_at_append] at h
  unfold kindAt
  cases at_ : (c.bind fun w => w.at? r) with
  | none => rw [at_] at h; cases h
  | some w =>
    rw [at_] at h
    exact kind_of_part h

/-! ## The parts above a place -/

/-- Each value above the place is a sequence that has the next part of the
path, so none is a map. -/
def Stands (w : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s → ∃ hp t ps, (w.bind fun a => a.at? r) = some (.agg hp t ps) ∧ i < ps.length

theorem stands_nil (w : Option Owned) : Stands w [] := by
  intro r i s eq
  cases r <;> cases eq

theorem Stands.below {w : Option Owned} {p q : Path} (h : Stands w (p ++ q)) :
    Stands (w.bind fun a => a.at? p) q := by
  intro r i s eq
  obtain ⟨hp, t, ps, at_, lt⟩ := h (p ++ r) i s (by rw [eq, List.append_assoc])
  rw [bind_at_append] at at_
  exact ⟨hp, t, ps, at_, lt⟩

theorem Stands.above {w : Option Owned} {p q : Path} (h : Stands w (p ++ q)) : Stands w p := by
  intro r i s eq
  exact h r i (s ++ q) (by rw [eq, List.append_assoc, List.cons_append])

theorem Stands.join {w : Option Owned} {p q : Path} (h : Stands w p) (h' : Stands (w.bind fun a => a.at? p) q) :
    Stands w (p ++ q) := by
  intro r i s eq
  rcases List.append_eq_append_iff.1 eq with ⟨m, rfl, rfl⟩ | ⟨m, rfl, eq'⟩
  · obtain ⟨hp, t, ps, at_, lt⟩ := h' m i s rfl
    rw [← bind_at_append] at at_
    exact ⟨hp, t, ps, at_, lt⟩
  · cases m with
    | nil =>
      obtain ⟨hp, t, ps, at_, lt⟩ := h' [] i s eq'.symm
      rw [← bind_at_append, List.append_nil, List.append_nil] at at_
      exact ⟨hp, t, ps, at_, lt⟩
    | cons j m =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq'
      exact h r i m rfl

theorem Stands.parents {w : Option Owned} {q : Path} (h : Stands w q) : PartsAbove w q := by
  intro r i s eq
  obtain ⟨_, _, _, at_, _⟩ := h r i s eq
  unfold kindAt
  rw [at_]
  rfl

/-- The steps of a path above a place, each with the kind of the value it starts in. -/
abbrev KindPath := List (PartsKind × Nat)

def KindPath.path (ks : KindPath) : Path := ks.map Prod.snd

def KindPath.tags (ks : KindPath) : Tagged := ks.map fun x => (x.1.tag?, x.2)

/-- The content has a value of each kind at its place on the path. -/
def HasKinds (c : Option Owned) (ks : KindPath) : Prop :=
  ∀ r k i s, ks = r ++ (k, i) :: s → kindAt c (KindPath.path r) = some k

theorem has_nil (c : Option Owned) : HasKinds c [] := by
  intro r k i s eq
  cases r <;> cases eq

theorem has_cons {c : Option Owned} {k : PartsKind} {i : Nat} {ks : KindPath} :
    HasKinds c ((k, i) :: ks) ↔ c.bind Owned.kind? = some k ∧ HasKinds (c.bind fun w => w.at? [i]) ks := by
  constructor
  · intro h
    refine ⟨(kindAt_nil c).symm.trans (h [] k i ks rfl), fun r k' j s eq => ?_⟩
    rw [← kindAt_append]
    exact h ((k, i) :: r) k' j s (by rw [eq]; rfl)
  · rintro ⟨here, rest⟩ r k' j s eq
    cases r with
    | nil =>
      cases eq
      exact (kindAt_nil c).trans here
    | cons x r =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      have below := rest r k' j s tail
      rw [← kindAt_append] at below
      exact below

theorem HasKinds.tags : ∀ {ks : KindPath} {c : Option Owned}, HasKinds c ks → tagsTo c ks.path = ks.tags
  | [], _, _ => rfl
  | (k, i) :: ks, c, h => by
    obtain ⟨here, rest⟩ := has_cons.1 h
    show tagsTo c (i :: KindPath.path ks) = (k.tag?, i) :: KindPath.tags ks
    rw [tagsTo_cons, rest.tags]
    cases c with
    | none => cases here
    | some w =>
      have here : w.kind? = some k := here
      have tag := Owned.kind_tag w
      rw [here, Option.bind_some] at tag
      rw [Option.bind_some, tag]

theorem HasKinds.parents {c : Option Owned} {ks : KindPath} (h : HasKinds c ks) : PartsAbove c ks.path := by
  intro r i s eq
  obtain ⟨a, b, rfl, rfl, eq'⟩ := List.map_eq_append_iff.1 eq
  obtain ⟨x, b', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 eq'
  rw [show kindAt c (a.map Prod.snd) = some x.1 from h a x.1 x.2 b' rfl]
  rfl

/-- The kinds of a content above a place are one list. -/
theorem has_of_parents : ∀ {q : Path} {c : Option Owned}, PartsAbove c q → ∃ ks : KindPath, ks.path = q ∧ HasKinds c ks
  | [], c, _ => ⟨[], rfl, has_nil c⟩
  | i :: q, c, h => by
    have first := h [] i q rfl
    rw [kindAt_nil] at first
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 first
    obtain ⟨ks, path, rest⟩ := has_of_parents (q := q) (c := c.bind fun w => w.at? [i]) fun r j s eq => by
      rw [← kindAt_append]
      exact h ([i] ++ r) j s (by rw [eq]; rfl)
    exact ⟨(k, i) :: ks, congrArg (i :: ·) path, has_cons.2 ⟨hk, rest⟩⟩

theorem HasKinds.kept {a b : Option Owned} {ks : KindPath} (h : HasKinds a ks) (same : KindsKept a b ks.path) : HasKinds b ks :=
  fun r k i s eq => (same (KindPath.path r) i (KindPath.path s) (by rw [eq]; simp [KindPath.path])).trans (h r k i s eq)

/-! ## A content that mixes two -/

theorem omix_at {a b c : Option Owned} (h : OMix a b c) (q : Path) :
    OMix (a.bind fun x => x.at? q) (b.bind fun x => x.at? q) (c.bind fun x => x.at? q) := by
  rcases h with rfl | rfl | ⟨u, v, w, rfl, rfl, rfl, m⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact m.at q

theorem header_agg {hp : Bool} {t : Nat} {ps : Parts} {z : Owned} (h : SameHeader (.agg hp t ps) z) :
    ∃ hp' qs, z = .agg hp' t qs ∧ ps.length = qs.length := by
  obtain ⟨tag, count⟩ := h
  cases z with
  | agg hp' t' qs =>
    obtain rfl : t = t' := Option.some.inj tag
    exact ⟨hp', qs, rfl, count⟩
  | _ => cases tag

theorem Stands.mixed {a b c : Option Owned} {q : Path} (m : OMix a b c) (ha : Stands a q) (hb : Stands b q) :
    Stands c q := by
  intro r i s eq
  obtain ⟨hp, t, ps, ea, la⟩ := ha r i s eq
  obtain ⟨hp', t', ps', eb, lb⟩ := hb r i s eq
  rcases omix_at m r with e | e | ⟨u, v, w, eu, ev, ew, mix⟩
  · exact ⟨hp, t, ps, e.trans ea, la⟩
  · exact ⟨hp', t', ps', e.trans eb, lb⟩
  · obtain rfl : u = .agg hp t ps := Option.some.inj (eu.symm.trans ea)
    obtain rfl : v = .agg hp' t' ps' := Option.some.inj (ev.symm.trans eb)
    rcases mix.header with h | h
    · obtain ⟨k, ys, rfl, len⟩ := header_agg h
      exact ⟨k, t, ys, ew, len ▸ la⟩
    · obtain ⟨k, ys, rfl, len⟩ := header_agg h
      exact ⟨k, t', ys, ew, len ▸ lb⟩

/-- Each value of a mixed content has the kind of the one there in one of the two. -/
theorem kinds_mixed {a b c : Option Owned} (m : OMix a b c) (r : Path) :
    kindAt c r = kindAt a r ∨ kindAt c r = kindAt b r := by
  unfold kindAt
  rcases omix_at m r with e | e | ⟨u, v, w, ha, hb, hc, mix⟩
  · exact .inl (by rw [e])
  · exact .inr (by rw [e])
  · rw [ha, hb, hc]
    have same : ∀ {x z : Owned}, SameParts x z → z.kind? = x.kind? := by
      intro x z h
      cases h with
      | agg => rfl
      | keyed _ _ h => exact congrArg (fun n => some (PartsKind.table n)) h.symm
    cases mix with
    | left => exact .inl rfl
    | right => exact .inr rfl
    | parts _ _ _ head => exact head.imp same same

/-- A value keeps its kind where its node is kept. -/
theorem kind_of_node {x y : Owned} (h : x.node = y.node) : x.kind? = y.kind? := by
  cases x <;> cases y <;> simp_all [Owned.node, Owned.kind?]

theorem kindAt_of_node {a b : Option Owned} {r : Path}
    (h : (a.bind fun w => w.at? r).map Owned.node = (b.bind fun w => w.at? r).map Owned.node) :
    kindAt a r = kindAt b r := by
  unfold kindAt
  generalize (a.bind fun w => w.at? r) = x at h ⊢
  generalize (b.bind fun w => w.at? r) = y at h ⊢
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases y with
    | none => cases h
    | some y => exact kind_of_node (Option.some.inj h)

/-- A call keeps the kind of a value where it keeps how the value is stored. -/
theorem kindAt_of_layout {a b : Option Owned} {r : Path} (h : writeShapeAt a r = writeShapeAt b r) :
    kindAt a r = kindAt b r := by
  unfold writeShapeAt at h
  unfold kindAt
  generalize (a.bind fun w => w.at? r) = x at h ⊢
  generalize (b.bind fun w => w.at? r) = y at h ⊢
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases y with
    | none => cases h
    | some y =>
      have same : x.writeShape = y.writeShape := Option.some.inj h
      show x.kind? = y.kind?
      clear h
      cases x <;> cases y <;> simp_all [Owned.writeShape, Owned.kind?]

/-- A part that is set changes the kind of no value above a place it is not itself above. -/
theorem kinds_set {a b : Owned} {q u r s : Path} {i : Nat} {y : Option Owned} (set : a.setAt q y = some b)
    (off : q <+: u → q = u) (eq : u = r ++ i :: s) : kindAt (some b) r = kindAt (some a) r := by
  refine kindAt_of_node (AlikeProof.setAt_node_beside set fun pre => ?_)
  have same := off (pre.trans ⟨i :: s, eq.symm⟩)
  have short := pre.length_le
  rw [same, eq, List.length_append, List.length_cons] at short
  omega

/-! ## The steps of a path -/

/-- A step with its subscript any one. -/
def star : SStep → SStep
  | .index _ => .index "*"
  | s => s

theorem storage_shape : ∀ p : SPath, shapeStorage p.shape = p.map star
  | [] => rfl
  | s :: p => by
    have rest := storage_shape p
    unfold shapeStorage SPath.shape at rest ⊢
    cases s <;> simp [star, rest]

theorem storage_append (a b : List ShapeStep) : shapeStorage (a ++ b) = shapeStorage a ++ shapeStorage b :=
  List.filterMap_append ..

theorem storage_runs (cs : List RangeStep) : shapeStorage (cs.map .run) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs _ =>
    unfold shapeStorage
    simp

/-- A subscript stands for any, whatever its name. -/
theorem wild_star : ∀ (P : SPath) (projected : Bool) (o : Option Owned) (ty : σ.Ty),
    wildParts σ projected o ty (P.map star) = wildParts σ projected o ty P
  | [], _, _, _ => rfl
  | .field f :: P, projected, o, ty => by
    show wildParts σ projected o ty (.field f :: P.map star) = _
    rw [wildParts, wildParts]
    simp only [wild_star P]
  | .payload vn f :: P, projected, o, ty => by
    show wildParts σ projected o ty (.payload vn f :: P.map star) = _
    rw [wildParts, wildParts]
    simp only [wild_star P]
  | .index s :: P, projected, o, ty => by
    show wildParts σ projected o ty (.index "*" :: P.map star) = _
    rw [wildParts, wildParts]
    simp only [wild_star P]

/-- What the rest of a path names from a part of its start, the whole names. -/
theorem wild_join : ∀ (a : SPath) {b : SPath} {projected : Bool} {o : Option Owned} {ty : σ.Ty} {y z : Path × σ.Ty},
    y ∈ wildParts σ projected o ty a →
    z ∈ wildParts σ (projected && a.isEmpty) (o.bind fun w => w.at? y.1) y.2 b →
      (y.1 ++ z.1, z.2) ∈ wildParts σ projected o ty (a ++ b)
  | [], b, projected, o, ty, y, z, hy, hz => by
    rw [wildParts, List.mem_singleton] at hy
    subst hy
    rw [List.isEmpty_nil, Bool.and_true] at hz
    have hz : z ∈ wildParts σ projected (o.bind fun w => w.at? []) ty b := hz
    rw [Writes.bind_at_nil] at hz
    exact hz
  | s :: a, b, projected, o, ty, y, z, hy, hz => by
    obtain ⟨u, hu, v, hv, rfl⟩ := wildParts_cons.1 hy
    rw [List.isEmpty_cons, Bool.and_false] at hz
    have hz : z ∈ wildParts σ false (o.bind fun w => w.at? (u.1 ++ v.1)) v.2 b := hz
    rw [bind_at_append] at hz
    refine wildParts_cons.2 ⟨u, hu, (v.1 ++ z.1, z.2), wild_join a hv (by rw [Bool.false_and]; exact hz), ?_⟩
    show (u.1 ++ v.1 ++ z.1, z.2) = (u.1 ++ (v.1 ++ z.1), z.2)
    rw [List.append_assoc]

/-- A header discards the suffix of a covered location when joining it.
The discarded steps become part of the witness below the common prefix. -/
theorem trail_of_takes {l d : HeaderLoc} (takes : l.takesIn d = true) (empty : l.suffix = []) (T : SPath) :
    l.mode = d.mode ∧ ∃ U, trail l U = trail d T := by
  unfold HeaderLoc.takesIn at takes
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at takes
  obtain ⟨⟨_, mode⟩, takes⟩ := takes
  refine ⟨mode, ?_⟩
  by_cases cover : l.cover = true
  · rw [ite_eq_left cover] at takes
    obtain ⟨X, steps⟩ := List.isPrefixOf_iff_prefix.1 (Bool.and_eq_true_iff.1 takes).1
    have storage : d.storage = l.storage ++ shapeStorage X := by
      unfold HeaderLoc.storage
      rw [← steps, storage_append]
    refine ⟨shapeStorage X ++ (if d.cover then T ++ shapeStorage d.suffix else []), ?_⟩
    simp [trail, cover, storage, mode, empty, shapeStorage, List.append_assoc]
  · rw [ite_eq_right cover, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at takes
    exact ⟨[], by simp [trail, HeaderLoc.storage, cover, takes.1, takes.2, mode]⟩

/-! ## The places of a location -/

theorem tagsTo_isEmpty (c : Option Owned) (p : Path) : (tagsTo c p).isEmpty = p.isEmpty := by cases p <;> rfl

theorem tagged_isEmpty {r : Tagged} {s : Path} (h : r.map Prod.snd = s) : r.isEmpty = s.isEmpty := by
  subst h
  cases r <;> rfl

/-- The steps the location stands for along `T` lead along `ks` and then along `s`
to the type `el`, whatever the values on `s` are. Of a run the place is one of its elements. -/
def StepsAlong (σ : StateSetting) (l : HeaderLoc) (projected : Bool) (ty : σ.Ty) (T : SPath) (el : σ.Ty) (ks : KindPath)
    (s : Path) : Prop :=
  ∀ r : Tagged, r.map Prod.snd = s → TagSteps σ projected ty (trail l T) (ks.tags ++ r) el

theorem StepsAlong.along {l : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath} {ks : KindPath} {s : Path}
    (f : StepsAlong σ l projected ty T el ks s) {c : Option Owned} (h : HasKinds c ks) :
    TagSteps σ projected ty (trail l T) (tagsTo c (ks.path ++ s)) el := by
  rw [tagsTo_append, h.tags]
  exact f _ (tagsTo_numbers _ _)

/-- The location names the place in each content with these kinds. -/
theorem StepsAlong.names (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath} {ks : KindPath}
    {s : Path} (f : StepsAlong σ l projected ty T el ks s) {w : Owned} (h : HasKinds (some w) ks) :
    l.names σ projected w ty el (ks.path ++ s) = true :=
  names_of_trail laws (f.along h)

/-- Steps along values that are all there. -/
theorem StepsAlong.of_steps {l : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath} {ks : KindPath} {c : Option Owned}
    (h : HasKinds c ks) (steps : TagSteps σ projected ty (trail l T) (tagsTo c ks.path) el) :
    StepsAlong σ l projected ty T el ks [] := by
  intro r eq
  obtain rfl := List.map_eq_nil_iff.1 eq
  rw [List.append_nil, ← h.tags]
  exact steps

theorem StepsAlong.same {l d : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T U : SPath} {ks : KindPath} {s : Path}
    (f : StepsAlong σ d projected ty T el ks s) (eq : trail l U = trail d T) : StepsAlong σ l projected ty U el ks s :=
  fun r h => by rw [eq]; exact f r h

/-- A subscript stands for any, whatever its name. -/
theorem steps_stars {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    TagSteps σ projected ty (P.map star) s t := by
  induction h with
  | here => exact .here _ _
  | field hf _ ih => exact .field hf ih
  | payload hv hf hn _ ih => exact .payload hv hf hn ih
  | index he hb _ ih => exact .index he hb ih

theorem StepsAlong.stars {l d : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T U : SPath} {ks : KindPath} {s : Path}
    (f : StepsAlong σ d projected ty T el ks s) (eq : trail l U = (trail d T).map star) :
    StepsAlong σ l projected ty U el ks s :=
  fun r h => by rw [eq]; exact steps_stars (f r h)

/-- Steps that need no value on the way may go on from a place that may be vacant. -/
theorem StepsAlong.append {l l' : HeaderLoc} {projected : Bool} {ty el el' : σ.Ty} {T T' P : SPath} {ks : KindPath}
    {s r : Path} (f : StepsAlong σ l projected ty T el ks s) (eq : trail l' T' = trail l T ++ P)
    (steps : ∀ t : Tagged, t.map Prod.snd = r → TagSteps σ (projected && (ks.path ++ s).isEmpty) el P t el') :
    StepsAlong σ l' projected ty T' el' ks (s ++ r) := by
  intro t ht
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 ht
  rw [eq, ← List.append_assoc]
  refine (f a ha).append ?_
  have same : (ks.tags ++ a).isEmpty = (ks.path ++ s).isEmpty := by
    rw [empty_append, empty_append, tagged_isEmpty ha]
    cases ks <;> rfl
  rw [same]
  exact steps b hb

/-- Steps that go on along values that are there make the whole path one of them. -/
theorem StepsAlong.solid {l l' : HeaderLoc} {projected : Bool} {ty el el' : σ.Ty} {T T' P : SPath} {ks ks' : KindPath}
    {s r : Path} {c : Option Owned} (f : StepsAlong σ l projected ty T el ks s) (h : HasKinds c ks) (h' : HasKinds c ks')
    (path : ks'.path = (ks.path ++ s) ++ r) (eq : trail l' T' = trail l T ++ P)
    (steps : TagSteps σ (projected && (ks.path ++ s).isEmpty) el P
      (tagsTo (c.bind fun w => w.at? (ks.path ++ s)) r) el') :
    StepsAlong σ l' projected ty T' el' ks' [] := by
  refine StepsAlong.of_steps h' ?_
  rw [eq, path, tagsTo_append]
  refine (f.along h).append ?_
  rw [tagsTo_isEmpty]
  exact steps

theorem StepsAlong.takes {l d : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath} {ks : KindPath} {s : Path}
    (takes : l.takesIn d = true) (empty : l.suffix = []) (f : StepsAlong σ d projected ty T el ks s) :
    ∃ U, StepsAlong σ l projected ty U el ks s := by
  obtain ⟨_, U, eq⟩ := trail_of_takes takes empty T
  exact ⟨U, f.same eq⟩

/-! ## Parts of what a location names -/

/-- The location of a place below an element of a run, or below a saved
reference (`State.locationsIn`). A cover also says whether the place may be a
length of selected entries, as `number` says of the part, and any other whether
it is the number of entries a parameter refers to (`counted`). -/
def childLoc (l : HeaderLoc) (way : SPath) (number counted : Bool) : HeaderLoc :=
  if l.cover then { l with suffix := l.suffix ++ way.shape, mode := none, lengths := l.lengths || number }
  else { l with steps := l.steps ++ way.shape, mode := none, number := counted }

/-- The location of a run taken of what the location names. -/
def runLoc (l : HeaderLoc) (steps : List RangeStep) (mode : Option RangeMode) : HeaderLoc :=
  if l.cover then { l with mode } else { l with steps := l.steps ++ steps.map .run, mode }

/-- A subscript of the way selects the element of the run the location names,
and the way below one place starts there. -/
def Way (l : HeaderLoc) (way rest : SPath) : Prop :=
  (l.mode.isSome = true ∧ ∃ x, way = .index x :: rest) ∨ (l.mode = none ∧ way = rest)

theorem trail_child {l : HeaderLoc} {way rest : SPath} (h : Way l way rest) (number counted : Bool) (T : SPath) :
    trail (childLoc l way number counted) T = trail l T ++ rest.map star := by
  have last : way.map star = lastOf l.mode ++ rest.map star := by
    rcases h with ⟨run, x, rfl⟩ | ⟨one, rfl⟩
    · simp [lastOf, run, star]
    · simp [lastOf, one]
  unfold trail childLoc
  by_cases cover : l.cover = true
  · simp [cover, HeaderLoc.storage, storage_append, storage_shape, last, lastOf, List.append_assoc]
  · simp [cover, HeaderLoc.storage, storage_append, storage_shape, last, lastOf, List.append_assoc]

theorem trail_run (l : HeaderLoc) (steps : List RangeStep) (m : RangeMode) (T : SPath) :
    trail (runLoc l steps (some m)) T = trail { l with mode := none } T ++ [.index "*"] := by
  unfold trail runLoc
  by_cases cover : l.cover = true
  · simp [cover, HeaderLoc.storage, lastOf, List.append_assoc]
  · simp [cover, HeaderLoc.storage, storage_append, storage_runs, lastOf]

theorem trail_slice {l : HeaderLoc} (run : l.mode.isSome = true) (steps : List RangeStep) (m : RangeMode) (T : SPath) :
    trail (runLoc l steps (some m)) T = trail l T := by
  have same : trail l T = trail { l with mode := none } T ++ [.index "*"] := by
    unfold trail lastOf
    simp [run, HeaderLoc.storage]
  rw [trail_run, ← same]

theorem trail_taken {l : HeaderLoc} (one : l.mode = none) (steps : List RangeStep) (m : RangeMode) (T : SPath) :
    trail (runLoc l steps (some m)) T = trail l T ++ [.index "*"] := by
  have same : ({ l with mode := none } : HeaderLoc) = l := by
    cases l
    cases one
    rfl
  rw [trail_run, same]

/-- The step to an element or an entry reads no value on its way. -/
theorem slot_steps {projected : Bool} {ty el : σ.Ty} {k : Nat} (wild : σ.wildElement ty = some el) (x : String)
    (t : Tagged) (ht : t.map Prod.snd = slotsBelow σ projected ty ++ [k]) :
    TagSteps σ projected ty [.index x] t el := by
  obtain ⟨b, e, rfl, hb, he⟩ := List.map_eq_append_iff.1 ht
  obtain ⟨z, r, rfl, _, hr⟩ := List.map_eq_cons_iff.1 he
  obtain rfl := List.map_eq_nil_iff.1 hr
  exact .index wild hb (.here _ _)

end NamedPlaces
end StateProof
end Kernel
