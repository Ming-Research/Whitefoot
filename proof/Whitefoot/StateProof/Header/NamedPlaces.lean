module

public import Whitefoot.StateProof.Header.Places
public import Whitefoot.StateProof.Header.Observed

/-!
# One place a header's location names (REF-1, STATE-5, #2195)

`HeaderLoc.names` lists the places of a content a location names. This file
follows one of them.

- `Stands`: every part above the place is a sequence that has the next one.
- `Named`: a path of steps the location stands for leads to the place. Below a
  known prefix the steps after it (`T`) are given, so that two contents can be
  said to name a place alike.
- `Named.names`: a location that takes in the one a place is named by names it.
- `Named.child`, `Named.slice`, `Named.taken`: the parts of what a location
  names are named by the locations `State.locationsIn` gives them.
- `Named.mixed`: a content that mixes two that name a place alike names it.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace NamedPlaces

open HeaderPlaces

variable {σ : StateSetting}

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

/-- Only the tags at proper prefixes matter to payload selection.
Each may come from either of the contents naming the path. -/
def TagsFrom (a b c : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s →
    (c.bind (·.at? r)).bind Owned.tag? = (a.bind (·.at? r)).bind Owned.tag? ∨
    (c.bind (·.at? r)).bind Owned.tag? = (b.bind (·.at? r)).bind Owned.tag?

theorem TagsFrom.below {a b c : Option Owned} {r q : Path} (m : TagsFrom a b c (r ++ q)) :
    TagsFrom (a.bind (·.at? r)) (b.bind (·.at? r)) (c.bind (·.at? r)) q := by
  intro d i s eq
  have at_ := m (r ++ d) i s (by rw [eq, List.append_assoc])
  rwa [bind_at_append, bind_at_append a, bind_at_append b] at at_

theorem TagsFrom.here {a b c : Option Owned} {i : Nat} {q : Path} (m : TagsFrom a b c (i :: q)) :
    c.bind Owned.tag? = a.bind Owned.tag? ∨ c.bind Owned.tag? = b.bind Owned.tag? := by
  have at_ := m [] i q rfl
  cases a <;> cases b <;> cases c <;> exact at_

/-- The tag at each proper prefix, including the root for a nonempty path. -/
def TagsKept (a b : Option Owned) (q : Path) : Prop :=
  ∀ r i s, q = r ++ i :: s →
    (b.bind (·.at? r)).bind Owned.tag? = (a.bind (·.at? r)).bind Owned.tag?

theorem TagsKept.refl (a : Option Owned) (q : Path) : TagsKept a a q := fun _ _ _ _ => rfl

theorem TagsKept.symm {a b : Option Owned} {q : Path} (h : TagsKept a b q) : TagsKept b a q :=
  fun r i s eq => (h r i s eq).symm

theorem TagsKept.trans {a b c : Option Owned} {q : Path} (h : TagsKept a b q) (h' : TagsKept b c q) :
    TagsKept a c q :=
  fun r i s eq => (h' r i s eq).trans (h r i s eq)

theorem TagsKept.below {a b : Option Owned} {r q : Path} (h : TagsKept a b (r ++ q)) :
    TagsKept (a.bind (·.at? r)) (b.bind (·.at? r)) q := by
  intro d i s eq
  have at_ := h (r ++ d) i s (by rw [eq, List.append_assoc])
  rwa [bind_at_append b, bind_at_append a] at at_

theorem TagsKept.part {hp k : Bool} {t u i : Nat} {ys xs : Parts} {q : Path}
    (h : TagsKept (some (.agg hp t ys)) (some (.agg k u xs)) (i :: q)) :
    TagsKept (ys.get? i).join (xs.get? i).join q := by
  intro r j s eq
  have at_ := h (i :: r) j s (by rw [eq]; rfl)
  simp only [Option.bind_some] at at_
  rw [at_cons, at_part, at_cons, at_part] at at_
  exact at_

/-- A content whose tags come from two that agree with a third agrees with it. -/
theorem TagsFrom.agree {a b c d : Option Owned} {q : Path} (m : TagsFrom a b c q) (ha : TagsKept d a q)
    (hb : TagsKept d b q) : TagsKept d c q :=
  fun r i s eq => (m r i s eq).elim (fun e => e.trans (ha r i s eq)) fun e => e.trans (hb r i s eq)

/-- All the contents have the same tags above the place. -/
def TagsAgree (cs : List (Option Owned)) (q : Path) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs, TagsKept c d q

theorem TagsAgree.nil (cs : List (Option Owned)) : TagsAgree cs [] := by
  intro _ _ _ _ r i s eq
  cases r <;> cases eq

theorem TagsAgree.same {cs : List (Option Owned)} {c : Option Owned} (h : ∀ d ∈ cs, d = c) (q : Path) :
    TagsAgree cs q := by
  intro x hx y hy
  rw [h x hx, h y hy]
  exact .refl _ _

theorem TagsAgree.mono {cs ds : List (Option Owned)} {q : Path} (h : TagsAgree cs q) (sub : ds ⊆ cs) :
    TagsAgree ds q := fun c hc d hd => h c (sub hc) d (sub hd)

theorem TagsAgree.cons {cs : List (Option Owned)} {c d : Option Owned} {q : Path} (h : TagsAgree cs q)
    (hd : d ∈ cs) (same : TagsKept d c q) : TagsAgree (c :: cs) q := by
  have each : ∀ e ∈ c :: cs, TagsKept d e q := by
    intro e he
    rcases List.mem_cons.1 he with eq | he
    · rw [eq]
      exact same
    · exact h d hd e he
  exact fun x hx y hy => (each x hx).symm.trans (each y hy)

theorem tags_mixed {a b c : Option Owned} (m : OMix a b c) (q : Path) : TagsFrom a b c q := by
  intro r _ _ _
  rcases omix_at m r with e | e | ⟨u, v, w, ha, hb, hc, mix⟩
  · exact .inl (by rw [e])
  · exact .inr (by rw [e])
  · rw [ha, hb, hc]
    exact mix.header.imp (fun h => h.1.symm) fun h => h.1.symm

/-- What a path names in two contents it names in one that mixes them. -/
theorem wild_mixed : ∀ (P : SPath) {projected : Bool} {a b c : Option Owned} {ty : σ.Ty} {x : Path × σ.Ty},
    TagsFrom a b c x.1 → Stands c x.1 → x ∈ wildParts σ projected a ty P → x ∈ wildParts σ projected b ty P →
      x ∈ wildParts σ projected c ty P
  | [], _, _, _, _, _, _, _, _, ha, _ => by
    rw [wildParts] at ha ⊢
    exact ha
  | .field f :: P, projected, a, b, c, ty, x, m, st, ha, hb => by
    rw [wildParts] at ha hb ⊢
    cases hf : σ.field ty f with
    | none =>
      rw [hf] at ha
      cases ha
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at ha hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      obtain ⟨z, hz, eq⟩ := List.mem_map.1 hb
      obtain rfl : z = y := by
        obtain ⟨h1, h2⟩ := Prod.mk.inj eq
        exact Prod.ext (List.cons.inj h1).2 h2
      exact List.mem_map.2 ⟨z, wild_mixed P (TagsFrom.below (r := [i]) m) (Stands.below (p := [i]) st) hy hz, rfl⟩
  | .payload vn f :: P, projected, a, b, c, ty, x, m, st, ha, hb => by
    obtain ⟨vs, i, el, hv, hf, hc, y, hy, rfl⟩ := payload_mem ha
    obtain ⟨vs', i', el', hv', hf', hc', z, hz, eq⟩ := payload_mem hb
    obtain rfl : vs = vs' := Option.some.inj (hv.symm.trans hv')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hf.symm.trans hf'))
    obtain rfl : y = z := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (List.cons.inj h1).2 h2
    have tag := TagsFrom.here (i := i) (q := y.1) m
    have hc'' : ((c.bind Owned.tag?).isSome && indexIn vn vs == c.bind Owned.tag?) = true := by
      rcases tag with e | e
      · rw [e]
        exact hc
      · rw [e]
        exact hc'
    rw [wildParts_payload hv hf hc'']
    exact List.mem_map.2 ⟨y, wild_mixed P (TagsFrom.below (r := [i]) m) (Stands.below (p := [i]) st) hy hz, rfl⟩
  | .index s :: P, projected, a, b, c, ty, x, m, st, ha, hb => by
    rw [wildParts] at ha hb ⊢
    cases he : σ.wildElement ty with
    | none =>
      rw [he] at ha
      cases ha
    | some el =>
      rw [he] at ha hb
      cases hsa : a.bind (·.at? (slotsBelow σ projected ty)) with
      | none =>
        rw [hsa] at ha
        cases ha
      | some sa =>
        cases hsb : b.bind (·.at? (slotsBelow σ projected ty)) with
        | none =>
          rw [hsb] at hb
          cases hb
        | some sb =>
          rw [hsa] at ha
          rw [hsb] at hb
          obtain ⟨k, _, ha⟩ := List.mem_flatMap.1 ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          obtain ⟨k', _, hb⟩ := List.mem_flatMap.1 hb
          obtain ⟨z, hz, eq⟩ := List.mem_map.1 hb
          obtain ⟨h1, h2⟩ := Prod.mk.inj eq
          obtain ⟨rfl, h3⟩ := List.cons.inj (List.append_cancel_left h1)
          obtain rfl : z = y := Prod.ext h3 h2
          have mid := TagsFrom.below (r := slotsBelow σ projected ty) m
          obtain ⟨hp, t, ps, at_, lt⟩ := st (slotsBelow σ projected ty) k' z.1 rfl
          have ea : (a.bind fun x => x.at? (slotsBelow σ projected ty)) = some sa := hsa
          have eb : (b.bind fun x => x.at? (slotsBelow σ projected ty)) = some sb := hsb
          rw [ea, eb, at_] at mid
          have st' := Stands.below (p := slotsBelow σ projected ty) st
          rw [at_] at st'
          have hsc : c.bind (·.at? (slotsBelow σ projected ty)) = some (.agg hp t ps) := at_
          rw [hsc]
          exact List.mem_flatMap.2 ⟨k', List.mem_range.2 lt,
            List.mem_map.2 ⟨z, wild_mixed P (TagsFrom.below (r := [k']) mid) (Stands.below (p := [k']) st') hy hz, rfl⟩⟩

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

/-! ## The places of a location -/

/-- The step from a run to one of its elements. -/
def lastOf (m : Option RangeMode) : SPath := if m.isSome then [.index "*"] else []

/-- The steps to a place of the location, `T` those after a known prefix. -/
def trail (l : HeaderLoc) (T : SPath) : SPath :=
  l.storage ++ ((if l.cover then T ++ shapeStorage l.suffix else []) ++ lastOf l.mode)

/-- The location names the place `q` of the content `w` along `T`: its steps
lead there, to the type `el`. Of a run the place is one of its elements. The
place may be vacant. -/
structure Named (σ : StateSetting) (l : HeaderLoc) (projected : Bool) (w : Owned) (ty : σ.Ty) (T : SPath) (el : σ.Ty)
    (q : Path) : Prop where
  along : (q, el) ∈ wildParts σ projected (some w) ty (trail l T)
  stands : Stands (some w) q

/-- A content that mixes two that name a place alike names it. -/
theorem Named.mixed {l : HeaderLoc} {projected : Bool} {a b c : Owned} {ty el : σ.Ty} {T : SPath} {q : Path}
    (m : Mix a b c) (ha : Named σ l projected a ty T el q) (hb : Named σ l projected b ty T el q) :
    Named σ l projected c ty T el q := by
  have om : OMix (some a) (some b) (some c) := .inr (.inr ⟨a, b, c, rfl, rfl, rfl, m⟩)
  have stands := Stands.mixed om ha.stands hb.stands
  exact ⟨wild_mixed _ (tags_mixed om _) stands ha.along hb.along, stands⟩

/-- A part that a path below a prefix leads to is among those listed, where
each value above it is an aggregate. -/
theorem parts_listed (laws : StateLaws σ) {R T : SPath} {projected : Bool} {w : Owned} {ty : σ.Ty}
    {y : Path × σ.Ty} (hy : y ∈ wildParts σ projected (some w) ty (R ++ T)) (st : Stands (some w) y.1) :
    y ∈ partsBelow σ projected w ty R := by
  rcases List.eq_nil_or_concat T with rfl | ⟨T0, s, rfl⟩
  · rw [List.append_nil] at hy
    exact List.mem_append_left _ hy
  · rw [List.concat_eq_append, ← List.append_assoc] at hy
    obtain ⟨u, hu, z, hz, rfl⟩ := wildParts_append (R ++ T0) hy
    have flag := stepsTo_isEmpty (wildParts_steps [s] _ _ _ z hz)
    have present : ∃ v, w.at? u.1 = some v := by
      cases eq : z.1 with
      | nil =>
        rw [eq] at flag
        simp at flag
      | cons i r =>
        obtain ⟨_, _, _, e, _⟩ := st u.1 i r (show u.1 ++ z.1 = u.1 ++ i :: r by rw [eq])
        exact ⟨_, e⟩
    obtain ⟨v, hv⟩ := present
    have e : ((some w).bind fun a => a.at? u.1) = some v := hv
    rw [e, ← stepsTo_isEmpty (wildParts_steps _ _ _ _ u hu)] at hz
    obtain ⟨t, ht, hz⟩ := step_listed laws hz
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(u.1, v, u.2), below_listed laws hu hv,
      List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨z, hz, rfl⟩⟩⟩)

/-- The part following a cover includes the suffix added after the
reference was saved. Only the intervening steps are arbitrary. -/
theorem Named.names_self (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned}
    {ty el : σ.Ty} {T : SPath} {q : Path} (n : Named σ l projected w ty T el q) :
    l.names σ projected w ty el q = true := by
  have along := n.along
  unfold HeaderLoc.names
  refine List.any_eq_true.2 ⟨(q, el), ?_, by rw [laws.same_ty_refl, beq_self_eq_true]; rfl⟩
  by_cases cover : l.cover = true
  · rw [ite_eq_left cover]
    have path : trail l T = (l.storage ++ T) ++ (shapeStorage l.suffix ++ lastOf l.mode) := by
      simp [trail, cover, List.append_assoc]
    rw [path] at along
    obtain ⟨y, hy, z, hz, eq⟩ := wildParts_append _ along
    have eq : (q, el) = (y.1 ++ z.1, z.2) := eq
    have split : q = y.1 ++ z.1 := congrArg Prod.fst eq
    have above : Stands (some w) y.1 := by
      have h := n.stands
      rw [split] at h
      exact h.above
    have flag := stepsTo_isEmpty (wildParts_steps _ _ _ _ y hy)
    rw [← flag] at hz
    exact List.mem_flatMap.2 ⟨y, parts_listed laws hy above, List.mem_map.2 ⟨z, hz, eq.symm⟩⟩
  · rw [ite_eq_right cover]
    unfold trail at along
    rw [ite_eq_right cover, List.nil_append] at along
    exact along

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

theorem Named.names (laws : StateLaws σ) {l d : HeaderLoc} {projected : Bool} {w : Owned} {ty el : σ.Ty}
    {T : SPath} {q : Path} (takes : l.takesIn d = true) (empty : l.suffix = [])
    (n : Named σ d projected w ty T el q) : l.names σ projected w ty el q = true := by
  obtain ⟨_, U, he⟩ := trail_of_takes takes empty T
  exact Named.names_self laws (T := U) ⟨by rw [he]; exact n.along, n.stands⟩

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

/-- A part below what a location names is named by the part's location. -/
theorem Named.child {l : HeaderLoc} {projected : Bool} {w : Owned} {ty el el' : σ.Ty} {T way rest : SPath}
    {q r : Path} (n : Named σ l projected w ty T el q) (h : Way l way rest)
    (steps : (r, el') ∈ wildParts σ (projected && q.isEmpty) (w.at? q) el rest) (stands : Stands (w.at? q) r)
    (number counted : Bool) : Named σ (childLoc l way number counted) projected w ty T el' (q ++ r) := by
  refine ⟨?_, Stands.join n.stands stands⟩
  rw [trail_child h]
  refine wild_join (trail l T) (y := (q, el)) (z := (r, el')) n.along ?_
  rw [wild_star, ← stepsTo_isEmpty (wildParts_steps _ _ _ _ _ n.along)]
  exact steps

/-- The elements of a run taken of a run are among its own. -/
theorem Named.slice {l : HeaderLoc} {projected : Bool} {w : Owned} {ty el : σ.Ty} {T : SPath} {q : Path}
    (n : Named σ l projected w ty T el q) (run : l.mode.isSome = true) (steps : List RangeStep) (m : RangeMode) :
    Named σ (runLoc l steps (some m)) projected w ty T el q := by
  refine ⟨?_, n.stands⟩
  have same : trail l T = trail { l with mode := none } T ++ [.index "*"] := by
    unfold trail lastOf
    simp [run, HeaderLoc.storage]
  rw [trail_run, ← same]
  exact n.along

/-- The slots of a place a location names are named by the location of a run
taken of it. -/
theorem Named.taken {l : HeaderLoc} {projected : Bool} {w s : Owned} {ty el e : σ.Ty} {T : SPath} {q : Path} {k : Nat}
    (n : Named σ l projected w ty T el q) (one : l.mode = none) (element : σ.element el = some e)
    (slots : (w.at? q).bind (·.at? (slotsBelow σ (projected && q.isEmpty) el)) = some s) (listed : k ∈ s.partNumbers)
    (stands : Stands (w.at? q) (slotsBelow σ (projected && q.isEmpty) el ++ [k])) (steps : List RangeStep)
    (m : RangeMode) :
    Named σ (runLoc l steps (some m)) projected w ty T e (q ++ (slotsBelow σ (projected && q.isEmpty) el ++ [k])) := by
  refine ⟨?_, Stands.join n.stands stands⟩
  have same : ({ l with mode := none } : HeaderLoc) = l := by
    cases l
    cases one
    rfl
  rw [trail_run, same]
  refine wild_join (trail l T) (y := (q, el)) (z := (_, e)) n.along ?_
  rw [← stepsTo_isEmpty (wildParts_steps _ _ _ _ _ n.along)]
  show _ ∈ wildParts σ (projected && q.isEmpty) (w.at? q) el [.index "*"]
  rw [wildParts, StateSetting.wild_of_element element, slots]
  exact List.mem_flatMap.2 ⟨k, listed, by simp [wildParts]⟩

end NamedPlaces
end StateProof
end Kernel
