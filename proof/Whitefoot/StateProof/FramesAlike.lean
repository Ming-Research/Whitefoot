import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.RelSubstitution
import Whitefoot.StateProof.ReadMap.Through

/-!
# One clause read in two frames (part L8)

A clause looks up the names it holds, and reads through the references of
some of them. So it holds in one frame where it holds in another in which each
name it holds has one value and one type, or is one named constant with one
content (`EntryLike`), and each reference it reads through is valid alike and
leads to one content, at entry and at the point (`LeadsLike`):
`holds_like`, and `exitHolds_like` for a postcondition. The roots of the names
and the histories may differ. A reference the clause holds and does not read
through may lead to different contents, or be valid in one frame alone.

A call uses it: a callee's postconditions, true in the frame of its exit, are
read by the caller in a frame of its own.
-/

namespace Kernel
namespace FramesAlike

open RelSubst ClauseRoots

variable {σ : RelSetting} {f g : RelFrame σ}

/-- The two stores hold one content at each place `h` refers to. -/
def HeldAgree (s1 s2 : Store) (h : Held) : Prop := ∀ q ∈ heldPlaces h, s1.get? q = s2.get? q

/-- What `h` refers to is read alike through the root `r` in `f` and through
the root `r'` in `g`. -/
structure LeadsLike (f g : RelFrame σ) (r r' : Root) (h : Held) : Prop where
  valid : σ.refValid f.history r = σ.refValid g.history r'
  entry : HeldAgree f.entry g.entry h
  now : HeldAgree f.now g.now h

/-- The two frames give the name `x` one value and one type, or both give it
the content of one named constant. -/
def EntryLike (f g : RelFrame σ) (x : String) : Prop :=
  (∃ e e', f.lookup x = some e ∧ g.lookup x = some e' ∧ e.held = e'.held ∧ e.ty = e'.ty) ∨
    (f.lookup x = none ∧ g.lookup x = none ∧ ((σ.constant x).isSome = true →
      f.entry.get? ⟨.constant x, []⟩ = g.entry.get? ⟨.constant x, []⟩ ∧
        f.now.get? ⟨.constant x, []⟩ = g.now.get? ⟨.constant x, []⟩))

/-- The two frames are alike on the names `N`, and on what is read through the
names `T`. A bound variable hides what a root or a constant of its name is. -/
structure Like (f g : RelFrame σ) (N T : String → Prop) : Prop where
  bound : f.bound = g.bound
  entries : ∀ x, N x → List.lookup x f.bound = none → EntryLike f g x
  leads : ∀ x, T x → List.lookup x f.bound = none → ∀ e e', f.lookup x = some e → g.lookup x = some e' →
    LeadsLike f g e.root e'.root e.held

theorem Like.mono {N T N' T' : String → Prop} (h : Like f g N T) (names : ∀ x, N' x → N x)
    (through : ∀ x, T' x → T x) : Like f g N' T' :=
  ⟨h.bound, fun x hx => h.entries x (names x hx), fun x hx => h.leads x (through x hx)⟩

theorem lookup_bound {x y : String} {z : Int} {bound : List (String × Int)}
    (h : List.lookup x ((y, z) :: bound) = none) : x ≠ y ∧ List.lookup x bound = none := by
  by_cases same : x = y
  · subst same
    simp [List.lookup] at h
  · exact ⟨same, by simpa [List.lookup, beq_false_of_ne same] using h⟩

/-- Under a bound variable the frames are alike on it too. -/
theorem Like.bind {N T : String → Prop} (h : Like f g N T) (y : String) (z : Int) :
    Like (f.bind y z) (g.bind y z) (fun x => N x ∨ x = y) (fun x => T x ∨ x = y) := by
  refine ⟨?_, fun x hx free => ?_, fun x hx free => ?_⟩
  · show (y, z) :: f.bound = (y, z) :: g.bound
    rw [h.bound]
  · obtain ⟨other, free⟩ := lookup_bound free
    exact h.entries x (hx.resolve_right other) free
  · obtain ⟨other, free⟩ := lookup_bound free
    intro e e' he he'
    have one := h.leads x (hx.resolve_right other) free e e' he he'
    exact ⟨one.valid, one.entry, one.now⟩

/-- Two cursors that every step reads alike, but for the selection of a
referent, which asks `P` of the roots and the reference. -/
inductive CursorsLike (P : Root → Root → Held → Prop) : Cursor → Cursor → Prop
  | held (r r' : Root) (h : Held) : P r r' h → CursorsLike P (.held r h) (.held r' h)
  | value (v : Owned) : CursorsLike P (.value v) (.value v)
  | place (s1 s2 : Store) (p : Place) : s1.get? p = s2.get? p → CursorsLike P (.place s1 p) (.place s2 p)
  | through (s1 s2 : Store) (h : Held) : HeldAgree s1 s2 h → CursorsLike P (.through s1 h) (.through s2 h)

inductive ReadsLike (P : Root → Root → Held → Prop) : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  | none : ReadsLike P Option.none Option.none
  | some (c1 c2 : Cursor) (ty : σ.Ty) (e : Bool) : CursorsLike P c1 c2 →
      ReadsLike P (Option.some (c1, ty, e)) (Option.some (c2, ty, e))

variable {P Q : Root → Root → Held → Prop}

theorem ReadsLike.mono (weaker : ∀ r r' h, P r r' h → Q r r' h) {o1 o2 : Option (ReadSoFar σ)}
    (h : ReadsLike P o1 o2) : ReadsLike Q o1 o2 := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    refine .some _ _ _ _ ?_
    cases same with
    | held r r' h p => exact .held _ _ _ (weaker _ _ _ p)
    | value v => exact .value v
    | place s1 s2 p same => exact .place _ _ p same
    | through s1 s2 h same => exact .through _ _ h same

theorem ReadsLike.flag {o1 o2 : Option (ReadSoFar σ)} (h : ReadsLike P o1 o2) :
    ReadsLike P (o1.map (relFlag true)) (o2.map (relFlag true)) := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same => exact .some _ _ _ _ same

theorem value_like {c1 c2 : Cursor} (h : CursorsLike P c1 c2) : c1.value? = c2.value? := by
  cases h with
  | held | value | through => rfl
  | place s1 s2 p same => simp only [Cursor.value?, same]

theorem measure_like {c1 c2 : Cursor} (h : CursorsLike P c1 c2) (ty : σ.Ty) (m : String) :
    c1.measure σ ty m = c2.measure σ ty m := by
  cases h with
  | held | value | through => rfl
  | place s1 s2 p same =>
    rw [measure_plain _ ty m (by intro s h e; cases e), measure_plain _ ty m (by intro s h e; cases e)]
    simp only [Cursor.value?, same]

theorem part_like {c1 c2 : Cursor} (h : CursorsLike P c1 c2) (i : Nat) (pre : Path) :
    (c1.part i pre = none ∧ c2.part i pre = none) ∨
      ∃ d1 d2, c1.part i pre = some d1 ∧ c2.part i pre = some d2 ∧ CursorsLike Q d1 d2 := by
  cases h with
  | held r r' h =>
    cases h with
    | owned v =>
      cases e : v.at? (pre ++ [i]) with
      | none => exact .inl ⟨by simp [Cursor.part, e], by simp [Cursor.part, e]⟩
      | some w => exact .inr ⟨.value w, .value w, by simp [Cursor.part, e], by simp [Cursor.part, e], .value w⟩
    | ref | range => exact .inl ⟨rfl, rfl⟩
  | value v =>
    cases e : v.at? (pre ++ [i]) with
    | none => exact .inl ⟨by simp [Cursor.part, e], by simp [Cursor.part, e]⟩
    | some w => exact .inr ⟨.value w, .value w, by simp [Cursor.part, e], by simp [Cursor.part, e], .value w⟩
  | through => exact .inl ⟨rfl, rfl⟩
  | place s1 s2 p same =>
    have below : s1.get? ⟨p.root, p.path ++ (pre ++ [i])⟩ = s2.get? ⟨p.root, p.path ++ (pre ++ [i])⟩ :=
      PlaceFrame.get?_below same (pre ++ [i])
    cases there : (s2.get? ⟨p.root, p.path ++ (pre ++ [i])⟩).isSome with
    | false => exact .inl ⟨by simp [Cursor.part, below, there], by simp [Cursor.part, there]⟩
    | true =>
      exact .inr ⟨.place s1 ⟨p.root, p.path ++ (pre ++ [i])⟩, .place s2 ⟨p.root, p.path ++ (pre ++ [i])⟩,
        by simp [Cursor.part, below, there], by simp [Cursor.part, there], .place _ _ _ below⟩

theorem step_like (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : ReadsLike P o1 o2) :
    ReadsLike Q (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    show ReadsLike Q (partStep parents sel (c1, ty, e)) (partStep parents sel (c2, ty, e))
    simp only [partStep, value_like same]
    cases sel ty c2.value? with
    | none => exact .none
    | some k =>
      show ReadsLike Q ((c1.part k.1 (parents ty)).map _) ((c2.part k.1 (parents ty)).map _)
      rcases part_like (Q := Q) same k.1 (parents ty) with ⟨n1, n2⟩ | ⟨d1, d2, e1, e2, one⟩
      · rw [n1, n2]
        exact .none
      · rw [e1, e2]
        exact .some _ _ _ _ one

theorem index_like (z : Int) {o1 o2 : Option (ReadSoFar σ)} (h : ReadsLike P o1 o2) :
    ReadsLike Q (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := by
  have plain : (∀ c ty e, o1 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) →
      (∀ c ty e, o2 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) →
      ReadsLike Q (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := fun h1 h2 => by
    rw [bind_index z o1 h1, bind_index z o2 h2]
    exact step_like _ _ h
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    cases same with
    | through s1 s2 h held =>
      show ReadsLike Q (stepIndex σ z (.through s1 h, ty, e)) (stepIndex σ z (.through s2 h, ty, e))
      simp only [stepIndex]
      cases σ.element ty with
      | none => exact .none
      | some el =>
        cases at_ : derefStep h (.index z.toNat) with
        | none => exact .none
        | some q =>
          cases q with
          | inr => exact .none
          | inl p =>
            have there : s1.get? p = s2.get? p := by
              cases h with
              | range b es sup =>
                obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 at_
                cases e'
                exact held p (List.mem_of_getElem? hq)
              | owned | ref => cases at_
            simp only [there]
            split
            · exact .some _ _ _ _ (.place _ _ p there)
            · exact .none
    | held | value | place =>
      refine plain (fun c ty e he s hd hc => ?_) (fun c ty e he s hd hc => ?_) <;>
      · subst hc
        cases he

theorem deref_like (a : Bool) {o1 o2 : Option (ReadSoFar σ)} (h : ReadsLike (LeadsLike f g) o1 o2) :
    ReadsLike Q (o1.bind (stepDeref σ f a)) (o2.bind (stepDeref σ g a)) := by
  cases h with
  | none => exact .none
  | some c1 c2 ty e same =>
    show ReadsLike Q (stepDeref σ f a (c1, ty, e)) (stepDeref σ g a (c2, ty, e))
    cases same with
    | held r r' h lead =>
      have content : HeldAgree (if a || e then f.entry else f.now) (if a || e then g.entry else g.now) h := by
        cases a || e
        · exact lead.now
        · exact lead.entry
      simp only [stepDeref]
      generalize (if a || e then f.entry else f.now) = s1 at content ⊢
      generalize (if a || e then g.entry else g.now) = s2 at content ⊢
      cases σ.referent ty with
      | none => exact .none
      | some rty =>
        dsimp only
        rw [lead.valid]
        split
        · cases h with
          | owned => exact .none
          | ref p sup => exact .some _ _ _ _ (.place _ _ p (content p (List.mem_singleton.2 rfl)))
          | range b es sup => exact .some _ _ _ _ (.through _ _ _ content)
        · exact .none
    | value | place | through => exact .none

/-- Reads in the two frames are read alike by every step and every relation. -/
def likeSim (f g : RelFrame σ) : ReadSim f g True where
  W := ReadsLike fun _ _ _ => True
  D := ReadsLike (LeadsLike f g)
  S := ReadsLike (LeadsLike f g)
  weak := fun h => h.mono fun _ _ _ _ => trivial
  strong := fun h => h
  empty := .none
  flag := by
    intro _ o1 o2 h
    exact h.flag
  flagged := by
    intro _ o1 o2 h
    exact h.flag
  field := by
    intro fl o1 o2 h
    rw [stepField_eq]
    exact step_like _ _ h
  payload := by
    intro v fl o1 o2 h
    rw [stepPayload_eq]
    exact step_like _ _ h
  index := by
    intro z o1 o2 h
    exact index_like z h
  deref := by
    intro a _ o1 o2 h
    exact deref_like a h
  value := by
    intro o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show (c1.value?).map Val.ofOwned = (c2.value?).map Val.ofOwned
      rw [value_like same]
  measure := by
    intro m o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show (c1.measure σ ty m).map Val.int = (c2.measure σ ty m).map Val.int
      rw [measure_like same]
  variant := by
    intro neg v o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same =>
      show isVOf σ neg v (c1, ty, e) = isVOf σ neg v (c2, ty, e)
      simp only [isVOf, value_like same]
  whole := by
    intro _ o1 o2 h
    cases h with
    | none => rfl
    | some c1 c2 ty e same => exact value_like same

theorem constRead_like {x : String} (h : (σ.constant x).isSome = true →
      f.entry.get? ⟨.constant x, []⟩ = g.entry.get? ⟨.constant x, []⟩ ∧
        f.now.get? ⟨.constant x, []⟩ = g.now.get? ⟨.constant x, []⟩) (a : Bool) :
    ReadsLike P (constRead σ f a x) (constRead σ g a x) := by
  simp only [constRead]
  cases hc : σ.constant x with
  | none => exact .none
  | some c =>
    obtain ⟨ty, k⟩ := c
    have both := h (by rw [hc]; rfl)
    have same : (if a then f.entry else f.now).get? ⟨.constant x, []⟩ =
        (if a then g.entry else g.now).get? ⟨.constant x, []⟩ := by
      cases a
      · exact both.2
      · exact both.1
    simp only [same]
    split
    · exact .some _ _ _ _ (.place _ _ _ same)
    · exact .none

/-- The frames read the name `x` alike, and select its referent alike where
the reference it holds leads alike. -/
theorem name_like {N T : String → Prop} (h : Like f g N T) {x : String} (hx : N x) (a : Bool)
    (lead : ∀ e e', List.lookup x f.bound = none → f.lookup x = some e → g.lookup x = some e' →
      P e.root e'.root e.held) :
    ReadsLike P (readAt σ f a (.name x)) (readAt σ g a (.name x)) := by
  show ReadsLike P
    (match List.lookup x f.bound with
      | some _ => none
      | none => match f.lookup x with
        | some e => some (.held e.root e.held, e.ty, false)
        | none => constRead σ f a x)
    (match List.lookup x g.bound with
      | some _ => none
      | none => match g.lookup x with
        | some e => some (.held e.root e.held, e.ty, false)
        | none => constRead σ g a x)
  rw [← h.bound]
  cases free : List.lookup x f.bound with
  | some => exact .none
  | none =>
    rcases h.entries x hx free with ⟨e, e', look, look', held, ty⟩ | ⟨none1, none2, constant⟩
    · rw [look, look']
      dsimp only
      rw [← held, ← ty]
      exact .some _ _ _ _ (.held _ _ _ (lead e e' free look look'))
    · rw [none1, none2]
      exact constRead_like constant a

theorem names_like {N T : String → Prop} (h : Like f g N T) {y : String} (hy : N y) :
    NameSim (likeSim f g) Term.name y where
  ty := by
    show (match List.lookup y f.bound with
        | some _ => some (σ.int 64 true)
        | none => match f.lookup y with
          | some e => some e.ty
          | none => (σ.constant y).map (·.1)) =
      (match List.lookup y g.bound with
        | some _ => some (σ.int 64 true)
        | none => match g.lookup y with
          | some e => some e.ty
          | none => (σ.constant y).map (·.1))
    rw [← h.bound]
    cases free : List.lookup y f.bound with
    | some => rfl
    | none =>
      rcases h.entries y hy free with ⟨e, e', look, look', -, ty⟩ | ⟨none1, none2, -⟩
      · rw [look, look']
        exact congrArg some ty
      · rw [none1, none2]
  val := by
    show (match List.lookup y f.bound with
        | some z => some (Val.int z)
        | none => match f.lookup y with
          | some e => match e.held with
            | .owned v => some (Val.ofOwned v)
            | _ => none
          | none => match constRead σ f false y with
            | some (c, _, _) => c.value?.map Val.ofOwned
            | none => ((σ.constant y).bind (·.2)).map Val.int) =
      (match List.lookup y g.bound with
        | some z => some (Val.int z)
        | none => match g.lookup y with
          | some e => match e.held with
            | .owned v => some (Val.ofOwned v)
            | _ => none
          | none => match constRead σ g false y with
            | some (c, _, _) => c.value?.map Val.ofOwned
            | none => ((σ.constant y).bind (·.2)).map Val.int)
    rw [← h.bound]
    cases free : List.lookup y f.bound with
    | some => rfl
    | none =>
      rcases h.entries y hy free with ⟨e, e', look, look', held, -⟩ | ⟨none1, none2, constant⟩
      · rw [look, look']
        dsimp only
        rw [held]
      · rw [none1, none2]
        dsimp only
        have same := constRead_like (P := fun _ _ _ => True) constant false
        generalize constRead σ f false y = o1 at same ⊢
        generalize constRead σ g false y = o2 at same ⊢
        cases same with
        | none => rfl
        | some c1 c2 ty e same => simp only [value_like same]
  read := name_like h hy false fun _ _ _ _ _ => trivial
  operand := rfl
  ent := fun _ => by
    have read := name_like (P := fun _ _ _ => True) h hy true fun _ _ _ _ _ => trivial
    refine ⟨read, ?_, rfl⟩
    show ((readAt σ f true (.name y)).bind curVal).map Val.ofOwned =
      ((readAt σ g true (.name y)).bind curVal).map Val.ofOwned
    rw [(likeSim f g).whole trivial read]

theorem through_like {N T : String → Prop} (h : Like f g N T) {y : String} (hy : N y) (ty : T y) :
    NameThrough (likeSim f g) Term.name y where
  read := name_like h hy false fun e e' free look look' => h.leads y ty free e e' look look'
  ent := fun _ => name_like h hy true fun e e' free look look' => h.leads y ty free e e' look look'

theorem mapR_name : ∀ r : Rel, mapR Term.name r = r
  | .truth1 _ a => by simp only [mapR, mapR_name a]
  | .truth2 _ a b => by simp only [mapR, mapR_name a, mapR_name b]
  | .paired a b => by simp only [mapR, mapT_name]
  | .cmp _ a b => by simp only [mapR, mapT_name]
  | .defined _ a b => by simp only [mapR, mapT_name]
  | .isV t _ _ => by simp only [mapR, mapT_name]
  | .unchanged t => by simp only [mapR, mapT_name]
  | .bare t => by simp only [mapR, mapT_name]

section Terms

variable {N T : String → Prop}

/-- The frames give a term one value and one read, where they are alike on the
names it holds and reads through. -/
theorem term_like (h : Like f g N T) (t : Term) (names : ∀ x ∈ Frames.occ t, N x) (through : ∀ x, Through x t → T x) :
    evalVal σ f t = evalVal σ g t ∧
      ReadsLike (fun _ _ _ => True) (readAt σ f false t) (readAt σ g false t) := by
  have one := sim_through (likeSim f g) (φ := Term.name) t (.inr trivial)
    (fun y hy => names_like h (names y hy))
    (fun y hy => through_like h (names y (through_occ t hy)) (through y hy))
  rw [mapT_name] at one
  exact ⟨one.1, one.2.1⟩

theorem evalInt_like (h : Like f g N T) (t : Term) (names : ∀ x ∈ Frames.occ t, N x)
    (through : ∀ x, Through x t → T x) : evalInt σ f t = evalInt σ g t := by
  simp only [evalInt, (term_like h t names through).1]

theorem evalRel_like (h : Like f g N T) (r : Rel) (names : ∀ x ∈ relNames r, N x)
    (through : ∀ x, RelThrough x r → T x) : evalRel σ f r = evalRel σ g r := by
  have one := simRel_through (likeSim f g) (φ := Term.name) r (.inr trivial)
    (fun y hy => names_like h (names y hy))
    (fun y hy => through_like h (names y (relThrough_occ r hy)) (through y hy))
  rwa [mapR_name] at one

theorem definedIn_like (h : Like f g N T) (t : Term) (names : ∀ x ∈ Frames.occ t, N x)
    (through : ∀ x, Through x t → T x) : t.definedIn σ f = t.definedIn σ g := by
  obtain ⟨value, read⟩ := term_like h t names through
  have some_ : (readAt σ f false t).isSome = (readAt σ g false t).isSome := by
    generalize readAt σ f false t = o1 at read ⊢
    generalize readAt σ g false t = o2 at read ⊢
    cases read <;> rfl
  unfold Term.definedIn
  rw [value, some_]

end Terms

/-- The name `x` is in an end of a range, or `leaf` holds, with no binder
before it of that name. -/
def BindersHold (x : String) (leaf : Prop) : List Binder → Prop
  | [] => leaf
  | b :: bs => (x ∈ Frames.occ b.lo ∨ x ∈ Frames.occ b.hi) ∨ (b.var ≠ x ∧ BindersHold x leaf bs)

/-- The clause holds the name `x`, which its own binders do not bind there. -/
def StatedHolds (x : String) : Stated → Prop
  | .rel r => x ∈ relNames r
  | .range c => BindersHold x (∃ r ∈ c.guards ++ c.concl, x ∈ relNames r) c.binders

theorem holdsFrom_like (c : RangeClause) : ∀ (bs : List Binder) {f g : RelFrame σ} {N T : String → Prop},
    Like f g N T → (∀ x, BindersHold x (∃ r ∈ c.guards ++ c.concl, x ∈ relNames r) bs → N x) →
    (∀ x, BindersThrough x (∃ r ∈ c.guards ++ c.concl, RelThrough x r) bs → T x) →
    holdsFrom σ c f bs → holdsFrom σ c g bs
  | [], f, g, N, T, h, names, through, all => fun r hr defined guards => by
    have rel : ∀ q ∈ c.guards ++ c.concl, evalRel σ f q = evalRel σ g q := fun q hq =>
      evalRel_like h q (fun x hx => names x ⟨q, hq, hx⟩) (fun x hx => through x ⟨q, hq, hx⟩)
    have reads : ∀ q ∈ c.guards ++ c.concl, ∀ t ∈ q.reads, t.definedIn σ f = t.definedIn σ g := fun q hq t ht =>
      definedIn_like h t (fun x hx => names x ⟨q, hq, reads_occ hx q ht⟩)
        (fun x hx => through x ⟨q, hq, rel_through hx q ht⟩)
    rw [← rel r (List.mem_append_right _ hr)]
    refine all r hr (fun t ht => ?_) (fun q hq => ?_)
    · have one : t.definedIn σ f = t.definedIn σ g := by
        rcases List.mem_append.1 ht with mem | mem
        · obtain ⟨q, hq, mem⟩ := List.mem_flatMap.1 mem
          exact reads q (List.mem_append_left _ hq) t mem
        · exact reads r (List.mem_append_right _ hr) t mem
      rw [one]
      exact defined t ht
    · rw [rel q (List.mem_append_left _ hq)]
      exact guards q hq
  | b :: bs, f, g, N, T, h, names, through, ⟨lo, hi, hlo, hhi, all⟩ => by
    refine ⟨lo, hi, ?_, ?_, fun z h1 h2 => ?_⟩
    · exact (evalInt_like h b.lo (fun x hx => names x (.inl (.inl hx)))
        (fun x hx => through x (.inl (.inl hx)))).symm.trans hlo
    · exact (evalInt_like h b.hi (fun x hx => names x (.inl (.inr hx)))
        (fun x hx => through x (.inl (.inr hx)))).symm.trans hhi
    · refine holdsFrom_like c bs (h.bind b.var z) (fun x hx => ?_) (fun x hx => ?_) (all z h1 h2)
      · by_cases own : x = b.var
        · exact .inr own
        · exact .inl (names x (.inr ⟨Ne.symm own, hx⟩))
      · by_cases own : x = b.var
        · exact .inr own
        · exact .inl (through x (.inr ⟨Ne.symm own, hx⟩))

/-- A clause holds in one frame where it holds in another alike on the names
it holds and on those it reads through. -/
theorem holds_like {N T : String → Prop} (h : Like f g N T) : ∀ s : Stated, (∀ x, StatedHolds x s → N x) →
    (∀ x, StatedThrough x s → T x) → Holds σ f s → Holds σ g s
  | .rel r, names, through, holds => (evalRel_like h r names through).symm.trans holds
  | .range c, names, through, holds => holdsFrom_like c c.binders h names through holds

/-- A postcondition with its route holds in one frame where it holds in
another alike on the result and on what the postcondition reads. -/
theorem exitHolds_like {N T : String → Prop} (h : Like f g N T) {result : String} (own : N result) :
    ∀ e : Stated × Option String, (∀ x, StatedHolds x e.1 → N x) → (∀ x, StatedThrough x e.1 → T x) →
      ExitHolds σ f result e → ExitHolds σ g result e
  | (s, none), names, through, holds => holds_like h s names through holds
  | (s, some v), names, through, holds => fun chosen => by
    have same : evalRel σ f (.isV (.name result) false v) = evalRel σ g (.isV (.name result) false v) :=
      evalRel_like h _ (fun x hx => by
        simp only [relNames, Frames.occ, List.mem_singleton] at hx
        rw [hx]
        exact own) (fun x hx => by simp [RelThrough, Through] at hx)
    exact holds_like h s names through (holds (same.trans chosen))

end FramesAlike
end Kernel
