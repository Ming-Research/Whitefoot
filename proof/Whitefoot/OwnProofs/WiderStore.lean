module

public import Whitefoot.OwnProofs.StrandLocal

/-!
# What a walk reads of a store with more references

A run of members in order keeps the references a finished iteration left
(`OwnProofs/KeptReferences.lean`), so its store holds more than the one the
premises speak of. Here `t` is a store that holds all that `s` holds and, at
names that hold nothing in `s`, references (`Wider`).

An owned value is found at the same places in both, and so are the descriptor
words of a window. Only a referent step tells the two apart, where it stands on
a name that holds nothing in `s`: it stays there in `s`, and every later step
stays under that root. So a walk that ends elsewhere is the same in both
(`along_of_end`), and so is one with no referent step (`along_plain`).
-/

@[expose] public section


namespace Kernel.WiderStore

open StrandLocal (HeldIn SelWF selRoot selWalk selWalk_cons selWalk_none concretize_selWalk rootSel_refParam
  rootSel_state covers_root sel_z_of_covers)

variable {Ty : Type} [DecidableEq Ty] {F : Root → Prop} {s t : Store} {tc : TypeCells Ty} {val : Valuation}
  {act : ActId}

/-- Store `t` is `s` with references added at names `F` holds of, which hold
nothing in `s`. What `s` holds points to no such name, and the elements of a
range it holds lie under its base's root. -/
structure Wider (F : Root → Prop) (s t : Store) : Prop where
  held : ∀ r h, s.root? r = some h → t.root? r = some h
  added : ∀ r h, s.root? r = none → t.root? r = some h → F r ∧ h.targets.isSome = true
  acts : ∀ a, a ∈ t.acts ↔ a ∈ s.acts
  apart : ∀ r h, s.root? r = some h → HeldIn (fun q => ¬ F q) h
  ranges : ∀ r b es ks, s.root? r = some (.range b es ks) → ∀ e ∈ es, e.root = b.root

/-- The root holds nothing in `t` where it holds nothing in `s`. -/
def Sure (s t : Store) (r : Root) : Prop := s.root? r = none → t.root? r = none

theorem Wider.sure (h : Wider F s t) {r : Root} (no : ¬ F r) : Sure s t r := by
  intro none_
  cases e : t.root? r with
  | none => rfl
  | some v => exact absurd (h.added r v none_ e).1 no

theorem sure_of_held {r : Root} {v : Held} (e : s.root? r = some v) : Sure s t r := by
  intro none_
  rw [e] at none_
  cases none_

theorem Wider.root (h : Wider F s t) {r : Root} (z : Sure s t r) : t.root? r = s.root? r := by
  cases e : s.root? r with
  | none => exact z e
  | some v => exact h.held r v e

theorem get_none {q : Place} (none_ : s.root? q.root = none) : s.get? q = none := by
  obtain ⟨r, path⟩ := q
  cases path <;> simp only [Store.get?, none_]

/-- A place holds the same in both, or is a name that holds nothing in `s` and
a reference in `t`. -/
theorem Wider.at_ (h : Wider F s t) (q : Place) : t.get? q = s.get? q ∨
    (q.path = [] ∧ s.root? q.root = none ∧ s.get? q = none ∧
      ((∃ p ks, t.get? q = some (.ref p ks)) ∨ ∃ b es ks, t.get? q = some (.range b es ks))) := by
  cases e : s.root? q.root with
  | some v =>
    refine .inl ?_
    unfold Store.get?
    rw [e, h.held _ v e]
  | none =>
    cases e' : t.root? q.root with
    | none => exact .inl ((get_none e').trans (get_none e).symm)
    | some w =>
      have ref := (h.added _ w e e').2
      obtain ⟨r, path⟩ := q
      cases path with
      | nil =>
        refine .inr ⟨rfl, rfl, get_none e, ?_⟩
        have value : t.get? ⟨r, []⟩ = some w := e'
        cases w with
        | owned v => cases ref
        | ref p ks => exact .inl ⟨p, ks, value⟩
        | range b es ks => exact .inr ⟨b, es, ks, value⟩
      | cons i is =>
        refine .inl ((?_ : _ = none).trans (get_none e).symm)
        have e₁ : t.root? r = some w := e'
        cases w with
        | owned v => cases ref
        | ref p ks => simp only [Store.get?, e₁]
        | range b es ks => simp only [Store.get?, e₁]

theorem Wider.get (h : Wider F s t) {q : Place} {v : Held} (e : s.get? q = some v) : t.get? q = some v := by
  rcases h.at_ q with same | ⟨_, _, none_, _⟩
  · exact same.trans e
  · rw [e] at none_
    cases none_

theorem Wider.deep (h : Wider F s t) {q : Place} (deep : q.path ≠ []) : t.get? q = s.get? q :=
  (h.at_ q).elim id fun x => absurd x.1 deep

theorem Wider.owned (h : Wider F s t) (q : Place) (v : Owned) :
    t.get? q = some (.owned v) ↔ s.get? q = some (.owned v) := by
  rcases h.at_ q with same | ⟨_, _, none_, ⟨p, ks, e⟩ | ⟨b, es, ks, e⟩⟩
  · rw [same]
  · rw [none_, e]
    constructor <;> intro x <;> cases x
  · rw [none_, e]
    constructor <;> intro x <;> cases x

theorem Wider.wordAt (h : Wider F s t) (q : Place) (i : Nat) : wordAt t q i = wordAt s q i := by
  unfold Kernel.wordAt
  rw [h.deep (q := q.below [i]) (by simp [Place.below])]

theorem Wider.descriptor (h : Wider F s t) (q : Place) : descriptor t q = descriptor s q := by
  unfold Kernel.descriptor
  rw [h.wordAt, h.wordAt, h.wordAt]

/-! ## Walks -/

omit [DecidableEq Ty] in
/-- No step but a referent step tells the stores apart. -/
theorem Wider.selStep (h : Wider F s t) (sel : Sel) {a : StepR Ty} (no : a ≠ .deref) :
    selStep tc val t sel a = selStep tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    have words := h.descriptor q
    rcases h.at_ q with same | ⟨_, _, none_, ⟨p, ks, e⟩ | ⟨b, es, ks, e⟩⟩
    · cases a <;> first | exact absurd rfl no | simp only [Kernel.selStep, same, words]
    · cases a <;> first | exact absurd rfl no | simp only [Kernel.selStep, none_, e, words]
    · cases a <;> first | exact absurd rfl no | simp only [Kernel.selStep, none_, e, words]

omit [DecidableEq Ty] in
/-- A name that holds nothing gives no elements. -/
theorem no_elements {q : Place} (none_ : s.root? q.root = none) {a : StepR Ty} {b : RunBase} {es : List Place} :
    selStep tc val s (.one q) a ≠ some (.elems b es) := by
  have words : descriptor s q = none := by
    unfold Kernel.descriptor Kernel.wordAt
    rw [get_none (q := q.below [Layout.len]) none_]
  have value := get_none none_
  cases a <;> simp [Kernel.selStep, words, value]

/-- What a walk stands on: the elements of a range lie under its base's root,
and that root is no name that holds nothing in `s` alone. -/
structure Stood (s t : Store) (sel : Sel) : Prop where
  wf : SelWF sel
  base : ∀ b es, sel = .elems b es → Sure s t b.root

theorem Stood.one (q : Place) : Stood s t (.one q) := ⟨trivial, fun _ _ e => nomatch e⟩

/-- A step is the same in both, or stays under a name that holds nothing in
`s` alone. -/
theorem Wider.step (h : Wider F s t) {sel sel' : Sel} {a : StepR Ty} (ok : Stood s t sel)
    (hs : Kernel.selStep tc val s sel a = some sel') :
    Stood s t sel' ∧ (Sure s t (selRoot sel) → Kernel.selStep tc val t sel a = some sel') ∧
      (¬ Sure s t (selRoot sel) → selRoot sel' = selRoot sel) := by
  by_cases hd : a = .deref
  · subst hd
    cases sel with
    | elems b es =>
      simp only [Kernel.selStep, Option.some.injEq] at hs
      subst hs
      exact ⟨ok, fun _ => rfl, fun _ => rfl⟩
    | one q =>
      cases hg : s.get? q with
      | none =>
        simp only [Kernel.selStep, hg, Option.some.injEq] at hs
        subst hs
        refine ⟨.one q, fun z => ?_, fun _ => rfl⟩
        have none_ : t.get? q = none := by
          rcases h.at_ q with same | ⟨empty, root, _, _⟩
          · exact same.trans hg
          · exact get_none (z root)
        simp only [Kernel.selStep, none_]
      | some held =>
        have hg' := h.get hg
        have sure : Sure s t q.root := by
          intro none_
          rw [get_none none_] at hg
          cases hg
        cases held with
        | owned v =>
          simp only [Kernel.selStep, hg, Option.some.injEq] at hs
          subst hs
          exact ⟨.one q, fun _ => by simp only [Kernel.selStep, hg'], fun _ => rfl⟩
        | ref p ks =>
          simp only [Kernel.selStep, hg, Option.some.injEq] at hs
          subst hs
          exact ⟨.one p, fun _ => by simp only [Kernel.selStep, hg'], fun no => absurd sure no⟩
        | range b es ks =>
          simp only [Kernel.selStep, hg, Option.some.injEq] at hs
          subst hs
          have whole : q.path = [] := Classical.byContradiction fun deep => by
            obtain ⟨v, eq⟩ := ov_get_deep deep hg
            cases eq
          have root : s.root? q.root = some (.range b es ks) := by
            obtain ⟨r, path⟩ := q
            dsimp only at whole
            subst whole
            exact hg
          refine ⟨⟨h.ranges _ b es ks root, ?_⟩, fun _ => by simp only [Kernel.selStep, hg'],
            fun no => absurd sure no⟩
          intro b' es' e
          cases e
          exact h.sure (h.apart _ _ root).1.1
  · refine (fun rest => ⟨rest.1, fun _ => (h.selStep sel hd).trans hs, fun _ => rest.2⟩ :
      Stood s t sel' ∧ selRoot sel' = selRoot sel → _) ?_
    cases sel with
    | one q =>
      rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd with e | ⟨k, rest, e⟩ | ⟨keyed, es, e, slots⟩
      · rw [e] at hs
        cases hs
      · rw [e] at hs
        cases hs
        exact ⟨.one _, rfl⟩
      · rw [e] at hs
        cases hs
        refine ⟨⟨fun x mem => ?_, fun b es' eq => ?_⟩, rfl⟩
        · obtain ⟨k, rfl⟩ := slots x mem
          rfl
        · cases eq
          exact fun none_ => absurd e (no_elements none_)
    | elems b es =>
      rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es a hd with e | ⟨x, mem, e⟩ |
          ⟨es', sub, e⟩ | ⟨_, _, e⟩
      · rw [e] at hs
        cases hs
      · rw [e] at hs
        cases hs
        exact ⟨.one _, ok.wf x mem⟩
      · rw [e] at hs
        cases hs
        refine ⟨⟨fun x mem => ok.wf x (sub.subset mem), fun b' es'' eq => ?_⟩, rfl⟩
        cases eq
        exact ok.base b es rfl
      · rw [e] at hs
        cases hs
        exact ⟨.one _, rfl⟩

theorem Wider.walk (h : Wider F s t) : ∀ (ss : List (StepR Ty)) {i fin : Sel}, Stood s t i →
    selWalk tc val s ss (some i) = some fin → Stood s t fin ∧ (Sure s t (selRoot fin) →
      Sure s t (selRoot i) ∧ ∀ n, selWalk tc val t (ss.take n) (some i) = selWalk tc val s (ss.take n) (some i))
  | [], i, fin, ok, hw => by
    have e : some i = some fin := hw
    cases e
    exact ⟨ok, fun z => ⟨z, fun n => by rw [List.take_nil]; rfl⟩⟩
  | a :: rest, i, fin, ok, hw => by
    rw [selWalk_cons] at hw
    cases hst : Kernel.selStep tc val s i a with
    | none =>
      simp only [Option.bind_some, hst] at hw
      rw [selWalk_none] at hw
      cases hw
    | some j =>
      simp only [Option.bind_some, hst] at hw
      obtain ⟨ok', same, stays⟩ := h.step ok hst
      obtain ⟨last, back⟩ := Wider.walk h rest ok' hw
      refine ⟨last, fun z => ?_⟩
      obtain ⟨zj, each⟩ := back z
      have zi : Sure s t (selRoot i) := Classical.byContradiction fun no => no (stays no ▸ zj)
      refine ⟨zi, fun n => ?_⟩
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.take_succ_cons, selWalk_cons, selWalk_cons]
        simp only [Option.bind_some, hst, same zi]
        exact each n

omit [DecidableEq Ty] in
theorem Wider.start (h : Wider F s t) (r : SRoot) {i : Sel} (e : rootSel s act r = some i) :
    Stood s t i ∧ rootSel t act r = some i := by
  cases r with
  | binding x =>
    cases e
    exact ⟨.one _, rfl⟩
  | constant c =>
    cases e
    exact ⟨.one _, rfl⟩
  | refParam x =>
    rw [rootSel_refParam] at e ⊢
    cases hr : s.root? (.binding act (entryName x)) with
    | none =>
      rw [hr] at e
      cases e
    | some held =>
      rw [hr] at e
      rw [h.held _ held hr]
      refine ⟨?_, e⟩
      cases held with
      | owned v => cases e
      | ref p ks =>
        cases e
        exact .one _
      | range b es ks =>
        cases e
        refine ⟨h.ranges _ b es ks hr, fun b' es' eq => ?_⟩
        cases eq
        exact h.sure (h.apart _ _ hr).1.1
  | state x =>
    rw [rootSel_state] at e ⊢
    cases hr : s.root? (.binding act x) with
    | none =>
      rw [hr] at e
      cases e
    | some held =>
      rw [hr] at e
      rw [h.held _ held hr]
      refine ⟨?_, e⟩
      split at e
      · cases e
        exact .one _
      · cases e

/-- A walk selects the same in both stores at each of its prefixes. -/
def Along (tc : TypeCells Ty) (val : Valuation) (act : ActId) (s t : Store) (p : RPlace Ty) : Prop :=
  ∀ n, concretize tc val t act (p.take n) = concretize tc val s act (p.take n)

omit [DecidableEq Ty] in
theorem Along.whole {p : RPlace Ty} (along : Along tc val act s t p) :
    concretize tc val t act p = concretize tc val s act p := by
  have all := along p.steps.length
  rwa [StrandLocal.rplace_take_length] at all

theorem Wider.stood (h : Wider F s t) {p : RPlace Ty} {fin : Sel} (e : concretize tc val s act p = some fin) :
    Stood s t fin := by
  rw [concretize_selWalk] at e
  cases start : rootSel s act p.root with
  | none =>
    rw [start, selWalk_none] at e
    cases e
  | some i =>
    rw [start] at e
    exact (h.walk p.steps (h.start p.root start).1 e).1

/-- A walk that does not end under a name that holds nothing in `s` alone is
the same in both stores. -/
theorem Wider.along_of_end (h : Wider F s t) {p : RPlace Ty} {fin : Sel}
    (e : concretize tc val s act p = some fin) (z : Sure s t (selRoot fin)) : Along tc val act s t p := by
  rw [concretize_selWalk] at e
  cases start : rootSel s act p.root with
  | none =>
    rw [start, selWalk_none] at e
    cases e
  | some i =>
    rw [start] at e
    obtain ⟨ok, same⟩ := h.start p.root start
    intro n
    rw [concretize_selWalk, concretize_selWalk]
    change selWalk tc val t (p.steps.take n) (rootSel t act p.root) =
      selWalk tc val s (p.steps.take n) (rootSel s act p.root)
    rw [same, start]
    exact ((h.walk p.steps ok e).2 z).2 n

omit [DecidableEq Ty] in
theorem Wider.walk_plain (h : Wider F s t) : ∀ (ss : List (StepR Ty)) (i : Option Sel), .deref ∉ ss →
    selWalk tc val t ss i = selWalk tc val s ss i
  | [], _, _ => rfl
  | a :: rest, i, no => by
    rw [selWalk_cons, selWalk_cons]
    have same : (i.bind fun sel => Kernel.selStep tc val t sel a) =
        i.bind fun sel => Kernel.selStep tc val s sel a := by
      cases i with
      | none => rfl
      | some sel => exact h.selStep sel fun e => no (e ▸ List.mem_cons_self)
    rw [same]
    exact Wider.walk_plain h rest _ fun mem => no (List.mem_cons_of_mem _ mem)

omit [DecidableEq Ty] in
/-- So is a walk with no referent step, where it starts in `s`. -/
theorem Wider.along_plain (h : Wider F s t) {p : RPlace Ty} (no : .deref ∉ p.steps) {i : Sel}
    (start : rootSel s act p.root = some i) : Along tc val act s t p := by
  intro n
  rw [concretize_selWalk, concretize_selWalk]
  change selWalk tc val t (p.steps.take n) (rootSel t act p.root) =
    selWalk tc val s (p.steps.take n) (rootSel s act p.root)
  rw [(h.start p.root start).2, start]
  exact h.walk_plain _ _ fun mem => no (List.mem_of_mem_take mem)

/-! ## Checks of a location -/

section
omit [DecidableEq Ty]

theorem Wider.lenOf (h : Wider F s t) {p : RPlace Ty} (e : concretize tc val t act p = concretize tc val s act p) :
    lenOf tc val t act p = lenOf tc val s act p := by
  unfold Kernel.lenOf
  rw [e]
  cases concretize tc val s act p with
  | none => rfl
  | some sel =>
    cases sel with
    | one q => exact h.wordAt q _
    | elems b es => rfl

theorem Wider.pageBound (h : Wider F s t) (ty : Ty) (k : Nat) (sel : Sel) :
    Sel.pageBound tc t ty k sel = Sel.pageBound tc s ty k sel := by
  cases sel with
  | one q => simp only [Sel.pageBound, h.wordAt]
  | elems b es => rfl

theorem Wider.lenShaped (h : Wider F s t) (ty : Ty) (sel : Sel) :
    Sel.lenShaped tc t ty sel = Sel.lenShaped tc s ty sel := by
  cases sel with
  | one q => simp only [Sel.lenShaped, h.descriptor]
  | elems b es => rfl

theorem Wider.stepShaped (h : Wider F s t) (sel : Sel) (a : StepR Ty) :
    Sel.stepShaped tc val t sel a = Sel.stepShaped tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    rcases h.at_ q with same | ⟨_, _, none_, ⟨p, ks, e⟩ | ⟨b, es, ks, e⟩⟩
    · cases a <;> simp only [Sel.stepShaped, h.lenShaped, h.descriptor, same]
    · cases a <;> simp only [Sel.stepShaped, h.lenShaped, h.descriptor, none_, e]
    · cases a <;> simp only [Sel.stepShaped, h.lenShaped, h.descriptor, none_, e]

theorem Wider.stepBound (h : Wider F s t) (sel : Sel) (a : StepR Ty) :
    Sel.stepBound tc val t sel a = Sel.stepBound tc val s sel a := by
  have len : sel.len? t = sel.len? s := by
    cases sel with
    | one q => exact h.wordAt q _
    | elems b es => rfl
  cases a <;> simp only [Sel.stepBound, len, h.pageBound]

theorem Wider.formationStep (h : Wider F s t) (sel : Sel) {a : StepR Ty} (no : a ≠ .deref) :
    formationStep tc val t sel a = formationStep tc val s sel a := by
  unfold Kernel.formationStep
  rw [h.stepBound, h.stepShaped, h.selStep sel no]

theorem Wider.boundedIn (h : Wider F s t) {p : RPlace Ty} (along : Along tc val act s t p) :
    boundedIn (fun q => q.holds tc val t act) p = boundedIn (fun q => q.holds tc val s act) p := by
  unfold Kernel.boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  have len := h.lenOf (along n)
  cases hs : p.steps[n]? with
  | none => rfl
  | some a =>
    cases a with
    | page ty i =>
      change (concretize tc val t act (p.take n)).any (Sel.pageBound tc t ty (val i)) =
        (concretize tc val s act (p.take n)).any (Sel.pageBound tc s ty (val i))
      rw [along n, funext (h.pageBound ty (val i))]
    | _ => first | rfl | simp only [Query.holds, len]

theorem Wider.shapedAlong (h : Wider F s t) {p : RPlace Ty} (along : Along tc val act s t p) :
    shapedAlong tc val t act p = shapedAlong tc val s act p := by
  unfold Kernel.shapedAlong
  apply own_all_congr
  intro n _
  try dsimp only
  cases hs : p.steps[n]? with
  | none => rfl
  | some a => simp only [along n, h.stepShaped]

theorem Wider.boundedAt (h : Wider F s t) {l : Loc Ty} (along : Along tc val act s t l.known) :
    l.boundedAt tc val t act = l.boundedAt tc val s act := by
  unfold Loc.boundedAt
  rw [h.boundedIn along, h.shapedAlong along]

theorem concretizesB_along {l : Loc Ty} (along : Along tc val act s t l.known) (q : Place) :
    concretizesB tc val t act l q = concretizesB tc val s act l q := by
  cases l with
  | path p =>
    have e : concretize tc val t act p = concretize tc val s act p := along.whole
    simp only [concretizesB, e]
  | cover a ty suf crossed =>
    have e : concretize tc val t act a = concretize tc val s act a := along.whole
    simp only [concretizesB, e]

theorem takesLength_along : ∀ (ss : List (StepR Ty)) {o o' : Option Sel},
    (∀ n, selWalk tc val t (ss.take n) o' = selWalk tc val s (ss.take n) o) →
      takesLength tc val t o' ss = takesLength tc val s o ss
  | [], _, _, _ => rfl
  | a :: rest, o, o', each => by
    have first : o' = o := each 0
    subst first
    unfold takesLength
    rw [takesLength_along rest (o := o'.bind fun x => Kernel.selStep tc val s x a) fun n => each (n + 1)]

theorem stored_along {l : Loc Ty} (along : Along tc val act s t l.known) (q : Place) :
    l.stored tc val t act q = l.stored tc val s act q := by
  unfold Loc.stored
  rw [along.whole, takesLength_along l.known.steps (o := rootSel s act l.known.root)
    (o' := rootSel t act l.known.root) fun n => along n]

end

omit [DecidableEq Ty] in
theorem locHolds_along (h : Wider F s t) {l : Loc Ty} (along : Along tc val act s t l.known) (ts : List Place)
    (base : Option RunBase) : locHolds tc val t act l ts base = locHolds tc val s act l ts base := by
  unfold locHolds
  rw [h.boundedAt along]
  congr 1
  cases l with
  | path p =>
    have e : concretize tc val t act p = concretize tc val s act p := along.whole
    simp only [locSelects, e]
  | cover a ty suf crossed =>
    have e : concretize tc val t act a = concretize tc val s act a := along.whole
    have each := funext (concretizesB_along (l := .cover a ty suf crossed) along)
    simp only [locSelects, e, each]

/-! ## Where a check that passes puts the walk -/

/-- A location that selects a place under no name `F` holds of has the same
walk in both stores. -/
theorem Wider.along_of_place (h : Wider F s t) {l : Loc Ty} {q : Place}
    (selects : concretizesB tc val s act l q = true) (z : Sure s t q.root) : Along tc val act s t l.known := by
  cases l with
  | path p =>
    cases e : concretize tc val s act p with
    | none => simp [concretizesB, e] at selects
    | some fin =>
      refine h.along_of_end (p := p) e ?_
      have mem : q ∈ fin.places := by simpa [concretizesB, e] using selects
      cases fin with
      | one x =>
        have same : q = x := by simpa [Sel.places] using mem
        exact same ▸ z
      | elems b es => exact (h.stood e).base b es rfl
  | cover a ty suf crossed =>
    cases e : concretize tc val s act a with
    | none => simp [concretizesB, e] at selects
    | some fin =>
      have inside : fin.holds q = true := by simpa [concretizesB, e] using selects
      exact h.along_of_end (p := a) e (sel_z_of_covers (Z := Sure s t) (h.stood e).wf z inside)

omit [DecidableEq Ty] in
theorem walked_of_selects {l : Loc Ty} {ts : List Place} {base : Option RunBase} (some_ : ts ≠ [] ∨ base ≠ none)
    (selects : locSelects tc val s act l ts base = true) : ∃ fin, concretize tc val s act l.known = some fin := by
  cases l with
  | path p =>
    cases e : concretize tc val s act p with
    | none => simp [locSelects, e] at selects
    | some fin => exact ⟨fin, e⟩
  | cover a ty suf crossed =>
    cases e : concretize tc val s act a with
    | some fin => exact ⟨fin, e⟩
    | none =>
      have no : ∀ q, concretizesB tc val s act (.cover a ty suf crossed) q = false := fun q => by
        simp [concretizesB, e]
      unfold locSelects at selects
      simp only [Bool.and_eq_true, List.all_eq_true, no, e] at selects
      rcases some_ with some_ | some_
      · obtain ⟨q, mem⟩ := List.exists_mem_of_ne_nil ts some_
        exact nomatch selects.1 q mem
      · cases base with
        | none => exact absurd rfl some_
        | some b => simp at selects

/-- A location a reference holds to places under no name `F` holds of. -/
theorem Wider.locHolds (h : Wider F s t) {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (some_ : ts ≠ [] ∨ base ≠ none) (inside : ∀ q ∈ ts, Sure s t q.root)
    (under : ∀ b : RunBase, base = some b → Sure s t b.root)
    (holds : locHolds tc val s act l ts base = true) : locHolds tc val t act l ts base = true := by
  have selects := (Bool.and_eq_true_iff.mp holds).1
  obtain ⟨fin, e⟩ := walked_of_selects some_ selects
  suffices z : Sure s t (selRoot fin) by
    rw [locHolds_along h (h.along_of_end e z)]
    exact holds
  cases fin with
  | elems b es => exact (h.stood e).base b es rfl
  | one q =>
    cases l with
    | path p =>
      have e' : concretize tc val s act p = some (.one q) := e
      simp only [locSelects, e', Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at selects
      exact inside q (by rw [selects.1]; exact List.mem_singleton_self q)
    | cover a ty suf crossed =>
      have e' : concretize tc val s act a = some (.one q) := e
      unfold locSelects at selects
      simp only [Bool.and_eq_true, List.all_eq_true] at selects
      have covered : ∀ x : Place, concretizesB tc val s act (.cover a ty suf crossed) x = true → x.root = q.root := by
        intro x yes
        simp only [concretizesB, e', Option.any_some, Sel.holds, Sel.places, List.any_cons, List.any_nil,
          Bool.or_false] at yes
        exact covers_root yes
      by_cases empty : ts = []
      · cases base with
        | none => exact absurd rfl (some_.elim (absurd empty) id)
        | some b =>
          have below := selects.2
          simp only [e', Bool.or_false] at below
          change Sure s t q.root
          rw [← covered b.toPlace below]
          exact under b rfl
      · obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil ts empty
        change Sure s t q.root
        rw [← covered x (selects.1 x mem)]
        exact inside x mem

/-- An argument's location has no referent step, so that where its walk ends
does not matter. -/
theorem Wider.argLocHolds (h : Wider F s t) {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (some_ : ts ≠ [] ∨ base ≠ none) (holds : argLocHolds tc val s act l ts base = true) :
    argLocHolds tc val t act l ts base = true := by
  unfold Kernel.argLocHolds at holds ⊢
  simp only [Bool.and_eq_true] at holds ⊢
  obtain ⟨⟨⟨plain, suffix⟩, stored⟩, held⟩ := holds
  obtain ⟨fin, e⟩ := walked_of_selects some_ (Bool.and_eq_true_iff.mp held).1
  have along : Along tc val act s t l.known := by
    rw [concretize_selWalk] at e
    cases start : rootSel s act l.known.root with
    | none =>
      rw [start, selWalk_none] at e
      cases e
    | some i => exact h.along_plain (fun mem => by simp [RPlace.hasDeref, mem] at plain) start
  have each := funext (stored_along (l := l) along)
  exact ⟨⟨⟨plain, suffix⟩, by rw [each]; exact stored⟩, by rw [locHolds_along h along]; exact held⟩

end Kernel.WiderStore
