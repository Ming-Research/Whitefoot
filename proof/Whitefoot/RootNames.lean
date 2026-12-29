import Whitefoot.OwnProofs.Store

/-!
# Roots under other names

A member of an overlap site that is not a call runs in an activation of its
own, so its frame and the frame of the activation that reached the site hold
one binding of the source under two names. This file changes the names of
bindings in places, values, stores and a row's records, and shows that a row
runs the same way from a store under other names (`RowAlong.run`).
-/

namespace Kernel

/-- Exchange activation `act` with `owner n` in each binding named `n`. -/
def swapOwner (act : ActId) (owner : String → ActId) : Root → Root
  | .binding a n =>
    if a = act then .binding (owner n) n else if a = owner n then .binding act n else .binding a n
  | r => r

theorem swapOwner_twice (act : ActId) (owner : String → ActId) (r : Root) :
    swapOwner act owner (swapOwner act owner r) = r := by
  cases r with
  | binding a n =>
    by_cases h : a = act
    · subst h
      by_cases e : owner n = a <;> simp [swapOwner, e]
    · by_cases e : a = owner n
      · subst e
        simp [swapOwner, h]
      · simp [swapOwner, h, e]
  | _ => rfl

/-- A place under a root's other name. -/
def Place.renamed (g : Root → Root) (p : Place) : Place := { p with root := g p.root }

/-- What a root holds, each place it names under its root's other name. -/
def Held.renamed (g : Root → Root) : Held → Held
  | .owned v => .owned v
  | .ref p ks => .ref (p.renamed g) (ks.map (·.renamed g))
  | .range b es ks => .range ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (·.renamed g)) (ks.map (·.renamed g))

/-- A store with its roots under other names. -/
def Store.renamed (g : Root → Root) (s : Store) : Store :=
  { s with roots := s.roots.map fun x => (g x.1, x.2.renamed g) }

theorem Place.renamed_id (p : Place) : p.renamed id = p := rfl

theorem Held.renamed_id (h : Held) : h.renamed id = h := by
  cases h <;> simp only [Held.renamed, Place.renamed_id, List.map_id']

theorem Store.renamed_id (s : Store) : s.renamed id = s := by
  have same : (s.roots.map fun x => (id x.1, x.2.renamed id)) = s.roots.map id :=
    List.map_congr_left fun x _ => Prod.ext rfl (Held.renamed_id x.2)
  exact congrArg (fun r => { s with roots := r }) (same.trans (List.map_id _))

theorem Place.renamed_overlaps {g : Root → Root} (inverse : ∀ r, g (g r) = r) {x y : Place}
    (h : (x.renamed g).overlaps (y.renamed g) = true) : x.overlaps y = true := by
  have same : ∀ {a b : Place}, (a.renamed g).covers (b.renamed g) = true → a.covers b = true := by
    intro a b h
    simp only [Place.covers, Place.renamed, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨by rw [← inverse b.root, h.1, inverse], h.2⟩
  simp only [Place.overlaps, Bool.or_eq_true] at h ⊢
  exact h.imp same same

theorem Place.renamed_covers {g : Root → Root} {x y : Place} (h : x.covers y = true) :
    (x.renamed g).covers (y.renamed g) = true := by
  simp only [Place.covers, Place.renamed, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨by rw [h.1], h.2⟩

/-! ## Rows from a store under other names -/

section Names

variable {g : Root → Root} {s t : Store}

/-- A change of roots' names that moves the bindings alone: each stays a
binding, and every other root keeps its name. -/
structure RootMap (g : Root → Root) : Prop where
  binding : ∀ a n, ∃ b, g (.binding a n) = .binding b n
  state : ∀ o, g (.state o) = .state o
  constant : ∀ x, g (.constant x) = .constant x
  frozen : ∀ o, g (.frozen o) = .frozen o
  word : ∀ o, g (.word o) = .word o

theorem RootMap.id : RootMap id where
  binding a _ := ⟨a, rfl⟩
  state _ := rfl
  constant _ := rfl
  frozen _ := rfl
  word _ := rfl

theorem RootMap.comp {h g : Root → Root} (outer : RootMap h) (inner : RootMap g) : RootMap (h ∘ g) where
  binding a n := by
    obtain ⟨b, e⟩ := inner.binding a n
    obtain ⟨c, e'⟩ := outer.binding b n
    exact ⟨c, by rw [Function.comp, e, e']⟩
  state o := by rw [Function.comp, inner.state, outer.state]
  constant x := by rw [Function.comp, inner.constant, outer.constant]
  frozen o := by rw [Function.comp, inner.frozen, outer.frozen]
  word o := by rw [Function.comp, inner.word, outer.word]

theorem swapOwner_rootMap (act : ActId) (owner : String → ActId) : RootMap (swapOwner act owner) where
  binding a n := by
    unfold swapOwner
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  state _ := rfl
  constant _ := rfl
  frozen _ := rfl
  word _ := rfl

theorem swapOwner_injective (act : ActId) (owner : String → ActId) {a b : Root}
    (h : swapOwner act owner a = swapOwner act owner b) : a = b := by
  rw [← swapOwner_twice act owner a, h, swapOwner_twice]

/-- An access, its place under its root's other name. -/
def Access.renamed (g : Root → Root) (a : Access) : Access := { a with place := a.place.renamed g }

/-- A copied reference may keep its binding name while its targets and
support change names with the other places in the event. -/
def EvKind.renameRoots (g binding : Root → Root) : EvKind → EvKind
  | .access a => .access (a.renamed g)
  | .refBind r ts b =>
    .refBind (binding r) (ts.map (Place.renamed g))
      ⟨b.base.map fun x => ⟨x.toPlace.renamed g, x.keyed⟩, b.selectors.map (Place.renamed g)⟩
  | .scopeEnd rs => .scopeEnd (rs.map g)
  | .hostNow fn args call outcome writes accesses =>
    .hostNow fn args call (outcome.renamed g) (writes.map (Held.renamed g)) (accesses.map (Access.renamed g))
  | .hostProduce call outcome writes => .hostProduce call (outcome.renamed g) (writes.map (Held.renamed g))
  | k => k

def Event.renameRoots (g binding : Root → Root) (e : Event) : Event :=
  { e with kind := e.kind.renameRoots g binding }

def EvKind.renamed (g : Root → Root) : EvKind → EvKind := EvKind.renameRoots g g

def Event.renamed (g : Root → Root) (e : Event) : Event := { e with kind := e.kind.renamed g }

/-- A record of a row, the roots it names under their other names. -/
def RowEvent.renamed (g : Root → Root) : RowEvent → RowEvent
  | .access a v => .access (a.renamed g) (v.map (Held.renamed g))
  | .refBind r ts b =>
    .refBind (g r) (ts.map (Place.renamed g))
      ⟨b.base.map fun x => ⟨x.toPlace.renamed g, x.keyed⟩, b.selectors.map (Place.renamed g)⟩

theorem RowEvent.ofWrite_renamed (g : Root → Root) (a : Access) (p : Place) (v : Held) :
    RowEvent.ofWrite (a.renamed g) (p.renamed g) (v.renamed g) = (RowEvent.ofWrite a p v).map (RowEvent.renamed g) := by
  obtain ⟨r, path⟩ := p
  cases path <;> cases v <;> rfl

theorem RootMap.admitted (m : RootMap g) (a : Access) (hs : List ObjId) :
    (a.renamed g).admitted hs = a.admitted hs := by
  obtain ⟨kind, ⟨r, path⟩, claim, mark⟩ := a
  cases r with
  | binding b n =>
    obtain ⟨c, e⟩ := m.binding b n
    simp only [Access.admitted, Access.renamed, Place.renamed, e]
  | state o => simp only [Access.admitted, Access.renamed, Place.renamed, m.state]
  | constant x => simp only [Access.admitted, Access.renamed, Place.renamed, m.constant]
  | frozen o => simp only [Access.admitted, Access.renamed, Place.renamed, m.frozen]
  | word o => simp only [Access.admitted, Access.renamed, Place.renamed, m.word]

/-- Store `t` is `s` with its roots under their other names, each root it
holds a value of holding one that `ok` admits. -/
structure NamedAs (g : Root → Root) (ok : Held → Prop) (s t : Store) : Prop where
  root : ∀ r, t.root? (g r) = (s.root? r).map (Held.renamed g)
  live : ∀ r, t.rootExists (g r) = s.rootExists r
  held : ∀ r h, s.root? r = some h → ok h

namespace NamedAs

variable {ok : Held → Prop}

theorem get (h : NamedAs g ok s t) (p : Place) : t.get? (p.renamed g) = (s.get? p).map (Held.renamed g) := by
  obtain ⟨r, path⟩ := p
  have e := h.root r
  cases path with
  | nil => simpa only [Store.get?, Place.renamed] using e
  | cons i is =>
    simp only [Store.get?, Place.renamed, e]
    cases s.root? r with
    | none => rfl
    | some v =>
      cases v with
      | owned v =>
        simp only [Option.map_some, Held.renamed]
        cases v.at? (i :: is) <;> rfl
      | ref _ _ => rfl
      | range _ _ _ => rfl

theorem holds (h : NamedAs g ok s t) (p : Place) : t.holds (p.renamed g) = s.holds p := by
  simp only [Store.holds, h.get, Option.isSome_map]

theorem placeExists (h : NamedAs g ok s t) (p : Place) : t.placeExists (p.renamed g) = s.placeExists p := by
  have holds : ∀ path, t.holds ⟨g p.root, path⟩ = s.holds ⟨p.root, path⟩ := fun path => h.holds ⟨p.root, path⟩
  have get : ∀ path, t.get? ⟨g p.root, path⟩ = (s.get? ⟨p.root, path⟩).map (Held.renamed g) :=
    fun path => h.get ⟨p.root, path⟩
  simp only [Store.placeExists, Place.renamed, h.live, holds, get]
  cases p.path.getLast? with
  | none => rfl
  | some i =>
    dsimp only
    generalize s.get? ⟨p.root, p.path.dropLast⟩ = got
    cases got with
    | none => rfl
    | some v =>
      cases v with
      | owned v => cases v <;> rfl
      | ref _ _ => rfl
      | range _ _ _ => rfl

theorem defined (h : NamedAs g ok s t) (m : RootMap g) (a : Access) (hs : List ObjId) :
    (a.renamed g).defined t hs = a.defined s hs := by
  show (t.placeExists (a.place.renamed g) && (a.kind == .write || t.holds (a.place.renamed g)) &&
    (a.renamed g).admitted hs) = _
  rw [h.placeExists, h.holds, m.admitted]
  rfl

private theorem rootExists_setRoot (s : Store) (r x : Root) (w : Option Held) :
    (s.setRoot r w).rootExists x = s.rootExists x := by
  cases w <;> cases x <;> rfl

theorem setRoot (h : NamedAs g ok s t) (inj : ∀ a b, g a = g b → a = b) (r : Root) (w : Option Held)
    (hw : ∀ v, w = some v → ok v) : NamedAs g ok (s.setRoot r w) (t.setRoot (g r) (w.map (Held.renamed g))) where
  root x := by
    by_cases e : x = r
    · subst e
      rw [Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ (fun same => e (inj _ _ same)), Store.root?_setRoot_other _ _ e, h.root]
  live x := by rw [rootExists_setRoot, rootExists_setRoot, h.live]
  held x v at_ := by
    by_cases e : x = r
    · subst e
      rw [Store.root?_setRoot_self] at at_
      exact hw v at_
    · rw [Store.root?_setRoot_other _ _ e] at at_
      exact h.held x v at_

theorem got (h : NamedAs g ok s t) (owned : ∀ v, ok (.owned v)) {p : Place} {v : Held} (at_ : s.get? p = some v) :
    ok v := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact h.held r v (by simpa only [Store.get?] using at_)
  | cons i is =>
    simp only [Store.get?] at at_
    split at at_
    · exact absurd ‹i :: is = []› (List.cons_ne_nil i is)
    · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp at_
      exact owned x
    · cases at_

theorem put (h : NamedAs g ok s t) (inj : ∀ a b, g a = g b → a = b) (owned : ∀ v, ok (.owned v)) (p : Place)
    (w : Option Held) (hw : ∀ v, w = some v → ok v) :
    (s.put p w = none ∧ t.put (p.renamed g) (w.map (Held.renamed g)) = none) ∨
      ∃ s' t', s.put p w = some s' ∧ t.put (p.renamed g) (w.map (Held.renamed g)) = some t' ∧ NamedAs g ok s' t' := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact .inr ⟨_, _, rfl, rfl, h.setRoot inj r w hw⟩
  | cons i is =>
    have back : ∀ v, NamedAs g ok (s.setRoot r (some (.owned v))) (t.setRoot (g r) (some (.owned v))) :=
      fun v => h.setRoot inj r (some (.owned v)) fun _ e => by cases e; exact owned v
    simp only [Store.put, Place.renamed, h.root]
    cases s.root? r with
    | none => cases w <;> exact .inl ⟨rfl, rfl⟩
    | some old =>
      cases old with
      | ref _ _ => cases w <;> exact .inl ⟨rfl, rfl⟩
      | range _ _ _ => cases w <;> exact .inl ⟨rfl, rfl⟩
      | owned v =>
        cases w with
        | none =>
          simp only [Option.map_some, Option.map_none, Held.renamed]
          cases v.setAt (i :: is) none with
          | none => exact .inl ⟨rfl, rfl⟩
          | some v' => exact .inr ⟨_, _, rfl, rfl, back v'⟩
        | some x =>
          cases x with
          | ref _ _ => exact .inl ⟨rfl, rfl⟩
          | range _ _ _ => exact .inl ⟨rfl, rfl⟩
          | owned x =>
            simp only [Option.map_some, Held.renamed]
            cases v.setAt (i :: is) (some x) with
            | none => exact .inl ⟨rfl, rfl⟩
            | some v' => exact .inr ⟨_, _, rfl, rfl, back v'⟩

end NamedAs

end Names

/-! ## Two rows that make the same accesses under two namings -/

/-- Row `r'` makes the accesses of row `r` at the places `g` names, in the
same order, goes on from the same values, each reference among them under the
other names, and ends with a control that `C` relates to that of `r`. `ok`
bounds the values `r` may meet. Where `D` relates a reason to the control of
`r'`, `r` has no step for that reason instead: a member makes no self-tail
transfer [FN-10]. -/
inductive RowAlong {P : Type} (g : Root → Root) (ok : Held → Prop) (D : String → Control P → Prop)
    (C : Control P → Control P → Prop) : Row P → Row P → Prop
  | read (p : Place) {k l : Held → Row P} (h : ∀ v, ok v → RowAlong g ok D C (k v) (l (v.renamed g))) :
      RowAlong g ok D C (.read p k) (.read (p.renamed g) l)
  | consume (p : Place) (mark : Bool) {k l : Held → Row P}
      (h : ∀ v, ok v → RowAlong g ok D C (k v) (l (v.renamed g))) :
      RowAlong g ok D C (.consume p k mark) (.consume (p.renamed g) l mark)
  | write (p : Place) (v : Held) {n n' : Row P} (hv : ok v) (h : RowAlong g ok D C n n') :
      RowAlong g ok D C (.write p v n) (.write (p.renamed g) (v.renamed g) n')
  | claim (p : Place) {u u' : Held → Option Held} {k l : Held → Row P}
      (hu : ∀ v, ok v → u' (v.renamed g) = (u v).map (Held.renamed g))
      (ho : ∀ v w, ok v → u v = some w → ok w)
      (h : ∀ v, ok v → RowAlong g ok D C (k v) (l (v.renamed g))) :
      RowAlong g ok D C (.claim p u k) (.claim (p.renamed g) u' l)
  | outside (why : String) : RowAlong g ok D C (.outside why) (.outside why)
  | refused {why : String} {c : Control P} (h : D why c) : RowAlong g ok D C (.outside why) (.finish c)
  | finish {c c' : Control P} (h : C c c') : RowAlong g ok D C (.finish c) (.finish c')

/-- The results of two such rows: the same store and records under the two
namings, with related controls, or no step for the same reason. -/
inductive ResultAlong {P : Type} (g : Root → Root) (ok : Held → Prop) (D : String → Control P → Prop)
    (C : Control P → Control P → Prop) : RowResult P → RowResult P → Prop
  | stuck (why : String) : ResultAlong g ok D C (.stuck why) (.stuck why)
  | refused {why : String} {t : Store} {es : List RowEvent} {c : Control P} (h : D why c) :
      ResultAlong g ok D C (.stuck why) (.ok t es c)
  | ok {s t : Store} (es : List RowEvent) {c c' : Control P} (stores : NamedAs g ok s t) (ends : C c c') :
      ResultAlong g ok D C (.ok s es c) (.ok t (es.map (RowEvent.renamed g)) c')

private theorem redirectBy_nil (p : Place) : p.redirectBy [] = p := rfl

/-- From two stores that hold the same under two namings, two such rows run
the same way. The strand accumulates into no copy. -/
theorem RowAlong.run {P : Type} {g : Root → Root} {ok : Held → Prop} {D : String → Control P → Prop}
    {C : Control P → Control P → Prop} (m : RootMap g) (inj : ∀ a b, g a = g b → a = b) (owned : ∀ v, ok (.owned v)) {R : StrandReach}
    (none : R.redirect = []) {r r' : Row P} (along : RowAlong g ok D C r r') :
    ∀ {s t : Store} (acc : List RowEvent), NamedAs g ok s t →
      ResultAlong g ok D C (execRow R r s acc) (execRow R r' t (acc.map (RowEvent.renamed g))) := by
  induction along with
  | read p h ih =>
    intro s t acc seen
    have d : Access.defined { kind := .read, place := p.renamed g } t R.holding =
      Access.defined { kind := .read, place := p } s R.holding := seen.defined m { kind := .read, place := p } R.holding
    simp only [execRow, none, redirectBy_nil, d, seen.get]
    generalize Access.defined { kind := .read, place := p } s R.holding = b
    cases found : s.get? p with
    | none => cases b <;> exact .stuck _
    | some v =>
      cases b with
      | false => exact .stuck _
      | true =>
        have next := ih v (seen.got owned found) (acc ++ [.access { kind := .read, place := p } .none]) seen
        rw [List.map_append] at next
        exact next
  | consume p mark h ih =>
    intro s t acc seen
    have d : Access.defined { kind := .consume, place := p.renamed g, updateTarget := mark } t R.writeHolding =
      Access.defined { kind := .consume, place := p, updateTarget := mark } s R.writeHolding :=
      seen.defined m { kind := .consume, place := p, updateTarget := mark } R.writeHolding
    simp only [execRow, none, redirectBy_nil, d, seen.get]
    generalize Access.defined { kind := .consume, place := p, updateTarget := mark } s R.writeHolding = b
    rcases seen.put inj owned p .none (fun _ e => nomatch e) with ⟨e, e'⟩ | ⟨s', t', e, e', seen'⟩
    · have e' : t.put (p.renamed g) .none = .none := e'
      rw [e, e']
      cases b <;> cases s.get? p <;> exact .stuck _
    · have e' : t.put (p.renamed g) .none = some t' := e'
      rw [e, e']
      cases found : s.get? p with
      | none => cases b <;> exact .stuck _
      | some v =>
        cases b with
        | false => exact .stuck _
        | true =>
          have next := ih v (seen.got owned found)
            (acc ++ [.access { kind := .consume, place := p, updateTarget := mark } (if mark then some v else .none)])
            seen'
          rw [List.map_append] at next
          cases mark <;> exact next
  | write p v hv h ih =>
    intro s t acc seen
    have d : Access.defined { kind := .write, place := p.renamed g } t R.writeHolding =
      Access.defined { kind := .write, place := p } s R.writeHolding :=
      seen.defined m { kind := .write, place := p } R.writeHolding
    simp only [execRow, none, redirectBy_nil, d]
    generalize Access.defined { kind := .write, place := p } s R.writeHolding = b
    rcases seen.put inj owned p (some v) (fun _ e => by cases e; exact hv) with ⟨e, e'⟩ | ⟨s', t', e, e', seen'⟩
    · have e' : t.put (p.renamed g) (some (v.renamed g)) = .none := e'
      rw [e, e']
      cases b <;> exact .stuck _
    · have e' : t.put (p.renamed g) (some (v.renamed g)) = some t' := e'
      rw [e, e']
      cases b with
      | false => exact .stuck _
      | true =>
        have next := ih (acc ++ RowEvent.ofWrite { kind := .write, place := p } p v) seen'
        rw [List.map_append, ← RowEvent.ofWrite_renamed] at next
        exact next
  | claim p hu ho h ih =>
    rename_i u u' k l
    intro s t acc seen
    have d : Access.defined { kind := .write, place := p.renamed g, claim := true } t R.writeHolding =
      Access.defined { kind := .write, place := p, claim := true } s R.writeHolding :=
      seen.defined m { kind := .write, place := p, claim := true } R.writeHolding
    simp only [execRow, none, redirectBy_nil, d, seen.get]
    generalize Access.defined { kind := .write, place := p, claim := true } s R.writeHolding = b
    cases found : s.get? p with
    | none => cases b <;> exact .stuck _
    | some v =>
      cases b with
      | false => exact .stuck _
      | true =>
        have fine := seen.got owned found
        simp only [Option.map_some, hu v fine]
        cases new : u v with
        | none =>
          have next := ih v fine (acc ++ [.access { kind := .write, place := p, claim := true } .none]) seen
          rw [List.map_append] at next
          exact next
        | some w =>
          simp only [Option.map_some]
          rcases seen.put inj owned p (some w) (fun _ e => by cases e; exact ho v w fine new) with
            ⟨e, e'⟩ | ⟨s', t', e, e', seen'⟩
          · have e' : t.put (p.renamed g) (some (w.renamed g)) = .none := e'
            rw [e, e']
            exact .stuck _
          · have e' : t.put (p.renamed g) (some (w.renamed g)) = some t' := e'
            rw [e, e']
            have next := ih v fine (acc ++ [.access { kind := .write, place := p, claim := true } (some w)]) seen'
            rw [List.map_append] at next
            exact next
  | outside why =>
    intro s t acc _
    exact .stuck why
  | refused h =>
    intro s t acc _
    exact .refused h
  | finish h =>
    intro s t acc seen
    exact .ok acc seen h

end Kernel
