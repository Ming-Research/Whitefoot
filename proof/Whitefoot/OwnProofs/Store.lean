import Whitefoot.Step

/-!
# The store and row lemmas the proofs of part L4 share

What a write of a whole root, the beginning of an activation and a row's
execution do to the store, to the events a step records and to the control it
ends with (`RowFinishes`), for every block of part L4 that follows a value or
a reference through a step, and for code that meets `RealizesProgram`. Reading a
place under a root that holds a value is part L7's (`rel_get?_owned`,
`rel_get?_of_root`, `rel_placeExists_of_get` in `RelProofs.lean`).
-/

namespace Kernel

/-- `a != b` holds where `a` and `b` differ. -/
theorem own_bne_of_ne {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) : (a != b) = true := by
  have hf : (a == b) = false := by
    cases hb : (a == b) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) h
  show (!(a == b)) = true
  simp [hf]

/-- Filtering a list keeps the first entry a search finds where every entry
the search accepts passes the filter. -/
theorem own_find?_filter_of_keeps {β : Type} (p q : β → Bool) (hpq : ∀ x, q x = true → p x = true) :
    ∀ l : List β, (l.filter p).find? q = l.find? q
  | [] => rfl
  | x :: xs => by
    have ih := own_find?_filter_of_keeps p q hpq xs
    cases hq : q x with
    | true => simp only [List.filter, List.find?, hpq x hq, hq]
    | false =>
      cases hp : p x with
      | true => simp only [List.filter, List.find?, hp, hq, ih]
      | false => simp only [List.filter, List.find?, hp, hq, ih]

/-- A search finds nothing in a filtered list where every entry the search
accepts fails the filter. -/
theorem own_find?_filter_of_drops {β : Type} (p q : β → Bool) (hpq : ∀ x, q x = true → p x = false) :
    ∀ l : List β, (l.filter p).find? q = none
  | [] => rfl
  | x :: xs => by
    have ih := own_find?_filter_of_drops p q hpq xs
    cases hq : q x with
    | true => simp only [List.filter, hpq x hq, ih]
    | false =>
      cases hp : p x with
      | true => simp only [List.filter, List.find?, hp, hq, ih]
      | false => simp only [List.filter, hp, ih]

namespace Store

/-- A place with no path holds what its root holds. -/
theorem get?_root (s : Store) (r : Root) : s.get? ⟨r, []⟩ = s.root? r := rfl

/-- A write of a place with no path sets its root. -/
theorem put_root (s : Store) (r : Root) (w : Option Held) : s.put ⟨r, []⟩ w = some (s.setRoot r w) := rfl

/-- Beginning an activation changes what no root holds. -/
theorem root?_beginActivation (s : Store) (act : ActId) (r : Root) :
    (s.beginActivation act).root? r = s.root? r := rfl

/-- Beginning an activation changes what no place holds. -/
theorem get?_beginActivation (s : Store) (act : ActId) (p : Place) :
    (s.beginActivation act).get? p = s.get? p := rfl

/-- Dropping an activation can remove roots but cannot expose an older
value of a root that remains. -/
theorem root?_of_dropActivation {u : Store} {act : ActId} {r : Root} {x : Held}
    (hx : (u.dropActivation act).root? r = some x) : u.root? r = some x := by
  let keep := fun (p : Root × Held) =>
    match p.1 with
    | .binding a _ => a != act
    | _ => true
  change ((u.roots.filter keep).find? (·.1 == r)).map Prod.snd = some x at hx
  by_cases hk : keep (r, x) = true
  · have keep_all : ∀ p : Root × Held, (p.1 == r) = true → keep p = true := by
      rintro ⟨q, w⟩ he
      have eq : q = r := beq_iff_eq.mp he
      subst q
      exact hk
    rw [own_find?_filter_of_keeps keep (fun p => p.1 == r) keep_all] at hx
    exact hx
  obtain ⟨⟨q, w⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hx
  have eq : q = r := by simpa using List.find?_some he
  subst q
  exact (hk (List.mem_filter.mp (List.mem_of_find?_eq_some he)).2).elim

/-- A root set to hold `h`, or nothing, holds `h`. -/
theorem root?_setRoot_self (s : Store) (r : Root) (h : Option Held) : (s.setRoot r h).root? r = h := by
  cases h with
  | none =>
    show ((s.roots.filter (·.1 != r)).find? (·.1 == r)).map (·.2) = none
    rw [own_find?_filter_of_drops (fun x : Root × Held => x.1 != r) (fun x => x.1 == r)
      (fun x hx => by
        rw [beq_iff_eq.mp hx]
        show (!(r == r)) = false
        simp) s.roots] <;> rfl
  | some h =>
    show ((((r, h) :: s.roots.filter (·.1 != r)).find? (·.1 == r)).map (·.2)) = some h
    simp [List.find?]

/-- Setting one root changes what no other root holds. -/
theorem root?_setRoot_other (s : Store) {r r' : Root} (h : Option Held) (hne : r' ≠ r) :
    (s.setRoot r h).root? r' = s.root? r' := by
  have hk := own_find?_filter_of_keeps (fun x : Root × Held => x.1 != r) (fun x => x.1 == r')
    (fun x hx => own_bne_of_ne fun e => hne ((beq_iff_eq.mp hx).symm.trans e)) s.roots
  cases h with
  | none =>
    show ((s.roots.filter (·.1 != r)).find? (·.1 == r')).map (·.2) = (s.roots.find? (·.1 == r')).map (·.2)
    rw [hk]
  | some h =>
    have hc : (r == r') = false := by
      cases hb : (r == r') with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb).symm hne
    show ((((r, h) :: s.roots.filter (·.1 != r)).find? (·.1 == r')).map (·.2)) =
      (s.roots.find? (·.1 == r')).map (·.2)
    simp only [List.find?, hc, hk]

/-- A write changes only the root it is under. -/
theorem put_root_other {s t : Store} {p : Place} {w : Option Held} {r : Root}
    (put : s.put p w = some t) (ne : r ≠ p.root) : t.root? r = s.root? r := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at put
    cases put
    exact Store.root?_setRoot_other _ _ ne
  | cons i path =>
    simp only [Store.put] at put
    split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact Store.root?_setRoot_other _ _ ne

/-- An entry at a root just set is the value it was set to. -/
theorem setRoot_entry {s : Store} {q : Root} {v : Option Held} {h : Held}
    (hm : (q, h) ∈ (s.setRoot q v).roots) : v = some h := by
  cases v with
  | none => simpa using (List.mem_filter.mp hm).2
  | some w =>
    rcases List.mem_cons.mp hm with eq | hm
    · cases eq; rfl
    · simpa using (List.mem_filter.mp hm).2

/-- Setting one root changes what no place under another root holds. -/
theorem get?_setRoot_other (s : Store) {r : Root} (h : Option Held) {p : Place} (hne : p.root ≠ r) :
    (s.setRoot r h).get? p = s.get? p := by
  simp only [Store.get?, root?_setRoot_other s h hne]

/-- An update of a place is one of its root. -/
theorem put_setRoot {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t) :
    ∃ v, t = s.setRoot p.root v := by
  unfold Store.put at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, rfl⟩
    · cases h

end Store

/-- A row's execution records its events after those it was given. -/
theorem own_execRow_extends {P : Type} (r : StrandReach) (row : Row P) :
    ∀ (s : Store) (acc : List RowEvent) (s' : Store) (evs : List RowEvent) (c : Control P),
      execRow r row s acc = .ok s' evs c → ∃ more, evs = acc ++ more := by
  induction row with
  | read p k ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact (ih _ _ _ _ _ _ h).elim fun more hm => ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | cases h
  | consume p k mark ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact (ih _ _ _ _ _ _ h).elim fun more hm => ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | cases h
  | write p v next ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact (ih _ _ _ _ _ h).elim fun more hm => ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | cases h
  | claim p u k ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> (try split at h) <;> (try split at h) <;> first
      | exact (ih _ _ _ _ _ _ h).elim fun more hm => ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | cases h
  | outside why =>
    intro s acc s' evs c h
    simp [execRow] at h
  | finish c =>
    intro s acc s' evs c' h
    simp only [execRow, RowResult.ok.injEq] at h
    exact ⟨[], by simp [h.2.1]⟩

/-- Every control a row can finish with, whatever values its reads give,
satisfies `Q`. -/
inductive RowFinishes {P : Type} (Q : Control P → Prop) : Row P → Prop
  | read (p : Place) (k : Held → Row P) : (∀ h, RowFinishes Q (k h)) → RowFinishes Q (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) :
      (∀ h, RowFinishes Q (k h)) → RowFinishes Q (.consume p k mark)
  | write (p : Place) (v : Held) (next : Row P) : RowFinishes Q next → RowFinishes Q (.write p v next)
  | claim (p : Place) (update : Held → Option Held) (k : Held → Row P) :
      (∀ h, RowFinishes Q (k h)) → RowFinishes Q (.claim p update k)
  | outside (why : String) : RowFinishes Q (.outside why)
  | finish (c : Control P) : Q c → RowFinishes Q (.finish c)

/-- A row whose finishes satisfy `Q` has finishes that satisfy what `Q`
gives. -/
theorem RowFinishes.mono {P : Type} {Q Q' : Control P → Prop} {row : Row P} (h : RowFinishes Q row)
    (f : ∀ c, Q c → Q' c) : RowFinishes Q' row := by
  induction h with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v next _ ih => exact .write p v next ih
  | claim p u k _ ih => exact .claim p u k ih
  | outside why => exact .outside why
  | finish c hq => exact .finish c (f c hq)

/-- A row's execution ends with one of the controls the row can finish with. -/
theorem own_execRow_finishes {P : Type} {Q : Control P → Prop} (r : StrandReach) {row : Row P}
    (hrow : RowFinishes Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {c : Control P}, execRow r row s acc = .ok s' evs c → Q c := by
  induction hrow with
  | read p k _ ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact ih _ h
      | cases h
  | consume p k _ ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact ih _ h
      | cases h
  | write p v next _ ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> first
      | exact ih h
      | cases h
  | claim p u k _ ih =>
    intro s acc s' evs c h
    simp only [execRow] at h
    split at h <;> (try split at h) <;> (try split at h) <;> first
      | exact ih _ h
      | cases h
  | outside why =>
    intro s acc s' evs c h
    simp [execRow] at h
  | finish c' hq =>
    intro s acc s' evs c h
    simp only [execRow, RowResult.ok.injEq] at h
    rw [← h.2.2]
    exact hq

theorem ov_covers_iff {p q : Place} : p.covers q = true ↔ q.root = p.root ∧ p.path <+: q.path := by
  simp [Place.covers, List.isPrefixOf_iff_prefix]

/-- A place covers places of its own root only. -/
theorem ov_covers_root {p q : Place} (h : p.covers q = true) : q.root = p.root := (ov_covers_iff.mp h).1

theorem ov_covers_refl (p : Place) : p.covers p = true :=
  ov_covers_iff.mpr ⟨rfl, ⟨[], List.append_nil _⟩⟩

theorem nodup_map_on {α β : Type} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) →
    l.Nodup → (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hg, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) h2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    have := hg b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact h1 (this ▸ hb)

end Kernel
