import Whitefoot.ConcurrencyProof.SerialBeside

/-!
# One row of a member and the starter's beside it, event by event

`ReplayRows.rowPair` runs a row twice and compares the accesses. Here the two
executions are of one row of a running member, alone and on its starter's
stack, and `rowExact` compares every event: the starter's row makes the
member's events with each copy read as the cell it stands for
(`RowEvent.onStack`). A reference is recorded only where it is written to a
whole root, and a store admits it nowhere else (`whole_of_ref`), so a write
through a cell with a path records none on either side.

`rowBeside` runs it with the relation `MemberSite.Beside` between the stores:
where the places the row accesses hold the same before it, they do after it,
and the row leaves the two stores beside each other. `rowBesideAt` says it also
of places named before the row, which its control may read or write after it.
-/

namespace Kernel.SerialMemberRow

open ReplayRows SerialBeside ReplayKeep
open ChildEvents (accesses_append)
open ChildWrites (accesses_single accesses_ofWrite)

variable {P : Type}

/-! ## The events of a write -/

/-- A store takes a reference only at a whole root. -/
theorem whole_of_ref {s s' : Store} {p : Place} {v : Held} {ts : List Place}
    (put : s.put p (some v) = some s') (ref : v.targets = some ts) : p.path = [] := by
  obtain ⟨r, l⟩ := p
  cases l with
  | nil => rfl
  | cons i l =>
    obtain ⟨_, _, y, _, eq, _, _⟩ := StorePut.putPart put
    cases y with
    | none => cases eq
    | some y =>
      cases eq
      cases ref

theorem onStack_single (b : MemberSite P) (z : StrandId) (a : Access) (v : Option Held) :
    [RowEvent.access a v].map (RowEvent.onStack b z) =
      [.access { a with place := b.onStack z a.place } v] := rfl

/-- A write that succeeds on both sides makes the same events. -/
theorem ofWrite_onStack (b : MemberSite P) (z : StrandId) {a : Access} {v : Held} {s s' t t' : Store}
    (left : s.put a.place (some v) = some s') (right : t.put (b.onStack z a.place) (some v) = some t') :
    RowEvent.ofWrite { a with place := b.onStack z a.place } (b.onStack z a.place) v =
      (RowEvent.ofWrite a a.place v).map (RowEvent.onStack b z) := by
  cases ref : v.targets with
  | none =>
    have plain : ∀ (x : Access) (p : Place), RowEvent.ofWrite x p v = [.access x none] := by
      intro x p
      unfold RowEvent.ofWrite
      rw [ref]
      cases p.path <;> rfl
    rw [plain, plain]
    rfl
  | some ts =>
    have wl := whole_of_ref left ref
    have wr := whole_of_ref right ref
    have full : ∀ (x : Access) (p : Place), p.path = [] →
        RowEvent.ofWrite x p v = [.access x none, .refBind p.root ts v.support] := by
      intro x p whole
      unfold RowEvent.ofWrite
      rw [ref, whole]
    rw [full _ _ wl, full _ _ wr]
    have eq : (⟨a.place.root, []⟩ : Place) = a.place := by
      rw [← wl]
    simp only [List.map_cons, List.map_nil, RowEvent.onStack, eq]

/-! ## Two executions of one row -/

/-- The member's row, checked for the reserved names, and the starter's row
beside it. A relation between the stores that each access keeps, and that
gives at each access the same value on both sides, holds at the end. The two
take the same control and make the same events. -/
theorem rowExact {b : MemberSite P} {z : StrandId} {r₁ r₂ : StrandReach} {log : List Access}
    {R : List Access → Store → Store → Prop}
    (map : ∀ p : Place, p.outsideCopies = true →
      p.redirectBy r₂.redirect = b.onStack z (p.redirectBy r₁.redirect))
    (reads : ∀ x ∈ log, ∀ L s t, R L s t → s.get? x.place = t.get? (b.onStack z x.place))
    (keep : ∀ x ∈ log, ∀ L s t, R L s t → R (L ++ [x]) s t)
    (puts : ∀ x ∈ log, (∃ p : Place, p.outsideCopies = true ∧ x.place = p.redirectBy r₁.redirect) →
      ∀ L h s t s₀ t₀, R L s t → s.placeExists x.place = true →
        t.placeExists (b.onStack z x.place) = true → x.writes = true → s.put x.place h = some s₀ →
        t.put (b.onStack z x.place) h = some t₀ → R (L ++ [x]) s₀ t₀)
    (row : Row P) :
    ∀ (s t s' t' : Store) (acc₁ acc₂ evs₁ evs₂ : List RowEvent) (ctl₁ ctl₂ : Control P),
      execRow r₁ row.checkCopyNames s acc₁ = .ok s' evs₁ ctl₁ →
      execRow r₂ row t acc₂ = .ok t' evs₂ ctl₂ →
      (∀ x ∈ RowEvent.accesses evs₁, x ∈ log) →
      acc₂ = acc₁.map (RowEvent.onStack b z) →
      R (RowEvent.accesses acc₁) s t →
      ctl₁ = ctl₂ ∧ R (RowEvent.accesses evs₁) s' t' ∧ evs₂ = evs₁.map (RowEvent.onStack b z) := by
  induction row with
  | outside why =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left
    simp [Row.checkCopyNames, execRow] at left
  | finish c =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right _ evq rel
    simp only [Row.checkCopyNames] at left
    split at left
    · simp only [execRow, RowResult.ok.injEq] at left right
      obtain ⟨rfl, rfl, rfl⟩ := left
      obtain ⟨rfl, rfl, rfl⟩ := right
      exact ⟨rfl, rel, evq⟩
    · simp [execRow] at left
  | read p k ih =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within evq rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    rw [map p plain] at right
    split at left <;> try contradiction
    rename_i v d₁ hv
    split at right <;> try contradiction
    rename_i w d₂ hw
    have mem := within _ (mem_of_run left (by rw [accesses_single]; exact List.mem_singleton_self _))
    have same : v = w := Option.some.inj (hv.symm.trans ((reads _ mem _ _ _ rel).trans hw))
    subst same
    refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [evq, List.map_append, onStack_single]
    · rw [accesses_append, accesses_single]
      exact keep _ mem _ _ _ rel
  | consume p k mark ih =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within evq rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    rw [map p plain] at right
    split at left <;> try contradiction
    rename_i v s₀ d₁ hv put₁
    split at right <;> try contradiction
    rename_i w t₀ d₂ hw put₂
    have mem := within _ (mem_of_run left (by rw [accesses_single]; exact List.mem_singleton_self _))
    have same : v = w := Option.some.inj (hv.symm.trans ((reads _ mem _ _ _ rel).trans hw))
    subst same
    refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [evq, List.map_append, onStack_single]
    · rw [accesses_append, accesses_single]
      exact puts _ mem ⟨p, plain, rfl⟩ _ _ _ _ _ _ rel (defined_exists d₁) (defined_exists d₂) rfl
        put₁ put₂
  | write p h next ih =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within evq rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i names
    have plain : p.outsideCopies = true := (Bool.and_eq_true_iff.mp names).1
    rw [execRow] at left right
    rw [map p plain] at right
    split at left <;> try contradiction
    rename_i s₀ d₁ put₁
    split at right <;> try contradiction
    rename_i t₀ d₂ put₂
    have mem := within _ (mem_of_run left (by rw [accesses_ofWrite]; exact List.mem_singleton_self _))
    refine ih _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
    · rw [evq, List.map_append]
      exact congrArg _ (ofWrite_onStack b z
        (a := { kind := .write, place := p.redirectBy r₁.redirect }) put₁ put₂)
    · rw [accesses_append, accesses_ofWrite]
      exact puts _ mem ⟨p, plain, rfl⟩ _ _ _ _ _ _ rel (defined_exists d₁) (defined_exists d₂) rfl
        put₁ put₂
  | claim p update k ih =>
    intro s t s' t' acc₁ acc₂ evs₁ evs₂ ctl₁ ctl₂ left right within evq rel
    simp only [Row.checkCopyNames] at left
    split at left
    case isFalse => simp [execRow] at left
    rename_i plain
    rw [execRow] at left right
    rw [map p plain] at right
    split at left <;> try contradiction
    rename_i v d₁ hv
    split at right <;> try contradiction
    rename_i w d₂ hw
    have at' : ∀ x : Access, x ∈ log → x.place = p.redirectBy r₁.redirect → v = w := by
      intro x hx hp
      have e := reads _ hx _ _ _ rel
      rw [hp] at e
      exact Option.some.inj (hv.symm.trans (e.trans hw))
    split at left
    · rename_i none₁
      have mem := within _ (mem_of_run left (by rw [accesses_single]; exact List.mem_singleton_self _))
      cases at' _ mem rfl
      split at right
      · refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
        · rw [evq, List.map_append, onStack_single]
        · rw [accesses_append, accesses_single]
          exact keep _ mem _ _ _ rel
      · rename_i new₂ some₂
        rw [none₁] at some₂
        cases some₂
    · rename_i new₁ some₁
      split at left <;> try contradiction
      rename_i s₀ put₁
      have mem := within _ (mem_of_run left (by rw [accesses_single]; exact List.mem_singleton_self _))
      cases at' _ mem rfl
      split at right
      · rename_i none₂
        rw [none₂] at some₁
        cases some₁
      · rename_i new₂ some₂
        rw [some₁] at some₂
        cases some₂
        split at right <;> try contradiction
        rename_i t₀ put₂
        refine ih v _ _ _ _ _ _ _ _ _ _ left right within ?_ ?_
        · rw [evq, List.map_append, onStack_single]
        · rw [accesses_append, accesses_single]
          exact puts _ mem ⟨p, plain, rfl⟩ _ _ _ _ _ _ rel (defined_exists d₁) (defined_exists d₂) rfl
            put₁ put₂

/-- One row of a running member and the starter's beside it, where every place
the member's row accesses holds the same in both stores before it, and so does
each place of `more`: they do after it. -/
theorem rowBesideAt {b : MemberSite P} {z : StrandId} {r₁ r₂ : StrandReach} {base s t s' t' : Store}
    {acts : ActId → Prop} {freed : Root → Prop} {row : Row P} {evs₁ evs₂ : List RowEvent}
    {ctl₁ ctl₂ : Control P} {more : Place → Prop} (near : Near b z acts)
    (map : ∀ p : Place, p.outsideCopies = true →
      p.redirectBy r₂.redirect = b.onStack z (p.redirectBy r₁.redirect))
    (sites : ∀ x ∈ RowEvent.accesses evs₁, OnSite b z x.place)
    (copies : ∀ p : Place, p.outsideCopies = true → (p.redirectBy r₁.redirect).root.copyOf z →
      ∃ i, i < b.cells.length ∧ (p.redirectBy r₁.redirect).root = (copyPlace (z, 0) i).root)
    (same : ∀ x ∈ RowEvent.accesses evs₁, PlaceProjects t (b.onStack z x.place) s x.place)
    (named : ∀ p, more p → OnSite b z p ∧ PlaceProjects t (b.onStack z p) s p)
    (start : b.Beside z base acts [] freed t s)
    (left : execRow r₁ row.checkCopyNames s [] = .ok s' evs₁ ctl₁)
    (right : execRow r₂ row t [] = .ok t' evs₂ ctl₂) :
    ctl₁ = ctl₂ ∧ b.Beside z base acts (RowEvent.accesses evs₁) freed t' s' ∧
      evs₂ = evs₁.map (RowEvent.onStack b z) ∧ ∀ p, more p → PlaceProjects t' (b.onStack z p) s' p := by
  let R : List Access → Store → Store → Prop := fun L s t =>
    (∀ y ∈ L, OnSite b z y.place) ∧ b.Beside z base acts L freed t s ∧
      (∀ y ∈ RowEvent.accesses evs₁, PlaceProjects t (b.onStack z y.place) s y.place) ∧
      ∀ p, more p → PlaceProjects t (b.onStack z p) s p
  have longer : ∀ {L : List Access} {x : Access}, x ∈ RowEvent.accesses evs₁ →
      (∀ y ∈ L, OnSite b z y.place) → ∀ y ∈ L ++ [x], OnSite b z y.place := by
    intro L x hx old y hy
    rcases List.mem_append.mp hy with h | h
    · exact old y h
    · rw [List.mem_singleton.mp h]
      exact sites x hx
  have run := rowExact (R := R) (log := RowEvent.accesses evs₁) map
    (fun x hx L s t rel => ((projects_iff.mp (rel.2.2.1 x hx)).2).symm)
    (fun x hx L s t rel => ⟨longer hx rel.1, rel.2.1.look (rel.2.2.1 x hx), rel.2.2⟩)
    (fun x hx from' L h s t s₀ t₀ rel es et writes ps pt => by
      obtain ⟨old, beside, all, rest⟩ := rel
      obtain ⟨p, plain, eq⟩ := from'
      have lands : Lands b z x.place := ⟨sites x hx, by rw [eq]; exact copies p plain⟩
      exact ⟨longer hx old, beside.put near old lands writes es et ps pt,
        fun y hy => projects_put near lands.1 (sites y hy) beside.cells es et ps pt (all y hy),
        fun q hq => projects_put near lands.1 (named q hq).1 beside.cells es et ps pt (rest q hq)⟩)
    row s t s' t' [] [] evs₁ evs₂ ctl₁ ctl₂ left right (fun _ h => h) rfl
    ⟨fun _ h => (List.not_mem_nil h).elim, start, same, fun p hp => (named p hp).2⟩
  exact ⟨run.1, run.2.1.2.1, run.2.2, run.2.1.2.2.2⟩

/-- `rowBesideAt` with no place but those the row accesses. -/
theorem rowBeside {b : MemberSite P} {z : StrandId} {r₁ r₂ : StrandReach} {base s t s' t' : Store}
    {acts : ActId → Prop} {freed : Root → Prop} {row : Row P} {evs₁ evs₂ : List RowEvent}
    {ctl₁ ctl₂ : Control P} (near : Near b z acts)
    (map : ∀ p : Place, p.outsideCopies = true →
      p.redirectBy r₂.redirect = b.onStack z (p.redirectBy r₁.redirect))
    (sites : ∀ x ∈ RowEvent.accesses evs₁, OnSite b z x.place)
    (copies : ∀ p : Place, p.outsideCopies = true → (p.redirectBy r₁.redirect).root.copyOf z →
      ∃ i, i < b.cells.length ∧ (p.redirectBy r₁.redirect).root = (copyPlace (z, 0) i).root)
    (same : ∀ x ∈ RowEvent.accesses evs₁, PlaceProjects t (b.onStack z x.place) s x.place)
    (start : b.Beside z base acts [] freed t s)
    (left : execRow r₁ row.checkCopyNames s [] = .ok s' evs₁ ctl₁)
    (right : execRow r₂ row t [] = .ok t' evs₂ ctl₂) :
    ctl₁ = ctl₂ ∧ b.Beside z base acts (RowEvent.accesses evs₁) freed t' s' ∧
      evs₂ = evs₁.map (RowEvent.onStack b z) := by
  obtain ⟨eqC, beside, eqE, _⟩ := rowBesideAt (more := fun _ => False) near map sites copies same
    (fun _ h => h.elim) start left right
  exact ⟨eqC, beside, eqE⟩

end Kernel.SerialMemberRow
