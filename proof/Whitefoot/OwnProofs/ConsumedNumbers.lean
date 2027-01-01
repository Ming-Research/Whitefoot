module

public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.OwnedMoves
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.OwnProofs.RowLastBinding

/-!
# A binding whose number a row consumes is of a primitive type [MOVE-1]

An access that consumes a binding of the running activation whole gives a value
of the type the body declares the binding with (`consumed_fits`), and a number
belongs to a primitive type alone.

Where a row's operands consume the number, a part of the row that writes
nothing leaves the binding as it was up to the consumption
(`number_stays`). So the type is known from what the store held when the part
began (`number_primitive`).
-/

@[expose] public section


namespace Kernel.ConsumedNumbers

/-! ## A row that writes nothing -/

section Rows

variable {P : Type} {r : StrandReach} {start row row₀ next : Row P} {initial s s₀ t : Store}
  {acc acc₀ added : List RowEvent} {a : Access} {X : Root} {bits : Nat} {sg : Bool} {n : Int}

theorem none_step (move : RowAdvance r row s a added next t) (kind : a.kind ≠ .write) (had : s.root? X = none) :
    t.root? X = none := by
  cases move with
  | read => exact had
  | consume ha hd hg hp =>
    obtain ⟨w, rfl, _⟩ := Occupancy.put_root hp
    rw [Store.root?_setRoot_ne _ _ _ _ (fun same => by
      rw [FrameStep.get?_of_root?_none (by rw [← same]; exact had)] at hg
      cases hg)]
    exact had
  | write ha => exact absurd (by rw [ha]) kind
  | claim ha => exact absurd (by rw [ha]) kind

/-- An access that is no write leaves a root that holds a number, or consumes
the root whole. -/
theorem number_step (move : RowAdvance r row s a added next t) (kind : a.kind ≠ .write)
    (had : s.root? X = some (.owned (.int bits sg n))) :
    t.root? X = some (.owned (.int bits sg n)) ∨ (t.root? X = none ∧ a.kind = .consume ∧ a.place = ⟨X, []⟩) := by
  cases move with
  | read => exact .inl had
  | consume ha hd hg hp =>
    obtain ⟨w, rfl, empty, _⟩ := Occupancy.put_root hp
    by_cases root : a.place.root = X
    · have path : a.place.path = [] := by
        cases eq : a.place.path with
        | nil => rfl
        | cons i rest =>
          unfold Store.get? at hg
          rw [eq, root, had] at hg
          simp [Owned.at?] at hg
      refine .inr ⟨?_, by rw [ha], ?_⟩
      · rw [root, empty path]
        exact Store.root?_setRoot_self _ _ _
      · rw [← root, ← path]
    · rw [Store.root?_setRoot_ne _ _ _ _ (fun same => root same.symm)]
      exact .inl had
  | write ha => exact absurd (by rw [ha]) kind
  | claim ha => exact absurd (by rw [ha]) kind

/-- A root that held a number and holds it no more was consumed. -/
theorem number_taken (path : RowPrefix r start initial row s acc)
    (still : ∀ a ∈ RowEvent.accesses acc, a.kind ≠ .write) (had : initial.root? X = some (.owned (.int bits sg n))) :
    s.root? X = some (.owned (.int bits sg n)) ∨
      (s.root? X = none ∧ ∃ a ∈ RowEvent.accesses acc, a.kind = .consume ∧ a.place = ⟨X, []⟩) := by
  induction path with
  | entry => exact .inl had
  | step path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at still ⊢
    have now := still _ (List.mem_append_right _ (List.mem_singleton_self _))
    rcases ih fun a mem => still a (List.mem_append_left _ mem) with old | ⟨gone, a, mem, took⟩
    · rcases number_step move now old with same | ⟨gone, took⟩
      · exact .inl same
      · exact .inr ⟨gone, _, List.mem_append_right _ (List.mem_singleton_self _), took⟩
    · exact .inr ⟨none_step move now gone, a, List.mem_append_left _ mem, took⟩

/-- From a cut on, a row that writes nothing leaves a root its number or
nothing. -/
theorem number_stays (point : P) (path₀ : RowPrefix r start initial row₀ s₀ acc₀)
    (had : s₀.root? X = some (.owned (.int bits sg n)) ∨ s₀.root? X = none)
    (path : RowPrefix r start initial row s acc) : ∀ more, acc = acc₀ ++ more →
      (∀ a ∈ RowEvent.accesses more, a.kind ≠ .write) →
      s.root? X = some (.owned (.int bits sg n)) ∨ s.root? X = none := by
  induction path with
  | entry =>
    intro more eq _
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp eq.symm
    rw [← (RowPrefix.same_cut point path₀ .entry rfl).1]
    exact had
  | @step row s acc a added next t path move ih =>
    intro more eq still
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
    have sum := congrArg (fun l => (RowEvent.accesses l).length) eq
    simp only [RowEvent.accesses_append acc₀, List.length_append] at sum
    by_cases same : (RowEvent.accesses acc₀).length = (RowEvent.accesses (acc ++ added)).length
    · rw [← (RowPrefix.same_cut point path₀ (.step path move) same).1]
      exact had
    · obtain ⟨before, parts⟩ := RowPrefix.prefix_of_le point path₀ path (by omega)
      have rest : more = before ++ added := by
        rw [← parts, List.append_assoc] at eq
        exact (List.append_cancel_left eq).symm
      rw [rest, RowEvent.accesses_append, move.one_access] at still
      have now := still _ (List.mem_append_right _ (List.mem_singleton_self _))
      rcases ih before parts.symm fun a mem => still a (List.mem_append_left _ mem) with old | gone
      · exact (number_step move now old).imp id And.left
      · exact .inr (none_step move now gone)

end Rows

/-! ## What the type of a consumed binding is -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a row consumes whole at a binding of its activation is of the type the
body declares the binding with. -/
theorem consumed_fits (d : RowPart C P Ty) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    {runs : String → Option Bool} (refs : ReadsTyped.RowKinded d runs) {a : Access} {value : Option Held}
    (starts : d.row.attempt d.st.reach = .access a value) (take : a.kind = .consume) {y : String}
    (at_ : a.place = Place.binding d.f.act y) {holding : List ObjId} {v : Owned}
    (defined : a.defined d.store holding = true) (get : d.store.get? a.place = some (.owned v)) :
    ∃ t, d.b.decl? y = some (t, .own) ∧ fitsTy d.R.tc t v = true := by
  obtain ⟨sa, _, index, matched, held, _⟩ := d.next starts
  obtain ⟨sa', index', kind, admits⟩ := ReadsTyped.read_typed d partBoundariesHold named refs starts
  obtain rfl : sa = sa' := Option.some.inj (index.symm.trans index')
  have fit := admits (by rw [← kind, take]; decide) holding _ defined get
  obtain ⟨k, locs, mark, place, key⟩ := sa
  cases place with
  | none =>
    exfalso
    obtain ⟨pre, e, post, left, right, _, inside, _⟩ := nodeAccesses_at _ _ _ _ _ _ _ index
    have found := matched_storage matched (matched_consume matched take)
    rw [OwnedMoves.named_event _ _ _ e ⟨k, locs, mark, none, key⟩ (by rw [inside]; simp) (kind.symm.trans take) rfl]
      at found
    simp at found
  | some p =>
    obtain ⟨_, t, _, _, ty, last, address⟩ := EventCut.consumed_address take held
    rw [at_] at address
    unfold RowEdit.addressTy at address
    obtain ⟨T, typed, path⟩ := Option.bind_eq_some_iff.mp address
    obtain rfl : T = t := by simpa [Place.binding, RowEdit.route] using path
    refine ⟨T, CutRow.own_of_type typed, ?_⟩
    have general : accessKind d.context runs ⟨k, locs, mark, some p, key⟩ =
        (if p.steps.getLast? = some (.measure Layout.bounds) then none
          else (d.context.body.placeTy d.context.tc p).map .value) → fitsTy d.R.tc T v = true := by
      intro is
      rw [is, ite_eq_right (last _), ty] at fit
      exact fit
    obtain ⟨root, steps⟩ := p
    cases root with
    | state x => simp [Body.placeTy] at ty
    | refParam x => exact general rfl
    | constant x => exact general rfl
    | binding x =>
      cases steps with
      | cons i rest => exact general rfl
      | nil =>
        have whole : accessKind d.context runs ⟨k, locs, mark, some ⟨.binding x, []⟩, key⟩ =
          bindingKind d.context.body runs x := rfl
        rw [whole] at fit
        cases decl : d.context.body.decl? x with
        | none => simp [Body.placeTy, decl] at ty
        | some e =>
          obtain ⟨T', how⟩ := e
          obtain rfl : T' = T := by simpa [Body.placeTy, decl, stepsTy] using ty
          cases how with
          | own =>
            simp only [bindingKind, decl, Option.map_some] at fit
            exact fit
          | ref =>
            exfalso
            simp only [bindingKind, decl, Option.map_some] at fit
            cases run : runs x <;> rw [run] at fit <;> exact (show False from fit)

/-- Where a part of a row that writes nothing consumes a binding of its
activation, and the binding held a number when the part began, its declared
type is primitive. -/
theorem number_primitive (d : RowPart C P Ty) (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    {runs : String → Option Bool} (refs : ReadsTyped.RowKinded d runs) {row₀ : Row P} {s₀ : Store}
    {acc₀ more : List RowEvent}
    (path₀ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₀ s₀ acc₀)
    (eq : d.events = acc₀ ++ more) (still : ∀ a ∈ RowEvent.accesses more, a.kind ≠ .write) {y : String}
    {bits : Nat} {sg : Bool} {n : Int}
    (had : s₀.root? (.binding d.f.act y) = some (.owned (.int bits sg n)) ∨ s₀.root? (.binding d.f.act y) = none)
    {a : Access} (mem : a ∈ RowEvent.accesses more) (take : a.kind = .consume)
    (place : a.place = Place.binding d.f.act y) :
    ∃ t, d.b.decl? y = some (t, .own) ∧ d.R.tc.primitive t = true := by
  obtain ⟨i, lt, get⟩ := List.getElem_of_mem mem
  have whole : RowEvent.accesses d.events = RowEvent.accesses acc₀ ++ RowEvent.accesses more := by
    rw [eq, RowEvent.accesses_append]
  obtain ⟨row₁, s₁, acc₁, a', added, next, t, rest, path₁, move, count, parts⟩ :=
    CutRow.cut_at d.path (i := (RowEvent.accesses acc₀).length + i) (by rw [whole, List.length_append]; omega)
  obtain rfl : a = a' := by
    have one := (CutRow.access_made move parts).1
    rw [count, whole, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem lt,
      get] at one
    exact Option.some.inj one
  obtain ⟨before, split⟩ := RowPrefix.prefix_of_le d.f.point path₀ path₁ (by omega)
  have inner : more = before ++ (added ++ rest) := by
    have all := eq.symm.trans parts
    rw [← split] at all
    simp only [List.append_assoc] at all
    exact List.append_cancel_left all
  have here := number_stays d.f.point path₀ had path₁ before split.symm fun b inside =>
    still b (by rw [inner, RowEvent.accesses_append]; exact List.mem_append_left _ inside)
  obtain ⟨value, starts, _⟩ := move.attempted
  obtain ⟨⟨holding, defined⟩, v, got⟩ : (∃ holding, a.defined s₁ holding = true) ∧ ∃ v, s₁.get? a.place = some v := by
    cases move with
    | read ha => simp [ha] at take
    | consume ha hd hg hp => exact ⟨⟨_, hd⟩, _, hg⟩
    | write ha => simp [ha] at take
    | claim ha => simp [ha] at take
  have root : s₁.root? (.binding d.f.act y) = some v := by
    rw [place] at got
    simpa [Store.get?, Place.binding] using got
  rcases here with number | gone
  · obtain rfl : v = .owned (.int bits sg n) := Option.some.inj (root.symm.trans number)
    obtain ⟨T, decl, fit⟩ := consumed_fits (d.cut path₁) named refs starts take place defined got
    refine ⟨T, decl, ?_⟩
    have both : (d.R.tc.primitive T && d.R.tc.scalar T (.int bits sg n)) = true := by
      change fitsTy d.R.tc T (.int bits sg n) = true at fit
      simpa [fitsTy, fitsF] using fit
    exact (Bool.and_eq_true_iff.mp both).1
  · rw [gone] at root
    cases root

end Kernel.ConsumedNumbers
