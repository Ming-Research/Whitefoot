module

public import Whitefoot.ReadBodies.Exprs

/-!
# What a reading keeps of what was read before it

Reading a place adds to the records of the body and changes none of them. So a
symbol has in the finished body the operand, the binding and the atom it had
where it was captured (`Final`), which is what a comparison of the row with the
body's node asks of a place's offsets.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty α β : Type}

/-- The records of `m` stand in `m'`, and each symbol that `m'` adds is new. -/
structure Grown (m m' : Made Ty) : Prop where
  size : m.offsets.size ≤ m'.offsets.size
  offsets : ∀ j, j < m.offsets.size → m'.offsets[j]? = m.offsets[j]?
  syms : ∀ e ∈ m.syms, e ∈ m'.syms
  new : ∀ e ∈ m'.syms, e ∈ m.syms ∨ ∃ j, e.1 = .at j ∧ m.offsets.size ≤ j ∧ j < m'.offsets.size
  captures : ∀ e ∈ m.captures, e ∈ m'.captures

/-- Each symbol with a binding is one that the offsets have a place for. -/
def Made.Fresh (m : Made Ty) : Prop := ∀ e ∈ m.syms, ∃ j, e.1 = .at j ∧ j < m.offsets.size

theorem Grown.refl (m : Made Ty) : Grown m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ h => .inl h, fun _ h => h⟩

theorem Grown.trans {a b c : Made Ty} (h : Grown a b) (g : Grown b c) : Grown a c where
  size := Nat.le_trans h.size g.size
  offsets j lt := (g.offsets j (Nat.lt_of_lt_of_le lt h.size)).trans (h.offsets j lt)
  syms e mem := g.syms e (h.syms e mem)
  new e mem := by
    rcases g.new e mem with old | ⟨j, eq, low, high⟩
    · rcases h.new e old with first | ⟨j, eq, low, high⟩
      · exact .inl first
      · exact .inr ⟨j, eq, low, Nat.lt_of_lt_of_le high g.size⟩
    · exact .inr ⟨j, eq, Nat.le_trans h.size low, high⟩
  captures e mem := g.captures e (h.captures e mem)

theorem Made.Fresh.grown {m m' : Made Ty} (fresh : m.Fresh) (h : Grown m m') : m'.Fresh := by
  intro e mem
  rcases h.new e mem with old | ⟨j, eq, _, high⟩
  · obtain ⟨j, eq, lt⟩ := fresh e old
    exact ⟨j, eq, Nat.lt_of_lt_of_le lt h.size⟩
  · exact ⟨j, eq, high⟩

theorem Grown.record (m : Made Ty) (pos : SPos) (phase : Nat) (a : Tree) (x : Option String)
    (src : Option (RPlace Ty × Spell)) : Grown m (m.record pos phase a x src) where
  size := by simp [Made.record]
  offsets j lt := m.record_keeps pos phase a x src j lt
  syms e mem := List.mem_append_left _ mem
  new e mem := by
    rcases List.mem_append.1 mem with old | new
    · exact .inl old
    · rw [Option.toList_map] at new
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 new
      exact .inr ⟨m.offsets.size, rfl, Nat.le_refl _, by simp [Made.record]⟩
  captures e mem := List.mem_append_left _ mem

/-! ## The steps of a reading -/

/-- However a reading ends, it keeps what was there. -/
def Grows (x : Rd Ty α) : Prop := ∀ m a m', x.run m = .ok (a, m') → Grown m m'

theorem bind_ok {x : Rd Ty α} {f : α → Rd Ty β} {m m'' : Made Ty} {b : β}
    (h : (x >>= f).run m = .ok (b, m'')) : ∃ a m', x.run m = .ok (a, m') ∧ (f a).run m' = .ok (b, m'') := by
  rw [StateT.run_bind] at h
  cases first : x.run m with
  | error => rw [first] at h; cases h
  | ok r =>
    obtain ⟨a, m'⟩ := r
    rw [first] at h
    exact ⟨a, m', rfl, h⟩

theorem pure_ok {a b : α} {m m' : Made Ty} (h : (pure a : Rd Ty α).run m = .ok (b, m')) : b = a ∧ m' = m := by
  have h : (Except.ok (a, m) : Except Unread (α × Made Ty)) = .ok (b, m') := h
  cases h
  exact ⟨rfl, rfl⟩

theorem throw_ok {e : Unread} {m : Made Ty} {r : α × Made Ty} (h : (throw e : Rd Ty α).run m = .ok r) : False := by
  have h : (Except.error e : Except Unread (α × Made Ty)) = .ok r := h
  cases h

theorem need_ok {o : Option α} {e : Unread} {m m' : Made Ty} {a : α} (h : (need o e : Rd Ty α).run m = .ok (a, m')) :
    o = some a ∧ m' = m := by
  cases o with
  | none => exact (throw_ok h).elim
  | some b =>
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl⟩

theorem placeTy_ok {at_ : At Ty} {p : Tree} {n : Nat} {m m' : Made Ty} {t : Ty × BindMode}
    (h : (at_.placeTy p n).run m = .ok (t, m')) : at_.types.place at_.pos (at_.source p) n = some t ∧ m' = m :=
  need_ok h

theorem capture_ok {at_ : At Ty} {a : Tree} {x : Option String} {src : Option (RPlace Ty × Spell)} {m m' : Made Ty}
    {i : Sym} (h : (capture at_ a x src).run m = .ok (i, m')) :
    i = .at m.offsets.size ∧ m' = m.record at_.pos at_.phase a x src := by
  have h : (Except.ok (Sym.at m.offsets.size, m.record at_.pos at_.phase a x src) :
      Except Unread (Sym × Made Ty)) = .ok (i, m') := h
  cases h
  exact ⟨rfl, rfl⟩

theorem Grows.pure (a : α) : Grows (pure a : Rd Ty α) := fun m _ _ h => by
  obtain ⟨_, rfl⟩ := pure_ok h
  exact .refl _

theorem Grows.throw (e : Unread) : Grows (throw e : Rd Ty α) := fun _ _ _ h => (throw_ok h).elim

theorem Grows.need (o : Option α) (e : Unread) : Grows (need o e : Rd Ty α) := fun m _ _ h => by
  obtain ⟨_, rfl⟩ := need_ok h
  exact .refl _

theorem Grows.bind {x : Rd Ty α} {f : α → Rd Ty β} (first : Grows x) (next : ∀ a, Grows (f a)) :
    Grows (x >>= f) := fun m b m'' h => by
  obtain ⟨a, m', one, two⟩ := bind_ok h
  exact (first m a m' one).trans (next a m' b m'' two)

theorem Grows.capture (at_ : At Ty) (a : Tree) (x : Option String) (src : Option (RPlace Ty × Spell)) :
    Grows (capture at_ a x src) := fun m _ _ h => by
  obtain ⟨_, rfl⟩ := capture_ok h
  exact .record ..

theorem Grows.placeTy (at_ : At Ty) (p : Tree) (n : Nat) : Grows (at_.placeTy p n) := Grows.need _ _

theorem Grows.wholeMode (at_ : At Ty) (p : Tree) : Grows (at_.wholeMode p) := by
  unfold At.wholeMode
  split
  · exact Grows.pure _
  · exact (Grows.placeTy _ _ _).bind fun _ => Grows.pure _

/-- A named constant is declared apart from the offsets. -/
theorem Grows.consts (f : Made Ty → List (String × Ty)) :
    Grows (modify fun m => { m with consts := f m } : Rd Ty PUnit) := fun m a m' h => by
  have h : (Except.ok (PUnit.unit, { m with consts := f m }) : Except Unread (PUnit × Made Ty)) = .ok (a, m') := h
  cases h
  exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ h => .inl h, fun _ h => h⟩

theorem Grows.constant (x : String) (t : Ty) :
    Grows (modify fun m => if m.consts.any (·.1 == x) then m else { m with consts := m.consts ++ [(x, t)] } :
      Rd Ty PUnit) := fun m a m' h => by
  have h : (Except.ok (PUnit.unit, if m.consts.any (·.1 == x) then m else
      { m with consts := m.consts ++ [(x, t)] }) : Except Unread (PUnit × Made Ty)) = .ok (a, m') := h
  cases h
  split
  · exact .refl _
  · exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ h => .inl h, fun _ h => h⟩

/-- Reading an atom, a place, its steps or an offset keeps every record. -/
theorem reading_grows (at_ : At Ty) : ∀ fuel : Nat,
    (∀ n, Grows (atomOf at_ fuel n)) ∧ (∀ n, Grows (placeOf at_ fuel n)) ∧
    (∀ whole n p ss, Grows (stepsOf at_ fuel whole n p ss)) ∧ ∀ a, Grows (offsetOf at_ fuel a)
  | 0 => by
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ => ?_⟩
    · rw [atomOf]; exact Grows.throw _
    · rw [placeOf]; exact Grows.throw _
    · rw [stepsOf]; exact Grows.throw _
    · rw [offsetOf]; exact Grows.throw _
  | fuel + 1 => by
    obtain ⟨atom, place, steps, offset⟩ := reading_grows at_ fuel
    refine ⟨fun n => ?_, fun n => ?_, fun whole n p ss => ?_, fun a => ?_⟩
    · rw [atomOf]
      repeat' first
        | exact Grows.pure _
        | exact Grows.throw _
        | exact place _
        | exact Grows.need _ _
        | exact Grows.wholeMode _ _
        | (refine Grows.bind ?_ fun _ => ?_)
        | split
        | dsimp only
    · rw [placeOf]
      repeat' first
        | exact Grows.throw _
        | exact steps _ _ _ _
        | exact Grows.placeTy _ _ _
        | exact Grows.constant _ _
        | (refine Grows.bind ?_ fun _ => ?_)
        | split
        | dsimp only
    · cases ss with
      | nil => rw [stepsOf]; exact Grows.pure _
      | cons s rest =>
        rw [stepsOf]
        dsimp only
        repeat' first
          | exact Grows.pure _
          | exact Grows.throw _
          | exact steps _ _ _ _
          | exact offset _
          | exact atom _
          | exact Grows.placeTy _ _ _
          | exact Grows.need _ _
          | exact Grows.capture _ _ _ _
          | (refine Grows.bind ?_ fun _ => ?_)
          | split
          | dsimp only
    · rw [offsetOf]
      repeat' first
        | exact Grows.throw _
        | exact atom _
        | exact Grows.capture _ _ _ _
        | (refine Grows.bind ?_ fun _ => ?_)
        | split
        | dsimp only

/-! ## The finished body -/

/-- The records a reading had made are those of the body, with the atoms the
body's symbols capture. -/
structure Final (b : Body Ty) (atoms : List (Sym × SPos × Nat × Tree)) (m : Made Ty) : Prop where
  offsets : ∀ j, j < m.offsets.size → b.offset? (.at j) = m.offsets[j]?.join
  syms : ∀ j x, j < m.offsets.size → ((Sym.at j, x) ∈ b.syms ↔ (Sym.at j, x) ∈ m.syms)
  captures : ∀ e ∈ m.captures, e ∈ atoms

variable {b : Body Ty} {atoms : List (Sym × SPos × Nat × Tree)} {m m' : Made Ty}

/-- What the body has of a later reading, it has of an earlier one. -/
theorem Final.before (h : Final b atoms m') (g : Grown m m') : Final b atoms m where
  offsets j lt := (h.offsets j (Nat.lt_of_lt_of_le lt g.size)).trans (by rw [g.offsets j lt])
  syms j x lt := (h.syms j x (Nat.lt_of_lt_of_le lt g.size)).trans ⟨fun mem => by
    rcases g.new _ mem with old | ⟨k, eq, low, _⟩
    · exact old
    · cases eq
      exact absurd lt (Nat.not_lt.2 low), g.syms _⟩
  captures e mem := h.captures e (g.captures e mem)

section Record

variable {pos : SPos} {phase : Nat} {a : Tree} {x : Option String} {src : Option (RPlace Ty × Spell)}

/-- The body has a symbol's operand where its capture put it. -/
theorem Final.operand (h : Final b atoms (m.record pos phase a x src)) :
    b.offset? (.at m.offsets.size) = src := by
  have here := h.offsets m.offsets.size (by simp [Made.record])
  rw [(m.record_new pos phase a x src).1] at here
  exact here

theorem Final.atom (h : Final b atoms (m.record pos phase a x src)) :
    (.at m.offsets.size, pos, phase, a) ∈ atoms :=
  h.captures _ (List.mem_append_right _ (List.mem_singleton.2 rfl))

private theorem own_symbol (fresh : m.Fresh) {y : String}
    (mem : (Sym.at m.offsets.size, y) ∈ (m.record pos phase a x src).syms) : x = some y := by
  rcases List.mem_append.1 mem with old | new
  · obtain ⟨j, eq, lt⟩ := fresh _ old
    cases eq
    exact absurd lt (Nat.lt_irrefl _)
  · cases x with
    | none => cases new
    | some z =>
      cases List.mem_singleton.1 new
      rfl

/-- A symbol that reads no binding has none in the body. -/
theorem Final.unnamed (h : Final b atoms (m.record pos phase a none src)) (fresh : m.Fresh) :
    b.syms.find? (·.1 == .at m.offsets.size) = none := by
  refine List.find?_eq_none.2 fun e mem same => ?_
  obtain ⟨i, y⟩ := e
  obtain rfl : i = .at m.offsets.size := eq_of_beq same
  cases own_symbol fresh ((h.syms _ y (by simp [Made.record])).1 mem)

/-- A symbol that reads a binding has it in the body. -/
theorem Final.named {y : String} (h : Final b atoms (m.record pos phase a (some y) src)) (fresh : m.Fresh) :
    b.syms.find? (·.1 == .at m.offsets.size) = some (.at m.offsets.size, y) := by
  have there : (Sym.at m.offsets.size, y) ∈ b.syms :=
    (h.syms _ y (by simp [Made.record])).2 (List.mem_append_right _ (List.mem_singleton.2 rfl))
  cases found : b.syms.find? (·.1 == .at m.offsets.size) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.1 found _ there)
  | some e =>
    obtain ⟨i, z⟩ := e
    have same := List.find?_some found
    obtain rfl : i = .at m.offsets.size := eq_of_beq (a := i) same
    cases own_symbol fresh ((h.syms _ z (by simp [Made.record])).1 (List.mem_of_find?_eq_some found))
    rfl

end Record

end Kernel.ReadBodies
