import Fixtures.StateCounterexamples
import Fixtures.StatementInstances
import Whitefoot.DescribeStatements.References
import Whitefoot.StateProof.Beside

/-!
# A slot that no offset selects, written through a reference

`StateLaws.part_replaced` says that a value with a part replaced by one of the
part's type keeps its type. The part is any that steps of the type lead to
(`TypeLeads`), and here is why the parts a walk reaches (`walkPath`) are not enough.
A walk finds an element's slot from an offset below the length. A reference may refer
to a slot past the length that holds a value: `KeepsWays` leads it there, for a
place's way does not depend on the length.

`f(p: &u64, r: &Array<u64>)`, whose row writes `p` and does not name `r`, is called
with `r` at `obj`, whose length is 1, and `p` at its second slot. The setting's type
asks of that slot, while no offset selects it, that it hold at most 5. A write of 9
through `p` is taken and the state after it covers the arrival, but `r` refers to a
value that is not of its type.

The setting meets the law for the parts a walk reaches (`walked_replaced`), and the
laws of parts and slots that could have excluded such a type. It does not meet
`part_replaced` (`not_lawful`). The acts are of one edge from an entry. The fixture
is of no program.
-/

namespace ReplacedSlots

open Kernel RelProbe StateProbe StateCounter StatementInstances
open StateProof StateProof.Writes

/-- An array of two slots with the words given. -/
def window (n c h x y : Int) : Owned :=
  .agg false 0 (.full (u n) (.full (u c) (.full (u h) (.full (.agg false 0 (.full (u x) (.full (u y) .nil))) .nil))))

/-- An array of two slots whose second holds at most 5 where the length leaves it
out. -/
def windowTyped : Owned → Bool
  | .agg false 0 (.full (.int 64 false n) (.full (.int 64 false _) (.full (.int 64 false _)
      (.full (.agg false 0 (.full (.int 64 false x) (.full (.int 64 false y) .nil))) .nil)))) =>
    decide (0 ≤ n) && decide (n ≤ 2) && fits u64 x && fits u64 y && (decide (n = 2) || decide (y ≤ 5))
  | _ => false

/-- The types that have values are `u64` and its array. -/
def shutTyped (w : Owned) (ty : T) : Bool :=
  if ty = u64 then (match w with
    | .int 64 false z => fits u64 z
    | _ => false)
  else if ty = .arr u64 then windowTyped w
  else false

/-- The probes' setting without fields, `f`'s row writing `p`. -/
def shut : StateSetting :=
  { cx with
    field := fun _ _ => none
    payloadField := fun _ _ _ => none
    partSteps := fun _ => []
    typed := shutTyped
    rowPaths := fun _ _ => []
    rowWrites := fun _ => [("p", { path := [] })] }

instance : DecidableEq shut.Ty := inferInstanceAs (DecidableEq T)

/-! ## The write -/

def sig : EntrySig shut :=
  { fn := "f", params := ([("p", T.ref u64, true), ("r", T.ref (.arr u64), true)] : List (String × T × Bool)),
    ctx := { params := ([("p", T.ref u64), ("r", T.ref (.arr u64))] : List (String × T)) },
    contract := { params := ["p", "r"], result := "result", requires := [], ensures := [] } }

/-- The second slot of `obj`. -/
def second : Place := (pl "obj").below [Layout.slots, 1]

def entered : ArrivalAt shut :=
  let s := storeOf [("p", .ref second), ("r", .ref (pl "obj")), ("obj", .owned (window 1 2 0 4 3))]
  { store := s, entry := s, history := ([rootOf "p", rootOf "r"] : List Root), took := fun _ => none,
    place := fun x => some (if x == "p^" then second else if x == "r^" then pl "obj" else pl x) }

def values : SValuation :=
  { base := fun x => ([("entry p^", u 3), ("entry r^", window 1 2 0 4 3)] : List (String × Owned)).lookup x,
    own := fun _ => none, took := entered.took, place := entered.place }

def start : State shut := stateAtEntry shut sig

/-- `set p^ = z;` -/
def acts (z : Int) : List (Act shut) := [.lit "z" (u z) u64, .write "p^" [] (.value "z") "p1"]

def covered (st : State shut) (a : ArrivalAt shut) (v : SValuation) : Bool :=
  (checkCovers shut st a v fun _ => "").problems.isEmpty

/-- Whether a store has a value of `r`'s referent type where `r` refers to. -/
def arrayThere (s : Store) : Bool :=
  (captureContents s (.ref (pl "obj"))).any fun w => typedHeld shut (.owned w) (T.arr u64)

theorem arrayThere_of {s : Store} (h : ReferentThere shut s (T.arr u64) (.ref (pl "obj"))) :
    arrayThere s = true := by
  obtain ⟨w, hw, typed⟩ := h
  unfold arrayThere
  rw [hw]
  exact typed

/-- After the write: whether the state covers the arrival, whether `r` holds
`&obj` still, its binding valid, and whether an array is there; none where an act
is not taken. -/
def after (z : Int) : Option (Bool × Bool × Bool) :=
  (takeActs { base := fun x => if x == "z" then some (u z) else none, own := fun _ => none,
              took := entered.took, place := entered.place }
    start (acts z) entered values).map fun (b, w) =>
      (covered (start.applyAll (acts z)) b w,
        sameHeld (b.store.get? (pl "r")) (some (.ref (pl "obj"))) && shut.refValid b.history (rootOf "r"),
        arrayThere b.store)

-- The entry: formed, the arguments' comparison accepts them, and it is covered.
#guard sig.formed && start.WellFormed && start.actsFormed (acts 9)
#guard comparedApart shut sig entered.entry (entryFrame shut sig entered).roots
#guard covered start entered values && arrayThere entered.store
-- The slot becomes 9: covered, and no array is where `r` refers to.
#guard after 9 == some (true, true, false)
-- The control: with 2 the array is one of its type.
#guard after 2 == some (true, true, true)

/-! ## The laws the setting meets -/

theorem typed_cases {w : Owned} {ty : T} (h : shutTyped w ty = true) :
    (ty = u64 ∧ ∃ z, w = u z ∧ fits u64 z = true) ∨
      (ty = .arr u64 ∧ ∃ n c d x y, w = window n c d x y ∧ 0 ≤ n ∧ n ≤ 2 ∧ fits u64 x = true ∧
        fits u64 y = true ∧ (n = 2 ∨ y ≤ 5)) := by
  unfold shutTyped at h
  split at h
  · next e =>
    split at h
    · next z => exact .inl ⟨e, z, rfl, h⟩
    · cases h
  · split at h
    · next e =>
      unfold windowTyped at h
      split at h
      · next n c d x y =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        exact .inr ⟨e, n, c, d, x, y, rfl, h1, h2, h3, h4, h5⟩
      · cases h
    · cases h

theorem typed_window {n c d x y : Int} (h1 : 0 ≤ n) (h2 : n ≤ 2) (h3 : fits u64 x = true)
    (h4 : fits u64 y = true) (h5 : n = 2 ∨ y ≤ 5) : shutTyped (window n c d x y) (.arr u64) = true := by
  show windowTyped (window n c d x y) = true
  simp only [windowTyped, window, u, h3, h4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_true]
  exact ⟨⟨h1, h2⟩, h5⟩

/-- The slot of an offset is the offset, below the length. -/
theorem slot_iff {ty : T} {a : Owned} {z : Int} {k : Nat} :
    tSlot ty a z = some k ↔ ∃ n, tMeasure ty "len" a = some n ∧ 0 ≤ z ∧ z < n ∧ k = z.toNat := by
  unfold tSlot
  cases m : tMeasure ty "len" a with
  | none => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | some n =>
    show ((if 0 ≤ z ∧ z < n then some () else none).bind fun _ => some z.toNat) = some k ↔ _
    by_cases c : 0 ≤ z ∧ z < n
    · rw [ite_eq_left c]
      exact ⟨fun h => ⟨n, rfl, c.1, c.2, (Option.some.inj h).symm⟩, fun ⟨_, _, _, _, h⟩ => congrArg some h.symm⟩
    · rw [ite_eq_right c]
      exact ⟨fun h => (by cases h), fun ⟨n', e, h1, h2, _⟩ => absurd (by cases e; exact ⟨h1, h2⟩) c⟩

/-- Each step into a value is an offset's. -/
theorem part_index {o : ObservationStep} {a : Owned} {ty el : T} {p : Path}
    (h : ObservationStep.part shut a ty o = some (p, el)) :
    ∃ z k, o = .index z ∧ tElement ty = some el ∧ tSlot ty a z = some k ∧ p = tSlotsPath ty ++ [k] := by
  cases o with
  | index z =>
    simp only [ObservationStep.part] at h
    split at h
    · next e k he hk =>
      cases h
      exact ⟨z, k, rfl, he, hk, rfl⟩
    · cases h
  | payload vn f =>
    simp only [ObservationStep.part] at h
    split at h
    · next hf => exact nomatch (show (none : Option (Nat × T)) = some _ from hf)
    · cases h
  | _ => cases h

/-- Where a walk of a value of a type ends: at the value, or at a slot of the array
that an offset selects. -/
theorem walk_ends {idx : String → Option Int} {w : Owned} {ty ty' : T} {path : SPath} {q : Path}
    (typed : shutTyped w ty = true) (walk : walkPath shut idx w ty path = some (q, ty')) :
    (q = [] ∧ ty' = ty) ∨ (ty = .arr u64 ∧ ty' = u64 ∧ ∃ n c d x y, w = window n c d x y ∧ 0 ≤ n ∧ n ≤ 2 ∧
      fits u64 x = true ∧ fits u64 y = true ∧ (n = 2 ∨ y ≤ 5) ∧
      (q = [Layout.slots, 0] ∨ (q = [Layout.slots, 1] ∧ n = 2))) := by
  cases path with
  | nil =>
    cases walk
    exact .inl ⟨rfl, rfl⟩
  | cons s rest =>
    obtain ⟨o, tp, el, _, part, ends⟩ := walk_uncons walk
    obtain ⟨z, k, rfl, elem, slot, rfl⟩ := part_index part
    rcases typed_cases typed with ⟨rfl, _⟩ | ⟨rfl, n, c, d, x, y, rfl, h1, h2, h3, h4, h5⟩
    · cases elem
    · cases elem
      obtain ⟨n', e, z0, zn, rfl⟩ := slot_iff.1 slot
      cases e
      have only : q = [Layout.slots, z.toNat] ∧ ty' = u64 := by
        rcases ends with ⟨v, r, _, walk', rfl⟩ | ⟨_, rfl, rfl⟩
        · cases rest with
          | nil =>
            cases walk'
            exact ⟨rfl, rfl⟩
          | cons s' _ =>
            obtain ⟨o', _, _, _, part', _⟩ := walk_uncons walk'
            obtain ⟨_, _, _, elem', _⟩ := part_index part'
            cases elem'
        · exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := only
      refine .inr ⟨rfl, rfl, n, c, d, x, y, rfl, h1, h2, h3, h4, h5, ?_⟩
      have : z = 0 ∨ (z = 1 ∧ n = 2) := by omega
      rcases this with rfl | ⟨rfl, e⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, e⟩

/-- `StateLaws.part_replaced` with the part one a walk reaches. -/
theorem walked_replaced (idx : String → Option Int) (w w' w'' : Owned) (ty ty' : shut.Ty) (path : SPath)
    (q : Path) (typed : shut.typed w ty = true) (walk : walkPath shut idx w ty path = some (q, ty'))
    (typed' : shut.typed w' ty' = true) (put : w.setAt q (some w') = some w'') : shut.typed w'' ty = true := by
  rcases walk_ends typed walk with ⟨rfl, _⟩ | ⟨rfl, rfl, n, c, d, x, y, rfl, h1, h2, h3, h4, h5, which⟩
  · cases w <;> cases put
  · rcases typed_cases (w := w') (ty := u64) typed' with ⟨_, z, rfl, hz⟩ | ⟨e, _⟩
    · rcases which with rfl | ⟨rfl, rfl⟩
      · cases put
        exact typed_window (c := c) (d := d) h1 h2 hz h4 h5
      · cases put
        exact typed_window (c := c) (d := d) h1 h2 h3 hz (.inl rfl)
    · cases e

theorem parts (idx : String → Option Int) (w : Owned) (ty : shut.Ty) (path : SPath) (q : Path) (ty' : shut.Ty)
    (w' : Owned) (typed : shut.typed w ty = true) (walk : walkPath shut idx w ty path = some (q, ty'))
    (here : w.at? q = some w') : shut.typed w' ty' = true := by
  rcases walk_ends typed walk with ⟨rfl, rfl⟩ | ⟨rfl, rfl, n, c, d, x, y, rfl, _, _, h3, h4, _, which⟩
  · rw [at_nil] at here
    cases here
    exact typed
  · rcases which with rfl | ⟨rfl, _⟩
    · cases here
      exact h3
    · cases here
      exact h4

theorem part_present (ty el : shut.Ty) (a : Owned) (s : ObservationStep) (p : Path)
    (typed : shut.typed a ty = true) (part : s.part shut a ty = some (p, el)) : (a.at? p).isSome = true := by
  obtain ⟨z, k, rfl, elem, slot, rfl⟩ := part_index part
  rcases typed_cases typed with ⟨rfl, _⟩ | ⟨rfl, n, c, d, x, y, rfl, _, h2, _⟩
  · cases elem
  · obtain ⟨n', e, z0, zn, rfl⟩ := slot_iff.1 slot
    cases e
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl <;> rfl

theorem parts_distinct (ty : shut.Ty) (a : Owned) (s t : ObservationStep) (p : Path) (el el' : shut.Ty)
    (h : s.part shut a ty = some (p, el)) (h' : t.part shut a ty = some (p, el')) : s = t := by
  obtain ⟨z, k, rfl, _, slot, rfl⟩ := part_index h
  obtain ⟨z', k', rfl, _, slot', e⟩ := part_index h'
  obtain ⟨_, _, z0, _, rfl⟩ := slot_iff.1 slot
  obtain ⟨_, _, z0', _, rfl⟩ := slot_iff.1 slot'
  have same := List.append_cancel_left e
  simp only [List.cons.injEq, and_true] at same
  have : z = z' := by omega
  rw [this]

theorem slot_inside (ty el : shut.Ty) (a : Owned) (z n : Int) (_ : shut.typed a ty = true)
    (_ : shut.element ty = some el) (_ : shut.selectsElement ty = true) (len : shut.measure ty "len" a = some n)
    (h0 : 0 ≤ z) (hn : z < n) : (shut.slot ty a z).isSome = true :=
  Option.isSome_iff_exists.2 ⟨z.toNat, slot_iff.2 ⟨n, len, h0, hn, rfl⟩⟩

theorem slot_outside (ty el : shut.Ty) (a : Owned) (z : Int) (_ : shut.element ty = some el)
    (out : ∀ n, shut.measure ty "len" a = some n → ¬ (0 ≤ z ∧ z < n)) :
    shut.slot ty a z = none ∧ shut.layoutSupport ty a (.slot z) = shut.layoutSupport ty a (.measure "len") := by
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun k h => ?_, rfl⟩
  obtain ⟨n, len, h0, hn, _⟩ := slot_iff.1 h
  exact out n len ⟨h0, hn⟩

theorem slots_aligned (ty : shut.Ty) (a b : Owned) (i z : Int) (p q : Nat) (_ : a.tag? = b.tag?)
    (_ : a.partCount = b.partCount) (_ : ∀ d ∈ shut.layoutSupport ty a (.slot i), a.at? d = b.at? d)
    (h : shut.slot ty a i = some p) (h' : shut.slot ty b z = some q) : p = q ↔ i = z := by
  obtain ⟨_, _, h0, _, rfl⟩ := slot_iff.1 h
  obtain ⟨_, _, h0', _, rfl⟩ := slot_iff.1 h'
  omega

theorem slot_within_both (ty : shut.Ty) (a b : Owned) (z n n' : Int) (_ : a.tag? = b.tag?)
    (_ : a.partCount = b.partCount) (_ : ∀ d ∈ shut.layoutSupport ty a (.slot z), a.at? d = b.at? d)
    (len : shut.measure ty "len" a = some n) (len' : shut.measure ty "len" b = some n') (hn : z < n)
    (hn' : z < n') : shut.slot ty a z = shut.slot ty b z := by
  refine Option.ext fun k => ?_
  constructor
  · intro h
    obtain ⟨_, _, h0, _, e⟩ := slot_iff.1 h
    exact slot_iff.2 ⟨n', len', h0, hn', e⟩
  · intro h
    obtain ⟨_, _, h0, _, e⟩ := slot_iff.1 h
    exact slot_iff.2 ⟨n, len, h0, hn, e⟩

/-! ## The law it breaks -/

theorem not_lawful : ¬ StateLaws shut := fun laws =>
  absurd (laws.part_replaced (window 1 2 0 4 3) (u 9) (window 1 2 0 4 9) (T.arr u64) u64 [Layout.slots, 1]
    (by decide +kernel)
    (show TypeLeads shut (tagsIn (window 1 2 0 4 3)) (T.arr u64) ([Layout.slots, 1] ++ []) u64 from
      TypeLeads.cons (σ := shut) (ty := T.arr u64) [Layout.slots, 1] [] u64 u64 (TypeStep.slot (σ := shut) (ty := T.arr u64) 1 u64 rfl) (.nil _ _))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end ReplacedSlots
