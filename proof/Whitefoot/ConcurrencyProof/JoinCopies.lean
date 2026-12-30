import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.CopyEntries
import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.StorePut

/-! # Starts of a member's copies with chosen values

The replay in entry order (`JoinSegments.lean`) starts each child from copies
that hold what the targets hold at its turn. A family of cells has no bound on
its elements, so the parts to give a value are those the join may combine
(`MemberSite.Uses`): the children of a ready join have returned, each run alone
is one run, and an access lies under one part's copy, so they are finitely many
(`usedParts`). `vary` gives a store in which these parts hold chosen values and
every other element of a family reads as at the launch.
-/

namespace Kernel

namespace Segments

variable {C P Q : Type}

/-! ## A varied start -/

/-- The store with copy `i` of activation `(z, 0)` set to `init i` for every
`i < n`, as `MemberSite.CopyStarts` writes a varied start. -/
def copyStore (s : Store) (z : StrandId) (init : Nat → Option Held) (n : Nat) : Store :=
  (List.range n).foldl (fun store i => store.setRoot (copyPlace (z, 0) i).root (init i)) s

section
variable {s : Store} {z : StrandId} {init : Nat → Option Held} {n : Nat}

theorem copyStore_succ (s : Store) (z : StrandId) (init : Nat → Option Held) (n : Nat) :
    copyStore s z init (n + 1) =
      (copyStore s z init n).setRoot (copyPlace (z, 0) n).root (init n) := by
  simp only [copyStore, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem copyStore_acts : (copyStore s z init n).acts = s.acts := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih => rw [copyStore_succ, FrameStep.setRoot_acts, ih]

theorem copyStore_rootExists (r : Root) : (copyStore s z init n).rootExists r = s.rootExists r := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih => rw [copyStore_succ, FrameStep.rootExists_setRoot, ih]

theorem copyRoot_inj {a : ActId} {i j : Nat} (h : (copyPlace a i).root = (copyPlace a j).root) :
    i = j := by
  obtain ⟨_, names⟩ := Root.binding.inj h
  exact Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)

theorem copyStore_root_other {r : Root} (away : ∀ j, j < n → r ≠ (copyPlace (z, 0) j).root) :
    (copyStore s z init n).root? r = s.root? r := by
  induction n with
  | zero => simp [copyStore]
  | succ n ih =>
    rw [copyStore_succ, Store.root?_setRoot_other _ _ (away n (Nat.lt_succ_self n))]
    exact ih (fun j lt => away j (Nat.lt_succ_of_lt lt))

theorem copyStore_get_copy {i : Nat} (lt : i < n) :
    (copyStore s z init n).get? (copyPlace (z, 0) i) = init i := by
  induction n with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    show (copyStore s z init (n + 1)).root? (copyPlace (z, 0) i).root = init i
    rw [copyStore_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [Store.root?_setRoot_other _ _ (fun e => Nat.ne_of_lt lt (copyRoot_inj e))]
      exact ih lt
    · exact Store.root?_setRoot_self _ _ _

/-- A value set at a binding of an activation that exists keeps every
binding's value bound to an existing activation. -/
theorem setRoot_bound_act {t : Store} (bound : FrameStep.Bound t) {act : ActId} {name : String}
    (h : Option Held) (mem : act ∈ t.acts) : FrameStep.Bound (t.setRoot (.binding act name) h) := by
  intro a x hs
  rw [FrameStep.setRoot_acts]
  rcases Classical.em (Root.binding a x = Root.binding act name) with e | e
  · obtain ⟨rfl, -⟩ := Root.binding.inj e
    exact mem
  · rw [Store.root?_setRoot_other _ _ e] at hs
    exact bound a x hs

theorem copyStore_bound (bound : FrameStep.Bound s) (mem : (z, 0) ∈ s.acts) (n : Nat) :
    FrameStep.Bound (copyStore s z init n) := by
  induction n with
  | zero => simpa [copyStore] using bound
  | succ n ih =>
    rw [copyStore_succ]
    exact setRoot_bound_act ih _ (by rw [copyStore_acts]; exact mem)

end

/-! ## Legal starts -/

/-- A legal start of a member's copy of a cell of family `f` at the values
`T` (`MemberSite.CopyStarts`). -/
def Legal (T : Owned → Prop) (f : Family) (w : Option Held) : Prop :=
  f.Starts T w ∧ (w = none ∨ ∃ v, w = some (.owned v) ∧ T v)

/-- A value of the cell's type for each family: an operation's identity, a
mark's constant. -/
def sample : Family → Owned
  | .op identity _ => identity
  | .mark constant => constant

theorem legal_of_holds {T : Owned → Prop} {f : Family} {w : Option Held} (holds : f.Holds T w)
    (mark : ∀ v, f = .mark v → w = none ∨ ∃ x, w = some (.owned x) ∧ T x) : Legal T f w := by
  cases f with
  | mark v => exact ⟨trivial, mark v rfl⟩
  | op identity combine =>
    rcases w with _ | ⟨x | _ | _⟩
    · exact (holds : False).elim
    · exact ⟨holds, .inr ⟨x, rfl, holds⟩⟩
    · exact (holds : False).elim
    · exact (holds : False).elim

/-- A copy starts legally as the launch leaves it. -/
theorem legal_initial {T : Owned → Prop} {f : Family} (lawful : f.Lawful T) : Legal T f f.initialCopy := by
  cases f with
  | mark _ => exact ⟨trivial, .inl rfl⟩
  | op identity combine => exact ⟨lawful.1, .inr ⟨identity, rfl, lawful.1⟩⟩

/-- A member started from a value leaves a value. -/
theorem leaves_isSome {T : Owned → Prop} {f : Family} {w₁ w₂ e₁ e₂ : Option Held}
    (hw : w₂.isSome = true) (h : f.Leaves T w₁ w₂ e₁ e₂) : e₂.isSome = true := by
  cases f with
  | mark constant =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact hw
  | op identity combine =>
    rcases w₁ with _ | ⟨u₁ | _ | _⟩ <;> rcases w₂ with _ | ⟨u₂ | _ | _⟩ <;>
      first
      | exact (h : False).elim
      | (obtain ⟨_, _, _, rfl⟩ := h; rfl)

/-- A member started from a legal value leaves one: an operation's row is
closed on its type, and a mark writes a value of the cell's type. -/
theorem leaves_legal {T : Owned → Prop} {f : Family} {w₁ w₂ e₁ e₂ : Option Held}
    (lawful : f.Lawful T) (mark : ∀ v, f = .mark v → T v) (legal : Legal T f w₂)
    (h : f.Leaves T w₁ w₂ e₁ e₂) : Legal T f e₂ := by
  cases f with
  | mark constant =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨trivial, .inr ⟨_, rfl, mark constant rfl⟩⟩
    · exact legal
  | op identity combine =>
    rcases w₁ with _ | ⟨u₁ | _ | _⟩ <;> rcases w₂ with _ | ⟨u₂ | _ | _⟩ <;>
      first
      | exact (h : False).elim
      | (obtain ⟨d, td, _, rfl⟩ := h
         have closed : T (combine u₂ d) := lawful.2.1 u₂ d legal.1 td
         exact ⟨closed, .inr ⟨_, rfl, closed⟩⟩)

/-- What the launch row lists of a mark: its constant is of the cell's type,
and so is what the target holds. -/
theorem markTargets {C : Type} [Code C P] {c : C} {env : Env} {b : MemberSite P} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} (targets : b.Targets c env V den T) {cl : CellPart}
    (mem : b.Uses c env cl) {w : Owned} (hf : cl.family = .mark w) :
    T cl.cell w ∧ (b.store.get? (b.starter.reached cl.cell) = none ∨
      ∃ x, b.store.get? (b.starter.reached cl.cell) = some (.owned x) ∧ T cl.cell x) := by
  have h := (targets.2 cl mem).1
  rw [hf] at h
  exact h

/-! ## Copies with given values -/

/-- The payload of an entry that holds a value, or nothing. -/
private def payload : Option Owned → Parts
  | some v => .full v .nil
  | none => .vacant .nil

private theorem payload_ne (x : Option Owned) : payload x ≠ .nil := by
  cases x <;> simp [payload]

private theorem payload_at (x : Option Owned) : (Owned.agg false 1 (payload x)).at? [0] = x := by
  cases x <;> simp [payload, Owned.at?, Parts.get?]

/-- The value an owned copy holds. -/
private def content : Option Held → Option Owned
  | some (.owned v) => some v
  | _ => none

private theorem content_owned {h : Option Held} (own : h = none ∨ ∃ v, h = some (.owned v)) :
    (content h).map Held.owned = h := by
  rcases own with rfl | ⟨v, rfl⟩ <;> rfl

/-- A keyed component that stores chosen payloads at the keys `ks` and reads as
its default at every other. -/
private theorem entries (w : EntryFill) (f : Nat → Option Owned) : ∀ ks : List Nat,
    ∃ e : Sparse, e.numbers = .filled w ∧
      (∀ n, n ∈ ks → e.get n = some (.agg false 1 (payload (f n)))) ∧
      ∀ n, n ∉ ks → e.get n = some (Sparse.absent (.filled w) n)
  | [] => ⟨.nil (.filled w), rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => CopyEntries.get_unstored rfl⟩
  | k :: ks => by
    obtain ⟨e, numbers, stored, others⟩ := entries w f ks
    have set : e.set? k (some (.agg false 1 (payload (f k)))) =
        some (.keyed (e.put k (Sparse.stored e.numbers (payload (f k))))) := by
      rw [Sparse.set?, Sparse.pack_some (payload_ne _), Option.map_some]
    obtain ⟨e', eq, gets⟩ := Sparse.set_spec set
    refine ⟨e', (Sparse.set_numbers set e' eq).trans numbers, fun n mem => ?_, fun n out => ?_⟩
    · rw [gets n]
      by_cases here : n = k
      · rw [ite_eq_left here, here]
      · rw [ite_eq_right here]
        exact stored n ((List.mem_cons.mp mem).resolve_left here)
    · rw [gets n, ite_eq_right fun here => out (List.mem_cons.mpr (.inl here))]
      exact others n fun mem => out (List.mem_cons_of_mem _ mem)

/-- The part of cell number `i` whose copy is the entry `n`. -/
private def entryPart (cl : Cell) (e : Elements) (i n : Nat) : CellPart :=
  { index := i, sub := [n, 0], cell := ⟨cl.cell.root, cl.cell.path ++ e.path n⟩, family := cl.family }

private theorem part_one {cells : List Cell} {i : Nat} {cl : Cell} (at_ : cells[i]? = some cl)
    (one : cl.elements = none) {x : CellPart} (hx : x.In cells) (index : x.index = i) : x = cl.part i := by
  obtain ⟨cl', at', _, fam, part⟩ := hx
  rw [index, at_] at at'
  have eq := Option.some.inj at'
  subst eq
  unfold CellPlaces.Part at part
  rw [show cl.places.elements = none from one] at part
  obtain ⟨cell, sub⟩ := part
  cases x
  dsimp only at index fam cell sub
  subst index fam cell sub
  rfl

private theorem part_entry {cells : List Cell} {i : Nat} {cl : Cell} (at_ : cells[i]? = some cl)
    {e : Elements} (many : cl.elements = some e) {x : CellPart} (hx : x.In cells) (index : x.index = i) :
    ∃ n, x = entryPart cl e i n := by
  obtain ⟨cl', at', _, fam, part⟩ := hx
  rw [index, at_] at at'
  have eq := Option.some.inj at'
  subst eq
  unfold CellPlaces.Part at part
  rw [show cl.places.elements = some e from many] at part
  obtain ⟨n, _, cell, sub⟩ := part
  refine ⟨n, ?_⟩
  cases x
  dsimp only at index fam cell sub
  subst index fam cell sub
  rfl

/-- What to put at one copy so that chosen parts hold chosen values and the
others read as at the launch. -/
private theorem oneCopy {s : Store} {cells : List Cell} {z : StrandId}
    (root : ∀ i cl, cells[i]? = some cl → s.root? (copyPlace (z, 0) i).root = cl.initialCopy)
    (initial : ∀ x : CellPart, x.In cells → s.get? (x.copy (z, 0)) = x.family.initialCopy)
    {used : List CellPart} (inside : ∀ x ∈ used, x.In cells) {value : CellPart → Option Held}
    (owned : ∀ x : CellPart, x.In cells → x.sub = [] ∨ x ∈ used →
      value x = none ∨ ∃ v, value x = some (.owned v)) (i : Nat) :
    ∃ h : Option Held, ∀ t : Store, t.root? (copyPlace (z, 0) i).root = h →
      ∀ x : CellPart, x.In cells → x.index = i →
        (x.sub = [] ∨ x ∈ used → t.get? (x.copy (z, 0)) = value x) ∧
        (x.sub ≠ [] → x ∉ used → t.get? (x.copy (z, 0)) = x.family.initialCopy) ∧
        (x.sub = [] ∨ (t.rootExists (copyPlace (z, 0) i).root = true →
          t.placeExists (x.copy (z, 0)) = true ∧ t.selectsEntry (x.copy (z, 0)) = none)) := by
  cases at_ : cells[i]? with
  | none =>
    refine ⟨none, fun _ _ x hx index => ?_⟩
    have lt := hx.bound
    rw [index] at lt
    exact absurd lt (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp at_))
  | some cl =>
    have start := root i cl at_
    cases many : cl.elements with
    | none =>
      refine ⟨value (cl.part i), fun t got x hx index => ?_⟩
      have eq := part_one at_ many hx index
      subst eq
      exact ⟨fun _ => got, fun no => absurd rfl no, .inl rfl⟩
    | some e =>
      have shape : (∃ identity combine, cl.family = .op identity combine ∧ cl.initialCopy = none) ∨
          ∃ w, cl.initialCopy = some (.owned (.keyed (.nil (.filled w)))) := by
        cases kind : cl.family with
        | mark v => exact .inr ⟨.hole, by simp [Cell.initialCopy, many, kind]⟩
        | op identity combine =>
          cases fill : EntryFill.of identity with
          | some w => exact .inr ⟨w, by simp [Cell.initialCopy, many, kind, fill]⟩
          | none => exact .inl ⟨identity, combine, rfl, by simp [Cell.initialCopy, many, kind, fill]⟩
      rcases shape with ⟨identity, combine, kind, empty⟩ | ⟨w, init⟩
      · refine ⟨none, fun _ _ x hx index => ?_⟩
        exfalso
        obtain ⟨n, eq⟩ := part_entry at_ many hx index
        subst eq
        have gone : s.get? ((entryPart cl e i n).copy (z, 0)) = none :=
          PlaceFrame.get?_root_other (u := (copyPlace (z, 0) i).root)
            (fun v h => by rw [start, empty] at h; cases h) n [0]
        have said := initial _ hx
        rw [gone, show (entryPart cl e i n).family = cl.family from rfl, kind] at said
        cases said
      · obtain ⟨e', _, stored, others⟩ := entries w (fun n => content (value (entryPart cl e i n)))
          (used.filterMap fun x => if x.index = i then x.sub.head? else none)
        refine ⟨some (.owned (.keyed e')), fun t got x hx index => ?_⟩
        obtain ⟨n, eq⟩ := part_entry at_ many hx index
        subst eq
        have mem : n ∈ (used.filterMap fun x => if x.index = i then x.sub.head? else none) ↔
            entryPart cl e i n ∈ used := by
          constructor
          · intro h
            obtain ⟨x, hu, eq⟩ := List.mem_filterMap.mp h
            by_cases here : x.index = i
            · rw [ite_eq_left here] at eq
              obtain ⟨n', same⟩ := part_entry at_ many (inside x hu) here
              rw [same] at eq hu
              rw [show n = n' from (Option.some.inj eq).symm]
              exact hu
            · rw [ite_eq_right here] at eq
              cases eq
          · intro h
            exact List.mem_filterMap.mpr ⟨_, h, ite_eq_left rfl⟩
        have here : t.get? ((entryPart cl e i n).copy (z, 0)) =
            ((e'.get n).bind fun v => v.at? [0]).map Held.owned := CopyEntries.get_payload got n
        refine ⟨?_, ?_, .inr fun live => ?_⟩
        · intro chosen
          have hu : entryPart cl e i n ∈ used := chosen.resolve_left (by simp [entryPart])
          rw [here, stored n (mem.mpr hu), Option.bind_some, payload_at]
          exact content_owned (owned _ hx chosen)
        · intro _ free
          have there : s.get? ((entryPart cl e i n).copy (z, 0)) =
              (((Sparse.nil (.filled w)).get n).bind fun v => v.at? [0]).map Held.owned :=
            CopyEntries.get_payload (start.trans init) n
          rw [here, others n fun h => free (mem.mp h), ← initial _ hx, there,
            CopyEntries.get_unstored (s := .nil (.filled w)) (n := n) rfl]
          rfl
        · have parts : ∃ ps, e'.get n = some (.agg false 1 ps) ∧ 0 < ps.length := by
            by_cases chosen : n ∈ (used.filterMap fun x => if x.index = i then x.sub.head? else none)
            · refine ⟨_, stored n chosen, ?_⟩
              cases content (value (entryPart cl e i n)) <;> simp [payload, Parts.length]
            · refine ⟨w.parts, others n chosen, ?_⟩
              cases w <;> simp [EntryFill.parts, Parts.length]
          obtain ⟨ps, entry, room⟩ := parts
          have parent : t.get? ⟨(copyPlace (z, 0) i).root, [n]⟩ = some (.owned (.agg false 1 ps)) := by
            rw [CopyEntries.get_entry got n, entry]
            rfl
          refine ⟨StorePut.slotExists (l := [n]) (i := 0) live parent room, ?_⟩
          change keyedRead (t.get? ⟨(copyPlace (z, 0) i).root, [n]⟩) = none
          rw [parent]
          rfl

/-- A start of a child's copies in which chosen parts hold chosen values and
every other element of a family reads as at the launch. -/
theorem vary {s : Store} {cells : List Cell} {z : StrandId}
    (root : ∀ i cl, cells[i]? = some cl → s.root? (copyPlace (z, 0) i).root = cl.initialCopy)
    (initial : ∀ x : CellPart, x.In cells → s.get? (x.copy (z, 0)) = x.family.initialCopy)
    {used : List CellPart} (inside : ∀ x ∈ used, x.In cells) {value : CellPart → Option Held}
    (owned : ∀ x : CellPart, x.In cells → x.sub = [] ∨ x ∈ used →
      value x = none ∨ ∃ v, value x = some (.owned v)) :
    ∃ init : Nat → Option Held, ∀ x : CellPart, x.In cells →
      (x.sub = [] ∨ x ∈ used → (copyStore s z init cells.length).get? (x.copy (z, 0)) = value x) ∧
      (x.sub ≠ [] → x ∉ used →
        (copyStore s z init cells.length).get? (x.copy (z, 0)) = x.family.initialCopy) ∧
      (x.sub = [] ∨ (s.rootExists (copyPlace (z, 0) x.index).root = true →
        (copyStore s z init cells.length).placeExists (x.copy (z, 0)) = true ∧
        (copyStore s z init cells.length).selectsEntry (x.copy (z, 0)) = none)) := by
  obtain ⟨init, h⟩ := Classical.axiomOfChoice (oneCopy root initial inside owned)
  refine ⟨init, fun x hx => ?_⟩
  have all := h x.index (copyStore s z init cells.length)
    (copyStore_get_copy (s := s) (z := z) (init := init) hx.bound) x hx rfl
  rwa [copyStore_rootExists] at all

/-! ## The parts a join may combine are finitely many -/

/-- A place lies under the copy of one part. -/
theorem copyPart_same {cells : List Cell} {x x' : CellPart} (hx : x.In cells) (hx' : x'.In cells)
    {y y' : StrandId} {p : Place} (h : (x.copy (y, 0)).covers p = true)
    (h' : (x'.copy (y', 0)).covers p = true) : x = x' := by
  obtain ⟨r, l, e⟩ := ov_covers_iff.mp h
  obtain ⟨r', l', e'⟩ := ov_covers_iff.mp h'
  have names := (Root.binding.inj (r.symm.trans r')).2
  have index : x.index = x'.index := Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)
  exact hx.same hx' index (l := l) (l' := l') ⟨[], by rw [List.append_nil]; exact e.trans e'.symm⟩

/-- Finitely many places lie under the copies of finitely many parts. -/
theorem coveredParts {cells : List Cell} {G : CellPart → Prop} (inside : ∀ x, G x → x.In cells) :
    ∀ L : List Place, ∃ used : List CellPart, (∀ x ∈ used, G x) ∧
      ∀ (x : CellPart) (y : StrandId), G x → ∀ p ∈ L, (x.copy (y, 0)).covers p = true → x ∈ used
  | [] => ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ h => absurd h List.not_mem_nil⟩
  | p :: L => by
    obtain ⟨used, good, all⟩ := coveredParts inside L
    by_cases one : ∃ (x : CellPart) (y : StrandId), G x ∧ (x.copy (y, 0)).covers p = true
    · obtain ⟨x₀, y₀, g₀, c₀⟩ := one
      refine ⟨x₀ :: used, fun x mem => ?_, fun x y g q mem cover => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact g₀
        · exact good x mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.mem_cons.mpr (.inl (copyPart_same (inside x g) (inside x₀ g₀) cover c₀))
        · exact List.mem_cons_of_mem _ (all x y g q mem cover)
    · refine ⟨used, good, fun x y g q mem cover => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd ⟨x, y, g, cover⟩ one
      · exact all x y g q mem cover

/-- The places a machine's trace accesses. -/
private def accessed (u : Machine P) : List Place :=
  u.trace.toList.filterMap fun e => match e.kind with
    | .access a => some a.place
    | _ => none

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n after : Machine P}

/-- A strand that has completed takes no step. -/
private theorem doneStill {env' : Env} {s : StrandId} {inside : Machine P → Prop} {u w : Machine P}
    {t : Strand P} (look : u.strand? s = some t) (done : t.completed = true)
    (path : StepsAlone c env' s inside u w) : w = u := by
  cases path with
  | refl => rfl
  | step _ d _ _ move _ =>
    exfalso
    unfold stepBy stepStrand at move
    cases ended : u.ended <;> simp [ended, look, done] at move

private theorem childAccesses (inv : FrameStep.Inv b.start) : ∀ zs : List StrandId,
    (∀ z ∈ zs, ∃ (u : Machine P) (t : Strand P), StepsAlone c env.solo z (fun _ => True) b.start u ∧
      u.strand? z = some t ∧ t.completed = true) →
    ∃ L : List Place, ∀ z ∈ zs, ∀ u, StepsAlone c env.solo z (fun _ => True) b.start u →
      ∀ e ∈ u.trace.toList, ∀ a, e.kind = .access a → a.place ∈ L
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | z :: zs, all => by
    obtain ⟨L, rest⟩ := childAccesses inv zs fun z' h => all z' (List.mem_cons_of_mem _ h)
    obtain ⟨u, t, path, look, done⟩ := all z List.mem_cons_self
    refine ⟨accessed u ++ L, fun z' mem w run e he a kind => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨e, ?_, by rw [kind]⟩)
      rcases ReplaySides.soloComparable run path with later | earlier
      · exact (ReplaySides.grows later (FrameStep.inv_reaches run.reaches inv)).subset he
      · rw [← doneStill look done earlier]
        exact he
    · exact List.mem_append_right _ (rest z' mem w run e he a kind)

/-- A member the launch starts is one of the children the join waits for. -/
theorem startsMember (launched : JoinLaunch b ids n after) {z : StrandId} {key : MemberKey}
    (starts : b.Starts z key) : z ∈ ids := by
  obtain ⟨origin, _, _, index, eq, _⟩ := starts
  have lt : key.index < ids.length := by rw [launched.size]; exact index
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := launched.stack
  have h := (indexed key.index ids[key.index] b.entries[key.index].1 b.entries[key.index].2
    (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem index)).1
  rw [origin] at eq
  rw [eq, ← h]
  exact List.getElem_mem lt

/-- The elements of families that a ready join may combine, in a list. -/
theorem usedParts (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n)
    (launched : JoinLaunch b ids n after) :
    ∃ used : List CellPart, (∀ x ∈ used, b.Uses c env x) ∧
      ∀ x : CellPart, b.Uses c env x → x.sub = [] ∨ x ∈ used := by
  have occ := ready.wait.launch
  have inv : FrameStep.Inv b.start :=
    FrameStep.inv_reaches (.step _ _ _ (.strand _) occ.2.2.2.2.2.2.2.1 (.refl _))
      (FrameStep.inv_reaches occ.1 (FrameStep.inv_start c))
  obtain ⟨L, places⟩ := childAccesses inv ids (JoinProtection.returns facts ready)
  obtain ⟨used, good, all⟩ := coveredParts (G := b.Uses c env) (fun _ h => h.1) L
  refine ⟨used, good, fun x hx => hx.2.imp id fun touched => ?_⟩
  obtain ⟨z, key, u, born, fresh, path, e, he, a, kind, cover⟩ := touched
  exact all x z hx a.place (places z (startsMember launched (JoinProtection.startsOf occ born fresh))
    u path e (List.mem_of_mem_drop he) a kind) cover

/-- A member the launch starts has its first activation there. -/
theorem startAct (launched : JoinLaunch b ids n after) {z : StrandId} {key : MemberKey}
    (starts : b.Starts z key) : (z, 0) ∈ b.start.store.acts := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (startsMember launched starts)
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [launched.size] at lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := launched.stack
  exact (indexed j z b.entries[j].1 b.entries[j].2 hj
    (List.getElem?_eq_getElem lt)).2.2.2.2.2.2.1

/-- The launch with other values at a member's copies keeps the invariants of
every machine an execution reaches. -/
theorem copiesInv (occ : b.Occurs c env m) {z : StrandId} (inStart : (z, 0) ∈ b.start.store.acts) {s : Store}
    (from_ : b.CopyStarts T z s) :
    FrameStep.Inv ({ b.start with store := s } : Machine P) ∧
      PlaceFrame.Valid ({ b.start with store := s } : Machine P) := by
  have reach : Reaches c env (Machine.start c) b.start :=
    Lineage.append occ.1 (.step _ _ _ (.strand _) occ.2.2.2.2.2.2.2.1 (.refl _))
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have valid := PlaceFrame.reached reach
  rcases from_.1 with eq | ⟨init, eq⟩
  · rw [eq]
    exact ⟨inv, valid⟩
  · have e : s = copyStore b.start.store z init b.cells.length := eq
    have acts : s.acts = b.start.store.acts := by rw [e, copyStore_acts]
    have roots : ∀ n, RootsExist (copyStore b.start.store z init n) := by
      intro n
      induction n with
      | zero => simpa [copyStore] using valid.2.1
      | succ n ih =>
        rw [copyStore_succ]
        refine ih.set fun _ _ => ?_
        rw [copyStore_rootExists]
        exact List.contains_iff_mem.mpr inStart
    refine ⟨⟨inv.record, ?_, fun act h => inv.acts act (acts ▸ h), inv.ids, inv.frames, inv.first⟩,
      valid.1, ?_, ?_⟩
    · show FrameStep.Bound s
      rw [e]
      exact copyStore_bound inv.bound inStart _
    · show RootsExist s
      rw [e]
      exact roots _
    · show PlaceFrame.Bounds s.acts b.start.counts
      rw [acts]
      exact valid.2.2

/-- While a member's first activation lives, the place of each part in its copy
exists: no access of the member lies above one. -/
theorem partExists (occ : b.Occurs c env m) (sound : b.Contributions c env T) {z : StrandId}
    {key : MemberKey} (starts : b.Starts z key) (inStart : (z, 0) ∈ b.start.store.acts) {s : Store}
    (from_ : b.CopyStarts T z s) {u : Machine P}
    (alone : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u) {x : CellPart}
    (hx : x.In b.cells) (here : (z, 0) ∈ u.store.acts) : u.store.placeExists (x.copy (z, 0)) = true := by
  by_cases family : x.sub = []
  · unfold CellPart.copy
    rw [family]
    simp [Store.placeExists, Store.rootExists, copyPlace, Place.binding, here]
  · obtain ⟨inv, valid⟩ := copiesInv occ inStart from_
    obtain ⟨_, _, run⟩ := sound z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, clean, _⟩ := run s s from_ from_ u alone
    obtain ⟨n, sub⟩ := CopyEntries.entry_of hx family
    have before := ((from_.2 x hx).2.2.resolve_left family).1
    have first : (z, 0) ∈ s.acts := by
      have live : s.rootExists (x.copy (z, 0)).root = true := by
        simp only [Store.placeExists, Bool.and_eq_true] at before
        exact before.1.1
      exact List.contains_iff_mem.mp live
    have entry := CopyEntries.own_observe (x := ⟨(copyPlace (z, 0) x.index).root, [n]⟩) alone inv valid rfl
      first here (by
        intro ev he a kind _
        cases h : a.place.covers ⟨(copyPlace (z, 0) x.index).root, [n]⟩ with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨x', hx', index, under⟩ := (clean ev he a kind).2 x.index hx.bound (ov_covers_iff.mp h).1.symm
          obtain ⟨n', sub'⟩ := CopyEntries.entry_of hx' (CopyEntries.family_of hx hx' index family)
          have above : x'.sub <+: [n] := (ov_covers_iff.mp (ov_covers_trans under h)).2
          rw [sub'] at above
          have short := above.length_le
          simp at short)
    have same := PlaceFrame.exists_snoc_of_observe 0 entry
    have shape : x.copy (z, 0) = ⟨(copyPlace (z, 0) x.index).root, [n] ++ [0]⟩ := by
      unfold CellPart.copy
      rw [sub]
      rfl
    rw [shape] at before ⊢
    exact same.symm.trans before

/-- A value of a cell's type may start the copy of a part a join may combine. -/
theorem legal_sample (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m) {x : CellPart}
    (hx : b.Uses c env x) : Legal (T x.cell) x.family (some (.owned (sample x.family))) := by
  have lawful := (JoinProtection.partLawful facts occ x hx.1).1
  cases hf : x.family with
  | op identity combine =>
    rw [hf] at lawful
    exact ⟨lawful.1, .inr ⟨_, rfl, lawful.1⟩⟩
  | mark w =>
    exact ⟨trivial, .inr ⟨_, rfl, (markTargets (facts.sites b occ).1 hx hf).1⟩⟩

/-- A legal start in which each part a ready join may combine holds a chosen
value and every other element of a family reads as at the launch. -/
theorem varied_start (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n)
    (launched : JoinLaunch b ids n after) {z : StrandId} {key : MemberKey} (starts : b.Starts z key)
    {value : CellPart → Option Held}
    (legal : ∀ x : CellPart, b.Uses c env x → Legal (T x.cell) x.family (value x)) :
    ∃ init : Nat → Option Held, b.CopyStarts T z (copyStore b.start.store z init b.cells.length) ∧
      ∀ x : CellPart, b.Uses c env x →
        (copyStore b.start.store z init b.cells.length).get? (x.copy (z, 0)) = value x := by
  have occ := ready.wait.launch
  obtain ⟨used, good, all⟩ := usedParts facts ready launched
  have uses : ∀ x : CellPart, x.In b.cells → x.sub = [] ∨ x ∈ used → b.Uses c env x := by
    intro x hx chosen
    rcases chosen with one | mem
    · exact ⟨hx, .inl one⟩
    · exact good x mem
  obtain ⟨init, copies⟩ := vary (value := value)
    (fun i cl at_ => JoinProtection.copyRoot facts.faithful.names occ starts at_)
    ((facts.sites b occ).2 z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1).1
    (fun x mem => (good x mem).1) (fun x hx chosen => (legal x (uses x hx chosen)).2.imp id
      fun ⟨v, eq, _⟩ => ⟨v, eq⟩)
  refine ⟨init, ⟨.inr ⟨init, rfl⟩, fun x hx => ?_⟩, fun x hx => (copies x hx.1).1 (all x hx)⟩
  suffices ok : Legal (T x.cell) x.family
      ((copyStore b.start.store z init b.cells.length).get? (x.copy (z, 0))) from
    ⟨ok.1, ok.2, (copies x hx).2.2.imp id fun exists_ =>
      exists_ (List.contains_iff_mem.mpr (startAct launched starts))⟩
  by_cases chosen : x.sub = [] ∨ x ∈ used
  · rw [(copies x hx).1 chosen]
    exact legal x (uses x hx chosen)
  · obtain ⟨family, free⟩ := not_or.mp chosen
    rw [(copies x hx).2.1 family free]
    exact legal_initial (JoinProtection.partLawful facts occ x hx).1

/-- A completed child of a ready join that may combine something still has its
first activation at its return: started instead from a value at every part the
join may combine, it leaves a value at each, which a binding holds only while
its activation exists, and the two returns have the same activations. A
transfer from the child's first frame, which would end it, is not made by a
member PAR-1 lets overlap (`StepsFaithful.firstFrame`, `Turn.firstFrameKept`);
the contribution here says it of the isolated run. -/
theorem firstKept (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n)
    (launched : JoinLaunch b ids n after) {z : StrandId} {key : MemberKey} (starts : b.Starts z key)
    {s : Store} (from_ : b.CopyStarts T z s) {u : Machine P} {tc : Strand P}
    (alone : StepsAlone c env.solo z (fun _ => True) { b.start with store := s } u)
    (hu : u.strand? z = some tc) (finished : tc.completed = true) {x : CellPart} (hx : b.Uses c env x) :
    (z, 0) ∈ u.store.acts := by
  have occ := ready.wait.launch
  obtain ⟨init, legal, filled⟩ := varied_start facts ready launched starts
    (value := fun x => some (.owned (sample x.family))) fun x hx => legal_sample facts occ hx
  obtain ⟨_, _, run⟩ := (facts.sites b occ).2 z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨_, v, path, _, _, _, _, acts, _, _, leaves⟩ := run _ _ from_ legal u alone
  have left : (v.store.get? (x.copy (z, 0))).isSome = true := by
    refine leaves_isSome ?_ (leaves tc hu finished x hx.1)
    rw [filled x hx]
    rfl
  have reached : FrameStep.Inv v :=
    FrameStep.inv_reaches path.reaches (copiesInv occ (startAct launched starts) legal).1
  rw [← acts]
  refine reached.bound (z, 0) (copyName x.index) ?_
  show (v.store.root? (copyPlace (z, 0) x.index).root).isSome = true
  cases root : v.store.root? (copyPlace (z, 0) x.index).root with
  | some _ => rfl
  | none =>
    exfalso
    have gone : v.store.get? ⟨(copyPlace (z, 0) x.index).root, x.sub⟩ = none := by
      cases x.sub with
      | nil => exact root
      | cons i l => exact PlaceFrame.get?_root_other (fun _ h => by rw [root] at h; cases h) i l
    rw [show v.store.get? (x.copy (z, 0)) = none from gone] at left
    cases left

end

end Segments
end Kernel
