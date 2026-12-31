module

import all Init.Data.String.Defs
public import Whitefoot.DescribeProof.Expressions.PlaceRows
public import Whitefoot.SafetyProof.FirstStops

/-! # Where an operand can fail a bound

An operand that names an element or a run evaluates an offset or two
endpoints and then compares them. A row that stops for one of these bounds
stopped right after such operands had their values, and this file recovers
the cut where they were about to be evaluated. It speaks of the rows of
operands alone, wherever they stand in a statement.
-/

@[expose] public section

namespace Kernel.MemberEntry

/-! ## The bounds an operand checks -/

/-- A run is formed, or a run already evaluated is subscripted. -/
inductive OperandCheck where
  | run (form : RangeForm)
  | element (run : Held)

/-- The row from the point where the offset or the endpoints have values. An
element goes on as the reference to its place. -/
def OperandCheck.row {Q : Type} : OperandCheck → List Held → (Held → Row Q) → Row Q
  | .run form, hs, k => form.row hs k
  | .element held, [i], k =>
    match i with
    | .owned (.int 64 false n) =>
      match derefStep held (.index n.toNat) with
      | some (.inl q) => k (.ref q held.selectors)
      | _ => .outside "a subscript past the elements of a range reference"
    | _ => .outside "a subscript offset that is no u64"
  | .element _, _, _ => .outside "a subscript offset that is no u64"

/-- The step of the source that writes the check, with its operands. -/
def OperandCheck.Reads (prm : RowParams) (src : Source) (node : Tree) (exprs : List Tree) : OperandCheck → Prop
  | .run form => form.Reads prm src node exprs
  | .element _ => ∃ t a tail, node.kids = .leaf t :: a :: tail ∧ a.prod = "atom" ∧
      hasNode tail "range_tail" = false ∧ exprs = [a]

/-! ## The texts of a bound -/

private def boundText : ReasonText → Bool
  | .exact t => t.toList.take 2 == "a ".toList
  | .around b _ => b.toList.take 5 == "the d".toList && decide (5 ≤ b.toList.length)

theorem operation_text {why : String} (h : stuckOwner why = some .operations) :
    why.toList.take 2 = "a ".toList ∨ why.toList.take 5 = "the d".toList := by
  unfold stuckOwner at h
  split at h
  · cases h
  · obtain ⟨x, hx, owner⟩ := Option.map_eq_some_iff.mp h
    have table : ∀ x ∈ stopTable, x.1 = .operations → ∀ r ∈ x.2, boundText r = true := by decide +kernel
    have any : (x.2.any (·.matches why)) = true := by
      have found := List.find?_some hx
      exact found
    obtain ⟨r, hr, same⟩ := List.any_eq_true.mp any
    have text := table x (List.mem_of_find?_eq_some hx) owner r hr
    cases r with
    | exact t =>
      have eq : why = t := by simpa [ReasonText.matches] using same
      subst eq
      exact .inl (by simpa [boundText] using text)
    | around b a =>
      simp only [ReasonText.matches, Bool.and_eq_true] at same
      simp only [boundText, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at text
      obtain ⟨rest, eq⟩ := List.isPrefixOf_iff_prefix.mp same.1
      refine .inr ?_
      rw [← eq, List.take_append_of_le_length text.2]
      exact text.1

private theorem name_apart (x : String) : stuckOwner s!"the name {x} is not in scope" ≠ some .operations := by
  intro h
  have start : (s!"the name {x} is not in scope").toList.take 5 = "the n".toList := by
    show (("the name " ++ x) ++ " is not in scope").toList.take 5 = _
    rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide +kernel)]
    decide +kernel
  rcases operation_text h with short | long
  · have both := congrArg (List.take 2) start
    rw [List.take_take] at both
    rw [show min 2 5 = 2 from rfl, short] at both
    exact absurd both (by decide +kernel)
  · rw [start] at long
    exact absurd long (by decide +kernel)

private theorem literal_apart {t : Tok} {why : String} (h : literalValue t = .error why) :
    stuckOwner why ≠ some .operations := by
  unfold literalValue at h
  (repeat' split at h) <;> cases h <;> decide +kernel

/-! ## An evaluation and the checks inside it -/

/-- Two rows that evaluate the same operands and differ only in what follows
them: the row of the statement, and one that ends in the values. `D` relates
them where the operands are done. Each stop for a bound lies in a `check`,
whose own operands are located in the same way. -/
inductive Located (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) :
    (Row SourcePt → Row (List Held) → Prop) → Row SourcePt → Row (List Held) → Prop where
  | done {D : Row SourcePt → Row (List Held) → Prop} {a b} : D a b → Located prm src act scope D a b
  | outside {D : Row SourcePt → Row (List Held) → Prop} {why} : stuckOwner why ≠ some .operations →
      Located prm src act scope D (.outside why) (.outside why)
  | read {D : Row SourcePt → Row (List Held) → Prop} (p : Place) {k : Held → Row SourcePt}
      {l : Held → Row (List Held)} : (∀ h, Located prm src act scope D (k h) (l h)) →
      Located prm src act scope D (.read p k) (.read p l)
  | consume {D : Row SourcePt → Row (List Held) → Prop} (p : Place) (mark : Bool) {k : Held → Row SourcePt}
      {l : Held → Row (List Held)} : (∀ h, Located prm src act scope D (k h) (l h)) →
      Located prm src act scope D (.consume p k mark) (.consume p l mark)
  | check {D : Row SourcePt → Row (List Held) → Prop} (c : OperandCheck) {node : Tree} {exprs : List Tree}
      {fuel : Nat} {k : Held → Row SourcePt} {l : Held → Row (List Held)} (reads : c.Reads prm src node exprs)
      (inner : Located prm src act scope (fun a b => ∃ hs, a = c.row hs k ∧ b = .finish (.goto hs))
        (withAtoms prm src act scope fuel exprs fun hs => c.row hs k)
        (withAtoms prm src act scope fuel exprs fun hs => .finish (.goto hs)))
      (next : ∀ h, Located prm src act scope D (k h) (l h)) :
      Located prm src act scope D (withAtoms prm src act scope fuel exprs fun hs => c.row hs k)
        (withAtoms prm src act scope fuel exprs fun hs => c.row hs l)

namespace Located

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}

/-- What the evaluation of one atom with this much fuel gives. -/
abbrev AtomAt (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) : Prop :=
  ∀ (D : Row SourcePt → Row (List Held) → Prop) n (k : Held → Row SourcePt) (l : Held → Row (List Held)),
    (∀ h, Located prm src act scope D (k h) (l h)) →
    Located prm src act scope D (withAtom prm src act scope fuel n k) (withAtom prm src act scope fuel n l)

theorem atoms_of {fuel : Nat} (atom : AtomAt prm src act scope fuel)
    {D : Row SourcePt → Row (List Held) → Prop} : ∀ (ns : List Tree) (k : List Held → Row SourcePt)
      (l : List Held → Row (List Held)), (∀ hs, Located prm src act scope D (k hs) (l hs)) →
      Located prm src act scope D (withAtoms prm src act scope fuel ns k) (withAtoms prm src act scope fuel ns l)
  | [], _, _, hk => hk []
  | n :: ns, _, _, hk => atom D n _ _ fun v => atoms_of atom ns _ _ fun vs => hk (v :: vs)

variable {D : Row SourcePt → Row (List Held) → Prop}

theorem checked {fuel : Nat} (atom : AtomAt prm src act scope fuel) (c : OperandCheck) {node : Tree}
    {exprs : List Tree} (reads : c.Reads prm src node exprs) {k : Held → Row SourcePt} {l : Held → Row (List Held)}
    (hk : ∀ h, Located prm src act scope D (k h) (l h)) :
    Located prm src act scope D (withAtoms prm src act scope fuel exprs fun hs => c.row hs k)
      (withAtoms prm src act scope fuel exprs fun hs => c.row hs l) :=
  .check c reads (atoms_of atom exprs _ _ fun hs => .done ⟨hs, rfl, rfl⟩) hk

theorem run {fuel : Nat} (atom : AtomAt prm src act scope fuel) {node a b : Tree} (ends : rangeEnds? node = some (a, b))
    (base : Held) {k : Held → Row SourcePt} {l : Held → Row (List Held)}
    (hk : ∀ h, Located prm src act scope D (k h) (l h)) :
    Located prm src act scope D
      (withAtom prm src act scope fuel a fun lo => withAtom prm src act scope fuel b fun hi =>
        withRun (prm.subscript src node) base lo hi k)
      (withAtom prm src act scope fuel a fun lo => withAtom prm src act scope fuel b fun hi =>
        withRun (prm.subscript src node) base lo hi l) :=
  checked atom (.run (.run (prm.subscript src node) base)) (node := node) (exprs := [a, b])
    (k := k) (l := l) ⟨a, b, ends, rfl, rfl⟩ hk

theorem descriptor {fuel : Nat} (atom : AtomAt prm src act scope fuel) {p : Tree} {d : DescriptorBorrow}
    (found : descriptorBorrow? (prm.storage src) p = some d) (q : KeyedPlace) {k : Held → Row SourcePt}
    {l : Held → Row (List Held)} (hk : ∀ h, Located prm src act scope D (k h) (l h)) :
    Located prm src act scope D
      (match d.index with
        | some a => withAtom prm src act scope fuel a fun h => withDescriptor d q h k
        | none => withDescriptor d q (.owned (.int 64 false 0)) k)
      (match d.index with
        | some a => withAtom prm src act scope fuel a fun h => withDescriptor d q h l
        | none => withDescriptor d q (.owned (.int 64 false 0)) l) := by
  have last : ∃ node, p.kids.getLast? = some node := by
    cases h : p.kids.getLast? with
    | some node => exact ⟨node, rfl⟩
    | none =>
      simp [descriptorBorrow?, h] at found
  obtain ⟨node, last⟩ := last
  have whole := checked atom (.run (.descriptor d q)) (node := node) (k := k) (l := l) ⟨p, found, last, rfl⟩ hk
  revert whole
  cases d.index <;> exact id

/-- What follows an element, given the reference to its place. -/
private def fromElement {Q : Type} (k : KeyedPlace → Row Q) : Held → Row Q
  | .ref q ks => k { place := q, keys := ks }
  | _ => .outside "a referent step of a value that is no reference"

private theorem element_row {Q : Type} (run : Held) (k : KeyedPlace → Row Q) (i : Held) :
    (match i with
      | .owned (.int 64 false n) =>
        match derefStep run (.index n.toNat) with
        | some (.inl q) => k { place := q, keys := run.selectors }
        | _ => .outside "a subscript past the elements of a range reference"
      | _ => .outside "a subscript offset that is no u64") =
    (OperandCheck.element run).row [i] (fromElement k) := by
  first
    | rfl
    | (simp only [OperandCheck.row]
       split
       · split <;> simp_all [fromElement]
       · rfl)

theorem element {fuel : Nat} (atom : AtomAt prm src act scope fuel) {node a : Tree} {t : Tok} {tail : List Tree}
    (kids : node.kids = .leaf t :: a :: tail) (atomic : a.prod = "atom") (single : hasNode tail "range_tail" = false)
    (run : Held) {k : KeyedPlace → Row SourcePt} {l : KeyedPlace → Row (List Held)}
    (hk : ∀ q, Located prm src act scope D (k q) (l q)) :
    Located prm src act scope D
      (withAtom prm src act scope fuel a fun i =>
        match i with
        | .owned (.int 64 false n) =>
          match derefStep run (.index n.toNat) with
          | some (.inl q) => k { place := q, keys := run.selectors }
          | _ => .outside "a subscript past the elements of a range reference"
        | _ => .outside "a subscript offset that is no u64")
      (withAtom prm src act scope fuel a fun i =>
        match i with
        | .owned (.int 64 false n) =>
          match derefStep run (.index n.toNat) with
          | some (.inl q) => l { place := q, keys := run.selectors }
          | _ => .outside "a subscript past the elements of a range reference"
        | _ => .outside "a subscript offset that is no u64") := by
  have each : ∀ h, Located prm src act scope D (fromElement k h) (fromElement l h) := by
    intro h
    cases h with
    | ref q ks => exact hk _
    | owned | range => exact .outside (by decide +kernel)
  have whole : Located prm src act scope D
      (withAtom prm src act scope fuel a fun i => (OperandCheck.element run).row [i] (fromElement k))
      (withAtom prm src act scope fuel a fun i => (OperandCheck.element run).row [i] (fromElement l)) :=
    checked atom (.element run) (node := node) (exprs := [a]) (k := fromElement k) (l := fromElement l)
      ⟨t, a, tail, kids, atomic, single, rfl⟩ each
  rw [← funext (element_row run k), ← funext (element_row run l)] at whole
  exact whole

private theorem counted {k : Held → Row SourcePt} {l : Held → Row (List Held)}
    (hk : ∀ h, Located prm src act scope D (k h) (l h)) (h : Held) :
    Located prm src act scope D (withCount k h) (withCount l h) := by
  simp only [withCount]
  split <;> first | exact hk _ | exact .outside (by decide +kernel)

private theorem entries {k : Place → List Place → Row SourcePt} {l : Place → List Place → Row (List Held)}
    (hk : ∀ q ks, Located prm src act scope D (k q ks) (l q ks)) (h : Held) :
    Located prm src act scope D (withEntriesLength k h) (withEntriesLength l h) := by
  simp only [withEntriesLength]
  split <;> first | exact hk _ _ | exact .outside (by decide +kernel)

private theorem keyBytes (ps : List Place) {k : Prelude.MapKey → Row SourcePt}
    {l : Prelude.MapKey → Row (List Held)} (hk : ∀ key, Located prm src act scope D (k key) (l key)) :
    Located prm src act scope D (Row.readKeyBytes ps k) (Row.readKeyBytes ps l) := by
  induction ps generalizing k l with
  | nil => exact hk []
  | cons p ps ih =>
    refine .read p fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside (by decide +kernel)
    | ref | range => exact .outside (by decide +kernel)

private theorem mapEntries (p q : KeyedPlace) {k : Held → Row SourcePt} {l : Held → Row (List Held)}
    (hk : ∀ h, Located prm src act scope D (k h) (l h)) :
    Located prm src act scope D (Row.mapEntries p.borrowed q.borrowed k) (Row.mapEntries p.borrowed q.borrowed l) := by
  refine .read q.place fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside (by decide +kernel)
  | ref | range => exact .outside (by decide +kernel)

private theorem runBase (held : Bool) (p : KeyedPlace) {k : Held → Row SourcePt} {l : Held → Row (List Held)}
    (hk : ∀ h, Located prm src act scope D (k h) (l h)) :
    Located prm src act scope D (withRunBase held p k) (withRunBase held p l) := by
  cases held with
  | true => exact .read p.place hk
  | false => exact hk _

theorem borrowed_ends {p : Tree} {run : RunBorrow} (found : runBorrow? p = some run) :
    rangeEnds? run.step = some (run.lo, run.hi) :=
  (DescribeProof.run_borrow_parts found).2.1.ends

/-- Every evaluation of an operand is located. The fuel decreases into each
check's own operands. -/
theorem operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    AtomAt prm src act scope fuel ∧
    (∀ (D : Row SourcePt → Row (List Held) → Prop) n (k : KeyedPlace → Row SourcePt) (l : KeyedPlace → Row (List Held)),
      (∀ q, Located prm src act scope D (k q) (l q)) →
      Located prm src act scope D (withPlace prm src act scope fuel n k) (withPlace prm src act scope fuel n l)) ∧
    (∀ (D : Row SourcePt → Row (List Held) → Prop) p ss (k : KeyedPlace → Row SourcePt)
      (l : KeyedPlace → Row (List Held)), (∀ q, Located prm src act scope D (k q) (l q)) →
      Located prm src act scope D (withSteps prm src act scope fuel p ss k) (withSteps prm src act scope fuel p ss l)) ∧
    (∀ (D : Row SourcePt → Row (List Held) → Prop) (r : RunBorrow) (k : Held → Row SourcePt)
      (l : Held → Row (List Held)), rangeEnds? r.step = some (r.lo, r.hi) →
      (∀ h, Located prm src act scope D (k h) (l h)) →
      Located prm src act scope D (withRunOf prm src act scope fuel r k) (withRunOf prm src act scope fuel r l)) ∧
    (∀ (D : Row SourcePt → Row (List Held) → Prop) h s ss (k : KeyedPlace → Row SourcePt)
      (l : KeyedPlace → Row (List Held)), (∀ q, Located prm src act scope D (k q) (l q)) →
      Located prm src act scope D (withRangeStep prm src act scope fuel h s ss k)
        (withRangeStep prm src act scope fuel h s ss l)) ∧
    (∀ (D : Row SourcePt → Row (List Held) → Prop) h ss (k : KeyedPlace → Row SourcePt)
      (l : KeyedPlace → Row (List Held)), (∀ q, Located prm src act scope D (k q) (l q)) →
      Located prm src act scope D (withElement prm src act scope fuel h ss k)
        (withElement prm src act scope fuel h ss l)) := by
  induction fuel with
  | zero =>
    refine ⟨fun D n k l _ => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
      exact .outside (by decide +kernel)
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element'⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro D n k l hk
      rw [withAtom, withAtom]
      split
      · split
        · exact hk _
        · rename_i failed
          exact .outside (literal_apart failed)
      · exact place _ _ _ _ fun q => .consume q.place false hk
      · rename_i p _
        cases borrow : runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ _ _ fun q => place _ _ _ _ fun s => mapEntries q s hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ _ _ fun q => .read _ (entries fun q ks => hk (.ref q ks))
              · exact .outside (by decide +kernel)
            · cases found : descriptorBorrow? (prm.storage src) p with
              | some d => exact place _ _ _ _ fun q => descriptor atom found q hk
              | none => exact place _ _ _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ _ _ (borrowed_ends borrow) hk
      · repeat' first
          | exact .outside (by decide +kernel)
          | exact place _ _ _ _ fun q => .read _ hk
          | exact place _ _ _ _ fun q => .read _ (counted hk)
          | exact place _ _ _ _ fun q => .read _ (entries fun _ _ => .read _ hk)
          | exact place _ _ _ _ fun _ => hk _
          | exact runOf _ _ _ _ (borrowed_ends (by assumption)) (counted hk)
          | split
      · exact .outside (by decide +kernel)
    · intro D n k l hk
      rw [withPlace, withPlace]
      split
      · split
        · exact steps _ _ _ _ _ hk
        · exact .outside (name_apart _)
      · exact .outside (by decide +kernel)
    · intro D p ss k l hk
      cases ss with
      | nil => exact hk p
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact .outside (by decide +kernel)
          | exact steps _ _ _ _ _ hk
          | exact range _ _ _ _ _ _ hk
          | exact element' _ _ _ _ _ hk
          | (refine Located.read _ ?_; intro)
          | (apply keyBytes; intro)
          | (apply atom; intro)
          | split
    · intro D r k l ends hk
      rw [withRunOf, withRunOf]
      exact place _ _ _ _ fun q => runBase _ _ fun base => run atom ends base hk
    · intro D h s ss k l hk
      rw [withRangeStep, withRangeStep]
      cases ends : rangeEnds? s with
      | some pair =>
        obtain ⟨a, b⟩ := pair
        exact run atom ends h fun formed => element' _ _ _ _ _ hk
      | none => exact .outside (by decide +kernel)
    · intro D h ss k l hk
      cases ss with
      | nil => rw [withElement, withElement]; exact .outside (by decide +kernel)
      | cons s rest =>
        rw [withElement, withElement]
        split
        · rename_i t a tail kids
          split
          · exact .outside (by decide +kernel)
          · rename_i atomic
            split
            · exact .outside (by decide +kernel)
            · rename_i single
              exact element atom kids (by simpa using atomic) (by simpa using single) h
                (k := fun q => withSteps prm src act scope fuel q rest k)
                (l := fun q => withSteps prm src act scope fuel q rest l) fun q => steps _ _ _ _ _ hk
        · exact .outside (by decide +kernel)

/-- The operands of a statement, with the row that ends in their values. -/
theorem atoms (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (exprs : List Tree) (k : List Held → Row SourcePt) :
    Located prm src act scope (fun a b => ∃ hs, a = k hs ∧ b = .finish (.goto hs))
      (withAtoms prm src act scope fuel exprs k)
      (withAtoms prm src act scope fuel exprs fun hs => .finish (.goto hs)) :=
  atoms_of (operands prm src act scope fuel).1 exprs _ _ fun hs => .done ⟨hs, rfl, rfl⟩

end Located

/-! ## Paths through related rows -/

/-- A path either has not begun, or begins with an instruction of its row. -/
theorem firstMove {Q : Type} {r : StrandReach} {start row : Row Q} {s t : Store} {events : List RowEvent}
    (path : RowPrefix r start s row t events) :
    (row = start ∧ t = s ∧ events = []) ∨ ∃ a added next u rest, RowAdvance r start s a added next u ∧
      RowPrefix r next u row t rest ∧ events = added ++ rest := by
  induction path with
  | entry => exact .inl ⟨rfl, rfl, rfl⟩
  | step _ move ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨a, added, next, u, rest, first, tail, rfl⟩
    · exact .inr ⟨_, _, _, _, [], move, .entry, by simp⟩
    · exact .inr ⟨a, added, next, u, _, first, tail.step move, List.append_assoc _ _ _⟩

theorem pathsJoined {Q : Type} {r : StrandReach} {start mid row : Row Q} {s u t : Store}
    {before after : List RowEvent} (first : RowPrefix r start s mid u before)
    (second : RowPrefix r mid u row t after) : RowPrefix r start s row t (before ++ after) := by
  induction second with
  | entry => rw [List.append_nil]; exact first
  | step _ move ih => rw [← List.append_assoc]; exact ih.step move

/-- `Arguments` for a continuation of either kind. -/
inductive Continued {Q : Type} (k : List Held → Row Q) : Row Q → Row (List Held) → Prop where
  | done (hs) : Continued k (k hs) (.finish (.goto hs))
  | outside (why) : Continued k (.outside why) (.outside why)
  | read (p) {f : Held → Row Q} {g : Held → Row (List Held)} (rest : ∀ h, Continued k (f h) (g h)) :
      Continued k (.read p f) (.read p g)
  | consume (p) {f : Held → Row Q} {g : Held → Row (List Held)} (mark : Bool) (rest : ∀ h, Continued k (f h) (g h)) :
      Continued k (.consume p f mark) (.consume p g mark)

namespace Continued

theorem relation {Q : Type} (k : List Held → Row Q) : OperandRelation (Continued k) :=
  ⟨Continued.outside, Continued.read, Continued.consume⟩

variable {r : StrandReach} {s t : Store} {events : List RowEvent}

/-- The operands' own path is one of the row that goes on with them. -/
theorem resume {Q : Type} {k : List Held → Row Q} {start : Row Q} {marked : Row (List Held)}
    (same : Continued k start marked) {hs : List Held}
    (path : RowPrefix r marked s (.finish (.goto hs)) t events) : RowPrefix r start s (k hs) t events := by
  induction same generalizing s events with
  | done hs' =>
    rcases firstMove path with ⟨eq, rfl, rfl⟩ | ⟨_, _, _, _, _, move, _⟩
    · cases eq
      exact .entry
    · cases move
  | outside why =>
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, _, move, _⟩
    · cases eq
    · cases move
  | read p _ ih =>
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | read ha hd hg => exact pathsJoined (.step .entry (.read ha hd hg)) (ih _ tail)
  | consume p mark _ ih =>
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | consume ha hd hg hp => exact pathsJoined (.step .entry (.consume ha hd hg hp)) (ih _ tail)

theorem member {k : List Held → Row SourcePt} {start : Row SourcePt} {marked : Row (List Held)}
    (same : Continued k start marked) (w : MemberAt) (own : ActId) :
    Continued (fun hs => w.row own (k hs)) (w.row own start) (argumentHomes w own marked) := by
  induction same with
  | done hs => exact .done hs
  | outside why => exact .outside why
  | read p _ ih => exact .read (w.place own p) ih
  | consume p mark _ ih => exact .consume (w.place own p) mark ih

theorem homes {k : List Held → Row (List Held)} {start marked : Row (List Held)}
    (same : Continued k start marked) (w : MemberAt) (own : ActId) :
    Continued (fun hs => argumentHomes w own (k hs)) (argumentHomes w own start) (argumentHomes w own marked) := by
  induction same with
  | done hs => exact .done hs
  | outside why => exact .outside why
  | read p _ ih => exact .read (w.place own p) ih
  | consume p mark _ ih => exact .consume (w.place own p) mark ih

/-- A stopped row stopped in its operands, or after them. -/
theorem stopped {k : List Held → Row SourcePt} {start : Row SourcePt} {marked : Row (List Held)}
    (same : Continued k start marked) {why : String} (path : RowPrefix r start s (.outside why) t events) :
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧ RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest := by
  induction same generalizing s events with
  | done hs => exact .inr ⟨hs, s, [], events, rfl, .entry, path⟩
  | outside why' =>
    obtain ⟨eq, rfl, rfl⟩ := outsidePrefix path
    cases eq
    exact .inl .entry
  | read p _ ih =>
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | read ha hd hg =>
        rcases ih _ tail with stop | ⟨hs, u, pre, more, rfl, before, after⟩
        · exact .inl (pathsJoined (.step .entry (.read ha hd hg)) stop)
        · exact .inr ⟨hs, u, _, more, (List.append_assoc _ _ _).symm,
            pathsJoined (.step .entry (.read ha hd hg)) before, after⟩
  | consume p mark _ ih =>
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | consume ha hd hg hp =>
        rcases ih _ tail with stop | ⟨hs, u, pre, more, rfl, before, after⟩
        · exact .inl (pathsJoined (.step .entry (.consume ha hd hg hp)) stop)
        · exact .inr ⟨hs, u, _, more, (List.append_assoc _ _ _).symm,
            pathsJoined (.step .entry (.consume ha hd hg hp)) before, after⟩

end Continued

/-- The continuation of a check's one value. -/
private def fromOne {Q : Type} (k : Held → Row Q) : List Held → Row Q
  | [h] => k h
  | _ => .outside ""

/-- The check alone, up to the value it gives. -/
def OperandCheck.alone (c : OperandCheck) (hs : List Held) : Row (List Held) :=
  c.row hs fun h => .finish (.goto [h])

private theorem OperandCheck.continued (c : OperandCheck) (hs : List Held) {Q : Type} (k : Held → Row Q) :
    Continued (fromOne k) (c.row hs k) (c.alone hs) := by
  have rel := Continued.relation (fromOne k)
  have each : ∀ h, Continued (fromOne k) (k h) (.finish (.goto [h])) := fun h => .done [h]
  unfold OperandCheck.alone
  cases c with
  | run form =>
    cases form with
    | descriptor d q =>
      rcases hs with _ | ⟨h, _ | _⟩
      · exact rel.descriptor d q (.owned (.int 64 false 0)) _ _ each
      · exact rel.descriptor d q h _ _ each
      · exact rel.outside _
    | run sub base =>
      rcases hs with _ | ⟨lo, _ | ⟨hi, _ | _⟩⟩
      · exact rel.outside _
      · exact rel.outside _
      · exact rel.run sub base lo hi _ _ each
      · exact rel.outside _
  | element run =>
    rcases hs with _ | ⟨i, _ | _⟩
    · exact rel.outside _
    · simp only [OperandCheck.row]
      split
      · split
        · exact each _
        · exact rel.outside _
      · exact rel.outside _
    · exact rel.outside _

/-! ## The cut before a failed check -/

/-- A stopped row failed a check whose operands it had evaluated. The row is
known where those operands were still to be evaluated, and so is what the
check did with their values. -/
def StopsAtCheck (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (w : MemberAt)
    (own : ActId) (r : StrandReach) (start : Row SourcePt) (s : Store) (why : String) (t : Store)
    (events : List RowEvent) : Prop :=
  ∃ (c : OperandCheck) (node : Tree) (exprs : List Tree) (fuel : Nat) (k : Held → Row SourcePt) (hs : List Held)
    (before u : Store) (pre mid rest : List RowEvent),
    c.Reads prm src node exprs ∧ events = pre ++ (mid ++ rest) ∧
    RowPrefix r start s (w.row own (withAtoms prm src act scope fuel exprs fun hs => c.row hs k)) before pre ∧
    RowPrefix r (argumentHomes w own (withAtoms prm src act scope fuel exprs fun hs => .finish (.goto hs)))
      before (.finish (.goto hs)) u mid ∧
    RowPrefix r (argumentHomes w own (c.alone hs)) u (.outside why) t rest

variable {prm : RowParams} {src : Source} {act own : ActId} {scope : List (String × String)} {w : MemberAt}
  {r : StrandReach} {why : String} {s t : Store} {events : List RowEvent}

theorem StopsAtCheck.after {start mid : Row SourcePt} {u : Store} {pre rest : List RowEvent}
    (path : RowPrefix r start s mid u pre) (stop : StopsAtCheck prm src act scope w own r mid u why t rest) :
    StopsAtCheck prm src act scope w own r start s why t (pre ++ rest) := by
  obtain ⟨c, node, exprs, fuel, k, hs, before, v, pre', mid', rest', reads, rfl, to, args, fails⟩ := stop
  exact ⟨c, node, exprs, fuel, k, hs, before, v, pre ++ pre', mid', rest', reads,
    (List.append_assoc _ _ _).symm, pathsJoined path to, args, fails⟩

/-- Follow the statement's row and the row of its operands together to the
stop. -/
theorem Located.stops {D : Row SourcePt → Row (List Held) → Prop} {a : Row SourcePt} {b : Row (List Held)}
    (loc : Located prm src act scope D a b) (owner : stuckOwner why = some .operations)
    (path : RowPrefix r (w.row own a) s (.outside why) t events) :
    StopsAtCheck prm src act scope w own r (w.row own a) s why t events ∨
      ∃ a' b' u pre rest, D a' b' ∧ events = pre ++ rest ∧ RowPrefix r (w.row own a) s (w.row own a') u pre ∧
        RowPrefix r (argumentHomes w own b) s (argumentHomes w own b') u pre ∧
        RowPrefix r (w.row own a') u (.outside why) t rest := by
  induction loc generalizing s events with
  | @done D a b holds => exact .inr ⟨a, b, s, [], events, holds, rfl, .entry, .entry, path⟩
  | @outside D other apart =>
    have eq : Row.outside why = .outside other := (outsidePrefix path).1
    cases eq
    exact absurd owner apart
  | @read D p k l _ ih =>
    change RowPrefix r (.read (w.place own p) fun h => w.row own (k h)) s _ t events at path
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | read ha hd hg =>
        have one : RowPrefix r (.read (w.place own p) fun h => w.row own (k h)) s _ _ _ := .step .entry (.read ha hd hg)
        have two : RowPrefix r (.read (w.place own p) fun h => argumentHomes w own (l h)) s _ _ _ :=
          .step .entry (.read ha hd hg)
        rcases ih _ tail with stop | ⟨a', b', u, pre, more, holds, rfl, row, mark, after⟩
        · exact .inl (stop.after one)
        · exact .inr ⟨a', b', u, _, more, holds, (List.append_assoc _ _ _).symm, pathsJoined one row,
            pathsJoined two mark, after⟩
  | @consume D p mark k l _ ih =>
    change RowPrefix r (.consume (w.place own p) (fun h => w.row own (k h)) mark) s _ t events at path
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, rest, move, tail, rfl⟩
    · cases eq
    · cases move with
      | consume ha hd hg hp =>
        have one : RowPrefix r (.consume (w.place own p) (fun h => w.row own (k h)) mark) s _ _ _ :=
          .step .entry (.consume ha hd hg hp)
        have two : RowPrefix r (.consume (w.place own p) (fun h => argumentHomes w own (l h)) mark) s _ _ _ :=
          .step .entry (.consume ha hd hg hp)
        rcases ih _ tail with stop | ⟨a', b', u, pre, more, holds, rfl, row, marks, after⟩
        · exact .inl (stop.after one)
        · exact .inr ⟨a', b', u, _, more, holds, (List.append_assoc _ _ _).symm, pathsJoined one row,
            pathsJoined two marks, after⟩
  | @check D c node exprs fuel k l reads _ _ inner next =>
    rcases inner path with stop | ⟨_, _, u, pre, rest, ⟨hs, rfl, rfl⟩, rfl, row, marks, after⟩
    · exact .inl stop
    have marks : RowPrefix r (argumentHomes w own (withAtoms prm src act scope fuel exprs
        fun hs => .finish (.goto hs))) s (.finish (.goto hs)) u pre := marks
    rcases ((c.continued hs k).member w own).stopped after with fails | ⟨vs, v, more, last, rfl, value, tail⟩
    · exact .inl ⟨c, node, exprs, fuel, k, hs, s, u, [], pre, rest, reads, rfl, .entry, marks, fails⟩
    have one : ∃ h, vs = [h] := by
      rcases vs with _ | ⟨h, _ | _⟩
      · cases (outsidePrefix tail).1
        exact absurd owner (by decide +kernel)
      · exact ⟨h, rfl⟩
      · cases (outsidePrefix tail).1
        exact absurd owner (by decide +kernel)
    obtain ⟨h, rfl⟩ := one
    have rowOn := pathsJoined row (((c.continued hs k).member w own).resume value)
    have other : RowPrefix r (argumentHomes w own (withAtoms prm src act scope fuel exprs fun hs => c.row hs l)) s
        (argumentHomes w own (c.row hs l)) u pre :=
      (((Continued.relation (fun hs => c.row hs l)).atoms prm src act scope fuel exprs _ _
        Continued.done).homes w own).resume marks
    have markOn := pathsJoined other (((c.continued hs l).homes w own).resume value)
    rcases next h tail with stop | ⟨a', b', u', pre', rest', holds, rfl, row', mark', after'⟩
    · refine .inl ?_
      rw [← List.append_assoc]
      exact stop.after rowOn
    · exact .inr ⟨a', b', u', _, rest', holds, by simp only [List.append_assoc], pathsJoined rowOn row',
        pathsJoined markOn mark', after'⟩

/-- A row that begins with operands and stops for an operation's reason or a
bound stopped at a check inside them, or after all of them. -/
theorem operandsStop {fuel : Nat} {exprs : List Tree} {k : List Held → Row SourcePt}
    (owner : stuckOwner why = some .operations)
    (path : RowPrefix r (w.row own (withAtoms prm src act scope fuel exprs k)) s (.outside why) t events) :
    StopsAtCheck prm src act scope w own r (w.row own (withAtoms prm src act scope fuel exprs k)) s why t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r (argumentHomes w own (withAtoms prm src act scope fuel exprs fun hs => .finish (.goto hs)))
          s (.finish (.goto hs)) u pre ∧
        RowPrefix r (w.row own (k hs)) u (.outside why) t rest := by
  rcases (Located.atoms prm src act scope fuel exprs k).stops owner path with
    stop | ⟨_, _, u, pre, rest, ⟨hs, rfl, rfl⟩, parts, _, marks, after⟩
  · exact .inl stop
  · exact .inr ⟨hs, u, pre, rest, parts, marks, after⟩

/-! ## The bound that failed -/

/-- What the operands' values and the store say where a check fails: endpoints
in the wrong order, or an endpoint, a selector or an offset past the elements
there are. A descriptor is read at the place `reached` gives. -/
def OperandCheck.Failed (reached : Place → Place) (s : Store) : OperandCheck → List Held → Prop
  | .run (.run _ base), hs => ∃ lo hi, hs = [.owned (.int 64 false lo), .owned (.int 64 false hi)] ∧
      (hi.toNat < lo.toNat ∨ ∃ b es keys, base = .range b es keys ∧ es.length < hi.toNat)
  | .run (.descriptor d q), hs => ∃ i v, (hs = [] ∧ i = 0 ∨ ∃ h, hs = [h] ∧ selectorWord h = some i) ∧
      s.get? (reached (q.place.below [d.selector.word])) = some v ∧ d.selector.extent i v = none
  | .element held, hs => ∃ n, hs = [.owned (.int 64 false n)] ∧
      ∀ q, derefStep held (.index n.toNat) ≠ some (.inl q)

private theorem stoppedThere {Q : Type} {why other : String} {s t : Store} {events : List RowEvent}
    (path : RowPrefix r (.outside other : Row Q) s (.outside why) t events) : other = why ∧ t = s := by
  rcases firstMove path with ⟨eq, same, _⟩ | ⟨_, _, _, _, _, move, _⟩
  · exact ⟨(Row.outside.inj eq).symm, same⟩
  · cases move

/-- A reason that no bound gives. -/
private abbrev NoBound (why : String) : Prop := stuckOwner why ≠ some .operations

private theorem quietStop {Q : Type} {row : Row Q} (quiet : RowEnds (fun _ => True) NoBound row)
    (owner : stuckOwner why = some .operations) (path : RowPrefix r row s (.outside why) t events) : False :=
  outsideAtCut quiet path owner

private theorem quietHomes {ctl : Control (List Held) → Prop} {out : String → Prop} {row : Row (List Held)}
    (quiet : RowEnds ctl out row) : RowEnds ctl out (argumentHomes w own row) := by
  induction quiet with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write p v _ rest => exact .write p v _ rest
  | claim p u _ rest => exact .claim p u _ rest
  | outside why h => exact .outside why h
  | finish c h => exact .finish c h

private theorem runFailed {sub : Option Subscript} {base lo hi : Held}
    (path : RowPrefix r (argumentHomes w own (withRun sub base lo hi fun h => .finish (.goto [h]))) s (.outside why) t
      events) (owner : stuckOwner why = some .operations) :
    (∃ a b, lo = .owned (.int 64 false a) ∧ hi = .owned (.int 64 false b) ∧
      (b.toNat < a.toNat ∨ ∃ p es keys, base = .range p es keys ∧ es.length < b.toNat)) ∧ t = s := by
  simp only [withRun] at path
  split at path
  · split at path
    · rename_i less
      exact ⟨⟨_, _, rfl, rfl, .inl less⟩, (stoppedThere path).2⟩
    · split at path
      · split at path
        · rename_i short
          exact ⟨⟨_, _, rfl, rfl, .inr ⟨_, _, _, rfl, short⟩⟩, (stoppedThere path).2⟩
        · exact (quietStop (.finish _ trivial) owner path).elim
      · refine (quietStop (quietHomes ?_) owner path).elim
        repeat' first
          | exact .finish _ trivial
          | exact .outside _ (by decide +kernel)
          | (refine .read _ _ ?_; intro)
          | dsimp only
          | split
      · exact (quietStop (.outside _ (by decide +kernel)) owner path).elim
  · exact (quietStop (.outside _ (by decide +kernel)) owner path).elim

/-- The elements a selector gives lie in order. -/
private theorem extent_ordered {sel : RunSelector} {i lo hi : Nat} {v : Held} (h : sel.extent i v = some (lo, hi)) :
    lo ≤ hi := by
  cases sel with
  | segment =>
    unfold RunSelector.extent at h
    repeat' split at h
    all_goals try contradiction
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    by_cases valid : lo ≤ hi
    · exact valid
    · simp [guard, valid] at ok
  | all =>
    obtain ⟨a, _, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact Nat.zero_le _
  | page size =>
    obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    by_cases valid : 0 < size ∧ i * size < n
    · exact Nat.le_min.2 ⟨Nat.mul_le_mul_right _ (Nat.le_succ _), Nat.le_of_lt valid.2⟩
    · simp [guard, valid] at ok

private theorem descriptorFailed {d : DescriptorBorrow} {q : KeyedPlace} {h : Held}
    (path : RowPrefix r (argumentHomes w own (withDescriptor d q h fun h => .finish (.goto [h]))) s (.outside why) t
      events) (owner : stuckOwner why = some .operations) :
    (∃ i v, selectorWord h = some i ∧
      s.get? ((w.place own (q.place.below [d.selector.word])).redirectBy r.redirect) = some v ∧
      d.selector.extent i v = none) ∧ t = s := by
  unfold withDescriptor at path
  split at path
  · exact (quietStop (.outside _ (by decide +kernel)) owner path).elim
  · rename_i i word
    rcases firstMove path with ⟨eq, _⟩ | ⟨_, _, _, _, _, move, tail, _⟩
    · cases eq
    · cases move with
      | @read _ _ _ _ v ha _ hg =>
        subst ha
        cases found : d.selector.extent i v with
        | none =>
          simp only [found] at tail
          exact ⟨⟨i, v, word, hg, found⟩, (stoppedThere tail).2⟩
        | some pair =>
          obtain ⟨lo, hi⟩ := pair
          simp only [found] at tail
          obtain ⟨⟨a, b, low, high, bad⟩, _⟩ := runFailed tail owner
          cases low
          cases high
          rcases bad with less | ⟨_, _, _, eq, _⟩
          · have := extent_ordered found
            simp only [Int.toNat_natCast] at less
            omega
          · cases eq

/-- A check stops for a bound only where the bound fails, and before any
change of the store. -/
theorem OperandCheck.failed {c : OperandCheck} {hs : List Held}
    (path : RowPrefix r (argumentHomes w own (c.alone hs)) s (.outside why) t events)
    (owner : stuckOwner why = some .operations) :
    c.Failed (fun p => (w.place own p).redirectBy r.redirect) s hs ∧ t = s := by
  have other : ∀ {text : String}, stuckOwner text ≠ some .operations →
      RowPrefix r (.outside text : Row (List Held)) s (.outside why) t events → False :=
    fun apart path => quietStop (.outside _ apart) owner path
  cases c with
  | run form =>
    cases form with
    | descriptor d q =>
      rcases hs with _ | ⟨h, _ | _⟩
      · obtain ⟨⟨i, v, word, value, none_⟩, same⟩ :=
          descriptorFailed (d := d) (q := q) (h := .owned (.int 64 false 0)) path owner
        refine ⟨⟨i, v, .inl ⟨rfl, ?_⟩, value, none_⟩, same⟩
        have zero : selectorWord (.owned (.int 64 false 0)) = some 0 := by decide
        exact (Option.some.inj (zero.symm.trans word)).symm
      · obtain ⟨⟨i, v, word, value, none_⟩, same⟩ := descriptorFailed path owner
        exact ⟨⟨i, v, .inr ⟨h, rfl, word⟩, value, none_⟩, same⟩
      · exact (other (by decide +kernel) path).elim
    | run sub base =>
      rcases hs with _ | ⟨lo, _ | ⟨hi, _ | _⟩⟩
      · exact (other (by decide +kernel) path).elim
      · exact (other (by decide +kernel) path).elim
      · obtain ⟨⟨a, b, rfl, rfl, bad⟩, same⟩ := runFailed path owner
        exact ⟨⟨a, b, rfl, bad⟩, same⟩
      · exact (other (by decide +kernel) path).elim
  | element held =>
    rcases hs with _ | ⟨i, _ | _⟩
    · exact (other (by decide +kernel) path).elim
    · simp only [OperandCheck.alone, OperandCheck.row] at path
      split at path
      · split at path
        · exact (quietStop (.finish _ trivial) owner path).elim
        · rename_i past
          exact ⟨⟨_, rfl, past⟩, (stoppedThere path).2⟩
      · exact (other (by decide +kernel) path).elim
    · exact (other (by decide +kernel) path).elim

/-! ## The first row -/

/-- The first row of a member at a stop, where its statement begins with
operands. -/
theorem FirstCut.operandStop {R : Reader} {accepted : Witness R} {source : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m b : Machine SourcePt} {y : StrandId} {key : MemberKey}
    (c : FirstCut accepted source start received env m b y key (.outside why)) {fuel : Nat} {exprs : List Tree}
    {k : List Held → Row SourcePt}
    (begins : c.initial = w.row c.f.act (withAtoms prm src c.f.act scope fuel exprs k))
    (owner : stuckOwner why = some .operations) :
    StopsAtCheck prm src c.f.act scope w c.f.act c.child.reach c.initial b.store why c.t c.events ∨
      ∃ hs u pre rest, c.events = pre ++ rest ∧
        RowPrefix c.child.reach (argumentHomes w c.f.act
          (withAtoms prm src c.f.act scope fuel exprs fun hs => .finish (.goto hs)))
          b.store (.finish (.goto hs)) u pre ∧
        RowPrefix c.child.reach (w.row c.f.act (k hs)) u (.outside why) c.t rest := by
  have path : RowPrefix c.child.reach c.initial b.store (.outside why) c.t c.events := c.path
  rw [begins] at path ⊢
  exact operandsStop owner path

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Located.operands
#print axioms Kernel.MemberEntry.Located.stops
#print axioms Kernel.MemberEntry.operandsStop
#print axioms Kernel.MemberEntry.FirstCut.operandStop
#print axioms Kernel.MemberEntry.OperandCheck.failed
