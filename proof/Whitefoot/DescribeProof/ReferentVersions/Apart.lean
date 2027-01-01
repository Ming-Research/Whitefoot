module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.RowEntriesApart
public import Whitefoot.OwnProofs.WriteSource

/-!
# Places under distinct reference parameters' cut entries (#2199)

Chapter 7's row ends before a subscript or a window part. Its comparison
is the one obtained from `cutCallOk` by `ViewsProof.refArgs_of_views` and
kept in the frame by `rowsApartHeld`. Use the entry bindings, including
when a source assignment has changed a reference variable. For a run
selected whole, every captured slot is compared.
-/

@[expose] public section


namespace Kernel

variable {T : Type} {s : Store} {b : Body T} {act : ActId}

/-- Locations at or below the places selected by a cut entry. A removal
is covered by the same write entry as a replacement. -/
def UnderEntry (s : Store) (act : ActId) (e : RowEntry) (p : Place) : Prop :=
  ∃ q ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))), q.covers p = true

/-- A write or consumption below one parameter's entry misses the places
under every entry of a different parameter. -/
def ParameterWritesApart (s : Store) (b : Body T) (act : ActId) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ f ∈ b.row, f.path.param ≠ e.path.param →
    ∀ p q, UnderEntry s act e p → UnderEntry s act f q → p.overlaps q = false

private theorem selected_apart {p q : Place} {v : Option Held} {path : RowPath}
    (apart : rowApartFrom p v path = true) (unfrozen : p.root.isFrozen = false) (mem : q ∈ heldRowPlaces path v) :
    p.overlaps q = false := by
  simp only [rowApartFrom, unfrozen, Bool.false_or] at apart
  cases v with
  | none => simp at mem
  | some v =>
    cases v with
    | owned => simp at mem
    | ref z ks =>
      have h : (heldRowPlaces path (some (.ref z ks))).all (fun x => !p.overlaps x) = true := apart
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h q mem
    | range b es ks =>
      obtain ⟨name, steps⟩ := path
      cases steps with
      | nil =>
        have h : es.all (fun x => !p.overlaps x) = true := apart
        simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h q mem
      | cons => simp [heldRowPlaces_range] at mem

/-- A write or consumption below one parameter's entry lies strictly above no element
of a range another parameter was given, also where the row names only the range's
length, which is at none of them [REF-2]. -/
def ElementsKept (s : Store) (b : Body T) (act : ActId) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ f ∈ b.row, f.path.param ≠ e.path.param →
    ∀ p, UnderEntry s act e p → ∀ base es ks,
      s.root? (.binding act (entryName f.path.param)) = some (.range base es ks) →
      ∀ z ∈ es, p.covers z = true → p = z

private theorem selected_kept {p z : Place} {base : RunBase} {es ks : List Place} {path : RowPath}
    (apart : rowApartFrom p (some (.range base es ks)) path = true) (unfrozen : p.root.isFrozen = false) (mem : z ∈ es) (over : p.covers z = true) :
    p = z := by
  simp only [rowApartFrom, unfrozen, Bool.false_or] at apart
  obtain ⟨name, steps⟩ := path
  cases steps with
  | nil =>
    have h : es.all (fun x => !p.overlaps x) = true := apart
    have no := List.all_eq_true.mp h z mem
    simp [Place.overlaps, over] at no
  | cons =>
    have h : es.all (fun x => !machineRel.properPrefix p x) = true := apart
    have no := List.all_eq_true.mp h z mem
    obtain ⟨root, pre⟩ := ov_covers_iff.mp over
    rcases Nat.lt_or_ge p.path.length z.path.length with shorter | longer
    · simp [machineRel, root, shorter, List.isPrefixOf_iff_prefix.mpr pre] at no
    · exact covers_antisymm over (ov_covers_iff.mpr ⟨root.symm, by
        rw [pre.eq_of_length (Nat.le_antisymm pre.length_le longer)]
        exact List.prefix_refl _⟩)

theorem elementsKept (apart : rowsApartHeld s b act = true)
    (unfrozen : ∀ q ∈ writeEntryPlaces s b act, q.root.isFrozen = false) : ElementsKept s b act := by
  rintro e he write f hf diff p ⟨x, hx, px⟩ base es ks saved z mem over
  simp only [rowsApartHeld] at apart
  have one := List.all_eq_true.mp apart e he
  simp only [write, bne_self_eq_false, Bool.false_or] at one
  have pair := List.all_eq_true.mp one f hf
  simp only [beq_eq_false_iff_ne.mpr diff, Bool.false_or] at pair
  have rows : rowApartFrom x (s.root? (.binding act (entryName f.path.param))) f.path = true :=
    List.all_eq_true.mp pair x hx
  rw [saved] at rows
  have same := selected_kept rows (unfrozen x (WriteSource.entry_place he write hx)) mem (ov_covers_trans px over)
  rw [same] at px
  exact covers_antisymm over px

/-- Where a write entry selects no place of a frozen value, the comparison
says of each place it selects that it misses the other parameters' entries. -/
theorem parameterWritesApart (apart : rowsApartHeld s b act = true)
    (unfrozen : ∀ q ∈ writeEntryPlaces s b act, q.root.isFrozen = false) :
    ParameterWritesApart s b act := by
  rintro e he write f hf diff p q ⟨x, hx, px⟩ ⟨y, hy, qy⟩
  simp only [rowsApartHeld] at apart
  have one := List.all_eq_true.mp apart e he
  simp only [write, bne_self_eq_false, Bool.false_or] at one
  have pair := List.all_eq_true.mp one f hf
  simp only [beq_eq_false_iff_ne.mpr diff, Bool.false_or] at pair
  have rows : rowApartFrom x (s.root? (.binding act (entryName f.path.param))) f.path = true :=
    List.all_eq_true.mp pair x hx
  exact ov_apart_of_covers (selected_apart rows (unfrozen x (WriteSource.entry_place he write hx)) hy) px qy

theorem ParameterWritesApart.of_frame {lent : ObjId → Bool} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
    {trace : History} {rt : Root → Option T} {holes releasing : List Place} {a : AState T}
    {waiting : List (String × Place)}
    (ok : frameAgrees lent tc val s trace rt b act holes releasing a waiting = true)
    (unfrozen : ∀ q ∈ writeEntryPlaces s b act, q.root.isFrozen = false) :
    ParameterWritesApart s b act := by
  simp only [frameAgrees, Bool.and_eq_true] at ok
  exact parameterWritesApart ok.1.2.1.1 unfrozen

theorem ElementsKept.of_frame {lent : ObjId → Bool} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
    {trace : History} {rt : Root → Option T} {holes releasing : List Place} {a : AState T}
    {waiting : List (String × Place)}
    (ok : frameAgrees lent tc val s trace rt b act holes releasing a waiting = true)
    (unfrozen : ∀ q ∈ writeEntryPlaces s b act, q.root.isFrozen = false) :
    ElementsKept s b act := by
  simp only [frameAgrees, Bool.and_eq_true] at ok
  exact elementsKept ok.1.2.1.1 unfrozen

end Kernel
