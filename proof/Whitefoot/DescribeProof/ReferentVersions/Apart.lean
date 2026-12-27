import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowEntriesApart

/-!
# Places under distinct reference parameters' cut entries (#2199)

Chapter 7's row ends before a subscript or a window part. Its comparison
is the one obtained from `cutCallOk` by `ViewsProof.refArgs_of_views` and
kept in the frame by `rowsApartHeld`. Use the entry bindings, including
when a source assignment has changed a reference variable. For a run
selected whole, every captured slot is compared.
-/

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
    (apart : rowApartFrom p v path = true) (mem : q ∈ heldRowPlaces path v) :
    p.overlaps q = false := by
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

theorem parameterWritesApart (apart : rowsApartHeld s b act = true) :
    ParameterWritesApart s b act := by
  rintro e he write f hf diff p q ⟨x, hx, px⟩ ⟨y, hy, qy⟩
  simp only [rowsApartHeld] at apart
  have one := List.all_eq_true.mp apart e he
  simp only [write, bne_self_eq_false, Bool.false_or] at one
  have pair := List.all_eq_true.mp one f hf
  simp only [beq_eq_false_iff_ne.mpr diff, Bool.false_or] at pair
  have saved := List.all_eq_true.mp pair (entryName e.path.param, entryName f.path.param) (by simp)
  have rows : rowApartFrom x (s.root? (.binding act (entryName f.path.param))) f.path = true :=
    List.all_eq_true.mp saved x hx
  exact ov_apart_of_covers (selected_apart rows hy) px qy

theorem ParameterWritesApart.of_frame [DecidableEq T] {tc : TypeCells T} {val : Valuation}
    {trace : History} {rt : Root → Option T} {holes releasing : List Place} {a : AState T}
    {waiting : Option (String × Place)}
    (ok : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    ParameterWritesApart s b act := by
  simp only [frameAgrees, Bool.and_eq_true] at ok
  exact parameterWritesApart ok.1.2.1.1

theorem ParameterWritesApart.after_row {C P : Type} [Code C P] [DecidableEq T] (d : RowDone C P T) :
    ParameterWritesApart d.store d.b d.f.act :=
  parameterWritesApart (rowEntriesApart C P T d)

end Kernel
