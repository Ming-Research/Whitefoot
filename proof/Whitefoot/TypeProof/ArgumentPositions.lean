module

public import Whitefoot.TypeProof.ArgumentLists
public import Whitefoot.TypeProof.ArgumentTraces

/-! # Locating a type-name application in a complete argument list

The application walk sees a single flattened root. In the raw walk
a call, entry or binding keeps its arguments in separate rows. Locate
the enclosing row before using the split of a nested application. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (DeclView Site TyW WTok)
open SourceRecord (arguments)

variable {d : DeclView} {pt : Point} {s : Site} {w suffix : TyW} {ws : List TyW}

/-- A synthetic root uses its stored list. All other heads are at
checked type positions with complete children in a single source row. -/
def Located (d : DeclView) (pt : Point) (s : Site) (q : Modules.Path) (ws : List TyW) : Prop :=
  ws = [] ∨ Actuals d pt s ws ∨
    Slice d pt s (.name q ws.length :: ws.flatten) ∧ ∀ w ∈ ws, arguments 1 w = true

/-- Leave room for the later rows of the flattened root. -/
def LocatedIn (d : DeclView) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∀ pre q (items : List TyW) rest, w = pre ++ WTok.name q items.length :: rest →
    ∀ extra tail : TyW,
      takeItems ((rest ++ extra).length + 1) items.length (rest ++ extra) = some (items, tail) →
      Located d pt s q items

private theorem replay_at {tail : TyW} {items : List TyW}
    (each : ∀ w ∈ ws, arguments 1 w = true) (len : ws.length = items.length)
    (cut : takeItems ((ws.flatten ++ suffix).length + 1) items.length
      (ws.flatten ++ suffix) = some (items, tail)) : ws = items := by
  have back := Prefix.replay (fuel := (ws.flatten ++ suffix).length + 1) each
    (by rw [List.length_append]; omega) suffix
  rw [len, cut] at back
  exact (congrArg Prod.fst (Option.some.inj back)).symm

theorem Slice.located (src : Slice d pt s w) (complete : arguments 1 w = true) :
    LocatedIn d pt s w := by
  rintro before path items after rfl extra tail cut
  obtain ⟨m, ok⟩ := Prefix.name_tail complete
  obtain ⟨children, later, take, size, _, _, each⟩ :=
    Prefix.split (m := m) (n := items.length) ok (Nat.lt_succ_self after.length)
  have part := Selection.partition_items take
  rw [← part, List.append_assoc] at cut
  have eq := replay_at each size cut
  subst children
  rw [← part] at src
  exact .inr (.inr ⟨src.sub (before := before) (after := later), each⟩)

theorem LocatedIn.append {v : TyW} (left : LocatedIn d pt s w) (right : LocatedIn d pt s v) :
    LocatedIn d pt s (w ++ v) := by
  intro before path items after eq extra tail cut
  rcases token_in_append eq with ⟨inside, first, rfl⟩ | ⟨start, _, last⟩
  · rw [List.append_assoc] at cut
    exact left before path items inside first _ _ cut
  · exact right start path items after last _ _ cut

theorem LocatedIn.list (each : ∀ w ∈ ws, arguments 1 w = true)
    (src : ∀ w ∈ ws, Slice d pt s w) : LocatedIn d pt s ws.flatten := by
  induction ws with
  | nil => intro before path items after eq; simp at eq
  | cons w ws ih =>
    rw [List.flatten_cons]
    exact ((src w List.mem_cons_self).located (each w List.mem_cons_self)).append
      (ih (List.forall_mem_cons.mp each).2 (List.forall_mem_cons.mp src).2)

theorem LocatedIn.skip {t : WTok} (inside : LocatedIn d pt s w)
    (other : ∀ q k, t ≠ .name q k) : LocatedIn d pt s (t :: w) := by
  intro before path items after eq
  cases before with
  | nil => exact (other path _ (List.cons.inj eq).1).elim
  | cons x xs => exact inside xs path items after (List.cons.inj eq).2

theorem LocatedIn.single {t : WTok} (zero : ∀ q k, t = .name q k → k = 0) :
    LocatedIn d pt s [t] := by
  intro before path items after eq extra tail cut
  cases before with
  | nil => exact .inl (List.length_eq_zero_iff.mp (zero _ _ (List.cons.inj eq).1))
  | cons => have absurd := (List.cons.inj eq).2; simp at absurd

theorem Actuals.located (hd : SourceRecord.shape d = true) (a : Actuals d pt s ws)
    (path : Modules.Path) : LocatedIn d pt s (.name path ws.length :: ws.flatten) := by
  intro before q items after eq extra tail cut
  cases before with
  | nil =>
    have lengths := List.cons.inj eq
    have len := (WTok.name.inj lengths.1).2
    rw [← lengths.2] at cut
    have same := replay_at (a.complete hd) len cut
    exact .inr (.inl (same ▸ a))
  | cons t pre =>
    exact LocatedIn.list (a.complete hd) (fun _ h => a.slice h) pre q items after
      (List.cons.inj eq).2 extra tail cut

end Kernel.L3.ArgumentExpansion
