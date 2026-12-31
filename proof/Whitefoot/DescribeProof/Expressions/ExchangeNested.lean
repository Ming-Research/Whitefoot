module

public import Whitefoot.DescribeProof.Expressions.ExchangePlaceWords
public import Whitefoot.DescribeProof.Expressions.MeasureActs

/-!
# Moves in an exchange offset's own place [OP-11, OP-15]

Reading an offset, a stored measure or a constant measure can
require evaluating a nested path. Keep that path's moves even
when the final observation requires no machine read.
-/

@[expose] public section


namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {R : Reader} {program : SourceProgram} {rd : ActReads (R.setting program)}
  {Q : Type} {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {s t : Store} {evs : List RowEvent} {fuel depth : Nat} {name : String}
  {as : List (Act (R.setting program))} {ps : List Tree} {pr : String} {a : Tree} {h : Held}

theorem observed {op : Act (R.setting program)} (quiet : leavesStore op = true)
    (before : ExchangeWords act s t as) : ExchangeWords act s t (as ++ [op]) := by
  apply before.append
  refine ⟨Emptied.refl _, ?_, fun _ _ at_ _ => at_⟩
  intro x k mem
  have eq := List.mem_singleton.1 mem
  subst op
  cases quiet

private theorem nested (keys : rd.key = prm.key src)
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m) {p : Tree} {q : PlaceAt}
    (made : placeActs rd name depth p = some (as, q)) {k : KeyedPlace → Row Q} {c : Control Q}
    (last : ∀ x u more, execRow r (k x) u more = .ok t evs c → u = t)
    (ok : execRow r (withPlace prm src act rd.names fuel p k) s [] = .ok t evs c) :
    ExchangeWords act s t as := by
  cases fuel with
  | zero => rw [withPlace_zero, execRow] at ok; cases ok
  | succ fuel =>
    obtain ⟨u, x, more, words, ran⟩ := place_ran keys atoms (Nat.le_succ fuel) made ok
    rw [last x u more ran] at words
    exact words

theorem offset_read (keys : rd.key = prm.key src)
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m)
    (plain : measured? prm src (.node pr ps) = none) {q : PlaceAt} {op : Act (R.setting program)}
    (made : placeActs rd name depth (.node pr ps) = some (as, q))
    (reading : q.reading name = some op)
    (kids : a.kids = [.node pr ps]) (notBorrow : pr ≠ "borrow_expr")
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names (fuel + 1) a)
      (.gives t evs h)) : ExchangeWords act s t (as ++ [op]) := by
  have ok : execRow r (withAtom prm src act rd.names (fuel + 1) a
      (fun _ => .finish (.ret []))) s [] = .ok t evs (Control.ret (P := Q) []) :=
    walk (fun _ => .finish (.ret [])) []
  rw [withAtom, kids] at ok
  split at ok
  · grind
  · grind
  · grind
  case h_5 => grind
  rename_i same
  simp only [List.cons.injEq, and_true] at same
  subst same
  simp only [plain] at ok
  refine observed ?_ (nested keys atoms made ?_ ok)
  · cases root : q.root <;> cases ref : q.through <;>
      simp [PlaceAt.reading, root, ref] at reading <;> subst op <;> rfl
  · intro x u more ran
    obtain ⟨_, _, done⟩ := read_ran ran
    cases done
    rfl

theorem offset_measure (keys : rd.key = prm.key src)
    (atoms : ∀ m < fuel, AtomWords Q r prm src act rd m) {b : Tree} {how : MeasureRead}
    (measure : measured? prm src (.node pr ps) = some (b, how))
    (stored : (∃ z, how = .constant z) ∨ ∃ path, how = .word path)
    (made : measureActs rd name depth (.node pr ps) b how = some as)
    (kids : a.kids = [.node pr ps]) (notBorrow : pr ≠ "borrow_expr")
    (walk : Walks (Q := Q) r s (withAtom prm src act rd.names (fuel + 1) a)
      (.gives t evs h)) : ExchangeWords act s t as := by
  obtain ⟨_, _, _, q, op, _, place_, measuring, rfl⟩ := measureActs_stored stored made
  have ok : execRow r (withAtom prm src act rd.names (fuel + 1) a
      (fun _ => .finish (.ret []))) s [] = .ok t evs (Control.ret (P := Q) []) :=
    walk (fun _ => .finish (.ret [])) []
  rw [withAtom, kids] at ok
  split at ok
  · grind
  · grind
  · grind
  case h_5 => grind
  rename_i same
  simp only [List.cons.injEq, and_true] at same
  subst same
  rw [measure] at ok
  refine observed ?_ ?_
  · cases root : q.root <;> cases ref : q.through <;>
      simp [PlaceAt.measuring, root, ref] at measuring <;> subst op <;> rfl
  · rcases stored with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine nested keys atoms place_ ?_ ok
      intro x u more ran
      cases ran
      rfl
    · refine nested keys atoms place_ ?_ ok
      intro x u more ran
      obtain ⟨_, _, done⟩ := read_ran ran
      cases done
      rfl

end Kernel.DescribeProof.ExchangeWords
