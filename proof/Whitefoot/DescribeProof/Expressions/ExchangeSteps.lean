import Whitefoot.DescribeProof.Expressions.ExchangeMoves
import Whitefoot.DescribeProof.Forms.HeldSlots
import Whitefoot.DescribeProof.Forms.Walks

/-!
# Integer demand in an exchange operand's path [OP-11, REF-4]

Run the continuation of the same atom to obtain its integer demand.
The slot's head and capacity reads leave the store of the atom intact.
-/

namespace Kernel.DescribeProof.ExchangeWords

open FormsProof

variable {σ : StateSetting} {rd : ActReads σ} {Q : Type} {r : StrandReach}
  {prm : RowParams} {src : Source} {act : ActId} {s t : Store} {acc evs : List RowEvent}
  {c : Control Q}

/-- The continuation starts at the atom's actual result. -/
theorem atom_ran {a : Tree} {fuel : Nat} {k : Held → Row Q}
    (ok : execRow r (withAtom prm src act rd.names fuel a k) s acc = .ok t evs c) :
    ∃ u es h, Walks (Q := Q) r s (withAtom prm src act rd.names fuel a) (.gives u es h) ∧
      execRow r (k h) u (acc ++ es) = .ok t evs c := by
  obtain ⟨fin, walk, _⟩ := ends_atom (P := Q) (r := r) prm src act rd.names fuel a s
  cases fin with
  | stops why => rw [walk k acc] at ok; cases ok
  | gives u es h => exact ⟨u, es, h, walk, (walk k acc).symm.trans ok⟩

private theorem slot_ran {sub : Subscript} {p : Place} {i : Nat} {k : Place → Row Q}
    (ok : execRow r (withSlot sub p i k) s acc = .ok t evs c) :
    ∃ q more, execRow r (k q) s more = .ok t evs c := by
  unfold withSlot at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, first⟩ := read_ran ok
    split at first
    · obtain ⟨_, _, second⟩ := read_ran first
      split at second
      · exact ⟨_, _, second⟩
      · cases second
    · cases first
  · exact ⟨_, _, ok⟩

/-- The recursive atom case only needs to handle successful integer
uses, including further subscript expressions inside that atom. -/
def AtomWords (Q : Type) (r : StrandReach) (prm : RowParams) (src : Source)
    (act : ActId) (rd : ActReads σ) (fuel : Nat) : Prop :=
  ∀ name depth ak as x, atomActs rd name depth (.node "atom" ak) = some (as, x) →
    ∀ s u es h, Walks (Q := Q) r s (withAtom prm src act rd.names fuel (.node "atom" ak))
      (.gives u es h) → (∃ z, h = .owned (.int 64 false z)) → ExchangeWords act s u as

private theorem run_ran {sub : Option Subscript} {base : Held} {lo hi : Int} {k : Held → Row Q}
    (ok : execRow r (withRun sub base (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k)
      s acc = .ok t evs c) : ∃ run more, execRow r (k run) s more = .ok t evs c := by
  unfold withRun at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases base with
    | owned _ => cases ok
    | range b es ks =>
      dsimp only at ok
      split at ok
      · cases ok
      · exact ⟨_, _, ok⟩
    | ref q ks =>
      cases sub with
      | none => cases ok
      | some sub =>
        dsimp only at ok
        split at ok
        · obtain ⟨_, _, first⟩ := read_ran ok
          split at first
          · obtain ⟨_, _, second⟩ := read_ran first
            split at second
            · exact ⟨_, _, second⟩
            · cases second
          · cases first
        · exact ⟨_, _, ok⟩

/-- Keep the lower endpoint across the upper endpoint's moves.
Reading a ring's head and capacity adds events after both walks. -/
theorem endpoints {fuel : Nat} (atoms : AtomWords Q r prm src act rd fuel)
    {lower upper : List Tree} {ls us : List (Act σ)} {left right i j : String} {fl fu : Nat}
    (one : atomActs rd left fl (.node "atom" lower) = some (ls, i))
    (two : atomActs rd right fu (.node "atom" upper) = some (us, j))
    {sub : Option Subscript} {base : Held} {k : Held → Row Q}
    (ok : execRow r (withAtom prm src act rd.names fuel (.node "atom" lower) fun lo =>
      withAtom prm src act rd.names fuel (.node "atom" upper) fun hi =>
        withRun sub base lo hi k) s acc = .ok t evs c) :
    ∃ u run more, ExchangeWords act s u (ls ++ us) ∧ execRow r (k run) u more = .ok t evs c := by
  obtain ⟨mid, first, lo, low, next⟩ := atom_ran (rd := rd) ok
  obtain ⟨u, second, hi, high, last⟩ := atom_ran (rd := rd) next
  obtain ⟨l, h, rfl, rfl⟩ := exchange_endpoint_words last
  obtain ⟨run, more, ran⟩ := run_ran last
  have lowerWords := atoms _ _ _ _ _ one _ _ _ _ low ⟨l, rfl⟩
  have upperWords := atoms _ _ _ _ _ two _ _ _ _ high ⟨h, rfl⟩
  exact ⟨u, run, more, lowerWords.append upperWords, ran⟩

/-- The continuation can perform further moves, including the two
exchange writes. Stop accounting at its input store. -/
def ReachedAt (act : ActId) (as : List (Act σ)) (r : StrandReach) (s t : Store)
    (evs : List RowEvent) (c : Control Q) (k : KeyedPlace → Row Q) : Prop :=
  ∃ u p more, ExchangeWords act s u as ∧ execRow r (k p) u more = .ok t evs c

theorem steps (keys : rd.key = prm.key src) {n : Nat}
    (atoms : ∀ m < n, AtomWords Q r prm src act rd m) :
    ∀ fuel ≤ n, ∀ depth name j rest as path, stepsActs rd name depth j rest = some (as, path) →
      ∀ base s acc k, execRow r (withSteps prm src act rd.names fuel base rest k) s acc = .ok t evs c →
        ReachedAt act as r s t evs c k := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok
    rw [withSteps, execRow] at ok
    cases ok
  | succ fuel ih =>
    intro le depth name j rest as path made base start before k ok
    cases depth with
    | zero => rw [stepsActs] at made; cases made
    | succ depth =>
      cases rest with
      | nil =>
        rw [stepsActs] at made
        cases made
        rw [withSteps] at ok
        exact ⟨start, base, before, ⟨Emptied.refl _, fun _ _ mem => by cases mem⟩, ok⟩
      | cons step tail =>
        rcases steps_cons made with
          ⟨o, ak, more, left, x, right, suffix, kids, _, plain, key, one, two, rfl, rfl⟩ |
          ⟨part, suffix, wild, other, next, rfl⟩
        · rw [keys] at key
          rw [withSteps_offset kids plain key] at ok
          obtain ⟨u, es, h, walk, later⟩ := atom_ran (rd := rd) ok
          obtain ⟨z, rfl⟩ := exchange_offset_word later
          have first := atoms fuel le _ _ _ _ _ one _ _ _ _ walk ⟨z, rfl⟩
          unfold afterOffset at later
          dsimp only at later
          split at later
          · obtain ⟨_, _, ran⟩ := slot_ran later
            obtain ⟨v, p, more, second, done⟩ := ih (Nat.le_of_succ_le le) _ _ _ _ _ _ two _ _ _ _ ran
            exact ⟨v, p, more, first.append second, done⟩
          · cases later
        · rcases withSteps_part (Q := Q) (prm := prm) (source := src) (act := act) (names := rd.names)
            (fuel := fuel) (rest := tail) wild other base with ⟨_, _, eq⟩ | ⟨_, _, eq⟩
          · rw [eq] at ok
            exact ih (Nat.le_of_succ_le le) _ _ _ _ _ _ next _ _ _ _ ok
          · rw [eq, execRow] at ok
            cases ok

/-- A subscript on a run first selects a physical element, then
resumes ordinary steps in the store left by that subscript. -/
theorem element (keys : rd.key = prm.key src) {fuel : Nat}
    (atoms : ∀ m ≤ fuel, AtomWords Q r prm src act rd m)
    {depth j : Nat} {name : String} {rest : List Tree} {as : List (Act σ)} {path : SPath}
    (made : stepsActs rd name depth j rest = some (as, path)) {run : Held} {k : KeyedPlace → Row Q}
    (ok : execRow r (withElement prm src act rd.names (fuel + 1) run rest k) s acc = .ok t evs c) :
    ReachedAt act as r s t evs c k := by
  cases depth with
  | zero => rw [stepsActs] at made; cases made
  | succ depth =>
    cases rest with
    | nil => rw [withElement, execRow] at ok; cases ok
    | cons step tail =>
      rcases steps_cons made with
        ⟨o, ak, more, left, x, right, suffix, kids, _, plain, _, one, two, rfl, rfl⟩ |
        ⟨part, suffix, wild, other, next, rfl⟩
      · rw [withElement_offset kids plain] at ok
        obtain ⟨u, es, h, walk, later⟩ := atom_ran (rd := rd) ok
        obtain ⟨z, rfl⟩ := exchange_element_word later
        have first := atoms fuel (Nat.le_refl _) _ _ _ _ _ one _ _ _ _ walk ⟨z, rfl⟩
        unfold afterElement at later
        dsimp only at later
        split at later
        · obtain ⟨v, p, more, second, done⟩ := steps keys (n := fuel) (fun m lt => atoms m (Nat.le_of_lt lt))
            fuel (Nat.le_refl _) _ _ _ _ _ _ two _ _ _ _ later
          exact ⟨v, p, more, first.append second, done⟩
        · cases later
      · rw [withElement_other wild other, execRow] at ok
        cases ok

end Kernel.DescribeProof.ExchangeWords
