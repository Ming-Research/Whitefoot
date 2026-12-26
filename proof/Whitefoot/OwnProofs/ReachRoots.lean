import Whitefoot.OwnProofs.Overlap

/-!
# What the types of roots at a reference depend on

`RowEdit.reachTy` gives a frozen value the type a recorded handle of it names.
At every other root it is the typing it extends (`reachTy_of`). It reads the
frozen values of the store and, at each recorded place, the handle and its
type (`handleHead`), so it is unchanged by a step that keeps these
(`reachTy_kept`).
-/

namespace Kernel
namespace RowTail

theorem get_congr {s u : Store} {p : Place} (h : s.root? p.root = u.root? p.root) :
    s.get? p = u.get? p := by
  unfold Store.get?
  rw [h]

theorem route_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {R : Root} (h : s.root? R = u.root? R) :
    ∀ (l : Path) (q : Place) (t : Ty), q.root = R → RowEdit.route tc s q t l = RowEdit.route tc u q t l
  | [], _, _, _ => rfl
  | i :: rest, q, t, hq => by
    have hg : s.get? q = u.get? q := get_congr (by rw [hq]; exact h)
    have r1 : ∀ a, RowEdit.route tc s (q.below [i]) a rest = RowEdit.route tc u (q.below [i]) a rest :=
      fun a => route_congr h rest (q.below [i]) a hq
    rw [RowEdit.route, RowEdit.route]
    cases rest with
    | nil => simp only [hg, r1]
    | cons j tail =>
      have r2 : ∀ e, RowEdit.route tc s (q.below [i, j]) e tail =
          RowEdit.route tc u (q.below [i, j]) e tail :=
        fun e => route_congr h tail (q.below [i, j]) e hq
      simp only [hg, r1, r2]
termination_by l => l.length

theorem addressTy_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.addressTy tc s rt q = RowEdit.addressTy tc u rt' q := by
  unfold RowEdit.addressTy
  rw [ht]
  congr 1
  funext t
  exact route_congr h q.path ⟨q.root, []⟩ t rfl

theorem storageAt_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.storageAt tc s rt q = RowEdit.storageAt tc u rt' q := by
  unfold RowEdit.storageAt
  rw [addressTy_congr h ht]

end RowTail

namespace RowEdit

section
variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {hs : List Place}

/-- A root that is no frozen value keeps its declared type. -/
theorem reachTy_of {r : Root} (nf : r.isFrozen = false) : reachTy tc s rt hs r = rt r := by
  cases r with
  | frozen o => cases nf
  | _ => rfl

/-- What a store with the same frozen values holds at each. -/
theorem frozen_root (same : u.frozenRoots = s.frozenRoots) (o : ObjId) :
    u.root? (.frozen o) = s.root? (.frozen o) := by
  have listed : ∀ l : List (Root × Held),
      l.find? (·.1 == .frozen o) = (l.filter (·.1.isFrozen)).find? (·.1 == .frozen o) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases e : x.1 == Root.frozen o with
      | true =>
        have f : x.1.isFrozen = true := by rw [eq_of_beq e]; rfl
        rw [List.filter_cons_of_pos (by simpa using f), List.find?_cons_of_pos e, List.find?_cons_of_pos e]
      | false =>
        have no : ¬ (x.1 == Root.frozen o) = true := by rw [e]; exact Bool.false_ne_true
        rw [List.find?_cons_of_neg no, ih]
        cases f : x.1.isFrozen with
        | true => rw [List.filter_cons_of_pos (by simpa using f), List.find?_cons_of_neg no]
        | false => rw [List.filter_cons_of_neg (by simp [f])]
  unfold Store.root?
  rw [listed, listed]
  exact congrArg (fun l => (List.find? (·.1 == Root.frozen o) l).map (·.2)) same

theorem contentTy_kept (same : u.frozenRoots = s.frozenRoots) :
    ∀ (n : Nat) (xs : List (ObjId × Ty)) (o : ObjId), contentTy tc u n xs o = contentTy tc s n xs o
  | 0, _, _ => rfl
  | n + 1, xs, o => by
    unfold contentTy
    refine congrArg (List.findSome? · xs) (funext fun x => ?_)
    obtain ⟨y, t⟩ := x
    simp only [frozen_root same, contentTy_kept same n]

theorem filterMap_same {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x (List.mem_cons_self ..),
      filterMap_same fun y mem => same y (List.mem_cons_of_mem _ mem)]

/-- The typing at recorded handles is unchanged where the frozen values and the
handles are, at every root the typing it extends agrees at. -/
theorem reachTy_kept (same : u.frozenRoots = s.frozenRoots)
    (heads : ∀ q ∈ hs, handleHead tc u rt' q = handleHead tc s rt q) {r : Root}
    (agree : r.isFrozen = false → rt' r = rt r) : reachTy tc u rt' hs r = reachTy tc s rt hs r := by
  cases r with
  | frozen o =>
    unfold reachTy
    have listed : hs.filterMap (handleHead tc u rt') = hs.filterMap (handleHead tc s rt) :=
      filterMap_same heads
    simp only [listed, same, contentTy_kept same]
  | _ => simpa only [reachTy] using agree rfl

/-- What a recorded place gives is unchanged where its value and its type are. -/
theorem handleHead_kept {q : Place} (value : u.get? q = s.get? q)
    (type : addressTy tc u rt' q = addressTy tc s rt q) : handleHead tc u rt' q = handleHead tc s rt q := by
  unfold handleHead
  rw [value, type]

/-- What a recorded place gives reads the store at the place's root. -/
theorem handleHead_root {q : Place} (root : u.root? q.root = s.root? q.root) (type : rt' q.root = rt q.root) :
    handleHead tc u rt' q = handleHead tc s rt q :=
  handleHead_kept (RowTail.get_congr root) (RowTail.addressTy_congr root type)

/-- A write of a root that is no frozen value keeps every frozen value. -/
theorem frozen_setRoot {r : Root} (nf : r.isFrozen = false) (v : Option Held) :
    (s.setRoot r v).frozenRoots = s.frozenRoots := by
  have rest : (s.roots.filter (·.1 != r)).filter (·.1.isFrozen) = s.roots.filter (·.1.isFrozen) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    cases e : x.1.isFrozen with
    | false => rfl
    | true =>
      have ne : x.1 ≠ r := fun eq => by rw [eq, nf] at e; cases e
      simp [ne]
  cases v with
  | none => exact rest
  | some v =>
    show List.filter _ (_ :: _) = _
    rw [List.filter_cons_of_neg (by simp [nf])]
    exact rest

theorem frozen_put {q : Place} (nf : q.root.isFrozen = false) {w : Option Held} (put : s.put q w = some u) :
    u.frozenRoots = s.frozenRoots := by
  unfold Store.put at put
  split at put
  · cases put
    exact frozen_setRoot nf _
  · split at put
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact frozen_setRoot nf _
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact frozen_setRoot nf _
    · cases put

theorem frozen_drop (act : ActId) : (s.dropActivation act).frozenRoots = s.frozenRoots := by
  show List.filter _ (List.filter _ _) = _
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  obtain ⟨r, h⟩ := x
  cases r <;> rfl

/-- No access of a row changes a frozen value. -/
theorem advance_frozen {P : Type} {r : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next u) : u.frozenRoots = s.frozenRoots := by
  by_cases kind : a.kind = .read
  · rw [step.read_store kind]
  have nf := step.unfrozen kind
  cases step with
  | read => rfl
  | consume _ _ _ put | write _ _ put => exact frozen_put nf put
  | @claim _ _ _ _ _ _ value _ _ _ _ _ put =>
    cases value with
    | none => cases put; rfl
    | some => exact frozen_put nf put

theorem prefix_frozen {P : Type} {r : StrandReach} {start row : Row P} {es : List RowEvent}
    (path : RowPrefix r start s row u es) : u.frozenRoots = s.frozenRoots := by
  induction path with
  | entry => rfl
  | step _ move ih => exact (advance_frozen move).trans ih

end

end RowEdit
end Kernel
