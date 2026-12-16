import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.EntryChecks

/-! # Nominal inspections for one entry (L3, piece 14.4)

Seed every row before expanding fields. The queue keeps full requests in
discovery order. Only its membership test forgets nominal callbacks.
-/

namespace Kernel
namespace L3

namespace Argument

mutual
private def same : Argument → Argument → Bool
  | .typeParam i, .typeParam j | .fnParam i, .fnParam j | .float i, .float j => decide (i = j)
  | .constant a, .constant b => decide (a = b)
  | .int n s, .int m t => decide (n = m ∧ s = t)
  | .unit, .unit => true
  | .nominal d xs, .nominal e ys => decide (d = e) && sameList xs ys
  | .function d xs, .function e ys => decide (d = e) && sameList xs ys
  | _, _ => false

private def sameList : List Argument → List Argument → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameList xs ys
  | _, _ => false
end

mutual
private theorem same_iff (a b : Argument) : same a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same]
  all_goals
    rename_i d xs e ys
    exact fun _ => sameList_iff xs ys

private theorem sameList_iff (xs ys : List Argument) : sameList xs ys = true ↔ xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [sameList]
  | cons x xs =>
    cases ys with
    | nil => simp [sameList]
    | cons y ys => simp [sameList, same_iff x y, sameList_iff xs ys]
end

instance : DecidableEq Argument := fun a b => decidable_of_iff (same a b = true) (same_iff a b)

end Argument

namespace EntryVisits

abbrev Visit := Nat × NominalDemand

def key (v : Visit) := v.2.term.erase

def atRow (k : Nat) (ds : List NominalDemand) : Visits := ds.map (k, ·)

/-- Partially apply the reader to the entire closure once, sharing its
table. Each enumeration includes the subterms of repeated parents. -/
def seeds (ops : RequestOps) (rows : RowReader) (pr : Modules.Params) (l3 : L3Params)
    (p : Modules.Program) (vs : ClosureRows) : Visits :=
  let read := rows pr l3 p vs
  (List.range vs.length).reverse.flatMap fun k =>
    (read k).toList.flatMap fun i => atRow k (ops.direct pr l3 p i)

def children (ops : RequestOps) (v : Visit) : Visits := atRow v.1 (ops.fields v.2)

structure Queue where
  items : Visits
  seen : List Argument

def insert (q : Queue) (v : Visit) : Queue :=
  let k := key v
  if k ∈ q.seen then q else ⟨q.items ++ [v], k :: q.seen⟩

def batch (q : Queue) (vs : Visits) := vs.foldl insert q

/-- The cursor counts field expansions, including those producing no
further requests. Even at zero fuel an empty suffix is complete. -/
def drain (ops : RequestOps) : Nat → Nat → Queue → Queue × Bool
  | 0, c, q => (q, q.items[c]?.isNone)
  | n + 1, c, q =>
    match q.items[c]? with
    | none => (q, true)
    | some v => drain ops n (c + 1) (batch { q with seen := [] } (children ops v))

def group (n : Nat) (ds : Visits) : Array (List NominalDemand) :=
  ((List.range n).map fun k => (ds.filter (fun v => v.1 == k)).map Prod.snd).toArray

def schedule (ops : RequestOps) (rows : RowReader) : NominalVisits :=
  fun pr l3 fuel p vs =>
    let initial := batch ⟨[], []⟩ (seeds ops rows pr l3 p vs)
    let result := drain ops fuel 0 initial
    (group vs.length result.1.items, result.2)

end EntryVisits
end L3
end Kernel
