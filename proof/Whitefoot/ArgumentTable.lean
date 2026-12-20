import Whitefoot.TypeArguments

/-! # Computing once per distinct expanded argument

A binding can repeat another binding in several slots. The work list
puts each parent before its children. Evaluate it from the end, so that
every child result is available at all its positions in the parent.
-/

namespace Kernel.L3

namespace Argument

mutual
private def equal (a b : Argument) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; contradiction)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · rename_i x s y t
    exact decidable_of_iff (x = y ∧ s = t) (by simp)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · exact isTrue rfl
  · rename_i d xs e ys
    letI := equalList xs ys
    exact decidable_of_iff (d = e ∧ xs = ys) (by simp)
  · rename_i d xs e ys
    letI := equalList xs ys
    exact decidable_of_iff (d = e ∧ xs = ys) (by simp)

private def equalList : (xs ys : List Argument) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => nomatch e)
  | a :: xs, b :: ys =>
    match withPtrEqDecEq a b (fun _ => equal a b) with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h =>
      match equalList xs ys with
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
      | isTrue h' => isTrue (by rw [h, h'])
end

instance : DecidableEq Argument := fun a b =>
  withPtrEqDecEq a b (fun _ => equal a b)

def children : Argument → List Argument
  | .nominal _ xs | .function _ xs => xs
  | _ => []

end Argument

namespace ArgumentTable

mutual
def visit : Argument → List Argument → List Argument
  | a@(.nominal _ xs), acc => a :: visitList xs acc
  | a@(.function _ xs), acc => a :: visitList xs acc
  | a, acc => a :: acc

def visitList : List Argument → List Argument → List Argument
  | [], acc => acc
  | a :: xs, acc => visitList xs (visit a acc)
end

def order (roots : List Argument) := visitList (ShareCommon.shareCommon' roots) []

variable {α : Type}

abbrev Table (α : Type) := List (Argument × α)

def get (base : α) : Table α → Argument → α
  | [], _ => base
  | (b, v) :: t, a => if a = b then v else get base t a

def compute (base : α) (step : Argument → (Argument → α) → α) : List Argument → Table α
  | [] => []
  | a :: xs =>
    let t := compute base step xs
    (a, step a (get base t)) :: t

def close : Argument → (Argument → Bool) → Bool
  | .nominal _ xs, f | .function _ xs, f => xs.all f
  | a, _ => a.closed

def closedTable (roots : List Argument) := compute false close (order roots)

def check (caller receiver : List Kind) (closed : Argument → Bool) (i : Nat) (a : Argument) : Bool :=
  receiver[i]? == some a.kind &&
    match a.forwarded with
    | some j => ordinal? caller a.kind j == some i
    | none => closed a

end ArgumentTable
end Kernel.L3
