module

public import Whitefoot.TypeArguments

/-! # Computing once per distinct expanded argument

A binding can repeat another binding in several slots. The work list
puts each parent before its children. Evaluate it from the end, so that
every child result is available at all its positions in the parent.
-/

@[expose] public section


namespace Kernel.L3

namespace Argument

mutual
def equal (a b : Argument) : Decidable (a = b) := by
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

def equalList : (xs ys : List Argument) → Decidable (xs = ys)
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
  | .constant (.op _ x y) => [.constant x, .constant y]
  | _ => []

end Argument

namespace ArgumentTable

/-- Const operands are CArg trees. Use the same table as for the
enclosing application, including for operands repeated across roots. -/
def visitConst (c : CArg) (acc : List Argument) : List Argument :=
  if Argument.constant c ∈ acc then acc
  else .constant c :: match c with
    | .op _ x y => visitConst y (visitConst x acc)
    | _ => acc

mutual
def visit (a : Argument) (acc : List Argument) : List Argument :=
  if a ∈ acc then acc
  else a :: match a with
    | .nominal _ xs | .function _ xs => visitList xs acc
    | .constant (.op _ x y) => visitConst y (visitConst x acc)
    | _ => acc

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

/-- Keep every root position, including duplicates. Looking up an
independently read copy of a root could compare both copies of each
repeated child at every level. Query with the same nodes we visited. -/
structure Prepared (α : Type) where
  roots : List Argument
  table : Table α

def prepare (base : α) (step : Argument → (Argument → α) → α)
    (roots : List Argument) : Prepared α :=
  let shared := ShareCommon.shareCommon' roots
  ⟨shared, compute base step (visitList shared [])⟩

def close : Argument → (Argument → Bool) → Bool
  | .nominal _ xs, f | .function _ xs, f => xs.all f
  | .constant (.op _ x y), f => f (.constant x) && f (.constant y)
  | a, _ => a.closed

def closedTable (roots : List Argument) := prepare false close roots

def check (caller receiver : List Kind) (closed : Argument → Bool) (i : Nat) (a : Argument) : Bool :=
  receiver[i]? == some a.kind &&
    match a.forwarded with
    | some j => ordinal? caller a.kind j == some i
    | none => closed a

/- The FN-6 payload numbers rows from zero, children first and root last.
An application records its resolved head and one reference per position.
Two occurrences of a child thus cost two indices, even at great depth. -/

inductive Label where
  | argument (a : Argument)
  | operator (o : String)

instance : Repr Label where
  reprPrec
    | .argument a, p => Repr.reprPrec a p
    | .operator o, p => Repr.reprPrec o p

abbrev Row := Label × List Nat

def label : Argument → Label
  | .nominal d _ => .argument (.nominal d [])
  | .function r _ => .argument (.function r [])
  | .constant (.op o _ _) => .operator o
  | a => .argument a

def index (b : Argument) : List Argument → Nat
  | [] => 0
  | a :: xs => if b = a then 0 else index b xs + 1

def rows : List Argument → List Row
  | [] => []
  | a :: xs =>
    let prior := xs.reverse
    (label a, a.children.map (fun b => index b prior)) :: rows xs

def compact (a : Argument) := (rows (order [a])).reverse

def render (a : Argument) : String := reprStr (compact a)

end ArgumentTable
end Kernel.L3
