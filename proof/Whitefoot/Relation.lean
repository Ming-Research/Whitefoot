import Whitefoot.Ops
import Whitefoot.Layout

/-!
# The relations the operation table states (a stand-in for part L7)

The terms and relations of chapter 10 that the operation table's Domain and
Result facts cells use: the result r, the operands, constants, sums and
constant multiples, the value of a row at given operands, a window's measures
before or after a row, comparisons, and the domain atom [REL-1]. Part L7
models the relation language and replaces this file. What a relation reads of
the operation table is one record, `OpModel`, whose instance the table gives
(`opTable` in `Rows.lean`): the relation language is written over it, and
part L7 takes the same instance.
-/

namespace Kernel

/-- A measure of a window [TYPE-12]. -/
inductive Measure where
  | len | cap | head
  deriving DecidableEq, Repr

/-- Whether a measure is read before or after the row's step. -/
inductive When where
  | before | after
  deriving DecidableEq, Repr

/-- A term that denotes a value: the result r, an operand, a literal value,
or the value of a row of the table at operands that are terms. -/
inductive VTerm where
  | res
  | opd (i : Nat)
  | lit (v : Owned)
  | row (op : Op) (targs : List NumTy) (args : List VTerm)

/-- A term that denotes an integer. -/
inductive Term where
  | v (x : VTerm)
  | const (c : Int)
  | add (a b : Term)
  | scale (c : Int) (a : Term)
  /-- A measure of operand `i`, a window, before or after the step. -/
  | measure (i : Nat) (w : When) (m : Measure)

inductive Cmp where
  | le | lt | eq | ne
  deriving DecidableEq, Repr

/-- A relation. `dom pred targs args positive` is a domain atom: the domain
query `pred` at the type arguments and the operand values, positive or
negative [REL-1]. -/
inductive Rel where
  | cmp (a : Term) (c : Cmp) (b : Term)
  | and (p q : Rel)
  | or (p q : Rel)
  | dom (pred : Op) (targs : List NumTy) (args : List VTerm) (positive : Bool)

/-- What the relation language reads of the operation table: a row's value at
operand values, `none` outside its Domain. A domain atom is the value of its
domain query. -/
structure OpModel where
  apply : Op → List NumTy → List Owned → Option Owned

/-- The values a relation is read at: the result, the operands in order, each
window operand's content after the step (`none` for an operand that is no
window or that the step consumes), and where windows keep their measures. -/
structure Valuation where
  res : Option Owned := none
  opds : List Owned := []
  after : List (Option Owned) := []
  layout : Option WindowLayout := none

mutual
def VTerm.eval (M : OpModel) (ρ : Valuation) : VTerm → Option Owned
  | .res => ρ.res
  | .opd i => ρ.opds[i]?
  | .lit v => some v
  | .row op targs args => (VTerm.evalList M ρ args).bind (M.apply op targs)

def VTerm.evalList (M : OpModel) (ρ : Valuation) : List VTerm → Option (List Owned)
  | [] => some []
  | t :: ts =>
    match VTerm.eval M ρ t, VTerm.evalList M ρ ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

/-- A window's measure. -/
def View.measure (v : View) : Measure → Nat
  | .len => v.len
  | .cap => v.cap
  | .head => v.head

/-- Operand `i`'s window before or after the step. -/
def Valuation.view? (ρ : Valuation) (i : Nat) (w : When) : Option View :=
  match ρ.layout with
  | none => none
  | some L =>
    let content : Option Owned :=
      match w with
      | .before => ρ.opds[i]?
      | .after => (ρ.after[i]?).join
    content.bind L.view

def Term.eval? (M : OpModel) (ρ : Valuation) : Term → Option Int
  | .v x => (x.eval M ρ).bind Owned.intVal?
  | .const c => some c
  | .add a b =>
    match a.eval? M ρ, b.eval? M ρ with
    | some x, some y => some (x + y)
    | _, _ => none
  | .scale c a => (a.eval? M ρ).map (c * ·)
  | .measure i w m => (ρ.view? i w).map fun v => (v.measure m : Int)

/-- Whether a relation holds; a term with no value makes it fail. -/
def Rel.eval (M : OpModel) (ρ : Valuation) : Rel → Bool
  | .cmp a c b =>
    match a.eval? M ρ, b.eval? M ρ with
    | some x, some y =>
      match c with
      | .le => decide (x ≤ y)
      | .lt => decide (x < y)
      | .eq => x == y
      | .ne => x != y
    | _, _ => false
  | .and p q => p.eval M ρ && q.eval M ρ
  | .or p q => p.eval M ρ || q.eval M ρ
  | .dom pred targs args pos =>
    match VTerm.evalList M ρ args with
    | some vs => M.apply pred targs vs == some (Owned.bool pos)
    | none => false

def Rel.Holds (M : OpModel) (ρ : Valuation) (r : Rel) : Prop := r.eval M ρ = true

/-! Terms written as the table writes them. -/

namespace Term

def r : Term := .v .res
def a : Term := .v (.opd 0)
def b : Term := .v (.opd 1)
def k (c : Int) : Term := .const c
def sub (x y : Term) : Term := .add x (.scale (-1) y)

end Term

namespace Rel

def le (x y : Term) : Rel := .cmp x .le y
def lt (x y : Term) : Rel := .cmp x .lt y
def eq (x y : Term) : Rel := .cmp x .eq y
def ne (x y : Term) : Rel := .cmp x .ne y
def ge (x y : Term) : Rel := .cmp y .le x
/-- lo <= x <= hi. -/
def within (lo : Int) (x : Term) (hi : Int) : Rel := .and (le (.const lo) x) (le x (.const hi))

end Rel

end Kernel
