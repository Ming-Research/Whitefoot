import Whitefoot.OpTable
import Whitefoot.Permission
import Whitefoot.SiteStates

/-!
# The writes that accumulate a binding (PAR-4)

[PAR-4] lets the members of an overlap site write one cell where each write
accumulates it: by one row of the operation table that has an accumulation
identity at the cell's type, applied to the cell's old value and to a value
that reads no cell, or by one value that reads no storage. This file names the
types such a cell has, an integer type or `Bool`, the ways it is accumulated
(`CellBy`), the forms of an expression that is one operation over two atoms or a
constant, and what a member's temporary may hold of a cell (`CellValue`).

It names, too, the reference variables a function's statements use
(`isReference`), since what one leads to may be such a binding.

An accumulation of a part of a binding, and one through a reference variable, are
not read, so members that make them are refused (#2150,
`research/investigations/spec-redesign/LEAN-L12/2115.md`).
-/

namespace Kernel

/-- The type of a cell this file reads. -/
inductive CellTy where
  | int (bits : Nat) (signed : Bool)
  | bool
  deriving DecidableEq, Repr

def CellTy.ty : CellTy → Ty
  | .int b s => .int b s
  | .bool => Ty.bool

/-- The type of a cell, for a binding of an integer type or of `Bool`. -/
def cellTy? : MT → Option CellTy
  | .owned (.int b s) => some (.int b s)
  | .owned t => if t == Ty.bool then some .bool else none
  | _ => none

/-- How a write accumulates its cell: by a row of the operation table at the
cell's type, or by one marked value [PAR-4]. -/
inductive CellBy where
  | op (o : Op) (t : CellTy)
  | mark (v : Owned)
  deriving DecidableEq

/-- What the judgment compares two writes by (`AccBy`): a row's spelling with
its type, or the value's. -/
def CellBy.key : CellBy → String
  | .op o (.int b s) => s!"{o.spelling} {if s then "i" else "u"}{b}"
  | .op o .bool => s!"{o.spelling} Bool"
  | .mark (.int b s n) => s!"{n} {if s then "i" else "u"}{b}"
  | .mark (.agg _ tag _) => s!"variant {tag}"
  | .mark _ => "value"

/-- How the judgment names such a cell's accumulation. -/
def CellBy.told (h : CellBy) : AccBy :=
  match h with
  | .op _ _ => .op h.key
  | .mark _ => .mark h.key

/-- The family the machine reduces such a cell by, if the row has an
accumulation identity at the type [OP-17]. -/
def CellBy.family? : CellBy → Option Family
  | .op o t => Family.ofRow (Inventory.of []) o t.ty
  | .mark v => some (.mark v)

/-- The types a cell can have. -/
def cellTys : List CellTy :=
  .bool :: [8, 16, 32, 64].flatMap fun b => [.int b false, .int b true]

/-- Whether a row, by its key, has an accumulation identity at the cell's type,
which the key holds [OP-17]. -/
def rowHasIdentity (key : String) : Bool :=
  Op.all.any fun o => cellTys.any fun t => (CellBy.op o t).key == key && (CellBy.op o t).family?.isSome

/-- The binding an assignment writes whole, by its source name, and the
expression it writes. -/
def wholeSet? : Tree → Option (String × Tree)
  | .node "set_stmt" (.leaf _ :: .node "place" [.node "pbase" [.leaf x]] :: rest) =>
    (rest.find? (·.prod == "expr")).map (x.text, ·)
  | _ => none

/-- An expression that is one operation over two atoms: the row's spelling and
the atoms. -/
def binaryRow? (prm : RowParams) (src : Source) (e : Tree) : Option (String × Tree × Tree) :=
  match e.kids with
  | [a, .node "infix_tail" [op, b]] => some (String.join (op.tokens.map (·.text)), a, b)
  | [.node "truth_apply" (row :: rest)] =>
    match rest.filter (·.prod == "atom") with
    | [a, b] => some (String.join (row.tokens.map (·.text)), a, b)
    | _ => none
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck), callArgs ck, callTargs ck with
    | .operation row, [(_, a), (_, b)], [] => some (row, a, b)
    | _, _, _ => none
  | _ => none

/-- The value of an expression that reads no storage: a literal, or a
construction with no field. -/
def constant? (prm : RowParams) (src : Source) (e : Tree) : Option Owned :=
  match e.kids with
  | [.node "atom" [.leaf t]] => (literalValue t).toOption
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck), callArgs ck with
    | .construction tag [], [] => some (.agg false tag .nil)
    | _, _ => none
  | _ => none

/-! ## What a temporary holds of a cell -/

/-- What a binding of a member holds of one cell: nothing that depends on it,
the cell's present value, the result of a row over the present value and an
operand that does not depend on the cell, or a value that depends on it in
another way, as the present value does once the cell is written. -/
inductive CellValue where
  | clean
  | old
  | result (how : CellBy)
  | varied
  deriving DecidableEq

/-- What each binding holds of one cell, those that hold nothing of it left
out. -/
abbrev HeldState := List (String × CellValue)

/-- What the bindings hold of one cell at each position of a member. -/
abbrev HeldStates := List (SPos × HeldState)

namespace HeldState

def held (σ : HeldState) (x : String) : CellValue := (σ.lookup x).getD .clean

/-- The state once `x` is given `v`. -/
def put (σ : HeldState) (x : String) (v : CellValue) : HeldState :=
  let rest := σ.filter (·.1 != x)
  if v == .clean then rest else (x, v) :: rest

/-- The state once the cell is written. -/
def spoil (σ : HeldState) : HeldState := σ.map fun (x, _) => (x, .varied)

/-- The state where two paths arrive. -/
def meet (σ τ : HeldState) : HeldState :=
  ((σ ++ τ).map (·.1)).eraseDups.filterMap fun x =>
    let v := if σ.held x == τ.held x then σ.held x else .varied
    if v == .clean then none else some (x, v)

end HeldState

/-- A cell of a site: the binding, by its name on the machine, how the site's
members accumulate it, and the family the machine reduces it by. -/
structure SiteCell where
  root : String
  how : CellBy
  family : Family

/-! ## Reference variables -/

/-- The expressions whose value a binding statement binds: its own, or those
the conditional or match on its right side delivers [GIVE-1]. -/
def boundValues (s : Tree) : List Tree :=
  match (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun r => r.kids.find? (·.prod == "expr") with
  | some e => [e]
  | none =>
    (((valueForm? s).toList.flatMap Tree.subtrees).filter (·.prod == "give_stmt")).filterMap fun g =>
      g.kids.find? (·.prod == "expr")

/-- Whether a binding of a function is a reference variable: a reference
parameter, a `let` whose every value is a borrow or another reference variable,
the binding of an atomic statement, or an arm's binder where the match selects
through a reference [REF-1, SHARE-2, OWN-13]. `fuel` bounds the chain of `let`s.
-/
def isReference (f : SourceFn) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, r => f.refParams.contains r || (fnPositions f).any fun p =>
    match stmtAt f.body p with
    | none => false
    | some s =>
      ((bindsAfter s).any (fun x => binderName x p == r) && !(boundValues s.stmt).isEmpty &&
        (boundValues s.stmt).all fun e =>
          match e.kids with
          | [.node "atom" [.node "borrow_expr" _]] => true
          | [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]] =>
            ((scopeAt f p).lookup y.text).any fun n => isReference f fuel n
          | _ => false) ||
      ((s.stmt.prod == "atomic_stmt" ||
          ((((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr")).bind scrutineeThrough?).isSome) &&
        (List.range (blocksOf s).length).any fun k => (bindsIn s k).any fun x => binderName x (p ++ [k]) == r)

end Kernel
