import Whitefoot.OpTable
import Whitefoot.Permission
import Whitefoot.Places
import Whitefoot.SiteStates

/-!
# The writes that accumulate a cell (PAR-4)

[PAR-4] lets the members of an overlap site write one cell where each write
accumulates it: by one row of the operation table that has an accumulation
identity at the cell's type, applied to the cell's old value and to a value
that reads no cell, or by one value that reads no storage. This file names the
types such a cell has, an integer type or `Bool`, the ways it is accumulated
(`CellBy`), the forms of an expression that is one operation over two atoms or a
constant, and what a member's temporary may hold of a cell (`CellValue`).

A cell is told by the places it stands for (`CellShape`): a binding or what a
reference parameter leads to, a field or an element of one, or, where members
compute the subscript, the same part of every element. One number stands for all
the places of a shape, since [PAR-4] asks of each of them the same.

The file names, too, the reference variables a function's statements use
(`isReference`), since what one leads to may be such a cell.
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

/-! ## The places a cell stands for -/

/-- Bounds at one access, in the order of the free subscripts of the
cell. A union of these regions retains the correlations between the
subscripts of each write, without enumerating the elements. -/
abbrev KeyRegion := List Itv

namespace KeyRegion

def admits : KeyRegion → List Nat → Bool
  | [], [] => true
  | b :: bs, n :: ns => b.mem n && admits bs ns
  | _, _ => false

def includes : KeyRegion → KeyRegion → Bool
  | [], [] => true
  | b :: bs, a :: as => a.within b.lo b.hi && includes bs as
  | _, _ => false

def apart : KeyRegion → KeyRegion → Bool
  | b :: bs, a :: as => decide (b.hi < a.lo ∨ a.hi < b.lo) || apart bs as
  | _, _ => false

theorem covered {bs as : KeyRegion} {ns : List Nat} (sub : includes bs as = true)
    (hit : admits as ns = true) : admits bs ns = true := by
  induction bs generalizing as ns with
  | nil =>
    cases as with
    | nil => exact hit
    | cons => cases sub
  | cons b bs ih =>
    cases as with
    | nil => cases sub
    | cons a as =>
      cases ns with
      | nil => cases hit
      | cons n ns =>
        simp only [includes, admits, Bool.and_eq_true] at sub hit ⊢
        refine ⟨?_, ih sub.2 hit.2⟩
        have h := sub.1
        have k := hit.1
        simp only [Itv.within, Itv.mem, Bool.and_eq_true, decide_eq_true_eq] at h k ⊢
        omega

theorem excluded {bs as : KeyRegion} {ns : List Nat} (sep : apart bs as = true)
    (hit : admits as ns = true) : admits bs ns = false := by
  induction bs generalizing as ns with
  | nil => cases sep
  | cons b bs ih =>
    cases as with
    | nil => cases sep
    | cons a as =>
      cases ns with
      | nil => cases hit
      | cons n ns =>
        simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at sep
        simp only [admits, Bool.and_eq_true] at hit
        rw [admits]
        rcases sep with h | h
        · have k := hit.1
          have miss : b.mem n = false := by
            simp only [Itv.mem, Bool.and_eq_true, decide_eq_true_eq] at k
            simp only [Itv.mem, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          rw [miss, Bool.false_and]
        · rw [ih h hit.2, Bool.and_false]

end KeyRegion

/-- The places a cell stands for: those below a root by steps of these forms,
of a type a cell can have. -/
structure CellShape where
  root : SRoot
  steps : List CellStep := []
  ty : Option CellTy := none
  keys : Option (List KeyRegion) := none
  deriving DecidableEq, Repr

namespace CellShape

/-- This predicate is also the selection used by the machine, on the
coordinates of the free steps only. -/
def only (s : CellShape) (ns : List Nat) : Bool :=
  s.keys.all fun regions => regions.any fun r => KeyRegion.admits r ns

def containsKeys (s : CellShape) (a : KeyRegion) : Bool :=
  s.keys.all fun regions => regions.any fun r => KeyRegion.includes r a

def excludesKeys (s : CellShape) (a : KeyRegion) : Bool :=
  s.keys.any fun regions => regions.all fun r => KeyRegion.apart r a

theorem only_of_contains {s : CellShape} {a : KeyRegion} {ns : List Nat}
    (sub : s.containsKeys a = true) (hit : KeyRegion.admits a ns = true) :
    s.only ns = true := by
  unfold containsKeys at sub
  unfold only
  cases e : s.keys with
  | none => rfl
  | some rs =>
    rw [e, Option.all_some] at sub
    rw [Option.all_some]
    obtain ⟨r, mem, h⟩ := List.any_eq_true.mp sub
    exact List.any_eq_true.mpr ⟨r, mem, KeyRegion.covered h hit⟩

theorem not_only_of_excludes {s : CellShape} {a : KeyRegion} {ns : List Nat}
    (sep : s.excludesKeys a = true) (hit : KeyRegion.admits a ns = true) :
    s.only ns = false := by
  unfold excludesKeys at sep
  unfold only
  cases e : s.keys with
  | none => rw [e] at sep; cases sep
  | some rs =>
    rw [e, Option.any_some] at sep
    rw [Option.all_some]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨r, mem, h⟩ := List.any_eq_true.mp h
    have miss := KeyRegion.excluded (bs := r) (List.all_eq_true.mp sep r mem) hit
    rw [miss] at h
    cases h

/-- Whether a place of one shape may lie in, or hold, a place of the other. -/
def meets (s t : CellShape) : Bool := s.root == t.root && (s.steps.zip t.steps).all fun x => x.1.meets x.2

/-- Whether every place of the second shape is one of the first. -/
def covers (s t : CellShape) : Bool :=
  s.root == t.root && s.steps.length == t.steps.length && (s.steps.zip t.steps).all fun x => x.1.covers x.2

/-- A shape that covers two of as many steps that meet. -/
def join (s t : CellShape) : CellShape := { s with steps := (s.steps.zip t.steps).map fun x => x.1.join x.2 }

/-- Whether the shape is one whole binding. -/
def isBinding (s : CellShape) : Bool :=
  s.steps.isEmpty && match s.root with
    | .binding _ => true
    | _ => false

/-- A list of shapes with one more, each that meets it joined with it. -/
def add (s : CellShape) : List CellShape → List CellShape
  | [] => [s]
  | t :: rest => if t.steps.length == s.steps.length && t.meets s then add (t.join s) rest else t :: add s rest

/-- The shapes that meet no later one of the list. -/
def apart : List CellShape → List CellShape
  | [] => []
  | s :: rest => if rest.any s.meets then apart rest else s :: apart rest

/-- Shapes no two of which meet that cover the ones given, as many of them as
have a type. A join may meet a shape that its parts did not, so the list is gone
through once for each. -/
def joined (shapes : List CellShape) : List CellShape :=
  apart ((List.range shapes.length).foldl (fun l _ => l.foldl (fun acc s => add s acc) []) shapes)

end CellShape

/-- The shape of a part of what a reference parameter leads to. -/
def ParamPart.shape (x : ParamPart) : CellShape := { root := .refParam x.param, steps := x.steps }

/-! ## What a temporary holds of a cell -/

/-- Where a reference variable keeps an offset its formation captured: the
slot of its place that `after` more path components follow, or, of a run, the
first of its elements or the one after its last. -/
inductive HeldPart where
  | slot (after : Nat)
  | first
  | stop
  deriving DecidableEq, Repr

/-- What an element's offset, or an end of a range, is: a literal; the value the binding `root` holds
where the statement at `here` begins; or, of a reference variable `holder` that
the member finds formed, the value `root` had where the statement at `formed`
formed it, which the variable keeps in its part `part` [REF-1]. An offset among
the elements of a run is counted in the run that the variable `within` holds. -/
inductive SiteOffset where
  | lit (n : Nat)
  | value (root : String) (here : SPos)
  | captured (root : String) (formed : SPos) (holder : String) (part : HeldPart)
    (within : Option String)
  deriving DecidableEq, Repr

/-- Whether the member's own run reads an offset; a literal and a captured one
are what they are at its launch. -/
def SiteOffset.isRead : SiteOffset → Bool
  | .value .. => true
  | _ => false

/-- An offset without the statement that evaluates it: two of one binding are
equal where nothing gave the binding another value between the two. -/
def SiteOffset.still : SiteOffset → SiteOffset
  | .lit n => .lit n
  | o@(.captured ..) => o
  | .value r _ => .value r []

/-- Whether an offset is the value of one of these bindings. -/
def SiteOffset.isOf (names : List String) : SiteOffset → Bool
  | .lit _ | .captured .. => false
  | .value r _ => names.contains r

/-- What a binding of a member holds of one cell: nothing that depends on it,
the present value of the cell's place at the offsets `at_`, the result of a row
over that value and an operand that does not depend on the cell, or a value that
depends on it in another way, as the present value does once the cell is
written or an offset has another value. -/
inductive CellValue where
  | clean
  | old (at_ : List SiteOffset)
  | result (how : CellBy) (at_ : List SiteOffset)
  | varied
  deriving DecidableEq

/-- The offsets of the place whose value it depends on. -/
def CellValue.offsets : CellValue → List SiteOffset
  | .old at_ | .result _ at_ => at_
  | _ => []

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

/-- The state once these bindings have another value: what was read of a place
that one of them selects is no longer that place's by its written offsets. -/
def moved (σ : HeldState) (names : List String) : HeldState :=
  σ.map fun (x, v) => (x, if v.offsets.any (·.isOf names) then .varied else v)

/-- The state where two paths arrive. -/
def meet (σ τ : HeldState) : HeldState :=
  ((σ ++ τ).map (·.1)).eraseDups.filterMap fun x =>
    let v := if σ.held x == τ.held x then σ.held x else .varied
    if v == .clean then none else some (x, v)

end HeldState

/-- A cell of a site: the places it stands for, their root a binding by its name
on the machine, how the site's members accumulate it, and the family the machine
reduces it by. -/
structure SiteCell where
  shape : CellShape
  how : CellBy
  family : Family

/-- The name of the binding or the parameter a cell's places lie below. -/
def SiteCell.root (c : SiteCell) : String :=
  match c.shape.root with
  | .binding x | .refParam x | .constant x | .state x => x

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
