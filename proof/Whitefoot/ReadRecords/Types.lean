module

public import Whitefoot.ReadRecords.Core
public import Whitefoot.TypeShapes

/-!
# Written types, type arguments and callees (GRAM-3, GRAM-5, CONST-1)

A type is read into prefix order with the span of each of its tokens. A
function argument writes a callee, and a callee's group application writes
arguments again, so the two are read together.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (Site Use Role WTok ArgumentSites CTerm ConstW TyW)

/-! ## Const arguments [CONST-1] -/

def constTerm (t : Tok) : CTerm :=
  if satisfies t .digits then .num (decimalOf t.text.toList) else .name t.text

/-- An operator's bare spelling, its one character, and its mode word. -/
def operatorParts (s : String) : String × String :=
  match s.toList with
  | c :: cs => (charsText [c], charsText cs)
  | [] => ("", "")

/-- A `const`: a term, or an operation over two. -/
def constItem (w : Where) (n : Tree) : Got (List Spelled) :=
  let name (t : Tok) : Met := if satisfies t .digits then {} else nameUse w .value t
  let at_ (t : Tok) : Option Site := some (tokSpan w.file t)
  match leaves n, (child? n "infix_op").bind (leaves · |>.head?) with
  | [a], none =>
    ([{ tok := .const { left := constTerm a }, sites := { argument := nodeSpan w.file n, left := at_ a } }], name a)
  | [a, b], some o =>
    let (op, mode) := operatorParts o.text
    ([{ tok := .const { left := constTerm a, op := some (op, mode, constTerm b) },
        sites := { argument := nodeSpan w.file n, left := at_ a, right := at_ b, operator := at_ o } }], name a ++ name b)
  | _, _ => ([], unreadNode w n)

/-! ## The names of a callee [GRAM-5] -/

/-- A callee's parts: the names of its path before a group's or type's own
name, or all of them for an ordinary function; the `pack_use` with that name
and its arguments; and the member or variant after it. -/
structure CalleeParts where
  names : List Tok := []
  pack : Option Tree := none
  member : Option Tok := none
  deriving Inhabited

/-- The parts of a `callee` or `callee_path`, whose tail is a `callee_path`
again. -/
def calleeParts : Nat → Tree → CalleeParts
  | 0, _ => {}
  | fuel + 1, n =>
    let own := pathNames (leaves n)
    match child? n "pack_use" with
    | some k => { pack := some k, member := own.head? }
    | none =>
      match child? n "callee_path" with
      | some rest => let r := calleeParts fuel rest; { r with names := own ++ r.names }
      | none => { names := own }

def partsOf (n : Tree) : CalleeParts := calleeParts (n.tokens.length + 1) n

/-- The name a `pack_use` writes before its arguments. -/
def packName (k : Tree) : List Tok := (leaf? k .typeid).toList

/-- The names of the path through a group's or type's own name. -/
def CalleeParts.path (c : CalleeParts) : List Tok := c.names ++ (c.pack.map packName).getD []

/-- The names with the member too. -/
def CalleeParts.whole (c : CalleeParts) : List Tok := c.path ++ c.member.toList

/-- The path a callee looks up at module level, in its domain: a group or a
type by its own name, and a function by the complete path. A function argument
and a binding's entry (`argument`) name a function wherever they write no
member, so a type's name there is looked up as one [FN-3]. -/
def CalleeParts.lookup (w : Where) (c : CalleeParts) (argument : Bool := false) : Met :=
  pathUse w (if (if argument then c.member.isSome else c.pack.isSome) then .typeName else .callable)
    (pathOf c.path) (spanOf w.file c.path)

/-- The span of a group's application: its path and its arguments. -/
def CalleeParts.applied (w : Where) (c : CalleeParts) : Site :=
  spanOf w.file (c.names ++ (c.pack.map Tree.tokens).getD [])

/-! ## Types -/

/-- The fixed atoms of `type` that name a primitive type [TYPE-1]. -/
def primToken (t : Tok) : Bool := (primTy t.text).isSome

/-- An application's prefix stream: its head with the count of its arguments,
then each argument. -/
def applied (head : Nat → WTok) (site : Site) (args : List (List Spelled)) : List Spelled :=
  { tok := head args.length, sites := { argument := site } } :: args.flatten

mutual
/-- A `type`, an `rtype` or a `targ` in prefix order. -/
def typeAt : Nat → Where → Tree → Got (List Spelled)
  | 0, w, n => ([], unreadNode w n)
  | fuel + 1, w, n =>
    if n.prod == "type" then
      let args := targsAt fuel w (child? n "targs")
      match child? n "type_path" with
      | some p =>
        let names := pathNames (leaves p)
        (applied (WTok.name (pathOf names)) (nodeSpan w.file n) args.1,
          pathUse w .typeName (pathOf names) (nodeSpan w.file p) ++ args.2)
      | none =>
        match leaves n with
        | [t] =>
          if satisfies t .typeid then 
            (applied (WTok.name (pathOf [t])) (nodeSpan w.file n) args.1, nameUse w .typeName t ++ args.2)
          else if primToken t then ([{ tok := .prim t.text, sites := { argument := nodeSpan w.file n } }], {})
          else ([], unreadNode w n)
        | _ => ([], unreadNode w n)
    else if n.prod == "const" then constItem w n
    else if n.prod == "function_arg" then
      match child? n "callee" with
      | some c =>
        let parts := partsOf c
        let own := targsAt fuel w (parts.pack.bind (child? · "targs"))
        let args := targsAt fuel w (child? n "targs")
        ({ tok := .fnArg (pathOf parts.whole) args.1.length own.1.length,
           sites := { argument := nodeSpan w.file n },
           qualifier := if parts.member.isSome then some (parts.applied w) else none } ::
            (own.1.flatten ++ args.1.flatten),
          parts.lookup w true ++ own.2 ++ args.2)
      | none => ([], unreadNode w n)
    else if n.prod == "rtype" || n.prod == "targ" then
      match n.kids with
      | [k] => typeAt fuel w k
      | _ => ([], unreadNode w n)
    else ([], unreadNode w n)

/-- The arguments of an optional `targs`, each apart. -/
def targsAt : Nat → Where → Option Tree → Got (List (List Spelled))
  | 0, _, none => ([], {})
  | 0, w, some n => ([], unreadNode w n)
  | _ + 1, _, none => ([], {})
  | fuel + 1, w, some n =>
    let rs := (children n "targ").map (typeAt fuel w)
    (rs.map (·.1), Met.join (rs.map (·.2)))
end

/-- Enough steps for a node: each step enters a child, or a list of them. -/
def steps (n : Tree) : Nat := 2 * n.size + 2

def readType (w : Where) (n : Tree) : Got (List Spelled) := typeAt (steps n) w n

def readTargs (w : Where) : Option Tree → Got (List (List Spelled))
  | none => ([], {})
  | some n => targsAt (steps n) w (some n)

/-- The type among a node's children. -/
def typeOf (w : Where) (n : Tree) (p : String := "type") : Got (List Spelled) :=
  match child? n p with
  | some t => readType w t
  | none => ([], unreadNode w n)

/-! ## Callees -/

/-- A callee as a call and a binding's entry read it. -/
structure CalleeRead where
  parts : CalleeParts := {}
  bare : List (List Spelled) := []
  deriving Inhabited

def readCallee (w : Where) (n : Tree) (argument : Bool := false) : Got (Option CalleeRead) :=
  match child? n "callee" with
  | some c =>
    let parts := partsOf c
    let bare := readTargs w (parts.pack.bind (child? · "targs"))
    (some { parts, bare := bare.1 }, parts.lookup w argument ++ bare.2)
  | none => missing w n

end Kernel.ReadRecords
