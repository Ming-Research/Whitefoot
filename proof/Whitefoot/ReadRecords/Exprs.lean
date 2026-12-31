module

public import Whitefoot.ReadRecords.Types
public import Whitefoot.Literals

/-!
# Atoms, places, expressions and calls of a body (GRAM-5)
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (Site TyW PStep PlaceW AtomW CallW ExprW)

/-! ## Literals [FORM-5] -/

/-- A literal's text before its suffix and the suffix as a written type,
empty for the unit literal. -/
def literalParts (t : Tok) : String × TyW :=
  match t.shape with
  | .num | .chr =>
    match splitSuffix t.text.toList with
    | some (body, suffix) =>
      (charsText body, if (primTy suffix).isSome then [.prim suffix] else [.name ⟨.here, [suffix]⟩ 0])
    | none => (t.text, [])
  | _ => (t.text, [])

def literalAtom (w : Where) (t : Tok) : AtomW :=
  let (text, suffix) := literalParts t
  .lit text suffix (tokSpan w.file t)

/-! ## Places and atoms -/

mutual
/-- An `atom`: a literal, a read, a `move` or a borrow. -/
def atomAt : Nat → Where → Tree → Got (Option AtomW)
  | 0, w, n => missing w n
  | fuel + 1, w, n =>
    match leaf? n .literal, child? n "borrow_expr", child? n "place" with
    | some t, _, _ => (some (literalAtom w t), {})
    | none, some b, _ =>
      match child? b "place" with
      | some p => let r := placeAt fuel w p; (some (.borrow r.1), r.2)
      | none => missing w n
    | none, none, some p =>
      let r := placeAt fuel w p
      (some (if writes n "move" then .move r.1 else .read r.1), r.2)
    | none, none, none => missing w n

/-- A `place`: its base and its steps. The entry former stands only in a
postcondition [MSR-3], and a place of the view has no base for it: its name
and all the steps after it are read, and the form is reported. -/
def placeAt : Nat → Where → Tree → PlaceW × Met
  | 0, w, n => ({ base := "", site := nodeSpan w.file n }, unreadNode w n)
  | fuel + 1, w, n =>
    let site := nodeSpan w.file n
    let outer := gather (stepAt fuel w) (children n "psuffix")
    match child? n "pbase" with
    | some b =>
      match leaf? b .ident with
      | some x =>
        if writes b "entry" then
          let inner := gather (stepAt fuel w) (children b "psuffix")
          let form : Met := { unread := [{ site := nodeSpan w.file b, form := .entryPlace }] }
          ({ base := x.text, steps := inner.1 ++ outer.1, site }, form ++ inner.2 ++ outer.2)
        else ({ base := x.text, steps := outer.1, site }, outer.2)
      | none => ({ base := "", steps := outer.1, site }, unreadNode w b ++ outer.2)
    | none => ({ base := "", steps := outer.1, site }, unreadNode w n ++ outer.2)

/-- A `psuffix`: a field, a payload step, a subscript or a range, or the
referent step. -/
def stepAt : Nat → Where → Tree → Got (Option PStep)
  | 0, w, n => missing w n
  | fuel + 1, w, n =>
    match child? n "atom" with
    | some a =>
      let lo := atomAt fuel w a
      match lo.1, child? n "range_tail" with
      | some x, none => (some (.index x), lo.2)
      | some x, some t =>
        match child? t "atom" with
        | some b =>
          let hi := atomAt fuel w b
          (hi.1.map (.range x), lo.2 ++ hi.2)
        | none => missing w n
      | none, _ => (none, lo.2)
    | none =>
      match leaf? n .ident, leaf? n .typeid with
      | some x, some v => (some (.payload v.text x.text), {})
      | some x, none => (some (.field x.text), {})
      | none, _ => if writes n "^" then (some .referent, {}) else missing w n
end

def readAtom (w : Where) (n : Tree) : Got (Option AtomW) := atomAt (steps n) w n

def readPlace (w : Where) (n : Tree) : PlaceW × Met := placeAt (steps n) w n

/-! ## Calls -/

/-- A `fieldinit`: the parameter or field it names and its atom. -/
def readInit (w : Where) (n : Tree) : Got (Option (String × AtomW)) :=
  match leaf? n .ident, child? n "atom" with
  | some x, some a => let r := readAtom w a; (r.1.map (x.text, ·), r.2)
  | _, _ => missing w n

/-- A call's arguments, each atom of an atom list with an empty name. -/
def readArguments (w : Where) (n : Tree) : Got (List (String × AtomW)) :=
  match child? n "atom_list", child? n "fieldinit_list" with
  | some l, _ => gather (fun a => let r := readAtom w a; (r.1.map ("", ·), r.2)) (children l "atom")
  | none, some l => gather (readInit w) (children l "fieldinit")
  | none, none => ([], {})

/-- The two roots of a call's type arguments. The head of the arguments
after `::` is the callee with them, and that of the arguments of a type's own
name is that application. -/
def callRoots (w : Where) (c : CalleeRead) (args : List (List Spelled)) (list : Option Tree)
    (callee : Tree) : List TypeRoot :=
  let q := pathOf c.parts.path
  let whole := spanOf w.file (callee.tokens ++ (list.map Tree.tokens).getD [])
  [{ cls := .call, head := some { tok := .fnArg q args.length, sites := { argument := whole } }, items := args.flatten },
   { cls := .call, head := some { tok := .name q c.bare.length, sites := { argument := c.parts.applied w } },
     items := c.bare.flatten }]

/-- A `call`. A `musttail` call is read as the call it writes: chapter 7
reads the marker from the parse tree [FN-10]. The view has no place for
`spawn`, which is reported. -/
def readCall (w : Where) (n : Tree) : Got (Option CallW) :=
  let head := readCallee w n
  match head.1, child? n "callee" with
  | some c, some k =>
    let list := child? n "targs"
    let targs := readTargs w list
    let args := readArguments w n
    let q := pathOf c.parts.path
    let start : Met := if writes n "spawn" then
        { unread := [{ site := nodeSpan w.file n, form := .spawnCall }] } else {}
    (some {
        callee := q, bare := c.bare.map spelledToks, member := c.parts.member.map (·.text),
        targs := targs.1.map spelledToks, args := args.1,
        calleeSite := if c.bare.isEmpty && targs.1.isEmpty && q.single?.isSome then
          some (spanOf w.file c.parts.path) else none,
        site := nodeSpan w.file n },
      start ++ head.2 ++ targs.2 ++ { roots := callRoots w c targs.1 list k } ++ args.2)
  | _, _ => (none, head.2 ++ if head.1.isSome then unreadNode w n else {})

/-- A `truth_apply`: a call of the operation its fixed word names. -/
def readTruth (w : Where) (n : Tree) : Got (Option CallW) :=
  match (child? n "truth_row").bind (leaves · |>.head?) with
  | some r =>
    let args := gather (fun a => let r := readAtom w a; (r.1.map ("", ·), r.2)) (children n "atom")
    (some { callee := ⟨.here, [r.text]⟩, args := args.1, calleeSite := some (tokSpan w.file r),
            site := nodeSpan w.file n },
      { roots := [{ cls := .call }, { cls := .call }] } ++ args.2)
  | none => missing w n

/-! ## Expressions -/

/-- The operator an `infix_tail` writes. -/
def infixOperator (n : Tree) : Option Tok :=
  ((child? n "infix_op").or (child? n "compare_op")).bind (leaves · |>.head?)

/-- An `expr`: a call, a truth application, or an atom with an optional
infix operation. -/
def readExpr (w : Where) (n : Tree) : Got (Option ExprW) :=
  match child? n "call", child? n "truth_apply", child? n "atom" with
  | some c, _, _ => let r := readCall w c; (r.1.map .call, r.2)
  | none, some c, _ => let r := readTruth w c; (r.1.map .call, r.2)
  | none, none, some a =>
    let l := readAtom w a
    match child? n "infix_tail" with
    | none => (l.1.map .atom, l.2)
    | some t =>
      match infixOperator t, child? t "atom" with
      | some op, some b =>
        let r := readAtom w b
        ((l.1.bind fun x => r.1.map fun y => .infix op.text x y (nodeSpan w.file n)), l.2 ++ r.2)
      | _, _ => missing w n
  | none, none, none => missing w n

/-- The expression among a node's children. -/
def exprOf (w : Where) (n : Tree) : Got (Option ExprW) :=
  match child? n "expr" with
  | some e => readExpr w e
  | none => missing w n

end Kernel.ReadRecords
