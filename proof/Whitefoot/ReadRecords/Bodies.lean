module

public import Whitefoot.ReadRecords.Exprs
public import Whitefoot.ReadRecords.Clauses

/-!
# The statements of a body (GRAM-4)

A statement that opens blocks numbers them: one count runs over a function's
body, and a statement takes the numbers of its blocks before the statements
inside them do. A conditional takes two, its `else` block's too when it writes
none. A value initializer takes one for the block its deliveries leave.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (StmtW StmtKind ArmW ArmHead ExprW)

/-- The statements of some nodes, the first block number they leave, and what
was met. -/
structure Block where
  stmts : List StmtW := []
  next : Nat
  met : Met := {}
  deriving Inhabited

/-- A statement before those of its blocks, or nothing where a part of it has
no value. -/
def Block.after (kind : Option StmtKind) (scope : List Nat) (n : Tree) (w : Where) (met : Met)
    (b : Block) : Block :=
  { b with stmts := ((kind.map fun k => ({ scope, kind := k, site := nodeSpan w.file n } : StmtW)).toList) ++ b.stmts,
           met := met ++ b.met }

def Block.unread (w : Where) (n : Tree) (k : Nat) : Block := { next := k, met := unreadNode w n }

/-! ## Statements without blocks -/

/-- A field and its binder. -/
def readFieldBind (w : Where) (n : Tree) : Got (Option (String × String)) :=
  match leaves n with
  | [f, _, x] => (some (f.text, x.text), {})
  | _ => missing w n

/-- A destructuring's or an arm's pairs of a field and its binder. -/
def fieldBinds (w : Where) (n : Tree) : Got (List (String × String)) :=
  gather (readFieldBind w) (((child? n "fieldbind_list").map (children · "fieldbind")).getD [])

/-- A LABEL's name, without its `@`. -/
def labelOf (n : Tree) : Option String := (leaf? n .label).map fun t => charsText (t.text.toList.drop 1)

/-- The first of a list of children that one of some productions gives. -/
def childOf (n : Tree) (ps : List String) : Option Tree := n.kids.find? fun k => ps.contains k.prod

/-- The names of the struct a `let_stmt` takes apart. -/
def structNames (n : Tree) : List Tok :=
  match child? n "type_path" with
  | some q => pathNames (leaves q)
  | none => (leaf? n .typeid).toList

/-- A `let_stmt` whose initializer is no value block. -/
def readLet (w : Where) (n : Tree) : Got (Option StmtKind) :=
  match child? n "call", child? n "place", childOf n ["ordinary_let_rhs", "propagate_let_rhs"] with
  | some c, _, _ =>
    let r := readCall w c
    (r.1.map (.letList (((leaves n).filter (satisfies · .ident)).map (·.text))), r.2)
  | none, some p, _ =>
    let names := structNames n
    let q := pathOf names
    let site := spanOf w.file names
    let src := readPlace w p
    let bs := fieldBinds w n
    (some (.letDestr q [] bs.1 (writes n "..") src.1 (writes n "move")),
      pathUse w .typeName q site ++
      { roots := [{ cls := .destructuring, head := some { tok := .name q 0, sites := { argument := site } } }] } ++ bs.2 ++ src.2)
  | none, none, some r =>
    match leaf? n .ident with
    | some x =>
      let e := exprOf w r
      (e.1.map (if r.prod == "ordinary_let_rhs" then .letE x.text else .letProp x.text), e.2)
    | none => missing w n
  | none, none, none => missing w n

/-- A statement that opens no block and holds no proof. Whether the root an
assignment writes is live is a judgment of chapter 7 on the statement's
state, so the record says that it is, and the assignment stands. -/
def readSimple (w : Where) (n : Tree) : Got (Option StmtKind) :=
  if n.prod == "let_stmt" then readLet w n
  else if n.prod == "set_stmt" then
    match child? n "place" with
    | some p =>
      let t := readPlace w p
      let e := exprOf w n
      (e.1.map (.assign t.1 · true), t.2 ++ e.2)
    | none => missing w n
  else if n.prod == "expr_stmt" then
    match child? n "call" with
    | some c => let r := readCall w c; (r.1.map .call, r.2)
    | none => missing w n
  else if n.prod == "return_stmt" then
    let es := gather (readExpr w) (children n "expr")
    (some (.ret es.1), es.2)
  else if n.prod == "give_stmt" then let e := exprOf w n; (e.1.map .give, e.2)
  else if n.prod == "break_stmt" then (some (.brk (labelOf n)), {})
  else if n.prod == "continue_stmt" then (some (.cont (labelOf n)), {})
  else missing w n

/-! ## Proofs -/

/-- The entry formers a tree writes. The `pbase` ends before any suffix of its
place. -/
def entrySites (f : Modules.FileId) : Nat → Tree → List Modules.Site
  | 0, _ => []
  | fuel + 1, n =>
    let here := if n.prod == "pbase" && writes n "entry" then [nodeSpan f n] else []
    here ++ n.kids.flatMap (entrySites f fuel)

def entryReports (w : Where) (n : Tree) : Met :=
  { unread := (entrySites w.file (steps n) n).map fun site => { site, form := .entryPlace } }

/-- The paths a proof form writes. The proof itself is read from the parse
tree by the judgments of chapters 8 and 10, and the record keeps the uses its
names make [MOD-5]: an invariant's and those of its certificate's steps. None
of these forms is a postcondition, so an entry former in one is reported
[REL-5 condition 2, MSR-3]. -/
def readProof (w : Where) (n : Tree) : Met :=
  (if n.prod == "apart_clause" then readUses { w with role := .certificateStep } n
  else if n.prod == "proof_use" then readUses { w with role := .certificateStep } n
  else if n.prod == "invariant_stmt" then
    Met.join (n.kids.map fun k =>
      readUses { w with role := if k.prod == "proof_use" then .certificateStep else .invariant } k)
  else readUses { w with role := .invariant } n) ++ entryReports w n

/-- The proof forms a loop's header writes. -/
def headerProofs (w : Where) (n : Tree) : Met :=
  Met.join ((n.kids.filter fun k => ["header_invariant", "apart_clause"].contains k.prod).map (readProof w))

/-! ## Statements with blocks -/

/-- Each identifier directly under atomic_stmt belongs to a handle.
The optional guard is an expression node, separate from the places. -/
def atomicHeader (w : Where) (n : Tree) (k : Nat) : Got (Option StmtKind) :=
  let names := (leaves n).filter (satisfies · .ident)
  let ps := children n "place"
  let hs := (names.zip ps).map fun (x, p) =>
    ({ name := x.text, site := tokSpan w.file x, source := (readPlace w p).1 } : Modules.HandleW)
  (some (.atomicS hs k), Met.join (ps.map fun p => (readPlace w p).2))

def withGuard (w : Where) (n : Tree) (scope : List Nat) (inside : Block) : Block :=
  match child? n "expr" with
  | none => inside
  | some g =>
    let e := readExpr w g
    inside.after (e.1.map .guardS) scope g w e.2

/-- The statements a conditional writes before its `else` and after it. -/
def branches (n : Tree) : List Tree × List Tree :=
  let isElse := fun k : Tree => match k with
    | .leaf t => t.text == "else"
    | .node .. => false
  let first := n.kids.takeWhile (!isElse ·)
  (first.filter (·.prod == "stmt"), (n.kids.drop first.length).filter (·.prod == "stmt"))

/-- An arm's head: a variant's, a literal, a const's name or `else`. -/
def armHead (w : Where) (n : Tree) : Got (Option ArmHead) :=
  match leaf? n .typeid, leaf? n .literal, leaf? n .ident with
  | some v, _, _ => let bs := fieldBinds w n; (some (.variant v.text bs.1 (writes n "..")), bs.2)
  | none, some t, _ => let (text, suffix) := literalParts t; (some (.lit text suffix), {})
  | none, none, some x => (some (.name x.text), {})
  | none, none, none => if writes n "else" then (some .otherwise, {}) else missing w n

/-- An arm's head with the arm's span. -/
def readHead (w : Where) (n : Tree) : Got (Option (ArmHead × Modules.Site)) :=
  let h := armHead w n
  (h.1.map (·, nodeSpan w.file n), h.2)

/-- A counted loop, `inner` being its block: its label, its binder and its two
bounds. -/
def readCounted (w : Where) (n : Tree) (inner : Nat) : Got (Option StmtKind) :=
  match child? n "for_binding" with
  | some b =>
    match leaf? b .ident, children b "atom" with
    | some x, [lo, hi] =>
      let lo := readAtom w lo
      let hi := readAtom w hi
      ((lo.1.bind fun lo => hi.1.map fun hi => .forLoop (labelOf n) x.text lo hi inner), lo.2 ++ hi.2)
    | _, _ => missing w b
  | none => missing w n

mutual
/-- The statements of a list of `stmt` nodes of one block. -/
def blockAt : Nat → Where → List Nat → Nat → List Tree → Block
  | 0, _, _, k, [] => { next := k }
  | 0, w, _, k, n :: _ => .unread w n k
  | fuel + 1, w, scope, k, ns =>
    ns.foldl (init := { next := k }) fun b n =>
      let r := stmtAt fuel w scope b.next n
      { stmts := b.stmts ++ r.stmts, next := r.next, met := b.met ++ r.met }

/-- A `stmt`. An `invariant` statement leaves none in the record. -/
def stmtAt : Nat → Where → List Nat → Nat → Tree → Block
  | 0, w, _, k, n => .unread w n k
  | fuel + 1, w, scope, k, s =>
    match s.kids with
    | [n] =>
      if n.prod == "if_stmt" then condAt fuel w scope k n
      else if n.prod == "match_stmt" then matchAt fuel w scope k n
      else if n.prod == "loop_stmt" then
        (blockAt fuel w (scope ++ [k]) (k + 1) (children n "stmt")).after (some (.loop (labelOf n) k)) scope n w
          (headerProofs w n)
      else if n.prod == "for_stmt" then
        let bounds := readCounted w n k
        (blockAt fuel w (scope ++ [k]) (k + 1) (children n "stmt")).after bounds.1 scope n w
          (bounds.2 ++ headerProofs w n)
      else if n.prod == "invariant_stmt" then { next := k, met := readProof w n }
      else if n.prod == "atomic_stmt" then
        let a := atomicHeader w n k
        let inner := scope ++ [k]
        (withGuard w n inner (blockAt fuel w inner (k + 1) (children n "stmt"))).after a.1 scope n w a.2
      else
        match childOf n ["value_if", "value_match"], leaf? n .ident with
        | some v, some x =>
          let inner := if v.prod == "value_if" then condAt fuel w (scope ++ [k]) (k + 1) v
            else matchAt fuel w (scope ++ [k]) (k + 1) v
          inner.after (some (.letValue x.text k)) scope n w {}
        | _, _ => let r := readSimple w n; ({ next := k } : Block).after r.1 scope n w r.2
    | _ => .unread w s k

/-- An `if_stmt` or a `value_if`. One after `else` is a statement of the
`else` block. -/
def condAt : Nat → Where → List Nat → Nat → Tree → Block
  | 0, w, _, k, n => .unread w n k
  | fuel + 1, w, scope, k, n =>
    let e := exprOf w n
    let (first, second) := branches n
    let a := blockAt fuel w (scope ++ [k]) (k + 2) first
    let b := match child? n n.prod with
      | some c => condAt fuel w (scope ++ [k + 1]) a.next c
      | none => blockAt fuel w (scope ++ [k + 1]) a.next second
    ({ stmts := a.stmts ++ b.stmts, next := b.next, met := a.met ++ b.met } : Block).after
      (e.1.map (.ifS · k (k + 1))) scope n w e.2

/-- A `match_stmt` or a `value_match`. -/
def matchAt : Nat → Where → List Nat → Nat → Tree → Block
  | 0, w, _, k, n => .unread w n k
  | fuel + 1, w, scope, k, n =>
    let e := exprOf w n
    let arms := Modules.indexed (children n "arm")
    let heads := gather (readHead w) (arms.map (·.2))
    let read : List ArmW := (Modules.indexed heads.1).map fun (i, h, site) => { head := h, inner := k + i, site }
    let inside := arms.foldl (init := ({ next := k + arms.length } : Block)) fun b (i, a) =>
      let r := blockAt fuel w (scope ++ [k + i]) b.next (children a "stmt")
      { stmts := b.stmts ++ r.stmts, next := r.next, met := b.met ++ r.met }
    inside.after (e.1.map (.matchS · read)) scope n w (e.2 ++ heads.2)
end

/-- The statements of a `fn_decl`'s body. -/
def readBody (w : Where) (n : Tree) : List StmtW × Met :=
  let b := blockAt (steps n) w [] 0 (children n "stmt")
  (b.stmts, b.met)

end Kernel.ReadRecords
