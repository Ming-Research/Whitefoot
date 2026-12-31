module

public import Whitefoot.Front

/-!
# The canonical rendering (FORM-2)

A record's derivation forest renders to exactly one byte sequence: its
terminals' exact bytes, separated by gaps that the layout table fixes. The
rendering is computed as a list of pieces, each a terminal with the
production whose node holds it and, when a line boundary comes before it,
the depth of its line and whether an empty line comes first; the gap between
two terminals on one line follows from the attachment sets and the
table's Spacing cells.
-/

@[expose] public section


namespace Kernel

-- spec FORM-2 78f6ebc6c3815049
-- spec FORM-2 953d76235c5d08e6
-- spec FORM-2 d021e054273c42dc
-- spec FORM-2 45df0555b4754e39
-- spec FORM-2 2f2017a27792868f
-- spec FORM-2 fcaebbda4b702036
/-- The productions whose row is a *line* row: each renders on one line of
its own, inside the braces of a block [FORM-2]. -/
def lineRows : List String :=
  ["field", "type_invariant", "variant", "fn_bind", "const_decl", "heap_decl", "doc",
   "contract_define", "requires_clause", "ensures_clause", "set_stmt", "expr_stmt",
   "return_stmt", "proof_use", "break_stmt", "continue_stmt", "give_stmt", "alias_decl",
   "package_decl", "module_row", "let_stmt", "invariant_stmt", "entry_decl"]

-- spec FORM-2 918ba1a245ab9e43
-- spec FORM-2 e7338f7f3aab2d74
-- spec FORM-2 f50ef322e4c64db4
-- spec FORM-2 dd7c878bf5098f75
-- spec FORM-2 323ba27800535d24
-- spec FORM-2 082ba77e1015aa3c
-- spec FORM-2 632d2a915177e751
-- spec FORM-2 9ad1629dbddb4ded
-- spec FORM-2 38e4e6fd395031cc
-- spec FORM-2 274d78d2dfec1457
-- spec FORM-2 4375d1235271bae1
-- spec FORM-2 3c948f3a7d43827a
-- spec FORM-2 3db81d1fb3a5dce5
-- spec FORM-2 5c1631598add0855
/-- The productions whose row is a *block* row, or a row that renders braces
as a block: the introducer through `{` on one line, the children on
following lines one level deeper, and `}` on its own line at the
introducer's depth [FORM-2]. An `if_stmt` or `value_if` closes its
then-block on the join line `} else {`, and a chained conditional after
`else` continues that line; a `fn_decl` with a contract block closes the
block on the line `} {`; a line row that holds a brace block, as
`invariant_stmt` with a proof block or `entry_decl` with a requirement
block, renders it as a block. -/
def blockRows : List String :=
  ["struct_decl", "enum_decl", "interface_decl", "binding_decl", "fn_decl", "contract_block",
   "match_stmt", "value_match", "arm", "atomic_stmt", "if_stmt", "value_if", "fn_sig",
   "invariant_stmt", "entry_decl", "for_stmt", "apart_clause", "loop_stmt"]

/-- Whether a production has a row of the layout table. -/
def hasRow (p : String) : Bool := lineRows.contains p || blockRows.contains p

/-- A terminal of the rendering: its token, the production whose node holds
it, and the line boundary before it, if any: the depth of the new line and
whether an empty line comes before it. -/
structure Piece where
  tok : Tok
  parent : String
  brk : Option (Nat × Bool)
  deriving Inhabited

/-- Whether a node is a leaf of a spelling. -/
def Tree.isLeafOf (n : Tree) (s : String) : Bool :=
  match n with
  | .leaf t => t.text == s
  | .node _ _ => false

-- spec FORM-2 274d78d2dfec1457
-- spec FORM-2 4375d1235271bae1
-- spec FORM-2 5c1631598add0855
/-- Whether a `for_stmt` or `loop_stmt` has a header whose elements stand on
lines of their own: a `header_invariant` or an `apart_clause` in a counted
loop, any parenthesized invariant header in an ordinary loop [FORM-2]. -/
def splitHeader (p : String) (kids : List Tree) : Bool :=
  match p with
  | "for_stmt" => kids.any fun k => k.prod == "header_invariant" || k.prod == "apart_clause"
  | "loop_stmt" => kids.any (·.isLeafOf "(")
  | _ => false

mutual
-- spec FORM-2 9280403d78b7b28f
-- spec FORM-2 7d5cbeeb91e26bde
/-- The pieces of a node rendered at depth `d`, the first of them taking the
line boundary `pending`. -/
def renderNode (d : Nat) (pending : Option (Nat × Bool)) : Tree → List Piece
  | .leaf t => [{ tok := t, parent := "", brk := pending }]
  | .node p kids => renderKids p d (splitHeader p kids) pending 0 false false kids

/-- The pieces of the children of a node of production `p` at depth `d`:
`inside` counts the node's own braces open, `afterOpen` says that the next
terminal follows one of them, and `inHeader` that it lies in a split loop
header. -/
def renderKids (p : String) (d : Nat) (split : Bool) (pending : Option (Nat × Bool))
    (inside : Nat) (afterOpen inHeader : Bool) : List Tree → List Piece
  | [] => []
  | .leaf t :: rest =>
    if t.text == "{" && blockRows.contains p then
      { tok := t, parent := p, brk := pending } ::
        renderKids p d split none (inside + 1) true inHeader rest
    else if t.text == "}" && blockRows.contains p && inside > 0 then
      { tok := t, parent := p, brk := some (d + inside - 1, false) } ::
        renderKids p d split none (inside - 1) false inHeader rest
    else if t.text == "(" && split && inside == 0 && !inHeader then
      { tok := t, parent := p, brk := pending } ::
        renderKids p d split none inside false true rest
    else if t.text == ")" && split && inHeader then
      { tok := t, parent := p, brk := some (d, false) } ::
        renderKids p d split none inside false false rest
    else
      let brk := if afterOpen then some (d + inside, false) else pending
      { tok := t, parent := p, brk } :: renderKids p d split none inside false inHeader rest
  | (n@(.node _ _)) :: rest =>
    let here :=
      if inside > 0 then renderNode (d + inside) (some (d + inside, false)) n
      else if inHeader then renderNode (d + 1) (some (d + 1, false)) n
      else renderNode d pending n
    here ++ renderKids p d split none inside false inHeader rest
end

-- spec FORM-2 45df0555b4754e39
/-- The kind of a top-level item or graph row for the runs that stand on
consecutive lines: the production of the item's declaration. -/
def itemKind (n : Tree) : String :=
  match n with
  | .node "item" kids => ((kids.filter fun k => k.prod != "").head?.map (·.prod)).getD ""
  | .node p _ => p
  | .leaf _ => ""

-- spec FORM-2 45df0555b4754e39
/-- Whether two consecutive top-level items of one kind stand on consecutive
lines: `alias_decl` in a source record, and `package_decl` and `module_row`
in a graph record [FORM-2]. -/
def joinsRun (prev next : String) : Bool :=
  prev == next && (prev == "alias_decl" || prev == "package_decl" || prev == "module_row")

-- spec FORM-2 14cc3feab913d488
-- spec FORM-2 f5ad04f76595f7a2
/-- The pieces of a record's forest: each top-level item at depth zero on a
new line, after one empty line unless it continues a run. -/
def renderItems : Option String → List Tree → List Piece
  | _, [] => []
  | prev, n :: rest =>
    let k := itemKind n
    let blank := match prev with
      | none => false
      | some p => !joinsRun p k
    renderNode 0 (some (0, blank)) n ++ renderItems (some k) rest

-- spec FORM-2 b235abc8118cb274
/-- The left-attachment set: no space after these [FORM-2]. -/
def leftAttach : List String := ["(", "[", "<", "&", ".", "..", "::"]

-- spec FORM-2 ba1fc94ae4d07b22
/-- The right-attachment set: no space before these [FORM-2]. -/
def rightAttach : List String := [")", "]", ">", ",", ";", ".", ":", "(", "<", "[", "..", "::", "^"]

-- spec FORM-2 ad86d65d1c0a0069
-- spec FORM-2 0f9e0a2489d20551
/-- Whether a piece is a member of neither attachment set although its
spelling is: `<` and `>` selected by `compare_op`, and the `:` between a
`binding_decl` name and its interface application [FORM-2]. -/
def neitherSet (x : Piece) : Bool :=
  (x.parent == "compare_op" && (x.tok.text == "<" || x.tok.text == ">")) ||
    (x.parent == "binding_decl" && x.tok.text == ":")

-- spec FORM-2 204fc506d6432403
-- spec FORM-2 f60a7ac54f28c075
-- spec FORM-2 1467171bd9c4da67
-- spec FORM-2 f0c1da1cc79bb435
-- spec FORM-2 0170957dfd2cb564
-- spec FORM-2 8c5374d7f43cbe19
-- spec FORM-2 fdea5057fd604e6d
-- spec FORM-2 274d78d2dfec1457
-- spec FORM-2 5c1631598add0855
-- spec FORM-2 632d2a915177e751
/-- The gap between two terminals on one line: one space where a row's
Spacing cell says so, and otherwise zero bytes when the left terminal is in
the left-attachment set or the right one in the right-attachment set, and
one space else [FORM-2]. -/
def sameLineGap (prev next : Piece) : String :=
  let l := prev.tok.text
  let r := next.tok.text
  let spaced :=
    (r == "(" && (next.parent == "fn_decl" || next.parent == "fn_sig") && l == "->") ||
    (r == "(" && next.parent == "let_stmt" && l == "let") ||
    (r == "(" && next.parent == "proof_use" && (l == "use" || l == "times")) ||
    (r == ".." && (next.parent == "let_stmt" || next.parent == "arm") && l == ",") ||
    (r == "[" && next.parent == "module_row" && l == ":") ||
    (r == "(" && (next.parent == "for_stmt" || next.parent == "loop_stmt"))
  if spaced then " "
  else if (leftAttach.contains l && !neitherSet prev) || (rightAttach.contains r && !neitherSet next) then ""
  else " "

/-- `n` spaces. -/
def spaces (n : Nat) : String := charsText (List.replicate n ' ')

-- spec FORM-2 8525c9c82002d7b3
-- spec FORM-2 14cc3feab913d488
-- spec FORM-2 9280403d78b7b28f
/-- The text of a list of pieces: the first terminal at the start, each next
one after its line boundary, LF, an empty line when it has one and two
spaces for each level of depth, or after its same-line gap; then one LF.
A record with no terminal is exactly one LF [FORM-2]. -/
def layoutText (acc : String) : Option Piece → List Piece → String
  | _, [] => acc ++ "\n"
  | prev, x :: rest =>
    let gap := match prev, x.brk with
      | none, _ => ""
      | some _, some (depth, blank) => (if blank then "\n\n" else "\n") ++ spaces (2 * depth)
      | some p, none => sameLineGap p x
    layoutText (acc ++ gap ++ x.tok.text) (some x) rest

/-- The forest of a record's tree: the items of a source record, the rows of
a graph record [FORM-2]. -/
def forest (tree : Tree) : List Tree := tree.kids

-- spec FORM-2 8525c9c82002d7b3
-- spec FORM-2 d4624e4be805c684
/-- The canonical rendering of a record whose complete derivation is the
tree [FORM-2]. -/
def rendering (tree : Tree) : String := layoutText "" none (renderItems none (forest tree))

-- spec FORM-1 338bed07ed6da0f2
-- spec FORM-2 faaea977dc5003a0
-- spec FORM-2 8525c9c82002d7b3
/-- Whether a record's bytes equal the canonical rendering of its derivation
forest byte for byte [FORM-2]: non-canonical input is rejected, never
formatted on the writer's behalf [FORM-1]. It is judged in the canonical
rendering stage, once every record has a complete derivation. -/
def canonical (tree : Tree) (bs : Bytes) : Bool := bytesOf (rendering tree) == bs

end Kernel
