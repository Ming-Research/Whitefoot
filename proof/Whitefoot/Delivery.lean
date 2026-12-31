module

public import Whitefoot.Render

/-!
# Delivery (GIVE-1)

A value initializer, a `value_match` or a `value_if` that a binding holds,
delivers its value by `give`. GIVE-1 is judged from the derivation tree
alone: completeness is a structural recursion on the last statement of each
arm or branch, as the Control cell of that statement's row in the construct
table states [GRAM-13].

Each recursion here takes fuel; a tree's token count times 128 bounds its
depth, every chain of single-child nodes being shorter than the grammar's
production count.
-/

@[expose] public section


namespace Kernel

/-- The statement a `stmt` node holds, or the node itself. -/
def Tree.stmt (n : Tree) : Tree :=
  match n with
  | .node "stmt" (k :: _) => k
  | _ => n

/-- The node children of each brace block among a node's children: those
between each `{` leaf and its `}` leaf at this level. -/
def bracedBlocks (kids : List Tree) : List (List Tree) :=
  let step := fun (st : Option (List Tree) × List (List Tree)) (k : Tree) =>
    match st, k with
    | (none, acc), .leaf t => if t.text == "{" then (some [], acc) else (none, acc)
    | (some cur, acc), .leaf t => if t.text == "}" then (none, acc ++ [cur]) else (some cur, acc)
    | (some cur, acc), n => (some (cur ++ [n]), acc)
    | (none, acc), _ => (none, acc)
  (kids.foldl step (none, [])).2

/-- Every node of a tree, the tree first. -/
def Tree.all : Nat → Tree → List Tree
  | 0, _ => []
  | _ + 1, .leaf t => [.leaf t]
  | fuel + 1, .node p kids => .node p kids :: kids.flatMap (Tree.all fuel)

/-- Every node of a tree. -/
def Tree.subtrees (n : Tree) : List Tree := n.all ((n.tokens.length + 1) * 128)

/-- The arm or branch blocks of a conditional or match node: a conditional's
then-block and else-block, its else-position conditional standing as a block
of its own; each arm's block. -/
def formBlocks (s : Tree) : List (List Tree) :=
  match s.prod with
  | "if_stmt" | "value_if" =>
    let bs := bracedBlocks s.kids
    match s.kids.find? (fun k => k.prod == "if_stmt" || k.prod == "value_if") with
    | some c => bs ++ [[c]]
    | none => bs
  | "match_stmt" | "value_match" =>
    (s.kids.filter (·.prod == "arm")).map fun a => (bracedBlocks a.kids).headD []
  | "loop_stmt" | "for_stmt" | "atomic_stmt" => [(bracedBlocks s.kids).headD []]
  | _ => []

/-- The value form a `let_stmt` binds, if any. -/
def valueForm? (s : Tree) : Option Tree :=
  if s.prod == "let_stmt" then s.kids.find? fun k => k.prod == "value_if" || k.prod == "value_match"
  else none

/-- The label a node's children write, if any. -/
def labelOf (kids : List Tree) : Option String :=
  kids.findSome? fun k =>
    match k with
    | .leaf t => if t.shape == .label then some t.text else none
    | .node _ _ => none

-- spec GRAM-13 4157197529794437
/-- Whether a break in a subtree resolves to the loop of label `lbl` that
encloses it: a break resolves to the innermost enclosing loop, or with a
label to the innermost enclosing loop of that label [TYPE-6]; `nested` holds
the labels of the loops between [GRAM-13]. -/
def breaksTo (lbl : Option String) : Nat → List (Option String) → Tree → Bool
  | 0, _, _ => false
  | fuel + 1, nested, n =>
    match n with
    | .leaf _ => false
    | .node p kids =>
      if p == "break_stmt" then
        match labelOf kids with
        | none => nested.isEmpty
        | some l => lbl == some l && !nested.contains (some l)
      else if p == "loop_stmt" || p == "for_stmt" then
        kids.any (breaksTo lbl fuel (labelOf kids :: nested))
      else kids.any (breaksTo lbl fuel nested)

-- spec GIVE-1 88bbdfe15bf7874c
-- spec GRAM-13 4157197529794437
/-- Whether a statement delivers or diverges relative to the value
initializer whose arm or branch holds it, as its row's Control cell states
[GIVE-1, GRAM-13]: a delivery delivers; a return, a break and a continue
leave the initializer; an `if_stmt` with an else whose blocks both do; a
`match_stmt` whose arms all do; a `loop_stmt` to which no break resolves; an
`atomic_stmt` whose block does. Every other statement, a counted loop and a
call with a normal result edge among them, continues. A block does when its
last statement does. -/
def completes : Nat → Tree → Bool
  | 0, _ => false
  | fuel + 1, n =>
    let block := fun (b : List Tree) =>
      match b.getLast? with
      | none => false
      | some l => completes fuel l
    let s := n.stmt
    match s.prod with
    | "give_stmt" | "return_stmt" | "break_stmt" | "continue_stmt" => true
    | "if_stmt" =>
      match bracedBlocks s.kids, s.kids.find? (·.prod == "if_stmt") with
      | [thn, els], _ => block thn && block els
      | [thn], some c => block thn && completes fuel c
      | _, _ => false
    | "match_stmt" =>
      (s.kids.filter (·.prod == "arm")).all fun a => block ((bracedBlocks a.kids).headD [])
    | "loop_stmt" => !(bracedBlocks s.kids).any fun b =>
        b.any (breaksTo (labelOf s.kids) fuel [])
    | "atomic_stmt" => block ((bracedBlocks s.kids).headD [])
    | _ => false

-- spec GIVE-1 0c5b7a49b8b951e6
/-- The arms or branches of a value initializer: a `value_match`'s arm
blocks; a `value_if`'s then-block and its else-block, or the branches of the
else-position value conditional that continues its chain [GIVE-1]. -/
def initBranches : Nat → Tree → List (List Tree)
  | 0, _ => []
  | fuel + 1, v =>
    match v.prod with
    | "value_match" => (v.kids.filter (·.prod == "arm")).map fun a => (bracedBlocks a.kids).headD []
    | "value_if" =>
      match v.kids.find? (·.prod == "value_if") with
      | some c => bracedBlocks v.kids ++ initBranches fuel c
      | none => bracedBlocks v.kids
    | _ => []

-- spec GIVE-1 0c5b7a49b8b951e6
/-- The deliveries of a subtree to its nearest enclosing value initializer:
those outside every value initializer the subtree holds [GIVE-1]. -/
def deliveries : Nat → Tree → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    match n with
    | .leaf _ => 0
    | .node p kids =>
      if p == "give_stmt" then 1
      else if p == "value_match" || p == "value_if" then 0
      else (kids.map (deliveries fuel)).foldl (· + ·) 0

-- spec GIVE-1 4eb0a7954523054f
-- spec GIVE-1 88bbdfe15bf7874c
-- spec GRAM-7 f3b07ae9d3c4cb92
/-- The failures of one value initializer: an arm or branch whose last
statement neither delivers nor diverges, so a path continues without a
delivery; and no delivering path at all [GIVE-1]. -/
def judgeInitializer (fuel : Nat) (v : Tree) : List String :=
  let branches := initBranches fuel v
  let open_ := branches.filter fun b =>
    match b.getLast? with
    | none => true
    | some l => !completes fuel l
  let gives := (branches.map fun b => (b.map (deliveries fuel)).foldl (· + ·) 0).foldl (· + ·) 0
  (open_.map fun _ => "an arm or branch of a value initializer has a path that continues without a delivery") ++
    (if gives == 0 then ["a value initializer has no delivering path"] else [])

-- spec GIVE-1 4eb0a7954523054f
-- spec GIVE-1 f68536f7330bd010
-- spec GIVE-1 88bbdfe15bf7874c
-- spec GRAM-7 884460c1c2c6bd9a
/-- The GIVE-1 failures of a subtree: a delivery outside every value
initializer; a statement that follows a delivery in one block; and each
failure of a value initializer that a binding holds [GIVE-1]. A delivery
leaves its initializer, so a path holds a second delivery only after a
statement that follows the first. -/
def giveWalk : Nat → Bool → Tree → List String
  | 0, _, _ => []
  | fuel + 1, inInit, n =>
    match n with
    | .leaf _ => []
    | .node p kids =>
      let outside := if p == "give_stmt" && !inInit then ["a delivery outside a value initializer"] else []
      let inits := if p == "let_stmt" then
          (kids.filter fun k => k.prod == "value_match" || k.prod == "value_if").flatMap (judgeInitializer fuel)
        else []
      let after := (bracedBlocks kids).filterMap fun b =>
        if b.dropLast.any (fun s => s.stmt.prod == "give_stmt") then some "a statement follows a delivery" else none
      let inner := inInit || p == "value_match" || p == "value_if"
      outside ++ inits ++ after ++ kids.flatMap (giveWalk fuel inner)

-- spec GIVE-1 4eb0a7954523054f
/-- The GIVE-1 failures of a record's derivation tree [GIVE-1]. -/
def giveFailures (tree : Tree) : List String :=
  giveWalk ((tree.tokens.length + 1) * 128) false tree

end Kernel
