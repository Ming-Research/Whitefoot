module

public import Whitefoot.Delivery
public import Whitefoot.Store

/-!
# The construct table (GRAM-13)

Each row of the construct table as data: the form it describes, what selects
it among the rows of one form, the row's own accesses beyond those of its
operands and blocks, how its three contribution columns are reached, the kind
of its control, the rules its obligations name and its owning rule. The
access table gives what each access contributes. `rowsOf` selects the rows of
a node of a derivation tree; `Rows.lean` executes them on the machine of
part L1.
-/

@[expose] public section


namespace Kernel

-- spec GRAM-13 c5ac9a5982971734
-- spec GRAM-13 dacae4127dfafaeb
/-- An access of the access table [GRAM-13]: a read, a write, a consumption
or a contract read of a place. -/
inductive TableAccess where
  | read
  | write
  | consumption
  | contractRead
  deriving DecidableEq, Repr

/-- What an access contributes to call interference [EFF-5]. -/
inductive Interference where
  | read
  | write
  | consumption
  deriving DecidableEq, Repr

-- spec GRAM-13 c4fdbaba4a53ede2
-- spec GRAM-13 dcf4f8a033f00c1c
-- spec GRAM-13 0aead617610336f2
-- spec GRAM-13 eeacabb1e665bedf
/-- The declared effect an access contributes: a read of its path, a write of
its path, or nothing, since handing a value over adds no read or write and
contracts are erased [GRAM-13]. -/
def TableAccess.effect : TableAccess → Option AccessKind
  | .read => some .read
  | .write => some .write
  | .consumption => none
  | .contractRead => none

-- spec GRAM-13 c4fdbaba4a53ede2
-- spec GRAM-13 dcf4f8a033f00c1c
-- spec GRAM-13 0aead617610336f2
-- spec GRAM-13 eeacabb1e665bedf
/-- What an access contributes to call interference: a read, a write, a
consumption of the place, or a read by the argument for a contract read
[GRAM-13]. -/
def TableAccess.interference : TableAccess → Interference
  | .read => .read
  | .write => .write
  | .consumption => .consumption
  | .contractRead => .read

-- spec GRAM-13 c4fdbaba4a53ede2
-- spec GRAM-13 dcf4f8a033f00c1c
-- spec GRAM-13 0aead617610336f2
-- spec GRAM-13 eeacabb1e665bedf
/-- What an access contributes to the parallel footprint: a read path, a
write path for a write and for a consumption, and nothing for a contract
read [GRAM-13]. -/
def TableAccess.footprint : TableAccess → Option AccessKind
  | .read => some .read
  | .write => some .write
  | .consumption => some .write
  | .contractRead => none

/-- The class a callee resolves to, which selects among the rows of `call`. -/
inductive CalleeClass where
  | function
  | operation
  | construction
  | exchange
  deriving DecidableEq, Repr

-- spec GRAM-13 8953bc3aa5caa872
/-- What selects a row among the rows of one form [GRAM-13]: nothing, when
the form has one row; whether the right side of a `set` is an in-place
update; whether a subscript has a range tail; the class the callee resolves
to; or the marker a call writes. -/
inductive Selects where
  | always
  | inPlaceUpdate (yes : Bool)
  | rangeTail (yes : Bool)
  | callee (c : CalleeClass)
  | marker (m : String)
  deriving DecidableEq, Repr

-- spec GRAM-13 8953bc3aa5caa872
/-- A contribution column of a row [GRAM-13]: "from its accesses", or what
differs, with the rules that state it. -/
inductive Contribution where
  | fromAccesses
  | differs (rules : List String)
  deriving DecidableEq, Repr

/-- The kind of control a row's Control cell states. -/
inductive RowControl where
  /-- An edge to its normal successor. -/
  | normal
  /-- On success an edge to its normal successor, on failure one to the
  function's return sink. -/
  | propagate
  /-- Its arm or branch blocks are entered and the selected one executes;
  each delivery's edge reaches the normal successor of its binding. -/
  | valueBranches
  /-- Its blocks are entered and the selected one executes; each block's
  normal exit reaches its normal successor. -/
  | statementBranches
  /-- An edge only to the function's return sink. -/
  | returnSink
  /-- An edge to the normal successor of the nearest enclosing value
  initializer's binding. -/
  | deliver
  /-- The body's entry, again from its normal exit; the normal successor
  when a break resolves to it. -/
  | ordinaryLoop
  /-- A preheader, a header comparison, the body and the update. -/
  | countedLoop
  /-- The normal successor of its resolved target loop. -/
  | breakTarget
  /-- The next-iteration edge of its resolved target loop. -/
  | continueTarget
  /-- A waiting step, then an edge to its normal successor. -/
  | waitingStep
  /-- An edge to its normal successor; erased before lowering. -/
  | erased
  /-- The next step. -/
  | nextStep
  /-- The enclosing evaluation. -/
  | evaluation
  /-- The callee's entry, then the enclosing evaluation. -/
  | calleeEntry
  /-- A transfer to the enclosing function's entry. -/
  | tailTransfer
  /-- Starts a strand, then the next statement. -/
  | startStrand
  deriving DecidableEq, Repr

-- spec GRAM-13 4157197529794437
-- spec GRAM-13 8953bc3aa5caa872
/-- A row of the construct table [GRAM-13]: the production its form is and
the text of its alternative ("" for the production as a whole), what selects
it among the rows of that form, its own accesses beyond those of its
operands and blocks, its three contribution columns, its control, the rules
that judge its obligations, and its owning rule. -/
structure ConstructRow where
  form : String
  alt : String
  selects : Selects
  own : List TableAccess
  effect : Contribution
  interference : Contribution
  footprint : Contribution
  control : RowControl
  obligations : List String
  owner : String
  deriving Repr

/-- A row whose three contribution columns are "from its accesses". -/
def plainRow (form alt : String) (selects : Selects) (own : List TableAccess)
    (control : RowControl) (obligations : List String) (owner : String) : ConstructRow :=
  { form, alt, selects, own, effect := .fromAccesses, interference := .fromAccesses,
    footprint := .fromAccesses, control, obligations, owner }

/-- The construct table, one entry per row in the document's order. -/
def constructTable : List ConstructRow := [
  -- spec TABLE.construct efd0262c18734a43
  plainRow "ordinary_let_rhs" "" .always [.write] .normal ["TYPE-6", "WAIT-3"] "TYPE-5",
  -- spec TABLE.construct a352fcfec15a8da6
  plainRow "propagate_let_rhs" "" .always [.write] .propagate ["ERR-3"] "ERR-3",
  -- spec TABLE.construct f34f5d4a87680153
  { plainRow "value_if" "" .always [.write] .valueBranches ["GRAM-6", "GRAM-4", "GIVE-1", "GIVE-2"] "GRAM-7" with
    footprint := .differs ["GRAM-13"] },
  -- spec TABLE.construct bcc3c9e8844f7342
  { plainRow "value_match" "" .always [.read, .write] .valueBranches
      ["GRAM-6", "GRAM-12", "GRAM-14", "ERR-2", "GRAM-8", "GIVE-1", "GIVE-2"] "GRAM-7" with
    footprint := .differs ["GRAM-13"] },
  -- spec TABLE.construct 1c1b59f0c00a598f
  plainRow "let_stmt" "tuple" .always [.write] .normal ["FN-1", "TYPE-6"] "FN-1",
  -- spec TABLE.construct 71f400993960da9f
  plainRow "let_stmt" "destructure" .always [.consumption, .write] .normal
    ["OWN-13", "TYPE-2", "GRAM-8", "MOD-5", "PROV-7"] "OWN-13",
  -- spec TABLE.construct 7ace84b0b4cce70e
  plainRow "set_stmt" "" (.inPlaceUpdate false) [.write] .normal
    ["SET-1", "REF-1", "TYPE-7", "WIN-4", "OWN-17"] "SET-1",
  -- spec TABLE.construct 7ed0bb5884869330
  plainRow "set_stmt" "" (.inPlaceUpdate true) [.write] .normal ["OP-12"] "OP-12",
  -- spec TABLE.construct 626fa9ca148f3a7c
  plainRow "expr_stmt" "" .always [] .normal ["WAIT-3", "STOR-3"] "GRAM-13",
  -- spec TABLE.construct 59bdb2da7d2d12d8
  plainRow "return_stmt" "" .always [] .returnSink ["FN-1", "REL-6", "STOR-3"] "FN-1",
  -- spec TABLE.construct 70760fd736f78edc
  plainRow "give_stmt" "" .always [] .deliver ["GIVE-1", "GIVE-2"] "GIVE-1",
  -- spec TABLE.construct 914116d15a64a162
  { plainRow "if_stmt" "" .always [] .statementBranches ["GRAM-6", "OP-5"] "GRAM-7" with
    footprint := .differs ["GRAM-13"] },
  -- spec TABLE.construct 23c49420d2d72b87
  { plainRow "match_stmt" "" .always [.read] .statementBranches
      ["GRAM-6", "GRAM-12", "GRAM-14", "ERR-2", "GRAM-8"] "GRAM-7" with
    footprint := .differs ["GRAM-13"] },
  -- spec TABLE.construct ead27dd49f91c53a
  plainRow "loop_stmt" "" .always [] .ordinaryLoop ["OWN-11", "REL-6"] "GRAM-13",
  -- spec TABLE.construct 92b7e900bfef04a5
  { plainRow "for_stmt" "" .always [] .countedLoop ["SET-1", "OWN-11", "REL-6", "PAR-3"] "GRAM-13" with
    effect := .differs ["EFF-2"], footprint := .differs ["PAR-2"] },
  -- spec TABLE.construct a858c8e65f60ee99
  plainRow "break_stmt" "" .always [] .breakTarget ["TYPE-6", "STOR-3"] "GRAM-13",
  -- spec TABLE.construct b439079b22d98a5e
  plainRow "continue_stmt" "" .always [] .continueTarget ["TYPE-6", "OWN-11", "REL-6", "SHARE-3"] "GRAM-13",
  -- spec TABLE.construct 4e8d98d71b6ac307
  plainRow "atomic_stmt" "" .always [.read] .waitingStep ["SHARE-2", "SHARE-3", "WAIT-1"] "SHARE-2",
  -- spec TABLE.construct a1be938cb615c5b0
  plainRow "invariant_stmt" "" .always [] .erased ["REL-6", "DER-1", "PRF-1"] "REL-6",
  -- spec TABLE.construct 356180dc6f2d1859
  plainRow "proof_use" "" .always [] .nextStep ["PRF-1", "PRF-2"] "PRF-1",
  -- spec TABLE.construct c51b75732f0b7220
  plainRow "literal" "" .always [] .evaluation ["FORM-7"] "FORM-5",
  -- spec TABLE.construct 18c4208b99c1e6df
  plainRow "atom" "move" .always [.consumption] .evaluation
    ["OWN-16", "OWN-1", "OWN-17", "WIN-3", "PROV-7"] "OWN-16",
  -- spec TABLE.construct ebcf12c817770310
  plainRow "place" "" .always [.read] .evaluation ["OWN-17", "OWN-16", "TYPE-7", "OP-15"] "OWN-1",
  -- spec TABLE.construct 70fd2a77dcdd3123
  plainRow "borrow_expr" "" .always [] .evaluation ["REF-1", "REF-2", "REF-3", "REF-4"] "REF-1",
  -- spec TABLE.construct 02cd03a848056953
  plainRow "psuffix" "field" .always [] .evaluation ["TYPE-5", "MOD-5", "TYPE-7"] "TYPE-5",
  -- spec TABLE.construct 1fe2e26554ff9602
  plainRow "psuffix" "payload" .always [] .evaluation ["REF-1"] "REF-1",
  -- spec TABLE.construct 50258262ea5a3232
  plainRow "psuffix" "subscript" (.rangeTail false) [] .evaluation ["OP-4"] "OP-4",
  -- spec TABLE.construct 029994924b97a972
  plainRow "psuffix" "subscript" (.rangeTail true) [] .evaluation ["OP-4", "REF-4"] "REF-4",
  -- spec TABLE.construct bc3f1f1aadaf7772
  plainRow "psuffix" "referent" .always [] .evaluation ["TYPE-8", "TYPE-7"] "TYPE-7",
  -- spec TABLE.construct 2a2bab74ba0fd4d7
  plainRow "infix_tail" "" .always [] .evaluation ["GRAM-6", "OP-17"] "GRAM-6",
  -- spec TABLE.construct 2a433c58686fd39b
  { plainRow "call" "" (.callee .function) [.contractRead] .calleeEntry
      ["REL-6", "GRAM-8", "EFF-5"] "EFF-5" with
    interference := .differs ["EFF-5"] },
  -- spec TABLE.construct e1fc35655afbca74
  plainRow "call" "" (.callee .operation) [] .evaluation ["OP-17"] "OP-17",
  -- spec TABLE.construct 1bfaf06e78c3b809
  plainRow "truth_apply" "" .always [] .evaluation ["OP-17"] "OP-17",
  -- spec TABLE.construct 25c2265f12532b39
  plainRow "call" "" (.callee .construction) [] .evaluation ["GRAM-8", "MOD-5", "TYPE-2", "REL-6"] "TYPE-5",
  -- spec TABLE.construct 86383aa3f56d7177
  { plainRow "call" "" (.callee .exchange) [.write, .write] .evaluation ["OP-11"] "OP-11" with
    interference := .differs ["OP-11", "EFF-5"] },
  -- spec TABLE.construct bed7feaa29436862
  plainRow "call" "musttail" (.marker "musttail") [] .tailTransfer ["FN-10"] "FN-10",
  -- spec TABLE.construct 0c7b996e49c83ae3
  plainRow "call" "spawn" (.marker "spawn") [] .startStrand ["WAIT-3"] "WAIT-3"
]

/-- Whether a node's children hold a leaf with exactly these bytes. -/
def hasLeaf (kids : List Tree) (s : String) : Bool :=
  kids.any fun k =>
    match k with
    | .leaf t => t.text == s
    | .node _ _ => false

/-- Whether a node's children hold a node of a production. -/
def hasNode (kids : List Tree) (p : String) : Bool := kids.any (·.prod == p)

/-- The first child of a node, when it is a leaf, with its token. -/
def firstLeaf? : List Tree → Option Tok
  | .leaf t :: _ => some t
  | _ => none

-- spec GRAM-5 5264db50c9f97ef0
/-- The form and the alternative of a node, when it is a construct of the
construct table: the production of its node, with its alternative for the
two `let_stmt` rows, the five `psuffix` rows and the marked calls; an `atom`
is a construct only as a literal or a `move`, and a `let_stmt` that binds
one name is the construct of its right side. A field step and a payload step
are told apart by the shape of the token after the `.` [GRAM-5]. -/
def formOf (n : Tree) : Option (String × String) :=
  match n with
  | .leaf _ => none
  | .node p kids =>
    match p with
    | "let_stmt" =>
      match kids with
      | _ :: .leaf t :: _ =>
        if t.text == "(" then some ("let_stmt", "tuple")
        else if t.shape == .upper then some ("let_stmt", "destructure")
        else none
      | _ :: .node "type_path" _ :: _ => some ("let_stmt", "destructure")
      | _ => none
    | "atom" =>
      match kids with
      | [.leaf _] => some ("literal", "")
      | [.leaf _, _] => some ("atom", "move")
      | _ => none
    | "psuffix" =>
      match kids with
      | [.leaf a, .leaf b] =>
        if a.text == "." && b.shape == .lower then some ("psuffix", "field") else none
      | [.leaf a, .leaf _, .leaf _, .leaf _] => if a.text == "." then some ("psuffix", "payload") else none
      | [.leaf a] => if a.text == "^" then some ("psuffix", "referent") else none
      | .leaf a :: _ => if a.text == "[" then some ("psuffix", "subscript") else none
      | _ => none
    | "call" =>
      if hasLeaf kids "musttail" then some ("call", "musttail")
      else if hasLeaf kids "spawn" then some ("call", "spawn")
      else some ("call", "")
    | _ =>
      if constructTable.any (·.form == p) then some (p, "") else none

/-- Whether a `set` statement's right side is an in-place update: a call
whose first argument is the target place itself, moved or, where its type has
copy, read bare [OP-12, OWN-1]. The judgment of the
callee's result condition is OP-12's; here the written shape selects. -/
def isInPlaceUpdate (kids : List Tree) : Bool :=
  match kids.find? (·.prod == "place"), kids.find? (·.prod == "expr") with
  | some target, some (.node _ [.node "call" ck]) =>
    let firstArg : Option Tree := ck.findSome? fun k =>
      match k with
      | .node "atom_list" (a :: _) => some a
      | .node "fieldinit_list" (.node _ [_, _, a] :: _) => some a
      | _ => none
    match firstArg with
    | some (.node "atom" [p]) | some (.node "atom" [.leaf _, p]) => p.tokens.map (·.text) == target.tokens.map (·.text)
    | _ => false
  | _, _ => false

-- spec GRAM-13 4157197529794437
/-- Whether a row's selector holds of a node, the callee of a call resolving
to `callee` [GRAM-13]. -/
def Selects.holds (s : Selects) (callee : CalleeClass) (n : Tree) : Bool :=
  match s with
  | .always => true
  | .inPlaceUpdate yes => isInPlaceUpdate n.kids == yes
  | .rangeTail yes => hasNode n.kids "range_tail" == yes
  | .callee c => c == callee && !hasLeaf n.kids "musttail" && !hasLeaf n.kids "spawn"
  | .marker m => hasLeaf n.kids m

-- spec GRAM-13 4157197529794437
/-- The rows of the construct table that a node of a derivation tree takes,
its callee resolving to `callee` when it is a call [GRAM-13]. -/
def rowsOf (callee : CalleeClass) (n : Tree) : List ConstructRow :=
  match formOf n with
  | none => []
  | some (form, alt) =>
    constructTable.filter fun r => r.form == form && r.alt == alt && r.selects.holds callee n

end Kernel
