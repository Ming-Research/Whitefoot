module

public import Whitefoot.Derive
public import Whitefoot.Modules.View

/-!
# What every reader of a source item shares

The readers of this directory take an item's derivation tree to the record
view the module and type judgments read (`Modules/View.lean`). Each reader
gives its value together with what it met on the way: the qualified paths it
wrote into the value, the forms the view does not hold, and the spans of the
types it read. One walk gives all of them, so no form can be left out of the
view without its entry.

A site is the byte span of a node, from its first token to its last [DIAG-1].
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (FileId Site Use Role WTok ArgumentSites)

/-- A source form the record view does not hold. Each prevents acceptance,
and `Form.rule?` identifies those that require a rejection. -/
inductive Form where
  /-- An `atomic` statement [GRAM-4]. -/
  | atomicStmt
  /-- A `spawn` call [GRAM-5]. -/
  | spawnCall
  /-- An entry former written outside a postcondition [MSR-3]. -/
  | entryPlace
  /-- A record of the bound unit that the input does not give. -/
  | missingRecord
  /-- A record of the bound unit that the input gives more than once. -/
  | repeatedRecord
  /-- A function of the bound unit whose calls the walk does not follow to
  their end [FN-6]. -/
  | unfinishedWalk
  /-- An entry the build does not select, or that no module's body gives as an
  ordinary function without generic parameters [PROG-3, MOD-9]. -/
  | unselectedEntry
  /-- A callee that names no function, operation or construction here. -/
  | unresolvedCallee
  /-- A constant that a body reads at a place, no whole read of an integer: the
  rows start each place at a binding [CONST-2]. -/
  | constantPlace
  /-- An entry of an effect row whose steps select nothing of their type. -/
  | unreadRow
  /-- A contract block that gives no clauses [REL-1]. -/
  | unreadContract
  /-- A postcondition of one of several results at a route [REL-3]: a caller's
  state holds the results as one value, and a route tells the variants of the
  whole. -/
  | routedResult
  /-- A header or local invariant or a separation certificate that gives no
  clause [REL-1, PAR-3]. -/
  | unreadClause
  /-- A call through a function parameter or a bound member, whose contract and
  row are the formal's [FN-5]. -/
  | boundCall
  /-- A call through a function parameter or a bound member where no chain of
  the listed bindings leads from the formal to the function the call runs, or
  either does not read [FN-5, REL-6]. -/
  | unlistedBinding
  /-- A field that a clause or an effect row selects, where the writing module
  or a client cannot access it or its place has no type [MOD-5, MOD-14]. -/
  | fieldAccess
  /-- A function with a type over the limit on the invariants a type carries,
  which no judgment of the states refuses [INV-2]. -/
  | carryLimit
  /-- A call of a function of the prelude whose instance does not read. -/
  | unreadApplication
  /-- An expression that has no type here. -/
  | untypedExpression
  /-- A written type that gives no closed type at an instance. -/
  | unreadType
  /-- A declaration whose instance does not derive with the reader's names,
  or whose record is not found. -/
  | unbuiltDeclaration
  /-- A node with no arm in its reader, by its production. -/
  | node (production : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Unread where
  site : Site
  form : Form
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rule that rejects a program holding the form. Condition 2 of [REL-5]
enforces the postcondition placement of the entry former [MSR-3]. -/
def Form.rule? : Form → Option String
  | .entryPlace => some "REL-5"
  | _ => none

/-- A token of a written type with its spans, and the span of the group
application that qualifies a function argument. -/
structure Spelled where
  tok : WTok
  sites : ArgumentSites
  qualifier : Option Site := none
  deriving Repr, Inhabited

def spelledToks (ws : List Spelled) : Modules.TyW := ws.map (·.tok)

/-- The place of a written type among a declaration's roots, in the order of
`DeclView.constRoots` up to a call's two lists. -/
inductive RootClass where
  | binding
  | header
  | formal
  | member
  | field
  | constType
  | initializer
  | call
  | destructuring
  | entry
  | constParam
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One root: its application's head, when the head is stored apart from the
arguments, and its types. A call gives two, the arguments after `::` and
those after a type name, either of them possibly empty. -/
structure TypeRoot where
  cls : RootClass
  head : Option Spelled := none
  items : List Spelled := []
  deriving Repr, Inhabited

/-- What a reader met beside its value, in written order. `names` are all the
names of a declaration's header with their domains, those written alone
included; `uses` are the paths that are not one name. -/
structure Met where
  uses : List Use := []
  names : List Use := []
  unread : List Unread := []
  roots : List TypeRoot := []
  deriving Repr, Inhabited

instance : Append Met :=
  ⟨fun a b =>
    { uses := a.uses ++ b.uses, names := a.names ++ b.names,
      unread := a.unread ++ b.unread, roots := a.roots ++ b.roots }⟩

def Met.join (ms : List Met) : Met :=
  { uses := ms.flatMap (·.uses), names := ms.flatMap (·.names), unread := ms.flatMap (·.unread),
    roots := ms.flatMap (·.roots) }

/-- A value with what its reader met. -/
abbrev Got (α : Type) := α × Met

/-- What a list of nodes gives, in order: the values of those that give one,
and all that was met. -/
def gather {α : Type} (read : Tree → Got (Option α)) (ns : List Tree) : Got (List α) :=
  (ns.filterMap fun n => (read n).1, Met.join (ns.map fun n => (read n).2))

/-- The file and the role a reader stands in. -/
structure Where where
  file : FileId
  role : Role := .body

/-- The number decimal digits write. -/
def decimalOf (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-! ## Children -/

def children (n : Tree) (p : String) : List Tree := n.kids.filter (·.prod == p)

def child? (n : Tree) (p : String) : Option Tree := n.kids.find? (·.prod == p)

/-- The tokens a node writes itself, those of its productions left out. -/
def leaves (n : Tree) : List Tok :=
  n.kids.filterMap fun
    | .leaf t => some t
    | .node .. => none

/-- The first token a node writes itself that satisfies a terminal. -/
def leaf? (n : Tree) (t : Terminal) : Option Tok := (leaves n).find? (satisfies · t)

/-- Whether a node writes a fixed atom itself. -/
def writes (n : Tree) (atom : String) : Bool := (leaves n).any (·.text == atom)

/-! ## Spans -/

def tokSpan (f : FileId) (t : Tok) : Site := ⟨f, t.start, t.stop⟩

/-- The span from the first of some tokens to the last. -/
def spanOf (f : FileId) (ts : List Tok) : Site :=
  ⟨f, (ts.head?.map (·.start)).getD 0, (ts.getLast?.map (·.stop)).getD 0⟩

def nodeSpan (f : FileId) (n : Tree) : Site := spanOf f n.tokens

/-- A node its reader has no arm for. -/
def unreadNode (w : Where) (n : Tree) : Met :=
  { unread := [{ site := nodeSpan w.file n, form := .node n.prod }] }

def missing {α : Type} (w : Where) (n : Tree) : Got (Option α) := (none, unreadNode w n)

/-! ## Paths -/

/-- A path from its root's token and the names after it. -/
def rootedPath (root : Tok) (names : List Tok) : Modules.Path :=
  ⟨if root.text == "pkg" then .pkg else if root.text == "std" then .std else .ident root.text,
    names.map (·.text)⟩

/-- The path its name tokens spell, the `::` between them left out: one name
is written alone, and the first of several is the root. A group's or type's
own name roots no path, so a member written after it stays beside it. -/
def pathOf : List Tok → Modules.Path
  | [] => ⟨.here, []⟩
  | [t] => ⟨.here, [t.text]⟩
  | t :: ts => if Modules.isTypeId t.text then ⟨.here, (t :: ts).map (·.text)⟩ else rootedPath t ts

/-- The names among a path's tokens. -/
def pathNames (ts : List Tok) : List Tok := ts.filter (·.text != "::")

/-- The name and the use a written path makes in a domain. A name written
alone makes no use: the record's own scope resolves it where it is written. -/
def pathUse (w : Where) (dom : Modules.Domain) (q : Modules.Path) (site : Site) : Met :=
  let u : Use := { kind := .path dom q, role := w.role, site }
  { uses := if q.single?.isSome then [] else [u], names := [u] }

/-- A name written alone. -/
def nameUse (w : Where) (dom : Modules.Domain) (t : Tok) : Met :=
  pathUse w dom ⟨.here, [t.text]⟩ (tokSpan w.file t)

end Kernel.ReadRecords
