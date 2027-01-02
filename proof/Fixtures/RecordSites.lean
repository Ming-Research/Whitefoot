import Whitefoot.Modules.Written
import Whitefoot.Modules.Graph
import Whitefoot.Lexer

/-!
# Comparing a transcribed record with the one read from its text

Section C of `lake exe runs` compares each transcribed record with what the
reader of records gives for the case's bytes. `item` changes every site an
item holds, `differences` lists what two records differ in, and `textFaults`
checks the reader's tables of spans against the text itself.

A transcription may leave out the spans of its type arguments, the names an
item outside an interface shows its module's clients, and the site of a
callee, a group or a path (`Modules/View.lean`). What it writes of them must
be what the text gives.
-/

namespace Kernel.Modules.Records

open Kernel.Modules

variable (s : Site → Site)

mutual
def step : PStep → PStep
  | .field n => .field n
  | .payload v f => .payload v f
  | .index a => .index (atom a)
  | .range a b => .range (atom a) (atom b)
  | .referent => .referent

def stepList : List PStep → List PStep
  | [] => []
  | x :: xs => step x :: stepList xs

def place : PlaceW → PlaceW
  | ⟨b, steps, site⟩ => ⟨b, stepList steps, s site⟩

def atom : AtomW → AtomW
  | .lit t sfx site => .lit t sfx (s site)
  | .read p => .read (place p)
  | .move p => .move (place p)
  | .borrow p => .borrow (place p)
end

def call (c : CallW) : CallW :=
  { c with args := c.args.map fun (n, a) => (n, atom s a), spawnSite := c.spawnSite.map s, calleeSite := c.calleeSite.map s, site := s c.site }

def expr : ExprW → ExprW
  | .atom a => .atom (atom s a)
  | .infix op l r site => .infix op (atom s l) (atom s r) (s site)
  | .call c => .call (call s c)

def stmt (x : StmtW) : StmtW :=
  { x with
    site := s x.site
    kind := match x.kind with
      | .letE n e => .letE n (expr s e)
      | .letProp n e => .letProp n (expr s e)
      | .letList ns c => .letList ns (call s c)
      | .letDestr q bare bs rest src moved => .letDestr q bare bs rest (place s src) moved
      | .assign t e live => .assign (place s t) (expr s e) live
      | .call c => .call (call s c)
      | .ret es => .ret (es.map (expr s))
      | .give e => .give (expr s e)
      | .forLoop l b lo hi inner => .forLoop l b (atom s lo) (atom s hi) inner
      | .atomicS hs k => .atomicS (hs.map fun h => { h with site := s h.site, source := place s h.source }) k
      | .guardS e => .guardS (expr s e)
      | .ifS e a b => .ifS (expr s e) a b
      | .matchS e arms => .matchS (expr s e) (arms.map fun a => { a with site := s a.site })
      | k => k }

def use (u : Use) : Use := { u with site := s u.site }

def arguments (a : ArgumentSites) : ArgumentSites :=
  { argument := s a.argument, left := a.left.map s, right := a.right.map s, operator := a.operator.map s,
    instanceSite := a.instanceSite.map s }

/-- A declaration with its sites changed, and the tables that hold nothing
but sites. -/
def decl (d : DeclView) : DeclView :=
  { d with
    site := s d.site
    functionNameSite := d.functionNameSite.map s
    header := { d.header with generics := d.header.generics.map fun g =>
      { g with groupSite := g.groupSite.map s, site := g.site.map s } }
    fields := d.fields.map fun f => { f with site := s f.site }
    members := d.members.map fun m => { m with site := s m.site }
    entries := d.entries.map fun e => { e with site := s e.site, qualifierSite := e.qualifierSite.map s }
    clientNames := d.clientNames.map fun (u, f) => (use s u, f)
    selections := d.selections.map fun a =>
      { a with site := s a.site, steps := a.steps.map fun
          | .field v x f => .field v x (s f)
          | k => k }
    rawArgSites := d.rawArgSites.map fun (i, x) => (i, s x)
    rawQualifierSites := d.rawQualifierSites.map fun (i, x) => (i, s x)
    argumentSites := d.argumentSites.map fun (k, a) => (k, arguments s a)
    stmts := d.stmts.map (stmt s) }

def item : ItemView → ItemView
  | .heap site => .heap (s site)
  | .aliasItem a => .aliasItem { a with pathSite := a.pathSite.map s, site := s a.site }
  | .decl d => .decl (decl s d)

/-- A record with `s` applied to every site it must hold: the parts that hold
sites alone, or only the names of an interface's clients, are empty. -/
def required (r : RecordView) : RecordView :=
  { r with
    items := r.items.map fun i => match item s i with
      | .aliasItem a => .aliasItem { a with pathSite := none }
      | .decl d =>
        .decl { d with
          functionNameSite := none, argumentSites := [], rawArgSites := [], rawQualifierSites := [], clientNames := [], selections := []
          entries := d.entries.map fun e => { e with qualifierSite := none }
          header := { d.header with generics := d.header.generics.map fun g => { g with groupSite := none, site := none } }
          stmts := d.stmts.map fun x => { x with kind := match x.kind with
            | .letE n (.call c) => .letE n (.call { c with calleeSite := none })
            | .letProp n (.call c) => .letProp n (.call { c with calleeSite := none })
            | .letList ns c => .letList ns { c with calleeSite := none }
            | .assign t (.call c) live => .assign t (.call { c with calleeSite := none }) live
            | .call c => .call { c with calleeSite := none }
            | .ret es => .ret (es.map fun
                | .call c => .call { c with calleeSite := none }
                | e => e)
            | .give (.call c) => .give (.call { c with calleeSite := none })
            | .guardS (.call c) => .guardS (.call { c with calleeSite := none })
            | .ifS (.call c) a b => .ifS (.call { c with calleeSite := none }) a b
            | .matchS (.call c) arms => .matchS (.call { c with calleeSite := none }) arms
            | k => k } }
      | i => i
    uses := [] }

/-- A record without its sites. -/
def siteless (r : RecordView) : RecordView := required (fun _ => default) r

/-- What a transcribed record and the record read from its text differ in. -/
def differences (written read : RecordView) : List String :=
  let same := required id
  let uses := if written.uses == read.uses then [] else
    [s!"the uses {reprStr written.uses} are not the text's {reprStr read.uses}"]
  let count := if written.items.length == read.items.length then [] else
    [s!"{written.items.length} items, where the text has {read.items.length}"]
  let nameOf : ItemView → String
    | .heap _ => "the heap declaration"
    | .aliasItem a => a.name
    | .decl d => d.name
  let itemsDiffer := ((same written).items.zip (same read).items).flatMap fun (w, r) =>
    if w == r then []
    else if item (fun _ => default) w == item (fun _ => default) r then
      [s!"{nameOf r}: the sites of {reprStr w} are not the text's {reprStr r}"]
    else [s!"{nameOf r}: {reprStr w} is not the text's {reprStr r}"]
  let keeps {α : Type} [BEq α] (a b : Option α) : Bool := a.isNone || a == b
  let aliasSites := (written.aliases.zip read.aliases).filterMap fun (w, r) =>
    if keeps w.pathSite r.pathSite then none else some s!"{r.name}: the site of the alias's path"
  let tables := (written.decls.zip read.decls).flatMap fun (w, r) =>
    [(w.argumentSites.all r.argumentSites.contains, "a type argument's sites"),
     (w.rawArgSites.all r.rawArgSites.contains, "a function argument's site"),
     (w.rawQualifierSites.all r.rawQualifierSites.contains, "a function argument's qualifier site"),
     (w.selections.isEmpty || w.selections == r.selections, "annotation selections"),
     (w.clientNames == r.clientNames || w.clientNames.isEmpty && !w.isPublic, "the names a client reads"),
     ((w.entries.zip r.entries).all fun (a, b) => keeps a.qualifierSite b.qualifierSite, "an entry's qualifier site"),
     ((w.header.generics.zip r.header.generics).all fun (a, b) => keeps a.groupSite b.groupSite && keeps a.site b.site,
      "a type parameter's site"),
     ((w.writtenCalls.zip r.writtenCalls).all fun (a, b) => keeps a.2.calleeSite b.2.calleeSite, "a callee's site")
    ].filterMap fun (ok, what) => if ok then none else some s!"{r.name}: {what} is not the text's"
  count ++ itemsDiffer ++ uses ++ aliasSites ++ tables

/-- The bytes a site spans. -/
def slice (text : Bytes) (x : Site) : Bytes := (text.drop x.start).take (x.stop - x.start)

/-- What a site in a table must span, by the token it belongs to: the token's
own spelling opens it. -/
def spells (text : Bytes) (t : WTok) (x : ArgumentSites) : Bool :=
  let opens (w : String) (at_ : Site) : Bool := (bytesOf w).isPrefixOf (slice text at_)
  let whole (w : String) (at_ : Option Site) : Bool := at_.all fun s => slice text s == bytesOf w
  let term : CTerm → String
    | .num n => toString n
    | .name n => n
  match t with
  | .prim kw => slice text x.argument == bytesOf kw
  | .name q _ => opens q.text x.argument
  | .fnArg q .. => opens "fn " x.argument || opens (q.text.takeWhile (· != ':')).toString x.argument
  | .run => opens "[" x.argument
  | .const c => opens (term c.left) x.argument && whole (term c.left) x.left &&
      match c.op with
      | some (op, mode, right) => whole (op ++ mode) x.operator && whole (term right) x.right
      | none => x.operator.isNone && x.right.isNone

/-- The entries of a read record's tables that do not span what they name. -/
def textFaults (text : Bytes) (r : RecordView) : List String :=
  let use (u : Use) : Bool := match u.kind with
    | .path _ q =>
      let s := slice text u.site
      s == bytesOf q.text || s.contains '<'.toNat
    | _ => true
  let uses := r.uses.filterMap fun u => if use u then none else some s!"the site of the use {reprStr u}"
  uses ++ r.decls.flatMap fun d =>
    let roots := d.constRoots
    (d.argumentSites.filterMap fun (k, x) =>
      match (roots[k.1]?).bind (·.2.1[k.2]?) with
      | some t => if spells text t x then none else some s!"{d.name}: the sites of {reprStr t} at {k}"
      | none => some s!"{d.name}: a site for no argument at {k}") ++
    (d.rawArgSites.filterMap fun (k, x) =>
      if (bytesOf "fn ").isPrefixOf (slice text x) then none else some s!"{d.name}: the site of function argument {k}") ++
    (d.selections.flatMap fun a => a.steps.filterMap fun
      | .field _ x f => if slice text f == bytesOf x then none else some s!"{d.name}: the site of field {x}"
      | _ => none) ++
    (d.clientNames.filterMap fun (u, _) => if use u then none else some s!"{d.name}: the site of the client's name {reprStr u}")

end Kernel.Modules.Records
