import Whitefoot.Modules.Graph
import Whitefoot.Prelude.Records

/-!
# A module's inventory, its forms and its aliases (part L13)

What a module declares and which of its declarations each record sees
[MOD-3], the order of a record's items [MOD-12, PROG-4], where `public` and
`readonly` may be written [MOD-6], the form of function items [MOD-7], and
what each alias binds [MOD-4]. Each judgment gives every rejection its rule
establishes, one for each failing site, in no meaningful order; which one is
reported is DIAG-4's choice (`Select`, `Composition.lean`).
-/

namespace Kernel.Modules

/-- The declarations among a list of items. -/
def itemDecls (items : List ItemView) : List DeclView :=
  items.filterMap fun
    | .decl d => some d
    | _ => none

def RecordView.decls (r : RecordView) : List DeclView := itemDecls r.items

def RecordView.aliases (r : RecordView) : List AliasView :=
  r.items.filterMap fun
    | .aliasItem a => some a
    | _ => none

/-- Whether a spelling is lowercase: its first character is a lowercase
letter. -/
def isLowerName (s : String) : Bool :=
  match s.toList.head? with
  | some c => c.isLower
  | none => false

-- spec MOD-3 3568dace379976e1
/-- A module's inventory: every top-level declaration of its records other
than an alias, an interface declaration of a function and its definition
counting as one declaration, the interface's. Whether it declares a
spelling once in each domain is TYPE-6's judgment (part L3). -/
def inventory (p : Program) (m : ModId) : List (FileId × DeclView) :=
  let all := (p.recordsOf m).flatMap fun f => ((p.view f).decls).map (f, ·)
  let declared := all.filter (fun x => isInterface x.1 && !p.isBundleModule m && x.2.kind == .func)
  all.filter fun x =>
    isInterface x.1 || p.isBundleModule m || x.2.kind != .func || !(declared.any (·.2.name == x.2.name))

-- spec MOD-3 dc15b18bfcfb3ecd
-- spec MOD-7 4bcaac3de281fc88
/-- The declarations of its own module a record sees: the interface record
sees the interface's declarations, and an implementation record every
declaration of the inventory, independently of record and item order. A
struct, enum, interface, binding or const of the interface has that one
definition, used by every record; one of the same name in an
implementation record is a redeclaration, TYPE-6's (part L3). -/
def visibleDecls (p : Program) (m : ModId) (f : FileId) : List DeclView :=
  if isInterface f && !p.isBundleModule m then (p.view f).decls
  else (inventory p m).map (·.2)

/-- The declaration that `name` names in module `n`'s inventory in a domain,
seen from record `f` of module `m`: in its own module what the record sees,
and in another module what that module's interface record declares, whose
implementation records no other module reads [MOD-8]. -/
def lookupIn (p : Program) (m : ModId) (f : FileId) (n : ModId) (name : String) (dom : Domain) :
    Option DeclView :=
  let ds := if n == m then visibleDecls p m f else (p.view n.interfaceFile).decls
  ds.find? fun d => d.name == name && d.kind.domain == dom

/-- The struct or enum a declaration identity names, as declared where
module `m` may read it: its own inventory, or another module's interface. -/
def Program.declOf (p : Program) (m : ModId) (r : DeclRef) : Option DeclView :=
  match r with
  | .prel _ => none
  | .decl n name =>
    let ds := if n == m then (inventory p m).map (·.2) else (p.view n.interfaceFile).decls
    ds.find? (·.name == name)

/-! ## Item order and forms -/

/-- The heap declarations of a module's records, each with its record's
position, its record and its own position among the record's items. -/
def heapItems (p : Program) (m : ModId) : List (Nat × FileId × Nat × Site) :=
  (indexed (p.recordsOf m)).flatMap fun rf =>
    (indexed (p.view rf.2).items).filterMap fun ji =>
      match ji.2 with
      | .heap s => some (rf.1, rf.2, ji.1, s)
      | _ => none

-- spec PROG-4 0d3c5497370fc6be
-- spec PROG-4 79edd3cf53820ee9
/-- In a source bundle, every heap declaration other than one written as the
first item of the first record: a heap declaration is written at most once,
and only there. -/
def prog4Bundle (p : Program) (m : ModId) : List Rejection :=
  if !p.isBundleModule m then []
  else (heapItems p m).filterMap fun h =>
    if h.1 == 0 && h.2.2.1 == 0 then none
    else some (rej "PROG-4" h.2.2.2 [h.2.1.2, toString h.2.2.1])

-- spec PROG-4 ed9e342691b868a7
/-- In a module program, every heap declaration: none of its records writes
one, and an entry states the requirement instead [MOD-9]. -/
def prog4Modules (p : Program) (m : ModId) : List Rejection :=
  if p.isBundleModule m then []
  else (heapItems p m).map fun h => rej "PROG-4" h.2.2.2 [h.2.1.2, toString h.2.2.1]

-- spec MOD-12 33a06eac0ccc7341
-- spec MOD-12 1daf37bed918fdf3
/-- Every alias that follows an item that is neither an alias nor the heap
declaration, with the first such item before it. -/
def mod12 (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    let items := (p.view f).items
    (indexed items).filterMap fun ji =>
      match ji.2 with
      | .aliasItem a => (itemDecls (items.take ji.1)).head?.map fun d => rej "MOD-12" a.site [d.name]
      | _ => none

/-- Whether a record of `m` is an interface record. -/
def Program.isInterfaceOf (p : Program) (m : ModId) (f : FileId) : Bool :=
  isInterface f && !p.isBundleModule m

-- spec MOD-6 50ffc9cf1a9b675f
-- spec MOD-6 42417860870e7c27
/-- Every item, field or payload field that writes `public` where MOD-6 does
not admit it, outside an interface record or on a field of a declaration
that is not public, and every `readonly` on a field that is not public. -/
def mod6 (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    let iface := p.isInterfaceOf m f
    (p.view f).decls.flatMap fun d =>
      (if d.isPublic && !iface then [rej "MOD-6" d.site ["public", "an implementation record"]] else []) ++
      d.fields.flatMap fun fl =>
        (if fl.isPublic && !iface then [rej "MOD-6" fl.site ["public", "an implementation record"]]
         else if fl.isPublic && !d.isPublic then [rej "MOD-6" fl.site ["public", s!"a field of {d.name}, which is not public"]]
         else []) ++
        (if fl.readonly && !fl.isPublic then [rej "MOD-6" fl.site ["readonly", "a field that is not public"]] else [])

-- spec MOD-7 e476cd629986c176
-- spec MOD-7 d4dc1ce8c9764ff1
/-- Every function item of another form than its record's: an interface
record's function items are declarations without a body that end in their
`doc` entry, and an implementation record's or a source bundle's write
their bodies. -/
def mod7 (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    let iface := p.isInterfaceOf m f
    let kind := if iface then "an interface record"
      else if p.isBundleModule m then "a source bundle record" else "an implementation record"
    ((p.view f).decls.filter (·.kind == .func)).filterMap fun d =>
      if iface then (if d.body || !d.doc then some (rej "MOD-7" d.site [kind]) else none)
      else if d.body then none
      else some (rej "MOD-7" d.site [kind])

-- spec MOD-3 17fdda7881cd1daa
-- spec MOD-3 49afaefc7fbaf190
-- spec MOD-3 38f80cd789f9fd1f
/-- Every lowercase top-level declaration whose spelling extends its
module's path to the path of a registered module of its package: it would
occupy one qualified name with that module. -/
def mod3 (p : Program) (m : ModId) : List Rejection :=
  (inventory p m).filterMap fun x =>
    let slot := m.path ++ [x.2.name]
    if isLowerName x.2.name && p.isRegistered ⟨m.pkg, slot⟩ then
      some (rej "MOD-3" x.2.site [pathText "pkg" slot])
    else none

/-! ## Aliases -/

/-- What a path names. -/
inductive Target where
  | module (n : ModId)
  | decl (r : DeclRef) (d : DeclView)
  | variant (r : DeclRef) (d : DeclView) (name : String)
  | prelude (name : String) (dom : Domain)

/-- The domains a target is looked up in: a module alias the lexical-IDENT
domain, which holds both callables and values. -/
def Target.domains : Target → List Domain
  | .module _ => [.callable, .value]
  | .decl _ d => [d.kind.domain]
  | .variant _ _ _ => [.typeName]
  | .prelude _ dom => [dom]

/-- What an alias's path names, or why it fails. -/
inductive AliasResult where
  | target (t : Target)
  /-- Its registered module is one the alias's module may not name, which is
  MOD-5's rejection at the alias. -/
  | notNameable (n : ModId)
  | fails (why : String)

/-- The declaration of a module that an alias of its case binds: a public
one of another module, and in the alias's own module one its record
sees. -/
def aliasDecl (p : Program) (m : ModId) (f : FileId) (n : ModId) (name : String) (doms : List Domain) :
    Option DeclView :=
  (doms.filterMap fun dom => lookupIn p m f n name dom).find? fun d => n == m || d.isPublic

-- spec MOD-4 adef48a3349be9c4
-- spec MOD-4 ca840a4d1537f074
-- spec MOD-4 ec0af4c410195d8d
/-- The identity an alias's complete path names in the alias's module. The
path is rooted at `pkg`, at `std` or at a name its package's graph binds. A
lowercase alias binds a registered module, or a function or named const of
one; an uppercase alias binds a struct, enum, interface or binding of one,
or a variant of a nongeneric enum of one, written as that enum's path and
the variant. -/
def aliasTarget (p : Program) (m : ModId) (f : FileId) (a : AliasView) : AliasResult :=
  match p.rootPackage m.pkg a.path.root with
  | none => .fails "the path is rooted at neither pkg, std nor a name the graph binds"
  | some d =>
    let cs := a.path.comps
    let whole : ModId := ⟨d, cs⟩
    let outer : ModId := ⟨d, cs.dropLast⟩
    let name := cs.getLast?.getD ""
    let nameable (n : ModId) (t : Target) : AliasResult :=
      if p.mayName m n then .target t else .notNameable n
    if a.path.root == .here then .fails "the path has no root"
    else if !a.upper then
      if p.isRegistered whole then nameable whole (.module whole)
      else if !p.isRegistered outer then .fails "the path names no registered module"
      else if !p.mayName m outer then .notNameable outer
      else
        match aliasDecl p m f outer name [.callable, .value] with
        | some decl =>
          if decl.kind == .func || decl.kind == .constDecl then .target (.decl (.decl outer name) decl)
          else .fails "the path names nothing a lowercase alias binds"
        | none => .fails "the path names nothing a lowercase alias binds"
    else if p.isRegistered outer then
      if !p.mayName m outer then .notNameable outer
      else
        match aliasDecl p m f outer name [.typeName] with
        | some decl => .target (.decl (.decl outer name) decl)
        | none => .fails "the path names nothing an uppercase alias binds"
    else
      let enumMod : ModId := ⟨d, cs.dropLast.dropLast⟩
      let enumName := (cs.dropLast.getLast?).getD ""
      if !p.isRegistered enumMod then .fails "the path names no registered module"
      else if !p.mayName m enumMod then .notNameable enumMod
      else
        match aliasDecl p m f enumMod enumName [.typeName] with
        | some e =>
          if e.kind != .enum || !e.variants.contains name then
            .fails "the path names nothing an uppercase alias binds"
          else if e.generic then .fails "the path names a variant of a generic enum"
          else .target (.variant (.decl enumMod enumName) e name)
        | none => .fails "the path names nothing an uppercase alias binds"

/-- Whether two lists of domains share one. -/
def overlaps (a b : List Domain) : Bool := a.any b.contains

-- spec MOD-4 fb169bde091e0adf
/-- Why an alias with this target collides, if it does: it takes its
target's domains, and collides as a declaration of its record's scope does
with an earlier alias, a declaration of its module's inventory, a prelude
declaration or a local declaration that would shadow it; a lowercase alias
whose spelling is a name its package's graph binds collides too. -/
def aliasCollision (pr : Params) (p : Program) (m : ModId) (f : FileId) (earlier : List AliasView)
    (a : AliasView) (t : Target) : Option String :=
  let doms := t.domains
  let sameName (b : AliasView) : Bool :=
    b.name == a.name &&
      (match aliasTarget p m f b with
       | .target t' => overlaps doms t'.domains
       | _ => true)
  if earlier.any sameName then some "the alias repeats an alias of its record"
  else if (inventory p m).any (fun x => x.2.name == a.name && doms.contains x.2.kind.domain) then
    some "the alias collides with a declaration of its module"
  else if pr.prel.any (fun x => x.1 == a.name && doms.contains x.2) then
    some "the alias collides with a prelude declaration"
  else if (p.view f).locals.any (fun (n, dom) => n == a.name && doms.contains dom) then
    some "a local declaration would shadow the alias"
  else if !a.upper && ((p.graphAt m.pkg).bindings.any (·.name == a.name)) then
    some "the alias's spelling is a name its package's graph binds"
  else none

-- spec MOD-4 adddf4e285df9e80
-- spec MOD-4 c1ecaa8e71662851
/-- Every alias that fails MOD-4, used or not, with its path and the failed
condition. An alias is never another alias's target, since its path is
rooted at `pkg`, `std` or a bound name, and grants no graph edge, since
`Program.deps` reads only rows. -/
def mod4 (pr : Params) (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    let als := (p.view f).aliases
    (indexed als).filterMap fun ia =>
      let a := ia.2
      match aliasTarget p m f a with
      | .notNameable _ => none
      | .fails why => some (rej "MOD-4" a.site [a.path.text, why])
      | .target t =>
        (aliasCollision pr p m f (als.take ia.1) a t).map fun why => rej "MOD-4" a.site [a.path.text, why]

end Kernel.Modules
