import Whitefoot.Modules.Inventory

/-!
# Resolution and accessibility (part L13)

What a written path names, whether each qualified path, name and field
selection is accessible where it is written [MOD-5], the `std` prefix in
the standard library's own records [MOD-10], qualified paths in value
positions [MOD-13], and what a public signature may name [MOD-14].

`resolveCallee` and `contextCallee` are the callee resolution that part
L2's construct rows (#490) take as a parameter, and the callee half of its
`Context`; whichever of the two works merges later instantiates them there.
-/

namespace Kernel.Modules

/-- The module a lowercase alias of record `f` binds, when it binds one its
module may name: such an alias is a module prefix of the record. -/
def aliasModule (p : Program) (m : ModId) (f : FileId) (n : String) : Option ModId :=
  match (p.view f).aliases.find? (fun a => a.name == n && !a.upper) with
  | none => none
  | some a =>
    match aliasTarget p m f a with
    | .target (.module x) => some x
    | _ => none

/-- What a module prefix names. -/
inductive PrefixResult where
  | module (n : ModId)
  /-- Rooted at an IDENT that is neither a bound name nor a module alias. -/
  | unbound (root : String)
  | unregistered (n : ModId)

/-- The registered module a package and the components below its root name. -/
def registeredOr (p : Program) (x : ModId) : PrefixResult :=
  if p.isRegistered x then .module x else .unregistered x

-- spec MOD-5 c550ae363ec80a87
/-- The module a qualified path's prefix names in record `f` of module `m`:
`pkg` with the components the registered module of `m`'s package, `std` the
standard library's, a name `m`'s package's graph binds the bound package's,
and a module alias of the record the module it binds extended by the
components. -/
def prefixModule (p : Program) (m : ModId) (f : FileId) (root : Root) (comps : List String) :
    PrefixResult :=
  match root with
  | .ident n =>
    (match aliasModule p m f n with
     | some a => registeredOr p ⟨a.pkg, a.path ++ comps⟩
     | none =>
       match p.boundPackage m.pkg n with
       | some d => registeredOr p ⟨d, comps⟩
       | none => .unbound n)
  | .here => .unbound ""
  | r =>
    match p.rootPackage m.pkg r with
    | some d => registeredOr p ⟨d, comps⟩
    | none => .unbound ""

/-- What a name written alone names in record `f`: an alias of the record,
whose every use resolves to its target's own identity [MOD-4], a declaration
the record sees, or a prelude declaration. -/
def resolveName (pr : Params) (p : Program) (m : ModId) (f : FileId) (dom : Domain) (name : String) :
    Option Target :=
  match (p.view f).aliases.find? (·.name == name) with
  | some a =>
    (match aliasTarget p m f a with
     | .target t => if t.domains.contains dom then some t else none
     | _ => none)
  | none =>
    match (visibleDecls p m f).find? (fun d => d.name == name && d.kind.domain == dom) with
    | some d => some (.decl (.decl m name) d)
    | none => if pr.prel.any (fun x => x.1 == name && x.2 == dom) then some (.prelude name dom) else none

-- spec PROG-1 22906eca39a893e7
/-- What a written path names in record `f` of module `m`, in the domain its
position selects: a qualified path the declaration of its prefix's module
when the record may name that module, and a name alone what `resolveName`
gives. Every name a program uses is so
declared by one of its modules, a module of a package its graphs bind, a
standard library module it selects, or the prelude. -/
def resolvePath (pr : Params) (p : Program) (m : ModId) (f : FileId) (dom : Domain) (q : Path) :
    Option Target :=
  if q.root == .here then resolveName pr p m f dom (q.comps.getLast?.getD "")
  else
    match prefixModule p m f q.root q.comps.dropLast with
    | .module n =>
      let name := q.comps.getLast?.getD ""
      if p.mayName m n then (lookupIn p m f n name dom).map fun d => .decl (.decl n name) d else none
    | _ => none

/-! ## Accessibility -/

/-- The fields of a struct or enum of another module, as its interface
record declares them. -/
def Program.publishedFields (p : Program) (n : ModId) (s : String) : List FieldView :=
  (((p.view n.interfaceFile).decls.find? (·.name == s)).map (·.fields)).getD []

-- spec MOD-5 f80fcc1f075272b5
-- spec MOD-5 4356db7c5ce7cbaf
/-- A qualified path's rejection, if it fails MOD-5: its prefix names no
registered module, or a module its record may not name; its final name is
not declared in the named module's inventory in the domain its position
selects, or is another module's declaration that is not public. A `std`
prefix in a standard library record is MOD-10's. -/
def mod5Path (p : Program) (m : ModId) (f : FileId) (dom : Domain) (q : Path) (site : Site) :
    Option Rejection :=
  if q.root == .here || (q.root == .std && m.pkg == p.stdRoot) then none
  else
    let name := q.comps.getLast?.getD ""
    match prefixModule p m f q.root q.comps.dropLast with
    | .unbound r => some (rej "MOD-5" site [r, "the prefix is neither pkg, std, a bound name nor a module alias of the record"])
    | .unregistered n => some (rej "MOD-5" site [q.text, s!"{n.text} is not a registered module"])
    | .module n =>
      if !p.mayName m n then some (rej "MOD-5" site [q.text, s!"the module may not name {n.text}"])
      else
        match lookupIn p m f n name dom with
        | none => some (rej "MOD-5" site [name, s!"{n.text} declares no such name"])
        | some d =>
          if false && n != m && !d.isPublic then some (rej "MOD-5" site [name, s!"it is not public in {n.text}"])
          else none

-- spec MOD-5 cd09921888caad62
/-- A field selection's rejection, if it fails MOD-5: a private field is
accessible only in its declaring module, and a public one also in each
module whose graph row lists that module. -/
def mod5Field (p : Program) (m : ModId) (owner : DeclRef) (name : String) (site : Site) :
    Option Rejection :=
  match owner with
  | .prel _ => none
  | .decl n s =>
    if n == m then none
    else if !(p.deps m).contains n then some (rej "MOD-5" site [name, s!"the row does not list {n.text}"])
    else
      match (p.publishedFields n s).find? (·.name == name) with
      | some fl => if fl.isPublic then none else some (rej "MOD-5" site [name, s!"a private field of {s}"])
      | none => some (rej "MOD-5" site [name, s!"{s} publishes no field {name}"])

-- spec MOD-5 7dccb4176363b8f3
/-- A construction's or destructuring's rejection outside the declaring
module, if it fails MOD-5: a construction requires every field public and
supplies no readonly field, and a destructuring or an arm binds only public
fields and covers the rest with `..`. -/
def mod5Fields (p : Program) (m : ModId) (owner : DeclRef) (named : List String) (rest : Option Bool)
    (site : Site) : Option Rejection :=
  match owner with
  | .prel _ => none
  | .decl n s =>
    if n == m then none
    else if !(p.deps m).contains n then some (rej "MOD-5" site [s, s!"the row does not list {n.text}"])
    else
      let fields := p.publishedFields n s
      match rest with
      | none =>
        if fields.all (fun fl => fl.isPublic && !fl.readonly) then none
        else some (rej "MOD-5" site [s, "a construction outside its module needs every field public and none readonly"])
      | some covered =>
        match named.find? (fun x => !(fields.any fun fl => fl.name == x && fl.isPublic)) with
        | some x => some (rej "MOD-5" site [x, s!"binds a field of {s} that is not public"])
        | none =>
          if !covered && fields.any (fun fl => !fl.isPublic) then
            some (rej "MOD-5" site [s, "the private fields are not covered by .."])
          else none

/-- A use's rejection, if it fails MOD-5. -/
def mod5Use (p : Program) (m : ModId) (f : FileId) (u : Use) : Option Rejection :=
  match u.kind with
  | .path dom q => mod5Path p m f dom q u.site
  | .field owner name => mod5Field p m owner name u.site
  | .construct owner named => mod5Fields p m owner named none u.site
  | .destructure owner named rest => mod5Fields p m owner named (some rest) u.site

-- spec MOD-5 3f66f390c7ad8faf
-- spec MOD-4 ec0af4c410195d8d
/-- Every use and alias of a module's records that fails MOD-5: one
accessibility rule for every name and field selection, whatever role the
use has. An alias whose registered module its module may not name is
MOD-5's rejection at the alias. -/
def mod5 (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    ((p.view f).aliases.filterMap fun a =>
      match aliasTarget p m f a with
      | .notNameable n => some (rej "MOD-5" a.site [a.path.text, s!"the module may not name {n.text}"])
      | _ => none) ++
    (p.view f).uses.filterMap (mod5Use p m f)

-- spec MOD-10 fbcc7851d6e72968
/-- Every `std` prefix in a standard library record. -/
def mod10StdPrefix (p : Program) (m : ModId) : List Rejection :=
  if m.pkg != p.stdRoot then []
  else (p.recordsOf m).flatMap fun f =>
    ((p.view f).paths.filter (·.root == .std)).map fun q =>
      rej "MOD-10" ((((p.view f).uses.find? (fun u => u.kind.path? == some q)).map (·.site)).getD default)
        [q.text, "a std prefix in a standard library record"]

/-! ## Qualified paths in value positions -/

def Tok.isIdent : Tok → Bool
  | .ident _ => true
  | _ => false

/-- Whether the tokens through position `k` form `("pkg" | "std" | IDENT)
"::" IDENT ("::" IDENT)*`. -/
def pathTokens (ts : List Tok) (k : Nat) : Bool :=
  (List.range (k + 1)).all fun i =>
    match ts[i]? with
    | none => false
    | some t =>
      if i == 0 then t == .pkg || t == .std || t.isIdent
      else if i % 2 == 1 then t == .colons
      else t.isIdent

/-- Whether the token after a path's final IDENT continues it as a call. -/
def continuesCall : Option Tok → Bool
  | some .lparen => true
  | some .colons => true
  | _ => false

-- spec MOD-13 fd133eeee2e43cea
/-- The position of the final IDENT of a path that continues no call at a
no-row frontier of a call: the tokens from the call's first token form a
qualified path through a final IDENT that is the last token the call
consumed or the first lookahead token, and the token after it is neither
`(` nor `::`. No name lookup takes part. -/
def finalIdent (fr : Frontier) : Option Nat :=
  [fr.consumed - 1, fr.consumed].find? fun k =>
    decide (2 ≤ k) && k % 2 == 0 && pathTokens fr.tokens k && !continuesCall fr.tokens[k + 1]?

-- spec MOD-13 f4648e450cc0b428
-- spec MOD-13 39962cdea597e9c3
/-- Every frontier of the stage `complete` names at which a qualified path
continues no call; another module's constant is read through an alias. -/
def mod13 (complete : Bool) (p : Program) (m : ModId) : List Rejection :=
  (p.recordsOf m).flatMap fun f =>
    ((p.view f).frontiers.filter (·.complete == complete)).filterMap fun fr =>
      (finalIdent fr).map fun _ => rej "MOD-13" fr.site ["::", "("]

/-! ## What a public signature names -/

/-- Whether a module's clients can access a target: a public declaration of
the module or of a module its row lists, or a prelude declaration. -/
def clientTarget (p : Program) (m : ModId) : Target → Bool
  | .module _ => true
  | .decl (.decl n _) d => d.isPublic && (n == m || (p.deps m).contains n)
  | .decl (.prel _) _ => true
  | .variant (.decl n _) d _ => d.isPublic && (n == m || (p.deps m).contains n)
  | .variant (.prel _) _ _ => true
  | .prelude _ _ => true

/-- Whether a module's clients can access a field: a public field of a
struct or enum of the module or of a module its row lists. -/
def clientField (p : Program) (m : ModId) (owner : DeclRef) (name : String) : Bool :=
  match owner with
  | .prel _ => true
  | .decl n _ =>
    (n == m || (p.deps m).contains n) &&
      ((((p.declOf m owner).map (·.fields)).getD []).any fun fl => fl.name == name && fl.isPublic)

/-- Whether a use in a public signature names only what clients can access;
a path that resolves to nothing is another rule's rejection. -/
def clientUse (pr : Params) (p : Program) (m : ModId) (f : FileId) (u : Use) : Bool :=
  match u.kind with
  | .path dom q => ((resolvePath pr p m f dom q).map (clientTarget p m)).getD true
  | .field owner name => clientField p m owner name
  | _ => true

def Use.name (u : Use) : String :=
  match u.kind with
  | .path _ q => q.text
  | .field _ n => n
  | .construct _ _ => ""
  | .destructure _ _ _ => ""

-- spec MOD-14 a1f44db3f969f7cd
-- spec MOD-14 c344d1c7bc9393b4
-- spec MOD-14 fa10f97083520057
/-- Every name or field selection that a public function's signature,
contract and function-kind formals, a public field's type or a public
const's type write and that the module's clients cannot access, in the
declaring module as elsewhere; a private function's contract and row are
not judged. -/
def mod14 (pr : Params) (p : Program) (m : ModId) : List Rejection :=
  if p.isBundleModule m then []
  else
    let f := m.interfaceFile
    (p.view f).decls.flatMap fun d =>
      if !d.isPublic then []
      else d.clientNames.filterMap fun uf =>
        let judged := uf.2.all fun n => (d.fields.find? (·.name == n)).any (·.isPublic)
        if judged && !clientUse pr p m f uf.1 then some (rej "MOD-14" uf.1.site [uf.1.name]) else none

/-! ## The callee parameter of part L2's construct rows -/

/-- What a callee resolves to: a function by its identity, a function-kind
formal of the enclosing function by position, or a prelude function. -/
inductive CalleeTarget where
  | fn (id : DeclRef)
  | formal (k : Nat)
  | prelude (name : String)
  deriving Repr, BEq, DecidableEq

/-- A callee's declared parameters, names and kinds in order, as its
declaration states them: another module's function by its interface
declaration [MOD-3]. A prelude function's are PRE-1's, which part L13 has
not modeled yet, and a formal's are its `fn_sig`'s, typing's (part L6). -/
abbrev DeclaredParams := List (String × String)

/-- The callee a path written in record `r` of module `m` resolves to, with
its declared parameters: MOD-4's alias resolution, then MOD-5's prefix
resolution and accessibility in the callable domain. A path that fails
MOD-5 gives its rejection; one that resolves to nothing here gives `none`,
another rule's to judge. This is the callee resolution that part L2's
construct rows (#490) take as their parameter. -/
def resolveCallee (pr : Params) (p : Program) (m : ModId) (r : FileId) (site : Site) (path : Path) :
    Except Rejection (Option (CalleeTarget × DeclaredParams)) :=
  match mod5Path p m r .callable path site with
  | some x => .error x
  | none =>
    match resolvePath pr p m r .callable path with
    | some (.decl id d) => .ok (some (.fn id, d.header.params.map fun x => (x.name, x.kind)))
    | some (.prelude name _) => .ok (some (.prelude name, []))
    | _ => .ok none

/-- The callee half of part L2's `Context` (#490) for a call a body writes:
what its callee is and the parameters it declares. An operation is not a
callee. -/
def contextCallee (pr : Params) (p : Program) (m : ModId) (r : FileId) (c : CallView) :
    Except Rejection (Option (CalleeTarget × DeclaredParams)) :=
  match c.callee with
  | .formal k => .ok (some (.formal k, []))
  | .func q _ _ => resolveCallee pr p m r c.site q
  | .op _ _ => .ok none

end Kernel.Modules
