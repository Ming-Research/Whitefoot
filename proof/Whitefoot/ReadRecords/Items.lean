module

public import Whitefoot.ReadRecords.Bodies
public import Whitefoot.ReadRecords.Selections
public import Whitefoot.ReadRecords.Values
public import Whitefoot.Modules.Written

/-!
# The items of a source record (GRAM-2)

`readItem` gives an item's view with the uses of its paths, and `unreadIn` the
forms of it that the view does not hold. Both are parts of one walk.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (FileId Site DeclView FieldView MemberView BindEntry AliasView ItemView ArgumentSites AtomW)

/-! ## The spans of written types -/

def RootClass.order : RootClass → Nat
  | .binding => 0 | .header => 1 | .formal => 2 | .member => 3 | .field => 4 | .constType => 5
  | .initializer => 6 | .call => 7 | .destructuring => 8 | .entry => 9 | .constParam => 10

/-- The roots of some classes, class by class. -/
def rootsOf (roots : List TypeRoot) (cs : List RootClass) : List TypeRoot :=
  cs.flatMap fun c => roots.filter (·.cls == c)

/-- A root's spans at the offsets of its tokens, its head at zero. -/
def TypeRoot.spans (r : TypeRoot) : List Spelled := r.head.toList ++ r.items

/-- The root of each literal's suffix, whose span is the end of the literal's
own token. -/
def suffixRoots (d : DeclView) : List TypeRoot :=
  d.stmts.flatMap fun s => s.literalAtoms.filterMap fun
    | .lit _ [t] site =>
      let text := match t with
        | .prim kw => kw
        | .name q _ => (q.comps.getLast?).getD ""
        | _ => ""
      some { cls := .call, items := [{ tok := t, sites := { argument := { site with start := site.stop - text.utf8ByteSize } } }] }
    | _ => none

/-- `argumentSites`: every root of `DeclView.constRoots` in its order. A call
gives a root for each of its two lists that writes an argument. -/
def siteTable (d : DeclView) (roots : List TypeRoot) : List ((Nat × Nat) × ArgumentSites) :=
  let all := (rootsOf roots [.binding, .header, .formal, .member, .field, .constType, .initializer, .call,
    .destructuring, .entry, .constParam]).filter fun r => r.cls != .call || !r.items.isEmpty
  (Modules.indexed (all ++ suffixRoots d)).flatMap fun (i, r) =>
    (Modules.indexed r.spans).map fun (j, s) => ((i, j), s.sites)

/-- A call's two roots exchanged: raw arguments count those of its type name
first. -/
def exchanged : List TypeRoot → List TypeRoot
  | a :: b :: rest => b :: a :: exchanged rest
  | rs => rs

/-- The `fn` tokens in the order of `L3.rawItems`. -/
def rawSpelled (roots : List TypeRoot) : List Spelled :=
  let all := rootsOf roots [.header, .constParam, .field, .constType] ++ exchanged (rootsOf roots [.call]) ++
    rootsOf roots [.formal, .member, .entry, .binding, .initializer]
  (all.flatMap (·.items)).filter fun s => match s.tok with
    | .fnArg .. => true
    | _ => false

/-- A declaration with the spans its reader met. -/
def withSites (d : DeclView) (m : Met) : DeclView :=
  let raw := Modules.indexed (rawSpelled m.roots)
  { d with
    argumentSites := siteTable d m.roots
    rawArgSites := raw.map fun (i, s) => (i, s.sites.argument)
    rawQualifierSites := raw.filterMap fun (i, s) => s.qualifier.map (i, ·) }

/-! ## Declarations -/

/-- The capability modifier a struct or an enum writes [TYPE-2]. -/
def readModifier (n : Tree) : Modifier :=
  if writes n "nocopy" then .nocopy else if writes n "nodrop" then .nodrop else .none

/-- A `field` or a `vfield`, `own` being the binders of its declaration, with
the names its type gives a client. -/
def readField (w : Where) (own : Binders) (variant : Option String) (n : Tree) :
    Got (Option (FieldView × List (Modules.Use × Option (Option String × String)))) :=
  match leaf? n .ident with
  | some x =>
    let t := typeOf w n
    (some ({ name := x.text, isPublic := writes n "public", readonly := writes n "readonly",
             ty := spelledToks t.1, variant, site := nodeSpan w.file n }, clientNames own (some (variant, x.text)) t.2.names),
      t.2 ++ { roots := [{ cls := .field, items := t.1 }] })
  | none => missing w n

/-- The proof forms of a struct. Their relations are read from the parse tree
(`Source.decls`), and the record keeps the uses of their paths. -/
def typeInvariants (w : Where) (n : Tree) : Met :=
  Met.join ((children n "type_invariant").map (readProof w))

def readStruct (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let gs := readGenerics w (child? n "generics")
  let fs := gather (readField w (headerBinders gs.1) none) (children n "field")
  ({ kind := .struct, name := x.text, header := { generics := gs.1 }, modifier := readModifier n,
     isOpaque := writes n "opaque", fields := fs.1.map (·.1), clientNames := fs.1.flatMap (·.2),
     site := nodeSpan w.file n },
    gs.2 ++ fs.2 ++ typeInvariants w n)

/-- A `variant`: its name and its payload fields. -/
def readVariant (w : Where) (own : Binders) (n : Tree) :
    Got (Option (String × List (FieldView × List (Modules.Use × Option (Option String × String))))) :=
  match leaf? n .typeid with
  | some v =>
    let fs := gather (readField w own (some v.text)) (((child? n "vfield_list").map (children · "vfield")).getD [])
    (some (v.text, fs.1), fs.2)
  | none => missing w n

def readEnum (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let gs := readGenerics w (child? n "generics")
  let vs := gather (readVariant w (headerBinders gs.1)) (children n "variant")
  let fs := vs.1.flatMap (·.2)
  ({ kind := .enum, name := x.text, header := { generics := gs.1 }, modifier := readModifier n,
     variants := vs.1.map (·.1), fields := fs.map (·.1), clientNames := fs.flatMap (·.2),
     site := nodeSpan w.file n }, gs.2 ++ vs.2)

/-- A `fn_decl`. A block makes a body, and without one the function ends in
its `doc` entry or in `;` [MOD-7]. -/
def readFn (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let w := { w with role := .signature }
  let gs := readGenerics w (child? n "generics")
  let own := headerBinders gs.1
  let sig := readSignature .header w own n
  let body := writes n "{"
  let stmts := readBody { w with role := .body } n
  ({ kind := .func, name := x.text, functionNameSite := some (tokSpan w.file x), body, doc := !body && (child? n "doc").isSome,
     header := { params := sig.1.params, results := sig.1.results, generics := gs.1, row := sig.1.row,
                 waits := sig.1.waits, repeatable := sig.1.repeatable, clauses := sig.1.clauses },
     clientNames := clientNames own none (gs.2.names ++ sig.2.names),
     stmts := if body then stmts.1 else [], site := nodeSpan w.file n },
    gs.2 ++ sig.2 ++ stmts.2)

/-- A member of an interface, a `fn_sig`. -/
def readMember (w : Where) (own : Binders) (n : Tree) : Got (Option MemberView) :=
  match leaf? n .ident with
  | some x =>
    let sig := readSignature .member w own n
    (some { name := x.text, sig := sig.1, site := nodeSpan w.file n }, sig.2)
  | none => missing w n

def readInterface (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let gs := readGenerics w (child? n "generics")
  let ms := gather (readMember w (headerBinders gs.1)) (children n "fn_sig")
  ({ kind := .interface, name := x.text, header := { generics := gs.1 }, members := ms.1,
     site := nodeSpan w.file n }, gs.2 ++ ms.2)

/-- A `fn_bind`. Its head spans the function and its arguments. -/
def readEntry (w : Where) (n : Tree) : Got (Option BindEntry) :=
  let c := readCallee w n true
  match leaf? n .ident, c.1, child? n "callee" with
  | some x, some r, some k =>
    let list := child? n "targs"
    let targs := readTargs w list
    let q := pathOf r.parts.whole
    let head := spanOf w.file (k.tokens ++ (list.map Tree.tokens).getD [])
    (some { member := x.text, fn := q, targs := targs.1.map spelledToks, site := nodeSpan w.file n,
            qualifier := r.bare.map spelledToks,
            qualifierSite := if r.parts.member.isSome then some (r.parts.applied w) else none },
      c.2 ++ targs.2 ++
      { roots := [{ cls := .entry,
                    head := some { tok := .fnArg q targs.1.length r.bare.length, sites := { argument := head } },
                    items := (r.bare ++ targs.1).flatten }] })
  | _, none, _ => (none, c.2)
  | _, _, _ => missing w n

def readBinding (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let (names, list) := groupParts n
  let args := readTargs w list
  let q := pathOf names
  let es := gather (readEntry w) (children n "fn_bind")
  let head := spanOf w.file (names ++ (list.map Tree.tokens).getD [])
  ({ kind := .binding, name := x.text, bindsTo := some (q, args.1.map spelledToks), entries := es.1,
     site := nodeSpan w.file n },
    pathUse w .typeName q (spanOf w.file names) ++ args.2 ++
    { roots := [{ cls := .binding, head := some { tok := .name q args.1.length, sites := { argument := head } },
                  items := args.1.flatten }] } ++ es.2)

def readConst (w : Where) (n : Tree) (x : Tok) : Got DeclView :=
  let t := typeOf w n
  let v := match child? n "cvalue" with
    | some c => readValue w c
    | none => ([], unreadNode w n)
  ({ kind := .constDecl, name := x.text, constTy := spelledToks t.1, cvalue := v.1,
     clientNames := clientNames {} none t.2.names, site := nodeSpan w.file n },
    t.2 ++ { roots := [{ cls := .constType, items := t.1 }] } ++ v.2)

/-- An `alias_decl`. The first component of its path is a root. -/
def readAlias (w : Where) (n : Tree) : Got (Option AliasView) :=
  match leaves n with
  | _ :: x :: _ :: root :: rest =>
    let names := (pathNames rest).filter (·.text != ";")
    (some { name := x.text, upper := satisfies x .typeid, path := rootedPath root names,
            pathSite := some (spanOf w.file (root :: names)), site := nodeSpan w.file n }, {})
  | _ => missing w n

/-! ## Items -/

/-- A declaration of the production `n`, its name being the first token of the
class its form gives it [GRAM-2]. -/
def readDecl (w : Where) (n : Tree) : Got (Option DeclView) :=
  let named (t : Terminal) (read : Where → Tree → Tok → Got DeclView) : Got (Option DeclView) :=
    match leaf? n t with
    | some x => let r := read w n x; (some (withSites r.1 r.2), r.2)
    | none => missing w n
  if n.prod == "fn_decl" then named .ident readFn
  else if n.prod == "struct_decl" then named .typeid readStruct
  else if n.prod == "enum_decl" then named .typeid readEnum
  else if n.prod == "interface_decl" then named .typeid readInterface
  else if n.prod == "binding_decl" then named .typeid readBinding
  else if n.prod == "const_decl" then named .ident readConst
  else missing w n

/-- An item. A node that derives no item has no view. -/
def itemOf (f : FileId) (item : Tree) : Got ItemView :=
  let w : Where := { file := f, role := .signature }
  let none' : ItemView := .heap (nodeSpan f item)
  match item.kids.filter (·.prod != "") with
  | [n] =>
    if n.prod == "alias_decl" then let r := readAlias w n; ((r.1.map .aliasItem).getD none', r.2)
    else if n.prod == "heap_decl" then (.heap (nodeSpan f n), {})
    else
      let r := readDecl w n
      ((r.1.map fun d => .decl { d with isPublic := writes item "public", selections := selectionsOf w n d }).getD none', r.2)
  | _ => (none', unreadNode w item)

def readItem (f : FileId) (item : Tree) : ItemView × List Modules.Use :=
  let r := itemOf f item
  (r.1, r.2.uses)

/-- The forms of an item that its view does not hold. -/
def unreadIn (f : FileId) (item : Tree) : List Unread := (itemOf f item).2.unread

end Kernel.ReadRecords
