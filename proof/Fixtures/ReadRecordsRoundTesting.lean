import Fixtures.ReadForms

/-!
# A record written back as source

The expected value is the source itself, by the productions GRAM-2 to GRAM-5,
CONST-1, CONST-2, EFF-1 and REL-1 of `spec/kernel-spec.md`. `Back` writes
an item's view as the grammar writes it, without the reader, and `flat` joins
the tokens of the item's tree. A field the reader drops, puts in another order
or gives to another part makes the two texts differ. DIAG-1 gives a node the
extent of its tokens, so the text at each site must also be what the view
holds there.

Left out on both sides is what the view does not hold by its documentation:
`doc` texts, the proof forms, `musttail`, an empty contract block and an empty
`else` block. A character literal of a const is compared by its scalar value.
-/

namespace Kernel.Modules.Fixtures.ReadRecordsRoundTesting

open Kernel.Modules
open Kernel.Modules.Fixtures.Forms (treeFrom itemsOf recordOf file demand)
open Kernel.ReadRecords (readItem unreadIn)

/-! ## The view as text -/

namespace Back

def joined (xs : List String) : String := ",".intercalate xs

def angle (xs : List String) : String := if xs.isEmpty then "" else "<" ++ joined xs ++ ">"

def path (q : Path) : String :=
  "::".intercalate ((match q.root with
    | .pkg => ["pkg"]
    | .std => ["std"]
    | .ident n => [n]
    | .here => []) ++ q.comps)

def term : CTerm → String
  | .num n => toString n
  | .name s => s

mutual
/-- The type at the front of a prefix stream, and what follows it. -/
partial def typeAt : TyW → String × TyW
  | [] => ("<no type>", [])
  | .prim k :: r => (k, r)
  | .const c :: r =>
    (term c.left ++ (match c.op with
      | some (op, mode, right) => op ++ mode ++ term right
      | none => ""), r)
  | .run :: r => let (t, r) := typeAt r; ("[" ++ t ++ "]", r)
  | .name q n :: r => let (as, r) := typesAt n r; (path q ++ angle as, r)
  | .fnArg q n k :: r =>
    let (own, r) := typesAt k r
    let (as, r) := typesAt n r
    let head := if own.isEmpty then path q
      else path { q with comps := q.comps.dropLast } ++ angle own ++ "::" ++ q.comps.getLast?.getD ""
    ("fn" ++ head ++ (if as.isEmpty then "" else "::" ++ angle as), r)

partial def typesAt : Nat → TyW → List String × TyW
  | 0, r => ([], r)
  | n + 1, r => let (t, r) := typeAt r; let (ts, r) := typesAt n r; (t :: ts, r)
end

def type (t : TyW) : String :=
  let (s, rest) := typeAt t
  if rest.isEmpty then s else s ++ "<more tokens>"

def types (ts : List TyW) : String := angle (ts.map type)

def token : STok → String
  | .path q => path q
  | .binder b => b
  | .lit s => s

def tokens (ts : List STok) : String := String.join (ts.map token)

def effects (ts : List STok) : String :=
  if ts == [.lit "pure"] then "pure" else
  let (s, some_) := ts.foldl (init := ("", false)) fun (s, some_) t =>
    if t == .lit "reads" || t == .lit "writes" then (s ++ (if some_ then ")," else "") ++ token t ++ "(", true)
    else (s ++ token t, some_)
  if some_ then s ++ ")" else s ++ "<no row>"

def clause : Clause → String
  | .requires e => "requires" ++ tokens e ++ ";"
  | .ensures e => "ensures" ++ tokens e ++ ";"
  | .define n e => "define" ++ n ++ "=" ++ tokens e ++ ";"

def param (p : Param) : String := p.name ++ ":" ++ p.kind ++ type p.ty

def signature (s : FnSigW) : String :=
  "(" ++ joined (s.params.map param) ++ ")->" ++
  (match s.results with
    | [r] => param r
    | rs => "(" ++ joined (rs.map param) ++ ")") ++
  effects s.row ++ (if s.waits then "waits" else "") ++ (if s.repeatable then "repeatable" else "") ++
  if s.clauses.isEmpty then "" else "contract{" ++ String.join (s.clauses.map clause) ++ "}"

/-- A group introduction's arguments in their written order: those apart at
their positions, and the binders in the places left. -/
def arguments (g : Generic) : List String :=
  ((List.range (g.binders.length + g.others.length)).foldl (init := (([] : List String), g.binders)) fun (out, bs) i =>
    match g.others.lookup i, bs with
    | some t, _ => (out ++ [type t], bs)
    | none, b :: bs => (out ++ [b], bs)
    | none, [] => (out ++ ["<no argument>"], [])).1

def generic (g : Generic) : String :=
  match g.kind, g.fnSig, g.group with
  | "", _, _ => g.name ++ (g.bound.map (":" ++ ·)).getD ""
  | "const", _, _ => "const" ++ g.name ++ ":" ++ type g.ty
  | "fn", some s, _ => "fn" ++ g.name ++ signature s
  | "interface", _, some q =>
    "interface" ++ path q ++ angle (arguments g) ++ if q.comps.getLast? == some g.name then "" else "<another name>"
  | _, _, _ => "<no parameter>"

def generics (gs : List Generic) : String := angle (gs.map generic)

mutual
def step : PStep → String
  | .field n => "." ++ n
  | .payload v f => "." ++ v ++ "." ++ f
  | .index a => "[" ++ atom a ++ "]"
  | .range a b => "[" ++ atom a ++ ".." ++ atom b ++ "]"
  | .referent => "^"

def steps : List PStep → String
  | [] => ""
  | s :: ss => step s ++ steps ss

def place : PlaceW → String
  | ⟨b, ss, _⟩ => b ++ steps ss

def atom : AtomW → String
  | .lit t s _ => t ++ if s.isEmpty then "" else "_" ++ type s
  | .read p => place p
  | .move p => "move" ++ place p
  | .borrow p => "&" ++ place p
end

def call (c : CallW) : String :=
  (if c.spawnSite.isSome then "spawn" else "") ++ path c.callee ++ types c.bare ++ (c.member.map ("::" ++ ·)).getD "" ++
  (if c.targs.isEmpty then "" else "::" ++ types c.targs) ++
  "(" ++ joined (c.args.map fun (n, a) => (if n.isEmpty then "" else n ++ ":") ++ atom a) ++ ")"

def expr : ExprW → String
  | .atom a => atom a
  | .infix op l r _ => atom l ++ op ++ atom r
  | .call c => call c

def binds (bs : List (String × String)) (rest : Bool) : String :=
  "(" ++ joined (bs.map (fun (f, x) => f ++ ":" ++ x) ++ if rest then [".."] else []) ++ ")"

def head : ArmHead → String
  | .variant v bs rest => v ++ binds bs rest
  | .lit t s => t ++ if s.isEmpty then "" else "_" ++ type s
  | .name x => x
  | .otherwise => "else"

def label (l : Option String) : String := (l.map ("@" ++ ·)).getD ""

mutual
/-- The statements of one block of a body. -/
partial def block (all : List StmtW) (scope : List Nat) : String :=
  String.join ((all.filter (·.scope == scope)).map (stmt all))

partial def stmt (all : List StmtW) (s : StmtW) : String :=
  let inside (k : Nat) := block all (s.scope ++ [k])
  match s.kind with
  | .letE x e => "let" ++ x ++ "=" ++ expr e ++ ";"
  | .letProp x e => "let" ++ x ++ "=propagate" ++ expr e ++ ";"
  | .letValue x k => "let" ++ x ++ "=" ++ inside k
  | .letList xs c => "let(" ++ joined xs ++ ")=" ++ call c ++ ";"
  | .letDestr q bare bs rest src moved =>
    "let" ++ path q ++ types bare ++ binds bs rest ++ "=" ++ (if moved then "move" else "") ++ place src ++ ";"
  | .assign t e _ => "set" ++ place t ++ "=" ++ expr e ++ ";"
  | .call c => call c ++ ";"
  | .ret es => "return" ++ joined (es.map expr) ++ ";"
  | .give e => "give" ++ expr e ++ ";"
  | .loop l k => "loop" ++ label l ++ "{" ++ inside k ++ "}"
  | .forLoop l x lo hi k => "for" ++ label l ++ "(" ++ x ++ "in" ++ atom lo ++ ".." ++ atom hi ++ "){" ++ inside k ++ "}"
  | .brk l => "break" ++ label l ++ ";"
  | .cont l => "continue" ++ label l ++ ";"
  | .guardS e => "when" ++ expr e
  | .atomicS hs k =>
    let body := all.filter (·.scope == s.scope ++ [k])
    let g := match body.head?.map (·.kind) with
      | some (.guardS e) => "when" ++ expr e
      | _ => ""
    "atomic" ++ joined (hs.map fun h => h.name ++ "=&" ++ place h.source) ++ g ++
      "{" ++ String.join ((body.drop (if g.isEmpty then 0 else 1)).map (stmt all)) ++ "}"
  | .ifS e a b => "if" ++ expr e ++ "{" ++ inside a ++ "}" ++ (if (inside b).isEmpty then "" else "else{" ++ inside b ++ "}")
  | .matchS e arms => "match" ++ expr e ++ "{" ++
      String.join (arms.map fun a => head a.head ++ "=>{" ++ inside a.inner ++ "}") ++ "}"
end

def field (f : FieldView) : String :=
  (if f.isPublic then "public" else "") ++ (if f.readonly then "readonly" else "") ++ f.name ++ ":" ++ type f.ty ++
    if f.variant.isSome then "" else ";"

def member (m : MemberView) : String := "fn" ++ m.name ++ signature m.sig

def entry (e : BindEntry) : String :=
  let head := if e.qualifier.isEmpty then path e.fn
    else path { e.fn with comps := e.fn.comps.dropLast } ++ types e.qualifier ++ "::" ++ e.fn.comps.getLast?.getD ""
  e.member ++ "=" ++ head ++ (if e.targs.isEmpty then "" else "::" ++ types e.targs) ++ ";"

/-- A STRING's text in its one spelling [FORM-7]. -/
def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '"' then "\\\"" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if c == '\r' then "\\r" else if 0x20 ≤ c.toNat && c.toNat ≤ 0x7e then toString c
    else "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}") ++ "\""

mutual
partial def valueAt : List CVTok → String × List CVTok
  | [] => ("<no value>", [])
  | .num n s :: r => (toString n ++ "_" ++ s, r)
  | .float t s :: r => (t ++ "_" ++ s, r)
  | .unitLit :: r => ("unit", r)
  | .str t :: r => (quoted t, r)
  | .ident n :: r => (n, r)
  | .list n :: r => let (vs, r) := valuesAt n r; ("[" ++ joined vs ++ "]", r)
  | .construct q as v fs :: r =>
    let (vs, r) := valuesAt fs.length r
    (path q ++ types as ++ (v.map ("::" ++ ·)).getD "" ++ "(" ++ joined ((fs.zip vs).map fun (f, v) => f ++ ":" ++ v) ++ ")", r)

partial def valuesAt : Nat → List CVTok → List String × List CVTok
  | 0, r => ([], r)
  | n + 1, r => let (v, r) := valueAt r; let (vs, r) := valuesAt n r; (v :: vs, r)
end

def value (v : List CVTok) : String :=
  let (s, rest) := valueAt v
  if rest.isEmpty then s else s ++ "<more tokens>"

def modifier : Modifier → String
  | .none => ""
  | .nocopy => "nocopy"
  | .nodrop => "nodrop"

def decl (d : DeclView) : String :=
  (if d.isPublic then "public" else "") ++ (if d.isOpaque then "opaque" else "") ++ modifier d.modifier ++
  match d.kind with
  | .func => "fn" ++ d.name ++ generics d.header.generics ++
      signature { params := d.header.params, results := d.header.results, row := d.header.row, waits := d.header.waits,
                  repeatable := d.header.repeatable, clauses := d.header.clauses } ++
      if d.body then "{" ++ block d.stmts [] ++ "}" else if d.doc then "doc" else ";"
  | .struct => "struct" ++ d.name ++ generics d.header.generics ++ "{" ++ String.join (d.fields.map field) ++ "}"
  | .enum => "enum" ++ d.name ++ generics d.header.generics ++ "{" ++ String.join (d.variants.map fun v =>
      v ++ "(" ++ joined ((d.fields.filter (·.variant == some v)).map field) ++ ");") ++ "}"
  | .interface => "interface" ++ d.name ++ generics d.header.generics ++ "{" ++
      String.join (d.members.map (member · ++ ";")) ++ "}"
  | .binding => "binding" ++ d.name ++ ":" ++ (d.bindsTo.map fun (q, as) => path q ++ types as).getD "<no interface>" ++
      "{" ++ String.join (d.entries.map entry) ++ "}"
  | .constDecl => "const" ++ d.name ++ ":" ++ type d.constTy ++ "=" ++ value d.cvalue ++ ";"

def item : ItemView → String
  | .heap _ => "programno_heap;"
  | .aliasItem a => "alias" ++ a.name ++ "=" ++ path a.path ++ ";"
  | .decl d => decl d

end Back

/-! ## The source as text -/

/-- The scalar value of a character literal's item [FORM-5]. -/
def scalar : List Char → Nat
  | ['\\', 'n'] => 10
  | ['\\', 't'] => 9
  | ['\\', 'r'] => 13
  | '\\' :: 'u' :: '{' :: hs => (hs.takeWhile (· != '}')).foldl (fun n c =>
      n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)) 0
  | ['\\', c] | [c] => c.toNat
  | _ => 0

/-- A character literal by its value: its item stands between the first quote
and the last. -/
def characterAsNumber (t : String) : String :=
  let suffix := (t.toList.reverse.takeWhile (· != '\'')).reverse
  toString (scalar ((t.toList.drop 1).take (t.length - suffix.length - 2))) ++ String.ofList suffix

partial def flat : Tree → String
  | .leaf t => if t.text == "musttail" then "" else t.text
  | .node p ks =>
    let all (ks : List Tree) : String := String.join (ks.map flat)
    let nodes (ks : List Tree) : List Tree := ks.filter (·.prod != "")
    let isLeaf (s : String) : Tree → Bool
      | .leaf t => t.text == s
      | .node .. => false
    if ["doc", "type_invariant", "invariant_stmt", "header_invariant", "apart_clause"].contains p then ""
    else if p == "contract_block" && (nodes ks).isEmpty then ""
    else if p == "loop_stmt" || p == "for_stmt" then
      let labels := all (ks.filter fun
        | .leaf t => t.shape == .label
        | .node .. => false)
      let bounds := all (ks.filter (·.prod == "for_binding"))
      (if p == "loop_stmt" then "loop" ++ labels else "for" ++ labels ++ "(" ++ bounds ++ ")") ++
        "{" ++ all (ks.filter (·.prod == "stmt")) ++ "}"
    else if p == "if_stmt" || p == "value_if" then
      let first := ks.takeWhile (!isLeaf "else" ·)
      let other := all (nodes (ks.drop first.length))
      all first ++ if other.isEmpty then "" else "else{" ++ other ++ "}"
    else if p == "fn_decl" && !ks.any (isLeaf "{") then
      all ks ++ if ks.any (·.prod == "doc") then "doc" else ""
    else if p == "cvalue" then
      String.join (ks.map fun
        | .leaf t => if t.shape == .chr then characterAsNumber t.text else t.text
        | k => flat k)
    else all ks

/-! ## The text at each site -/

/-- A record's text by byte offset. -/
abbrev Text := Array Nat

/-- The text a site spans, its white space and what the view leaves out
removed. -/
def spanned (text : Text) (s : Site) : String :=
  let bs := (text.extract s.start s.stop).toList.filter fun b => b != 0x20 && b != 0x0a
  ((asciiText bs).replace "musttail" "").replace "contract{}" ""

def bare (s : String) : String := s.replace " " ""

mutual
def stepSites : PStep → List (Site × String)
  | .index a => atomSites a
  | .range a b => atomSites a ++ atomSites b
  | _ => []

def stepsSites : List PStep → List (Site × String)
  | [] => []
  | s :: ss => stepSites s ++ stepsSites ss

def placeSites : PlaceW → List (Site × String)
  | ⟨b, ss, site⟩ => (site, b ++ Back.steps ss) :: stepsSites ss

def atomSites : AtomW → List (Site × String)
  | .lit t s site => [(site, Back.atom (.lit t s site))]
  | .read p | .move p | .borrow p => placeSites p
end

def callSites (c : CallW) : List (Site × String) :=
  (c.site, Back.call c) :: c.spawnSite.toList.map (·, "spawn") ++ (c.calleeSite.toList.map (·, Back.path c.callee)) ++ c.args.flatMap (atomSites ·.2)

def exprSites : ExprW → List (Site × String)
  | .atom a => atomSites a
  | .infix op l r site => (site, Back.expr (.infix op l r site)) :: atomSites l ++ atomSites r
  | .call c => callSites c

/-- The sites whose whole text a statement's view gives. A statement with
blocks may hold proof forms, so only its parts are here. -/
def stmtSites (s : StmtW) : List (Site × String) :=
  let whole := (s.site, Back.stmt [] s)
  match s.kind with
  | .letE _ e | .letProp _ e | .give e => whole :: exprSites e
  | .letList _ c | .call c => whole :: callSites c
  | .letDestr _ _ _ _ src _ => whole :: placeSites src
  | .assign t e _ => whole :: placeSites t ++ exprSites e
  | .ret es => whole :: es.flatMap exprSites
  | .brk _ | .cont _ => [whole]
  | .forLoop _ _ lo hi _ => atomSites lo ++ atomSites hi
  | .atomicS hs _ => hs.flatMap fun h => (h.site, h.name) :: placeSites h.source
  | .guardS e | .ifS e _ _ | .matchS e _ => exprSites e
  | .letValue .. | .loop .. => []

def useText (u : Use) : List (Site × String) := match u.kind with
  | .path _ q => [(u.site, Back.path q)]
  | _ => []

/-- The `fn` tokens of a written type, each with the tokens after it. -/
def functionTokens : TyW → List TyW
  | [] => []
  | .fnArg q n k :: r => (.fnArg q n k :: r) :: functionTokens r
  | _ :: r => functionTokens r

/-- Every token of a declaration's types and applications with the site the
view gives it, and each function argument's own site and its qualifier's
(`DeclView.argumentSites`, `rawArgSites`, `rawQualifierSites`). A call's and a
binding entry's head is its callee with the arguments, and is written with
other parts, so only its start is compared. -/
def tableSites (d : DeclView) : List (String × Option Site × String × Bool) :=
  let roots := (indexed d.constRoots).flatMap fun (i, _, ts, _) =>
    (List.range ts.length).flatMap fun j =>
      let sites := d.argumentSites.lookup (i, j)
      let named := s!"the type argument at {i}, {j}"
      let own := ts.drop j
      let whole := d.isTypeRoot i || j != 0
      let text := match whole, own with
        | false, .name q _ :: _ | false, .fnArg q _ _ :: _ => Back.path { q with comps := q.comps.take 1 }
        | _, _ => (Back.typeAt own).1
      let terms := match own with
        | .const c :: _ => (named ++ ", left", sites.bind (·.left), Back.term c.left, true) ::
            match c.op with
            | some (op, mode, right) => [(named ++ ", operator", sites.bind (·.operator), op ++ mode, true),
                (named ++ ", right", sites.bind (·.right), Back.term right, true)]
            | none => []
        | _ => []
      (named, sites.map (·.argument), text, whole) :: terms
  let raw := (indexed ((L3.rawItems d).flatMap fun (_, t, _) => functionTokens t)).flatMap fun (i, ts) =>
    (s!"function argument {i}", d.rawArgSites.lookup i, (Back.typeAt ts).1, true) ::
    match ts with
    | .fnArg q _ k :: r =>
      if q.memberQualifier?.isSome then
        [(s!"the qualifier of function argument {i}", d.rawQualifierSites.lookup i,
          Back.path { q with comps := q.comps.dropLast } ++ Back.angle (Back.typesAt k r).1, true)]
      else []
    | _ => []
  roots ++ raw

def declSites (d : DeclView) : List (Site × String) :=
  d.fields.map (fun f => (f.site, Back.field f)) ++ d.members.map (fun m => (m.site, Back.member m)) ++
  d.entries.map (fun e => (e.site, Back.entry e)) ++
  d.header.generics.flatMap (fun g => (g.site.toList.map (·, Back.generic g)) ++
    g.groupSite.toList.map (·, (g.group.map Back.path).getD "")) ++
  d.clientNames.flatMap (fun (u, _) => useText u) ++
  d.selections.flatMap (fun a => a.steps.filterMap fun
    | .field _ x site => some (site, x)
    | _ => none) ++ d.stmts.flatMap stmtSites

/-- What is wrong with an item's view and uses against its source. An item
with a form the view does not hold is not compared. -/
def faults (f : FileId) (text : Text) (n : Tree) : List String :=
  if !(unreadIn f n).isEmpty then [] else
  let (v, uses) := readItem f n
  let source := flat n
  let back := Back.item v
  let whole := if source == back then [] else [s!"the view gives {back}\n  of the source {source}"]
  let sites := uses.flatMap useText ++ match v with
    | .decl d => declSites d
    | .aliasItem a => (a.site, Back.item v) :: a.pathSite.toList.map (·, Back.path a.path)
    | .heap s => [(s, Back.item v)]
  let tables := match v with
    | .decl d => tableSites d
    | _ => []
  whole ++ (sites.filterMap fun (s, t) =>
      if spanned text s == bare t then none else some s!"{reprStr s} spans {spanned text s}, not {bare t}") ++
    tables.filterMap fun (what, s, t, exact) => match s with
      | none => some s!"{what}, {t}, has no site"
      | some s =>
        let got := spanned text s
        if got == bare t || !exact && got.startsWith (bare t) then none else some s!"{what} spans {got}, not {bare t}"

def faultsOf (src : String) : List String :=
  let text : Text := (bytesOf src).toArray
  let items := itemsOf src
  (if items.isEmpty && !src.isEmpty then [s!"no derivation: {src}"] else []) ++
    items.flatMap fun n => (faults file text n).map fun x => s!"{src}\n  {x}"

/-! ## Texts -/

-- each text of the grammar's forms, written back
#eval demand (Forms.texts.flatMap faultsOf)

/-- Forms inside one another and several of one kind side by side, with a name
of its own for each, so that a part given to its neighbour shows. -/
def dense : List String := [
  -- every kind of root of `constRoots` that a function has, twice
  "fn f<A, const n: T1<u8>, fn h(x: T2<n + 1>, y: &[T3<fn a1>]) -> (r: T4, s: T5<fn G1<u16>::m1>) reads(y[i..j].V.w), " ++
    "writes(y) waits contract { define d = x; requires h2(d) <= 1_u8; ensures r == s; }, const k: T6, " ++
    "interface p::I1<B, 7, T7<fn a2>, c, fn G2::m2::<u32>>, fn g() -> t: T8<n> pure>" ++
    "(v: T9<fn q::a3::<T10<2 * n>, u8>>, w: &[T11<fn G3<T12>::m3>], z: &T13) -> (o: T14<n -wrap 3>, e: pkg::T15<i8, i16>) " ++
    "reads(w.len), writes(z.V.a[i].b) { " ++
    "let x1 = c1::<T16<fn a4>, 5>(a: 1_i8, b: &w[2_i16..k1].f); let S1(..) = move s; " ++
    "let x2 = E1<T17<fn a5>, fn G4<u8>::m4>::V1(p: 3_i32); " ++
    "let (y1, y2) = q::G5<T18, 6>::m5::<fn a6, T19<n>>(4_i64, move s.b^[5_u16], z); " ++
    "let q::S2(a: a1, b: b1, ..) = s.t[6_u32].V.c; set a.b[7_u64][k .. 1_T]^ = 9_u8 +checked 10_u8; " ++
    "return musttail c2::<T20>(b[11_u8]), band(a, b), bnot(c), 1.5e-3_f32 / d[12_u8], 'x'_u8, ' '_u32, '_'_u8; }",
  -- blocks in blocks, with statements before, between and after them
  "fn f() -> r: unit pure { a(); if b(x: 1_u8) { c(); if d { e(); } else { g(); } h(); } else if i < j { k(); } else if l { } " ++
    "else { m(); match n { V(a: b) => { o(); loop @p { q(); break @p; } } W() => { } -3_i8 => { s(); } 'c'_u8 => { t(); } " ++
    "u => { } else => { v(); } } w(); } x(); for @y (z in 0_u8 .. a.len) { b(); let c = if d { give 1_u8; } else if e { " ++
    "give 2_u8; } else { let f = match g { A(..) => { give h; } B(a: i, ..) => { return j; } } give k; } continue @y; } l(); }",
  "fn f() -> r: unit pure { let a = if b { let c = if d { give e; } else { give g; } give h; } else { give i; } " ++
    "loop { for (j in k .. l, invariant m: n < o, apart (p, q) { use s(t); }) { invariant u: v < w { use (x < y); } z(); } } " ++
    "let (a, b, c) = propagate_all(); let d = propagate e::<u8>(f: g); }",
  -- generic literals and function arguments in clauses, each a name of the header with a site of its own
  "fn f<T: Int>(a: T) -> r: T pure contract { define l = 0_T + 1_U; requires g::<fn D, fn p::E<u8>, fn G<fn h>::m::<fn k>>(a) == 1_T; " ++
    "requires forall c(i in 0_T .. a): bor(i == 1_V, 1.5_f32 == 0_T); ensures r == 'a'_u8 - 0_T; };",
  -- several members, fields, variants and entries, each with types of its own
  "interface I<A, const n: T0> { fn m1(a: T1<fn a1>, b: &[T2<n>]) -> (r: T3, s: T4) reads(b); " ++
    "fn m2(b: q::T5<fn G::m>) -> r: T6 pure waits contract { requires b is not V; }; }",
  "public opaque nocopy struct S<A: drop, const n: T0, fn h(a: T1) -> r: T2<fn a1> pure> { public readonly a: T3<fn a2, A>; " ++
    "public b: q::T4<n * 2>; c: Slots<T5<n>, 9>; invariant i(s): s.a < 1_u8; }",
  "nodrop enum E<A, interface I<B>> { V1(public a: T1<fn a1>, b: T2); V2(); V3(c: T3<fn G<u8>::m::<n>>); }",
  "public binding B: q::I<T1<fn a1>, 3, fn G<T2>::m> { m1 = f1; m2 = q::f2::<T3, fn a2>; m3 = G1<T4<fn a3>>::m4::<T5, 6>; " ++
    "m5 = std::a::G2::m6; }",
  "const c: T1<T2<fn a1>, 4 /defined n> = q::S<T3<fn a2>, u8>(a: [1_u8, -2_i8, E::V(b: S2(), c: d)], " ++
    "e: T4<n>::W(f: \"a\\\"b\\\\\\n\\u{e9}\\u{1f600}\"), g: '\\''_u8, h: '\\u{e9}'_u32, i: -1.5e-3_f64, j: 0_T, k: [unit]);",
  "alias a = b::c::d::E; alias T = pkg::U; program no_heap; public const x: u8 = 'z'_u8;"]

#eval demand (dense.flatMap faultsOf)

/-! ## What the comparison finds -/

def sample : String := "fn f(a: T<fn g>) -> r: u8 pure { let x = h(1_u8, a.b); return x; }"

/-- Whether a changed view of `sample` no longer writes its source. -/
def found (g : DeclView → DeclView) : Bool :=
  (itemsOf sample).any fun n => match (readItem file n).1 with
    | .decl d => Back.decl (g d) != flat n && Back.decl d == flat n
    | _ => false

#guard found fun d => { d with stmts := d.stmts.drop 1 }
#guard found fun d => { d with stmts := d.stmts.map ({ · with scope := [0] }) }
#guard found fun d => { d with header := { d.header with row := [] } }
#guard found fun d => { d with header := { d.header with params := [] } }
-- a source whose offsets are one byte off its text
#guard (itemsOf sample).any fun n => (faults file (bytesOf (" " ++ sample)).toArray n).length > 5

end Kernel.Modules.Fixtures.ReadRecordsRoundTesting
