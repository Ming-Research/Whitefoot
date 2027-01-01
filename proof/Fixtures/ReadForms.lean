import Fixtures.Modules
import Fixtures.RecordSites
import Whitefoot.ReadRecords.Program

/-!
# What the item reader gives each form of the grammar

Each case is a source text and the record view written by hand from the
specification's grammar and the view's documentation. The views are compared without
their spans, which section C of `lake exe runs` compares on the conformance
cases. The texts of all the cases together take every alternative of every
production, every optional part and every repetition both ways (`untaken`), so
a form added to the grammar fails here until a case has it.
-/

namespace Kernel.Modules.Fixtures.Forms

open Kernel.Modules
open Kernel.ReadRecords (readItem unreadIn readGraph unreadGraph)

/-- The trees of a source text's items, whatever its layout. -/
def treeFrom (start src : String) : Option Tree :=
  match formTokens (src.length + 1) 0 (bytesOf src) with
  | .ok ts => (derive start ts).toOption
  | .error _ => none

def file : FileId := ([], "forms.wf")

def itemsOf (src : String) : List Tree := ((treeFrom "program" src).map Tree.kids).getD []

def recordOf (src : String) : RecordView :=
  L3.SourceRecord.assemble ((itemsOf src).map (readItem file))

/-- The items a text gives, without their spans. -/
def reads (src : String) : List ItemView := (Records.siteless (recordOf src)).items

def unread (src : String) : List ReadRecords.Form := ((itemsOf src).flatMap (unreadIn file)).map (·.form)

/-- Stops the build, naming each problem. -/
def demand (problems : List String) : IO Unit :=
  unless problems.isEmpty do throw (IO.userError ("\n".intercalate problems))

abbrev Case := String × List ItemView

def wrong (cases : List Case) : List String :=
  cases.filterMap fun (src, expected) =>
    let got := reads src
    if got == expected && (unread src).isEmpty then none
    else some s!"{src}\n  gives {reprStr got}\n  not   {reprStr expected}\n  unread {reprStr (unread src)}"

def z : Site := default

def pathOf (root : Root) (cs : List String) : Path := ⟨root, cs⟩

def fnD (header : Sig) (stmts : List StmtW := []) : DeclView :=
  { kind := .func, name := "f", body := true, header, stmts, site := z }

def unitR : List Param := [{ name := "r", ty := tyP "unit" }]

def pureRow : List STok := [.lit "pure"]

/-! ## Aliases, the heap declaration and structs [GRAM-2] -/

def aliasV (name : String) (upper : Bool) (path : Path) : ItemView := .aliasItem { name, upper, path, site := z }

def items : List Case := [
  ("", []),
  ("program no_heap;", [.heap z]),
  ("alias T = pkg::a::T; alias g = std::h; alias m = pkg; alias v = geo::v::Point;",
    [aliasV "T" true (pathOf .pkg ["a", "T"]), aliasV "g" false (pathOf .std ["h"]), aliasV "m" false (pathOf .pkg []),
     aliasV "v" false (pathOf (.ident "geo") ["v", "Point"])]),
  ("struct S { }", [.decl { kind := .struct, name := "S", site := z }]),
  ("public opaque nodrop struct S { doc \"d\"; public readonly a: u8; b: T; }",
    [.decl { kind := .struct, name := "S", isPublic := true, isOpaque := true, modifier := .nodrop, site := z,
             fields := [{ name := "a", isPublic := true, readonly := true, ty := tyP "u8", site := z },
                        { name := "b", ty := tyN "T", site := z }] }]),
  ("nocopy struct S<T, U: drop, V: copy, W: Eq, const n: u64, interface G<T>, interface p::H, interface pkg::I<K, 3>, " ++
    "fn h(x: T) -> r: U pure> { a: Box<T>; }",
    [.decl { kind := .struct, name := "S", modifier := .nocopy, site := z,
             header := { generics := [
               { name := "T" }, { name := "U", bound := some "drop" }, { name := "V", bound := some "copy" },
               { name := "W", bound := some "Eq" }, { name := "n", kind := "const", ty := tyP "u64" },
               { name := "G", kind := "interface", group := some (here "G"), binders := ["T"] },
               { name := "H", kind := "interface", group := some (pathOf (.ident "p") ["H"]) },
               { name := "I", kind := "interface", group := some (pkgP ["I"]), binders := ["K", "3"] },
               { name := "h", kind := "fn", fnSig := some { params := [{ name := "x", ty := tyN "T" }],
                                                            results := [{ name := "r", ty := tyN "U" }], row := pureRow } }] },
             fields := [{ name := "a", ty := tyN "Box" [tyN "T"], site := z }] }]),
  -- an argument of an introduction that is no single name stands apart at its position
  ("struct S<interface G<T, Box<u8>, pkg::U, fn h, 2 + n, u8>> { }",
    [.decl { kind := .struct, name := "S", site := z, header := { generics := [
      { name := "G", kind := "interface", group := some (here "G"), binders := ["T", "u8"],
        others := [(1, tyN "Box" [tyP "u8"]), (2, [.name (pkgP ["U"]) 0]), (3, [.fnArg (here "h") 0]),
                   (4, [.const { left := .num 2, op := some ("+", "", .name "n") }])] }] } }]),
  -- the view keeps no proof form of a struct
  ("struct S { a: u64; invariant small(s): s.a <= 3_u64; invariant (s): forall all(i in 0_u64 .. s.a): s.a <= 3_u64; }",
    [.decl { kind := .struct, name := "S", site := z, fields := [{ name := "a", ty := tyP "u64", site := z }] }]),
  ("public enum E { doc \"d\"; A(); B(public x: u8, y: T); }",
    [.decl { kind := .enum, name := "E", isPublic := true, variants := ["A", "B"], site := z,
             fields := [{ name := "x", isPublic := true, ty := tyP "u8", variant := some "B", site := z },
                        { name := "y", ty := tyN "T", variant := some "B", site := z }] }]),
  ("nocopy enum E<T> { A(x: T); }",
    [.decl { kind := .enum, name := "E", modifier := .nocopy, header := { generics := [{ name := "T" }] },
             variants := ["A"], fields := [{ name := "x", ty := tyN "T", variant := some "A", site := z }], site := z }]),
  ("enum E { A(x: u8, y: u8, z: T); }",
    [.decl { kind := .enum, name := "E", variants := ["A"], site := z,
             fields := [{ name := "x", ty := tyP "u8", variant := some "A", site := z },
                        { name := "y", ty := tyP "u8", variant := some "A", site := z },
                        { name := "z", ty := tyN "T", variant := some "A", site := z }] }]),
  ("nodrop enum E { }", [.decl { kind := .enum, name := "E", modifier := .nodrop, site := z }])]

#eval demand (wrong items)

/-! ## Interfaces, bindings and consts [GRAM-2, CONST-2] -/

def constOf (ty : TyW) (v : List CVTok) : ItemView :=
  .decl { kind := .constDecl, name := "c", constTy := ty, cvalue := v, site := z }

def bindingOf (to : Path) (args : List TyW) (entries : List BindEntry := []) : ItemView :=
  .decl { kind := .binding, name := "B", bindsTo := some (to, args), entries, site := z }

def groups : List Case := [
  ("interface I { }", [.decl { kind := .interface, name := "I", site := z }]),
  ("public interface I<T> { doc \"d\"; fn a() -> r: unit pure; " ++
    "fn b(x: &T, y: &[u8]) -> (r: T, s: u8) reads(x), writes(y) waits contract { requires y.len == 1_u64; }; }",
    [.decl { kind := .interface, name := "I", isPublic := true, header := { generics := [{ name := "T" }] }, site := z,
             members := [
               { name := "a", sig := { results := unitR, row := pureRow }, site := z },
               { name := "b", site := z, sig := {
                   params := [{ name := "x", kind := "&", ty := tyN "T" }, { name := "y", kind := "&", ty := [.run, .prim "u8"] }],
                   results := [{ name := "r", ty := tyN "T" }, { name := "s", ty := tyP "u8" }],
                   row := [.lit "reads", .binder "x", .lit "writes", .binder "y"], waits := true,
                   clauses := [.requires [.binder "y", .lit ".", .lit "len", .lit "==", .lit "1_u64"]] } }] }]),
  ("interface I { fn a() -> (r: T, s: u8, t: unit) pure; }",
    [.decl { kind := .interface, name := "I", site := z, members := [{ name := "a", site := z, sig := {
      results := [{ name := "r", ty := tyN "T" }, { name := "s", ty := tyP "u8" }, { name := "t", ty := tyP "unit" }],
      row := pureRow } }] }]),
  ("interface I { fn a() -> r: unit pure repeatable; }",
    [.decl { kind := .interface, name := "I", site := z,
             members := [{ name := "a", site := z, sig := { results := unitR, row := pureRow, repeatable := true } }] }]),
  ("binding B: I { }", [bindingOf (here "I") []]),
  ("binding B: I { m = g; }", [bindingOf (here "I") [] [{ member := "m", fn := here "g", site := z }]]),
  ("binding B: p::q::I { doc \"d\"; }", [bindingOf (pathOf (.ident "p") ["q", "I"]) []]),
  ("public binding B: std::I<u8, 4, fn g> { m = g; n = p::g::<u8>; o = D::m; q = pkg::D<T>::m::<fn k>; r = ineg.wrap; }",
    [.decl { kind := .binding, name := "B", isPublic := true, site := z,
             bindsTo := some (stdP ["I"], [tyP "u8", [.const { left := .num 4 }], [.fnArg (here "g") 0]]),
             entries := [
               { member := "m", fn := here "g", site := z },
               { member := "n", fn := pathOf (.ident "p") ["g"], targs := [tyP "u8"], site := z },
               { member := "o", fn := here' ["D", "m"], site := z },
               { member := "q", fn := pkgP ["D", "m"], qualifier := [tyN "T"], targs := [[.fnArg (here "k") 0]], site := z },
               { member := "r", fn := here "ineg.wrap", site := z }] }]),
  ("binding B: I<T> { }", [bindingOf (here "I") [tyN "T"]]),
  ("public const c: u8 = 3_u8;",
    [.decl { kind := .constDecl, name := "c", isPublic := true, constTy := tyP "u8", cvalue := [.num 3 "u8"], site := z }]),
  ("const c: i8 = -3_i8;", [constOf (tyP "i8") [.num (-3) "i8"]]),
  ("const c: f32 = 1.5_f32;", [constOf (tyP "f32") [.float "1.5" "f32"]]),
  ("const c: u8 = 'A'_u8;", [constOf (tyP "u8") [.num 65 "u8"]]),
  ("const c: unit = unit;", [constOf (tyP "unit") [.unitLit]]),
  ("const c: Str = \"a\\n\";", [constOf (tyN "Str") [.str "a\n"]]),
  ("const c: u8 = d;", [constOf (tyP "u8") [.ident "d"]]),
  ("const c: Array<u8, 1> = [1_u8];", [constOf (.name (here "Array") 2 :: [.prim "u8", .const { left := .num 1 }]) [.list 1, .num 1 "u8"]]),
  ("const c: T = [1_u8, d, 2_u8];", [constOf (tyN "T") [.list 3, .num 1 "u8", .ident "d", .num 2 "u8"]]),
  ("const c: T = S(a: 1_u8, b: d, c: 2_u8);",
    [constOf (tyN "T") [.construct (here "S") [] none ["a", "b", "c"], .num 1 "u8", .ident "d", .num 2 "u8"]]),
  ("const c: T = [[1_u8, d], S()];",
    [constOf (tyN "T") [.list 2, .list 2, .num 1 "u8", .ident "d", .construct (here "S") [] none []]]),
  ("const c: T = p::S<u8>(a: 1_u8);",
    [constOf (tyN "T") [.construct (pathOf (.ident "p") ["S"]) [tyP "u8"] none ["a"], .num 1 "u8"]]),
  ("const c: T = E::V(a: d, b: pkg::F<T, 2>::W());",
    [constOf (tyN "T") [.construct (here "E") [] (some "V") ["a", "b"], .ident "d",
      .construct (pkgP ["F"]) [tyN "T", [.const { left := .num 2 }]] (some "W") []]])]
where
  here' (cs : List String) : Path := ⟨.here, cs⟩

#eval demand (wrong groups)

/-! ## Written types [GRAM-3, CONST-1] -/

def consts : List (String × List WTok) :=
  [("7", [.const { left := .num 7 }]), ("2 * n", [.const { left := .num 2, op := some ("*", "", .name "n") }]),
   ("n +wrap 1", [.const { left := .name "n", op := some ("+", "wrap", .num 1) }]),
   ("n - m", [.const { left := .name "n", op := some ("-", "", .name "m") }])]

def types : List (String × TyW) :=
  ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "unit"].map (fun p => (p, tyP p)) ++
  consts.map (fun (s, t) => (s!"A<{s}>", .name (here "A") 1 :: t)) ++
  [("T", tyN "T"), ("pkg::T", [.name (pkgP ["T"]) 0]), ("std::a::b::T<u8, T>",
     [.name (stdP ["a", "b", "T"]) 2, .prim "u8", .name (here "T") 0]),
   ("p::T", [.name (pathOf (.ident "p") ["T"]) 0]),
   -- an IDENT alone is a const argument
   ("A<N, n>", [.name (here "A") 2, .name (here "N") 0, .const { left := .name "n" }]),
   ("A<fn g>", [.name (here "A") 1, .fnArg (here "g") 0]),
   ("A<fn p::g::<u8, B<T>>>", [.name (here "A") 1, .fnArg (pathOf (.ident "p") ["g"]) 2, .prim "u8", .name (here "B") 1,
     .name (here "T") 0]),
   ("A<fn D<u8>::m::<T>>", [.name (here "A") 1, .fnArg ⟨.here, ["D", "m"]⟩ 1 1, .prim "u8", .name (here "T") 0]),
   ("A<fn p::D::m>", [.name (here "A") 1, .fnArg (pathOf (.ident "p") ["D", "m"]) 0]),
   -- a type's name with no member is still looked up as the function argument
   ("A<fn p::D>", [.name (here "A") 1, .fnArg (pathOf (.ident "p") ["D"]) 0]),
   ("A<fn ineg.wrap>", [.name (here "A") 1, .fnArg (here "ineg.wrap") 0])]

#eval demand (wrong (types.map fun (s, t) =>
  (s!"struct S \{ a: {s}; }", [.decl { kind := .struct, name := "S", site := z, fields := [{ name := "a", ty := t, site := z }] }])))

/-! ## Functions and contracts [GRAM-2, EFF-1, REL-1] -/

def functions : List Case := [
  ("fn f() -> r: unit pure;", [.decl { kind := .func, name := "f", header := { results := unitR, row := pureRow }, site := z }]),
  ("public fn f() -> r: unit pure doc \"d\";",
    [.decl { kind := .func, name := "f", isPublic := true, doc := true, header := { results := unitR, row := pureRow }, site := z }]),
  ("fn f(a: &T) -> (r: T, s: u8) reads(a) { }",
    [.decl (fnD { params := [{ name := "a", kind := "&", ty := tyN "T" }],
                  results := [{ name := "r", ty := tyN "T" }, { name := "s", ty := tyP "u8" }],
                  row := [.lit "reads", .binder "a"] })]),
  ("fn f() -> r: unit pure repeatable { }", [.decl (fnD { results := unitR, row := pureRow, repeatable := true })]),
  ("fn f() -> r: unit pure { doc \"d\"; }", [.decl (fnD { results := unitR, row := pureRow })]),
  ("fn f<T>(a: T, b: &T, c: &[T]) -> (r: T, s: p::T, t: unit) reads(a), writes(b.x), reads(b.V.y), writes(c[i]), " ++
    "reads(c[i..j].x) waits contract { } { }",
    [.decl (fnD {
      generics := [{ name := "T" }], waits := true,
      params := [{ name := "a", ty := tyN "T" }, { name := "b", kind := "&", ty := tyN "T" },
                 { name := "c", kind := "&", ty := .run :: tyN "T" }],
      results := [{ name := "r", ty := tyN "T" }, { name := "s", ty := [.name (pathOf (.ident "p") ["T"]) 0] },
                  { name := "t", ty := tyP "unit" }],
      row := [.lit "reads", .binder "a", .lit "writes", .binder "b", .lit ".x", .lit "reads", .binder "b", .lit ".V.y",
              .lit "writes", .binder "c", .lit "[i]", .lit "reads", .binder "c", .lit "[i..j]", .lit ".x"] })])]

#eval demand (wrong functions)

/-- A contract block over the parameters `a` and `b`, the type parameter `T`
and the function parameter `h`, with its clauses. -/
def contracts : List (String × List Clause) :=
  let a : STok := .binder "a"
  let b : STok := .binder "b"
  let l (ws : List String) : List STok := ws.map .lit
  [ ("", []),
    ("define w = a + 1_u64; define x = w; requires w * 2_u64 <= b; requires a - (b) unchanged; ensures r == entry(a);",
      [.define "w" (a :: l ["+", "1_u64"]), .define "x" [.binder "w"],
       .requires (.binder "w" :: l ["*", "2_u64", "<="] ++ [b]), .requires ([a] ++ l ["-", "("] ++ [b] ++ l [")", "unchanged"]),
       .ensures (.binder "r" :: l ["==", "entry", "("] ++ [a] ++ l [")"])]),
    ("requires a is Some; requires a is not Some; requires a;",
      [.requires (a :: l ["is", "Some"]), .requires (a :: l ["is", "not", "Some"]), .requires [a]]),
    ("requires band(a, bnot(b)); requires bor(a, b); requires bxor(a, b);",
      [.requires (l ["band", "("] ++ [a] ++ l [",", "bnot", "("] ++ [b] ++ l [")", ")"]),
       .requires (l ["bor", "("] ++ [a] ++ l [","] ++ [b] ++ l [")"]),
       .requires (l ["bxor", "("] ++ [a] ++ l [","] ++ [b] ++ l [")"])]),
    ("requires a +defined b; requires a -defined b; requires a *defined b; requires a /defined b; requires a %defined b;",
      ["+defined", "-defined", "*defined", "/defined", "%defined"].map fun o => .requires [a, .lit o, b]),
    ("requires forall all(i in 0_u64 .. b): i < a;",
      [.requires (l ["forall"] ++ [.binder "all"] ++ l ["("] ++ [.binder "i"] ++ l ["in", "0_u64", ".."] ++ [b] ++ l [")", ":"] ++
        [.binder "i", .lit "<", a])]),
    ("ensures forall all(i in a .. b, j in i .. b) when i < j, j < b: i < a, a < j;",
      let i : STok := .binder "i"
      let j : STok := .binder "j"
      [.ensures (l ["forall"] ++ [.binder "all"] ++ l ["("] ++ [i] ++ l ["in"] ++ [a] ++ l [".."] ++ [b] ++ l [","] ++ [j] ++ l ["in"] ++
        [i] ++ l [".."] ++ [b] ++ l [")", "when"] ++ [i] ++ l ["<"] ++ [j] ++ l [","] ++ [j] ++ l ["<"] ++ [b] ++ l [":"] ++ [i] ++
        l ["<"] ++ [a] ++ l [","] ++ [a] ++ l ["<"] ++ [j])]),
    ("define w = a + b - 1_u64; requires w <= b;",
      [.define "w" (a :: .lit "+" :: b :: l ["-", "1_u64"]), .requires [.binder "w", .lit "<=", b]]),
    ("ensures forall all(i in a .. b, j in a .. b, k in a .. b) when i < j: i < a, j < a, k < a;",
      let i : STok := .binder "i"
      let j : STok := .binder "j"
      let k : STok := .binder "k"
      let span : List STok := [.lit "in", a, .lit "..", b]
      [.ensures ([.lit "forall", .binder "all", .lit "(", i] ++ span ++ [.lit ",", j] ++ span ++ [.lit ",", k] ++ span ++
        [.lit ")", .lit "when", i, .lit "<", j, .lit ":", i, .lit "<", a, .lit ",", j, .lit "<", a, .lit ",", k, .lit "<", a])]),
    ("ensures forall all(i in a .. b) when i < a, i < b, a < b: i < a;",
      let i : STok := .binder "i"
      [.ensures [.lit "forall", .binder "all", .lit "(", i, .lit "in", a, .lit "..", b, .lit ")", .lit "when", i, .lit "<", a,
        .lit ",", i, .lit "<", b, .lit ",", a, .lit "<", b, .lit ":", i, .lit "<", a]]),
    ("ensures when Three(x: v, y: w, z: u): v == w;",
      [.ensures (l ["when", "Three", "(", "x", ":"] ++ [.binder "v"] ++ l [",", "y", ":"] ++ [.binder "w"] ++ l [",", "z", ":"] ++
        [.binder "u"] ++ l [")", ":"] ++ [.binder "v", .lit "==", .binder "w"])]),
    ("ensures when Some(value: v): v == a; ensures when r is Both(x: v, y: w): v == w;",
      [.ensures (l ["when", "Some", "(", "value", ":"] ++ [.binder "v"] ++ l [")", ":"] ++ [.binder "v", .lit "==", a]),
       .ensures (l ["when"] ++ [.binder "r"] ++ l ["is", "Both", "(", "x", ":"] ++ [.binder "v"] ++ l [",", "y", ":"] ++ [.binder "w"] ++
         l [")", ":"] ++ [.binder "v", .lit "==", .binder "w"])]),
    ("requires a == n; requires h(a) == p::g::<T, u8, U>(x: a) + D<T>::m(b);",
      [.requires [a, .lit "==", .path (here "n")],
       .requires ([.binder "h"] ++ l ["("] ++ [a] ++ l [")", "=="] ++ [.path (pathOf (.ident "p") ["g"])] ++ l ["::", "<"] ++
         [.binder "T"] ++ l [",", "u8", ","] ++ [.path (here "U")] ++ l [">", "(", "x", ":"] ++ [a] ++ l [")", "+"] ++
         [.path (here "D")] ++ l ["<"] ++ [.binder "T"] ++ l [">", "::", "m", "("] ++ [b] ++ l [")"])])]

#eval demand (wrong (contracts.map fun (s, cs) =>
  (s!"fn f<T, fn h(x: u64) -> r: u64 pure>(a: u64, b: u64) -> r: u64 pure contract \{ {s} };",
    [.decl { kind := .func, name := "f", site := z, header := {
      generics := [{ name := "T" }, { name := "h", kind := "fn", fnSig := some {
        params := [{ name := "x", ty := tyP "u64" }], results := [{ name := "r", ty := tyP "u64" }], row := pureRow } }],
      params := [{ name := "a", ty := tyP "u64" }, { name := "b", ty := tyP "u64" }],
      results := [{ name := "r", ty := tyP "u64" }], row := pureRow, clauses := cs } }])))

/-! ## Statements and expressions [GRAM-4, GRAM-5] -/

def r (x : String) (steps : List PStep := []) : AtomW := rd x z steps
def one : AtomW := lit "1" "u8" z
def st (k : StmtKind) (scope : List Nat := []) : StmtW := stmt k z scope
def callOf (q : Path) (args : List (String × AtomW) := []) (targs bare : List TyW := []) (member : Option String := none) : CallW :=
  { callee := q, args, targs, bare, member, site := z }
def expr (e : ExprW) : List StmtW := [st (.letE "x" e)]

/-- Each expression as the initializer of `let x`. -/
def exprs : List (String × ExprW) :=
  [("1_u8", .atom one), ("unit", .atom (lit "unit" "" z)), ("'a'_u8", .atom (lit "'a'" "u8" z)),
   ("1.5_f64", .atom (lit "1.5" "f64" z)), ("1_T", .atom (.lit "1" (tyN "T") z)),
   ("a", .atom (r "a")), ("move a.b", .atom (mv "a" z [.field "b"])), ("&a^", .atom (.borrow (place "a" z [.referent]))),
   ("a.V.b[1_u8][i.k..&j]", .atom (r "a" [.payload "V" "b", .index one, .range (r "i" [.field "k"]) (.borrow (place "j" z))])),
   ("f()", .call (callOf (here "f"))), ("f(a, 1_u8)", .call (callOf (here "f") [("", r "a"), ("", one)])),
   ("f(a)", .call (callOf (here "f") [("", r "a")])),
   ("f(a, b, c)", .call (callOf (here "f") [("", r "a"), ("", r "b"), ("", r "c")])),
   ("S(a: a, b: b, c: c)", .call (callOf (here "S") [("a", r "a"), ("b", r "b"), ("c", r "c")])),
   ("p::f::<u8>(k: a)", .call (callOf (pathOf (.ident "p") ["f"]) [("k", r "a")] [tyP "u8"])),
   ("pkg::q::f(k: a, l: 1_u8)", .call (callOf (pkgP ["q", "f"]) [("k", r "a"), ("l", one)])),
   ("std::S<T>()", .call (callOf (stdP ["S"]) (bare := [tyN "T"]))),
   ("S(a: 1_u8)", .call (callOf (here "S") [("a", one)])),
   ("E::V()", .call (callOf (here "E") (member := some "V"))), ("G<u8>::m(a)", .call (callOf (here "G") [("", r "a")] [] [tyP "u8"] (some "m"))),
   ("p::E<T>::V()", .call (callOf (pathOf (.ident "p") ["E"]) [] [] [tyN "T"] (some "V"))),
   ("p::G::m()", .call (callOf (pathOf (.ident "p") ["G"]) (member := some "m"))),
   ("p::S()", .call (callOf (pathOf (.ident "p") ["S"]))),
   ("cvt::<u8>(a)", .call (callOf (here "cvt") [("", r "a")] [tyP "u8"])),
   ("spawn f()", .call { (callOf (here "f")) with spawnSite := some z }),
   ("musttail f()", .call (callOf (here "f"))),
   ("ineg.wrap(a, 1_u8)", .call (callOf (here "ineg.wrap") [("", r "a"), ("", one)])),
   ("bnot(a)", .call (callOf (here "bnot") [("", r "a")]))] ++
  ["band", "bor", "bxor"].map (fun o => (s!"{o}(a, 1_u8)", .call (callOf (here o) [("", r "a"), ("", one)]))) ++
  (((production? "infix_op").toList ++ (production? "compare_op").toList).flatMap fun p => p.rhs.atoms).map
    fun o => (s!"a {o} 1_u8", .infix o (r "a") one z)

def fnOf (body : String) (stmts : List StmtW) : Case :=
  (s!"fn f() -> r: unit pure \{ {body} }", [.decl (fnD { results := unitR, row := pureRow } stmts)])

#eval demand (wrong (exprs.map fun (s, e) => fnOf s!"let x = {s};" (expr e)))

def bodies : List (String × List StmtW) := [
  ("spawn f(); f();", [st (.call { (callOf (here "f")) with spawnSite := some z }), st (.call (callOf (here "f")))]),
  ("let x = propagate f();", [st (.letProp "x" (.call (callOf (here "f"))))]),
  ("let (x, y) = f(); let (x, y, w) = f();",
    [st (.letList ["x", "y"] (callOf (here "f"))), st (.letList ["x", "y", "w"] (callOf (here "f")))]),
  ("let S() = a; let S(..) = move a; let S(b: x) = a; let p::S(b: x, c: y, ..) = a.d;",
    [st (.letDestr (here "S") [] [] false (place "a" z) false), st (.letDestr (here "S") [] [] true (place "a" z) true),
     st (.letDestr (here "S") [] [("b", "x")] false (place "a" z) false),
     st (.letDestr (pathOf (.ident "p") ["S"]) [] [("b", "x"), ("c", "y")] true (place "a" z [.field "d"]) false)]),
  ("set a.b = 1_u8; f(); return a; return 1_u8, a;",
    [st (.assign (place "a" z [.field "b"]) (.atom one) true), st (.call (callOf (here "f"))), st (.ret [.atom (r "a")]),
     st (.ret [.atom one, .atom (r "a")])]),
  -- a block's number is the count of the blocks opened before it
  ("loop { } loop @out { break; break @out; continue; } continue @in;",
    [st (.loop none 0), st (.loop (some "out") 1), st (.brk none) [1], st (.brk (some "out")) [1], st (.cont none) [1],
     st (.cont (some "in"))]),
  ("loop (invariant a: x < y) { } loop @l (invariant a: x < y, invariant forall b(i in x .. y): i < y) { f(); }",
    [st (.loop none 0), st (.loop (some "l") 1), st (.call (callOf (here "f"))) [1]]),
  ("for (i in 1_u8 .. a) { } for @l (i in a .. b, invariant c: i < b, invariant d: i < b, apart (i, j) { }) { f(); }",
    [st (.forLoop none "i" one (r "a") 0), st (.forLoop (some "l") "i" (r "a") (r "b") 1), st (.call (callOf (here "f"))) [1]]),
  ("for (i in a .. b, apart (i, j) { use c(i, j); use (i < j); use k times (i < j); }) { }",
    [st (.forLoop none "i" (r "a") (r "b") 0)]),
  ("return a, b, c; let S(b: x, c: y, d: w) = a;",
    [st (.ret [.atom (r "a"), .atom (r "b"), .atom (r "c")]),
     st (.letDestr (here "S") [] [("b", "x"), ("c", "y"), ("d", "w")] false (place "a" z) false)]),
  ("loop (invariant a: x < y, invariant c: x < y, invariant d: x < y) { }", [st (.loop none 0)]),
  ("for (i in a .. b, invariant c: i < b) { f(); g(); } for (i in a .. b, apart (i, j) { use c(i, j); }) { }",
    [st (.forLoop none "i" (r "a") (r "b") 0), st (.call (callOf (here "f"))) [0], st (.call (callOf (here "g"))) [0],
     st (.forLoop none "i" (r "a") (r "b") 1)]),
  ("if a { } else { f(); g(); } let x = if a { f(); g(); } else { }",
    [st (.ifS (.atom (r "a")) 0 1), st (.call (callOf (here "f"))) [1], st (.call (callOf (here "g"))) [1],
     st (.letValue "x" 2), st (.ifS (.atom (r "a")) 3 4) [2], st (.call (callOf (here "f"))) [2, 3],
     st (.call (callOf (here "g"))) [2, 3]]),
  ("invariant c: a < b; invariant c: a < b { use d(a); } invariant c: a < b { use d(a, b); use (a < b); } f();",
    [st (.call (callOf (here "f")))]),
  ("if a { } if a { f(); } else { } if a { } else if b { f(); g(); } else { g(); }",
    [st (.ifS (.atom (r "a")) 0 1), st (.ifS (.atom (r "a")) 2 3), st (.call (callOf (here "f"))) [2],
     st (.ifS (.atom (r "a")) 4 5), st (.ifS (.atom (r "b")) 6 7) [5], st (.call (callOf (here "f"))) [5, 6],
     st (.call (callOf (here "g"))) [5, 6], st (.call (callOf (here "g"))) [5, 7]]),
  ("match a { else => { } } match a { V() => { } W(..) => { f(); } X(b: x) => { } Y(b: x, c: y, ..) => { g(); g(); } " ++
    "1_u8 => { } k => { } }",
    [st (.matchS (.atom (r "a")) [{ head := .otherwise, inner := 0, site := z }]),
     st (.matchS (.atom (r "a")) [
      { head := .variant "V" [] false, inner := 1, site := z }, { head := .variant "W" [] true, inner := 2, site := z },
      { head := .variant "X" [("b", "x")] false, inner := 3, site := z },
      { head := .variant "Y" [("b", "x"), ("c", "y")] true, inner := 4, site := z },
      { head := .lit "1" (tyP "u8"), inner := 5, site := z }, { head := .name "k", inner := 6, site := z }]),
     st (.call (callOf (here "f"))) [2], st (.call (callOf (here "g"))) [4], st (.call (callOf (here "g"))) [4]]),
  ("let x = if a { give 1_u8; } else { give a; } " ++
    "let y = if a { } else if b { } else { f(); f(); } " ++
    "let w = match a { V() => { give 1_u8; } else => { } } let v = match a { else => { f(); } }",
    [st (.letValue "x" 0), st (.ifS (.atom (r "a")) 1 2) [0], st (.give (.atom one)) [0, 1], st (.give (.atom (r "a"))) [0, 2],
     st (.letValue "y" 3), st (.ifS (.atom (r "a")) 4 5) [3], st (.ifS (.atom (r "b")) 6 7) [3, 5],
     st (.call (callOf (here "f"))) [3, 5, 7], st (.call (callOf (here "f"))) [3, 5, 7],
     st (.letValue "w" 8), st (.matchS (.atom (r "a")) [{ head := .variant "V" [] false, inner := 9, site := z },
       { head := .otherwise, inner := 10, site := z }]) [8], st (.give (.atom one)) [8, 9],
     st (.letValue "v" 11), st (.matchS (.atom (r "a")) [{ head := .otherwise, inner := 12, site := z }]) [11],
     st (.call (callOf (here "f"))) [11, 12]])]

#eval demand (wrong (bodies.map fun (s, ss) => fnOf s ss))

/-! ## The forms the view does not hold -/

/-- Each text with the text of every form it leaves unread, in order. -/
def unreads : List (String × List (ReadRecords.Form × String)) := [
  ("f(); atomic a = &b { f(); } f();", []),
  ("atomic a = &b, c = &d.e when a < c { } atomic a = &b { spawn f(); f(); }",
    []),
  ("let x = spawn p::f(a); if a { spawn f(); }", []),
  ("let x = entry(a.b)^; f(entry(b));", [(.entryPlace, "entry(a.b)"), (.entryPlace, "entry(b)")]),
  ("f(entry(a.b^).c);", [(.entryPlace, "entry(a.b^)")]),
  ("atomic a = &b, c = &d, e = &g { }", []),
  ("let x = f(a);", [])]

def sliced (src : String) (s : Site) : String :=
  String.ofList ((src.toList.drop s.start).take (s.stop - s.start))

#eval demand (unreads.filterMap fun (body, expected) =>
  let src := (fnOf body []).1
  let got := (itemsOf src).flatMap (unreadIn file) |>.map fun u => (u.form, sliced src u.site)
  if got == expected && !(itemsOf src).isEmpty then none else some s!"{src}\n  leaves unread {reprStr got}")

/-- The atomic block has its own scope and retains the order of all three calls. -/
def besideAtomic : Bool := reads (fnOf "f(); atomic a = &b { g(); } h();" []).1 ==
  [.decl (fnD { results := unitR, row := pureRow } [
    st (.call (callOf (here "f"))), st (.atomicS [⟨"a", z, place "b" z⟩] 0),
    st (.call (callOf (here "g"))) [0], st (.call (callOf (here "h")))])]

#guard besideAtomic

/-- A production no reader has an arm for is reported, not dropped: here the
derivation of the grammar is not asked for. -/
def unknownItem : Tree := .node "item" [.node "other_decl" []]
#guard (unreadIn file unknownItem).map (·.form) == [.node "other_decl"]
#guard (unreadIn file (.node "item" [])).map (·.form) == [.node "item"]

/-- A tree whose field binds have lost their binder. -/
partial def withoutBinders : Tree → Tree
  | .leaf t => .leaf t
  | .node p ks => .node p (if p == "fieldbind" then ks.take 2 else ks.map withoutBinders)

/-- The forms left unread of a body whose field binds have no binder. -/
def unboundIn (body : String) : List ReadRecords.Form :=
  ((itemsOf (fnOf body []).1).map withoutBinders).flatMap fun i => (unreadIn file i).map (·.form)

#guard unboundIn "let S(a: x) = s;" == [.node "fieldbind"]
#guard unboundIn "match o { Some(value: y) => { } None() => { } }" == [.node "fieldbind"]

/-! ## The uses of written paths -/

/-- The paths a text's record keeps, each with its domain and role. -/
def usesOf (src : String) : List (Domain × Path × Role) :=
  (recordOf src).uses.filterMap fun u => match u.kind with
    | .path d q => some (d, q, u.role)
    | _ => none

/-- A binding's entry and a function argument with no member are looked up as
functions, whatever the last name is [FN-3], and one with a member by its
group. -/
def usedPaths : List (String × List (Domain × Path × Role)) := [
  ("binding B: p::I<p::T> { m = p::D; n = p::D<p::T>::m; o = D::m; }",
    [(.typeName, pathOf (.ident "p") ["I"], .signature), (.typeName, pathOf (.ident "p") ["T"], .signature),
     (.callable, pathOf (.ident "p") ["D"], .signature), (.typeName, pathOf (.ident "p") ["D"], .signature),
     (.typeName, pathOf (.ident "p") ["T"], .signature)]),
  ("struct S { a: A<fn p::T>; b: A<fn p::g::<p::T>>; }",
    [(.callable, pathOf (.ident "p") ["T"], .signature), (.callable, pathOf (.ident "p") ["g"], .signature),
     (.typeName, pathOf (.ident "p") ["T"], .signature)]),
  ("fn f(a: p::T) -> r: unit pure contract { requires p::g(a) == a; } { let x = p::S(); invariant c: p::h(a) < a { use (p::k(a) < a); } }",
    [(.typeName, pathOf (.ident "p") ["T"], .signature), (.callable, pathOf (.ident "p") ["g"], .contract),
     (.typeName, pathOf (.ident "p") ["S"], .body), (.callable, pathOf (.ident "p") ["h"], .invariant),
     (.callable, pathOf (.ident "p") ["k"], .certificateStep)]),
  ("struct S<fn h(x: p::T) -> r: unit pure> { a: u8; invariant s(x): p::g(x) < x; }",
    [(.typeName, pathOf (.ident "p") ["T"], .fnFormal), (.callable, pathOf (.ident "p") ["g"], .invariant)])]

#eval demand (usedPaths.filterMap fun (src, expected) =>
  let got := usesOf src
  if got == expected then none else some s!"{src}\n  uses {reprStr got}")

/-! ## Graph records [MOD-1] -/

def graphText : String :=
  "package geo = \"../geo\"; package b = \"../b\"; pkg: []; pkg::a: [pkg]; pkg::a::b: [std::io, geo::v]; " ++
  "entry main = pkg::a::main; entry small = pkg::go { no_heap; }"

def shortGraph : String := "package geo = \"../geo\"; pkg: [pkg::a, pkg::b, std::io]; entry main = pkg::main;"

def graphView : GraphRecord :=
  { bindings := [{ name := "geo", location := "../geo", site := z }, { name := "b", location := "../b", site := z }],
    rows := [row [] [], row ["a"] [pkgP []], row ["a", "b"] [stdP ["io"], pathOf (.ident "geo") ["v"]]],
    entries := [entryOf "main" ["a", "main"] false, entryOf "small" ["go"] true] }

#guard ((treeFrom "graph_file" graphText).map fun t => Reader.graphShape (readGraph file t)) == some graphView
#guard ((treeFrom "graph_file" graphText).map (unreadGraph file)) == some []
#guard ((treeFrom "graph_file" shortGraph).map fun t => Reader.graphShape (readGraph file t)) == some
  { bindings := [{ name := "geo", location := "../geo", site := z }],
    rows := [row [] [pkgP ["a"], pkgP ["b"], stdP ["io"]]], entries := [entryOf "main" ["main"] false] }
#guard ((treeFrom "graph_file" "a: [];").map fun t => (readGraph file t).rows.map (·.path)) == some [pathOf (.ident "a") []]
#guard ((treeFrom "graph_file" "std::a: [];").map fun t => (readGraph file t).rows.map (·.path)) == some [stdP ["a"]]

/-! ## Every choice of the grammar is taken -/

/-- A choice of a right-hand side: its production, its place, and which
alternative it takes, or how often it repeats, two standing for more. -/
abbrev Choice := String × List Nat × Nat

mutual
/-- The choices a right-hand side offers. -/
def offered (p : String) (at' : List Nat) : Ebnf → List Choice
  | .term _ | .ref _ => []
  | .seq xs => offeredBelow p at' 0 xs
  | .alt xs => (List.range xs.length).map (fun i => (p, at', i)) ++ offeredBelow p at' 0 xs
  | .opt x => [(p, at', 0), (p, at', 1)] ++ offered p (at' ++ [0]) x
  | .star x => [(p, at', 0), (p, at', 1), (p, at', 2)] ++ offered p (at' ++ [0]) x
  | .plus x => [(p, at', 1), (p, at', 2)] ++ offered p (at' ++ [0]) x

def offeredBelow (p : String) (at' : List Nat) (i : Nat) : List Ebnf → List Choice
  | [] => []
  | x :: xs => offered p (at' ++ [i]) x ++ offeredBelow p at' (i + 1) xs
end

mutual
/-- The choices a node's children take, the first reading that fits. -/
partial def taken (p : String) (at' : List Nat) (e : Ebnf) (ks : List Tree) (acc : List Choice)
    (next : List Tree → List Choice → Option (List Choice)) : Option (List Choice) :=
  match e, ks with
  | .term t, .leaf x :: ks => if satisfies x t then next ks acc else none
  | .ref q, .node q' _ :: ks => if q == q' then next ks acc else none
  | .term _, _ | .ref _, _ => none
  | .seq xs, ks => inOrder p at' 0 xs ks acc next
  | .alt xs, ks => xs.zipIdx.findSome? fun (x, i) => taken p (at' ++ [i]) x ks ((p, at', i) :: acc) next
  | .opt x, ks => (taken p (at' ++ [0]) x ks ((p, at', 1) :: acc) next).or (next ks ((p, at', 0) :: acc))
  | .star x, ks => repeated p at' x 0 0 ks acc next
  | .plus x, ks => repeated p at' x 1 0 ks acc next

partial def inOrder (p : String) (at' : List Nat) (i : Nat) (xs : List Ebnf) (ks : List Tree) (acc : List Choice)
    (next : List Tree → List Choice → Option (List Choice)) : Option (List Choice) :=
  match xs with
  | [] => next ks acc
  | x :: xs => taken p (at' ++ [i]) x ks acc fun ks acc => inOrder p at' (i + 1) xs ks acc next

partial def repeated (p : String) (at' : List Nat) (x : Ebnf) (least n : Nat) (ks : List Tree) (acc : List Choice)
    (next : List Tree → List Choice → Option (List Choice)) : Option (List Choice) :=
  let more := if ks.isEmpty then none else
    taken p (at' ++ [0]) x ks acc fun ks' acc => if ks'.length < ks.length then repeated p at' x least (n + 1) ks' acc next else none
  more.or (if n < least then none else next ks ((p, at', min n 2) :: acc))
end

partial def choicesIn : Tree → List Choice
  | .leaf _ => []
  | .node p kids =>
    let own := (production? p).bind fun q => taken p [] q.rhs kids [] fun rest acc => if rest.isEmpty then some acc else none
    own.getD [] ++ kids.flatMap choicesIn

/-- Every text of this file. -/
def texts : List String :=
  (items ++ groups ++ functions).map (·.1) ++ types.map (fun (s, _) => s!"struct S \{ a: {s}; }") ++
  contracts.map (fun (s, _) =>
    s!"fn f<T, fn h(x: u64) -> r: u64 pure>(a: u64, b: u64) -> r: u64 pure contract \{ {s} };") ++
  exprs.map (fun (s, _) => (fnOf s!"let x = {s};" []).1) ++ bodies.map (fun (s, _) => (fnOf s []).1) ++
  unreads.map (fun (s, _) => (fnOf s []).1) ++ usedPaths.map (·.1)

def allTaken : List Choice :=
  (texts.flatMap fun s => ((treeFrom "program" s).map choicesIn).getD []) ++
  ([graphText, shortGraph, "a: [];", "std::a: [];"].flatMap fun s => ((treeFrom "graph_file" s).map choicesIn).getD [])

/-- The choices no text takes. `graph_segment` derives one segment of a graph
record for its diagnostics, and no record is read from it. -/
def untaken : List Choice :=
  let seen := allTaken.eraseDups
  (grammar.filter (·.name != "graph_segment")).flatMap fun p => (offered p.name [] p.rhs).filter (!seen.contains ·)

#eval demand (untaken.map fun (p, at', i) => s!"no text takes choice {i} at {at'} of {p}")

end Kernel.Modules.Fixtures.Forms
