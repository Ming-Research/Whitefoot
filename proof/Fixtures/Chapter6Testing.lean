import Fixtures.Chapter6
import Whitefoot.TypeProof.Expansion
import Whitefoot.TypeProof.FullArguments

/-!
# Tests of chapter 6's model against the specification

The program probes use the record view and `runProbe`, part L13's check
with chapter 6's judgments. Their expected verdicts come from the rules
of `spec/kernel-spec.md`. The argument laws also exercise individual
readers on hand-built records in the domain of the Lean statements.
-/

namespace Kernel.Modules.Fixtures.Chapter6Testing

open Kernel.Modules
open Kernel.Modules.Fixtures

/-- `fn name<gs>(params) -> r: unit pure { body; return unit; }`, its header
at `a` and its sites below `a + 30`; `body`'s statements take sites from
`a + 2` to `a + 19`. -/
def unitGeneric (name : String) (gs : List Generic) (a : Nat) (body : List StmtW := [])
    (params : List Param := []) (row : List STok := [.lit "pure"]) : ItemView :=
  .decl (fnView name { generics := gs, params, results := [{ name := "r", ty := tyP "unit" }], row }
    (body ++ [stmt (.ret [.atom (lit "unit" "" (cat (a + 22) (a + 26)))]) (cat (a + 21) (a + 27))]) (cat a (a + 1)))

/-- An expression statement `callee::<targs>()` at `a`. -/
def callStmt (callee : String) (targs : List TyW) (a : Nat) : StmtW :=
  stmt (.call (callW (here callee) (cat a (a + 5)) [] targs)) (cat a (a + 6))

/-- `main`, its header at 780, with `body` from 800 and its return at 900. -/
def mainWith (body : List StmtW) : ItemView :=
  .decl (mainView (body ++ [exitWith "0" (cat 900 930)]) (cat 780 790))

/-- A const argument of one term, or one operation over two terms. -/
def cTerm (t : CTerm) : TyW := [.const { left := t }]
def cOp (l : CTerm) (o : String) (r : CTerm) : TyW := [.const { left := l, op := some (o, "", r) }]

def constU64 (name : String) (value : List CVTok) (a : Nat) : ItemView :=
  .decl { kind := .constDecl, name, constTy := tyP "u64", cvalue := value, site := cat a (a + 9) }

def accepted (p : Program) : Bool := runProbe p == .accept

/-! ## CONST-1: a const argument's value

CONST-1 (spec/kernel-spec.md:1067-1086): a name in a const argument is an
in-scope const generic, an interface's const binder or a top-level named
const; the argument is evaluated exactly over `u64` under `const-reject`,
each judgment at the place condition 4 gives it, and its value must lie in
its parameter's type P. A named const's own value is fixed by CONST-2 (line
1096): a const of a type whose
Parts cell is `none` takes a literal or an IDENT naming a const of that exact
type. -/

/-- `consts`, `fn h<const k: kTy>()` and `main`, which calls `h::<arg>()`. -/
def constArg (consts : List ItemView) (kTy : String) (arg : TyW) : Program :=
  constructed (consts ++ [unitGeneric "h" [{ name := "k", kind := "const", ty := tyP kTy }] 100,
    mainWith [callStmt "h" [arg] 800]])

/-- `const a: u64 = 4_u64;` and `const b: u64 = a;`. -/
def chainedConsts : List ItemView := [constU64 "a" [.num 4 "u64"] 10, constU64 "b" [.ident "a"] 30]

-- A named const whose value is another named const is a top-level named
-- const of type u64, so `b + 1` is 5, in u64's range, and admitted; and so is
-- `a + 1` and `b` alone [CONST-1 lines 1072, 1074; CONST-2 line 1094].
#guard accepted (constArg chainedConsts "u64" (cOp (.name "a") "+" (.num 1)))
#guard accepted (constArg chainedConsts "u64" (cTerm (.name "b")))
#guard accepted (constArg chainedConsts "u64" (cOp (.name "b") "+" (.num 1)))

-- A literal outside P's closed range, alone or as an operation's value, is
-- condition 4; its range's bounds are admitted [CONST-1 line 1082].
#guard rejectsBy (constArg [] "u8" (cTerm (.num 256))) "CONST-1"
#guard accepted (constArg [] "u8" (cTerm (.num 255)))
#guard rejectsBy (constArg [] "u8" (cOp (.num 200) "+" (.num 100))) "CONST-1"
#guard rejectsBy (constArg [] "i8" (cTerm (.num 128))) "CONST-1"
#guard accepted (constArg [] "i8" (cTerm (.num 127)))
-- A value below zero leaves u64's range, and a zero divisor is condition 4.
#guard rejectsBy (constArg [] "u64" (cOp (.num 3) "-" (.num 5))) "CONST-1"
#guard rejectsBy (constArg [] "u64" (cOp (.num 4) "/" (.num 0))) "CONST-1"
-- A name declared with another type than P is condition 3 [CONST-1 line 1081].
def constS : ItemView :=
  .decl { kind := .constDecl, name := "s", constTy := tyP "u8", cvalue := [.num 3 "u8"], site := cat 10 19 }
#guard rejectsBy (constArg [constS] "u64" (cTerm (.name "s"))) "CONST-1"
-- A name that resolves to nothing is condition 1 [CONST-1 line 1079].
#guard rejectsBy (constArg [] "u64" (cTerm (.name "missing"))) "CONST-1"

/-! ## TYPE-2 condition 4: layout cycles

TYPE-2 condition 4: a nominal type is never among its own proper
owned parts other than below a part whose Layout ceiling cell is a pair;
the TYPE-12 table gives `Box<T>` the pair (8, 8), an enum `tag
then payloads` and `Array<T, N>` `elements repeated`. -/

def withMain (ds : List ItemView) : Program := constructed (ds ++ [mainWith []])

def structOf (name : String) (fields : List (String × TyW)) (a : Nat) : ItemView :=
  .decl { kind := .struct, name, site := cat a (a + 5),
          fields := (Modules.indexed fields).map fun (i, (n, t)) =>
            { name := n, ty := t, site := cat (a + 6 + 3 * i) (a + 8 + 3 * i) } }

-- TYPE-2 condition 4. P enters B → A → B. Its earlier field names B
-- but lies outside the cycle. Starting at B repeats that report, while
-- starting at A gives a different payload at the same site.
#eval show IO Unit from do
  let p := withMain [structOf "P" [("entry", tyN "B")] 10,
                     structOf "A" [("b", tyN "B")] 30,
                     structOf "B" [("a", tyN "A")] 50]
  let faults := (moduleReports fixtureParams l3Fixture p bundleModule).filter (·.2.rule == "TYPE-2")
  let a := (DeclId.program bundleModule "A").text
  let b := (DeclId.program bundleModule "B").text
  let expected := fun names => condRej "TYPE-2" 4 (cat 36 38) names
  let [(.semantic, x), (.semantic, y)] := faults
    | throw (IO.userError s!"expected two distinct TYPE-2 reports, got {repr faults}")
  unless x.repair.isSome && y.repair.isSome &&
      { x with repair := none } == expected [b, a] && { y with repair := none } == expected [a, b] do
    throw (IO.userError s!"expected B,A then A,B at A.b with repairs, got {repr faults}")

-- A cycle through `Box`, whose cell is a pair, is no layout cycle.
#guard accepted (withMain [structOf "S" [("next", tyN "Box" [tyN "S"])] 10])
#guard accepted (withMain [structOf "S" [("next", tyN "Option" [tyN "Box" [tyN "S"]])] 10])
-- An enum's payload field, a prelude enum's payload and a constant-capacity
-- array's elements are expanded: each holds the type itself.
#guard rejectsBy (withMain
  [.decl { kind := .enum, name := "E", variants := ["Leaf", "Node"], site := cat 10 15,
           fields := [{ name := "next", ty := tyN "E", variant := some "Node", site := cat 16 20 }] }]) "TYPE-2"
#guard rejectsBy (withMain [structOf "S" [("next", tyN "Option" [tyN "S"])] 10]) "TYPE-2"
#guard rejectsBy (withMain [structOf "S" [("items", tyN "Array" [tyN "S", cTerm (.num 2)])] 10]) "TYPE-2"
-- Two structs that hold each other: reported at the first field in source
-- order on the cycle, `A.b` [TYPE-2 condition 4].
#guard match runProbe (withMain [structOf "A" [("x", tyP "u8"), ("b", tyN "B")] 10,
                                 structOf "B" [("a", tyN "A")] 30]) with
  | .reject r => r.rule == "TYPE-2" && r.site == cat 19 21
  | _ => false

-- TYPE-2 condition 4 applies at each instance. Reset<T> reaches the
-- self-cycle of Reset<u8> unless the field's layout stops at Box.
private def resetProgram (boxed : Bool) : Program :=
  let inner := tyN "Reset" [tyP "u8"]
  withMain [.decl { kind := .struct, name := "Reset",
                    header := { generics := [{ name := "T" }] }, site := cat 10 20,
                    fields := [{ name := "next", ty := if boxed then tyN "Box" [inner] else inner,
                                 site := cat 21 40 }] }]

#guard accepted (resetProgram true)
#guard match runProbe (resetProgram false) with
  | .reject r => r.repair.isSome &&
      { r with repair := none } == condRej "TYPE-2" 4 (cat 21 40) [(DeclId.program bundleModule "Reset").text]
  | _ => false

-- TYPE-6 permits the same name in two variants. Only Node.next is
-- on the TYPE-2 cycle, even though Leaf.next also names E.
#guard match runProbe (withMain
  [.decl { kind := .enum, name := "E", variants := ["Leaf", "Node"], site := cat 10 15,
           fields := [{ name := "next", ty := tyN "Box" [tyN "E"], variant := some "Leaf", site := cat 16 26 },
                      { name := "next", ty := tyN "E", variant := some "Node", site := cat 30 36 }] }]) with
  | .reject r => r.rule == "TYPE-2" && r.site == cat 30 36
  | _ => false

/-! ## TYPE-6: domains, competition, redeclaration and visibility -/

-- Two fields of one struct, and two payload fields of one variant, with one
-- spelling are a redeclaration; payload fields of two variants are of
-- unrelated owners [TYPE-6 line 1020].
#guard rejectsBy (withMain [structOf "S" [("x", tyP "u64"), ("x", tyP "u64")] 10]) "TYPE-6"
#guard rejectsBy (withMain
  [.decl { kind := .enum, name := "E", variants := ["A"], site := cat 10 15,
           fields := [{ name := "x", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                      { name := "x", ty := tyP "u8", variant := some "A", site := cat 19 21 }] }]) "TYPE-6"
#guard accepted (withMain
  [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
           fields := [{ name := "x", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                      { name := "x", ty := tyP "u8", variant := some "B", site := cat 19 21 }] }])

-- A local value beside a top-level function of its spelling: a value and a
-- callable share no use class, and the local enters no inventory, so they do
-- not compete [TYPE-6 lines 1018-1019].
#guard accepted (constructed [unitGeneric "helper" [] 100,
  mainWith [stmt (.letE "helper" (.atom (lit "1" "u8" (cat 800 805)))) (cat 800 806)]])
-- A function and a named const of one spelling in one module's inventory
-- compete whatever their class [TYPE-6 line 1019].
#guard rejectsBy (constructed [unitGeneric "width" [] 100, constU64 "width" [.num 4 "u64"] 200, mainWith []]) "TYPE-6"
-- A struct and an enum of one spelling are a redeclaration in the
-- nominal-type domain [TYPE-6 lines 990, 1020].
#guard rejectsBy (withMain [structOf "S" [] 10,
  .decl { kind := .enum, name := "S", variants := ["A"], site := cat 30 35 }]) "TYPE-6"
-- A type parameter competes with every live entry of the nominal-type domain:
-- a source struct (condition 5) and a prelude nominal (condition 3)
-- [TYPE-6 line 1019].
#guard rejectsBy (constructed [structOf "Point" [("x", tyP "u64")] 10,
  unitGeneric "f" [{ name := "Point" }] 100, mainWith []]) "TYPE-6"
#guard rejectsBy (constructed [unitGeneric "f" [{ name := "Option" }] 100, mainWith []]) "TYPE-6"

/-- `struct Pair { x: u64; y: u64; }` and `main`, which binds `p` and then
destructures it as `let Pair(x: bx, y: by) = p;`. -/
def destructured (bx byName : String) : Program :=
  constructed [structOf "Pair" [("x", tyP "u64"), ("y", tyP "u64")] 10,
    mainWith
      [stmt (.letE "p" (.call (callW (here "Pair") (cat 800 820)
          [("x", lit "1" "u64" (cat 805 810)), ("y", lit "2" "u64" (cat 812 817))]))) (cat 800 821),
       stmt (.letDestr (here "Pair") [] [("x", bx), ("y", byName)] false (place "p" (cat 840 841)) true)
         (cat 830 842)]]

-- A destructuring's binder is a local binding: it may have its paired field's
-- name, and two of one name in one list are a redeclaration, condition 4.
#guard accepted (destructured "a" "b")
#guard accepted (destructured "x" "b")
#guard rejectsBy (destructured "a" "a") "TYPE-6"

/-- `fn give() -> r: u64 pure`, whose body is `body` and then `return x;`. -/
def giveReturning (x : String) (body : List StmtW) (clauses : List Clause := []) : Program :=
  constructed [.decl (fnView "give" { results := [{ name := "r", ty := tyP "u64" }], row := [.lit "pure"], clauses }
      (body ++ [stmt (.ret [.atom (rd x (cat 130 131))]) (cat 125 132)]) (cat 100 101)),
    mainWith []]

-- A result binder is visible only in its signature's postconditions, so a
-- body that reads it fails a place base's lookup, TYPE-5's condition 2, and a
-- body binding may take its spelling [TYPE-6 lines 1005, 1016; TYPE-5 line 947].
#guard rejectsBy (giveReturning "r" []) "TYPE-5"
#guard accepted (giveReturning "r" [stmt (.letE "r" (.atom (lit "1" "u64" (cat 110 115)))) (cat 105 116)])
-- A result binder is one scope with its function's parameters, so one of a
-- parameter's spelling is a redeclaration, condition 4, and it may not shadow
-- a declaration of the module it competes with, condition 5 [TYPE-6 line 1035].
def giveResult (name param const : String) : Program :=
  constructed [.decl (constItem const (tyP "u64") [.num 1 "u64"] (cat 50 60)),
    .decl (fnView "give"
      { params := [{ name := param, ty := tyP "u64" }], results := [{ name := name, ty := tyP "u64" }],
        row := [.lit "pure"] }
      [stmt (.ret [.atom (rd param (cat 130 131))]) (cat 125 132)] (cat 100 101)),
    mainWith []]
#guard accepted (giveResult "r" "p" "c")
#guard rejectsBy (giveResult "r" "r" "c") "TYPE-6"
#guard rejectsBy (giveResult "r" "p" "r") "TYPE-6"
-- A contract definition is never visible in the body [TYPE-6 line 1006].
#guard rejectsBy (giveReturning "lim" [] [.define "lim" [.lit "10_u64"]]) "TYPE-5"

-- A counted loop's binder is visible after its complete binding, both
-- endpoints included, so an endpoint that reads it fails its lookup
-- [TYPE-6 line 1009; TYPE-5 line 947].
#guard rejectsBy (constructed [mainWith
  [stmt (.forLoop none "i" (lit "0" "u64" (cat 805 810)) (rd "i" (cat 812 813)) 0) (cat 800 815)]]) "TYPE-5"

-- Disjoint scopes may reuse a spelling; a local that redeclares a parameter
-- of its function is refused [TYPE-6 lines 1020-1021].
#guard accepted (constructed [mainWith
  [stmt (.ifS (.infix "==" (lit "1" "u8" (cat 803 806)) (lit "1" "u8" (cat 808 811)) (cat 803 811)) 0 1)
     (cat 800 812),
   stmt (.letE "x" (.atom (lit "1" "u8" (cat 820 825)))) (cat 815 826) [0],
   stmt (.letE "x" (.atom (lit "2" "u8" (cat 840 845)))) (cat 835 846) [1]]])
#guard rejectsBy (constructed [unitGeneric "f" [] 100
    [stmt (.letE "x" (.atom (lit "2" "u64" (cat 105 110)))) (cat 102 111)] [{ name := "x", ty := tyP "u64" }],
  mainWith []]) "TYPE-6"

/-! ## FN-2: bounds

FN-2 (lines 1112-1120) and the property table (lines 770, 774, 855): the copy
bound requires copy and drop, the drop bound drop, the integer and float
bounds the integer or float types and parameters so bounded, and a forwarded
type parameter is judged by its own bound. `nocopy` removes copy and
`nodrop` removes drop and copy (TYPE-2 line 709). -/

def nocopyN : ItemView :=
  .decl { kind := .struct, name := "N", modifier := .nocopy, site := cat 10 15,
          fields := [{ name := "x", ty := tyP "u64", site := cat 16 18 }] }
def nodropD : ItemView :=
  .decl { kind := .struct, name := "D", modifier := .nodrop, site := cat 20 25,
          fields := [{ name := "x", ty := tyP "u64", site := cat 26 28 }] }
def holderH : ItemView := structOf "H" [("d", tyN "D")] 30

/-- `N`, `D`, `H`, `fn f<T: bound>()` and `main`, which calls `f::<arg>()`. -/
def boundCall (bound : String) (arg : TyW) : Program :=
  constructed [nocopyN, nodropD, holderH, unitGeneric "f" [{ name := "T", bound := some bound }] 100,
    mainWith [callStmt "f" [arg] 800]]

#guard accepted (boundCall "copy" (tyP "u64"))
#guard rejectsBy (boundCall "copy" (tyN "N")) "FN-2"
#guard accepted (boundCall "drop" (tyN "N"))
#guard rejectsBy (boundCall "drop" (tyN "D")) "FN-2"
#guard rejectsBy (boundCall "drop" (tyN "H")) "FN-2"
#guard accepted (boundCall "copy" (tyN "Option" [tyP "u64"]))
#guard rejectsBy (boundCall "copy" (tyN "Option" [tyN "N"])) "FN-2"
#guard rejectsBy (boundCall "Int" (tyP "f64")) "FN-2"
#guard accepted (boundCall "Int" (tyP "u16"))
#guard accepted (boundCall "Float" (tyP "f32"))

/-- `fn f<T: copy>()` and `fn g<U: uBound>()`, whose body calls `f::<U>()`. -/
def forwardedBound (uBound : String) : Program :=
  constructed [unitGeneric "f" [{ name := "T", bound := some "copy" }] 100,
    unitGeneric "g" [{ name := "U", bound := some uBound }] 200 [callStmt "f" [tyN "U"] 202], mainWith []]

-- A forwarded type parameter is judged by its own bound: drop grants no copy,
-- and the integer bound grants copy and drop [FN-2 lines 1113, 1120].
#guard rejectsBy (forwardedBound "drop") "FN-2"
#guard accepted (forwardedBound "Int")
#guard accepted (forwardedBound "copy")

-- Arguments that differ from the parameters in count or kind are condition 1.
#guard rejectsBy (constructed [unitGeneric "f" [{ name := "T" }] 100,
  mainWith [callStmt "f" [tyP "u8", tyP "u8"] 800]]) "FN-2"
#guard rejectsBy (constructed [unitGeneric "h" [{ name := "k", kind := "const", ty := tyP "u64" }] 100,
  mainWith [callStmt "h" [tyP "u8"] 800]]) "FN-2"

/-! ## FN-6: finitely many instances

FN-6 (lines 1183-1196): on a cycle each argument is the caller's own
parameter at its position, forwarded unchanged, or a closed term; another
is rejected at the call or type that supplies it. -/

-- `f<T, U>` calling `f::<U, T>()` supplies a caller parameter at another
-- position [FN-6 line 1191].
#guard rejectsBy (constructed [unitGeneric "f" [{ name := "T" }, { name := "U" }] 100
    [callStmt "f" [tyN "U", tyN "T"] 102], mainWith []]) "FN-6"
-- Closed terms and same-position forwarding are admitted, on one template or
-- through two [FN-6 line 1183].
#guard accepted (constructed [unitGeneric "f" [{ name := "T" }] 100 [callStmt "f" [tyP "u64"] 102], mainWith []])
#guard accepted (constructed [unitGeneric "f" [{ name := "T" }] 100 [callStmt "g" [tyN "T"] 102],
  unitGeneric "g" [{ name := "U" }] 200 [callStmt "f" [tyN "U"] 202], mainWith []])
-- A growing argument with no cycle forms finitely many instances.
#guard accepted (constructed [unitGeneric "f" [{ name := "T" }] 100 [callStmt "g" [tyN "Option" [tyN "T"]] 102],
  unitGeneric "g" [{ name := "U" }] 200, mainWith []])
-- A const argument built from the caller's const parameter on a cycle.
#guard rejectsBy (constructed [unitGeneric "f" [{ name := "n", kind := "const", ty := tyP "u64" }] 100
    [callStmt "f" [cOp (.name "n") "+" (.num 1)] 102], mainWith []]) "FN-6"
-- FN-6 requires the cycle and changed argument. The only route back
-- from B to A passes through C. Box stops TYPE-2 at C.a but leaves the
-- written dependency on A intact. A literal capacity closes the argument.
private def threeNominals (capacity : CTerm) : Program :=
  withMain
    [.decl { kind := .struct, name := "A", site := cat 10 30,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "b", site := cat 31 52,
                          ty := tyN "B" [tyN "Array" [tyP "u8", cTerm capacity]] }] },
     .decl { kind := .struct, name := "B", site := cat 60 74,
             header := { generics := [{ name := "T" }] },
             fields := [{ name := "c", ty := tyN "C", site := cat 75 81 }] },
     structOf "C" [("a", tyN "Box" [tyN "A" [cTerm (.num 2)]])] 90]

#guard accepted (threeNominals (.num 2))
#eval show IO Unit from do
  let verdict := runProbe (threeNominals (.name "n"))
  let .reject r := verdict
    | throw (IO.userError s!"expected FN-6 at A.b, got {repr verdict}")
  unless r.rule == "FN-6" && r.site == cat 31 52 && r.repair.isSome do
    throw (IO.userError s!"expected FN-6 with a repair at A.b, got {repr r}")
  let names := ["A", "B", "C", "A"].map fun n => (DeclRef.decl bundleModule n).text
  let arg := L3.Argument.nominal (.prelude "Array") [.int 8 false, .constant (.param 0)]
  unless r.payload == names ++ [L3.ArgumentTable.render arg] do
    throw (IO.userError s!"expected the cycle A → B → C → A and the changed argument, got {repr r.payload}")

-- The specification's own example: `struct P<T> { item: T; rest:
-- Option<Box<P<Option<T>>>>; }` is rejected, and with `P<T>` it is admitted
-- [FN-6 lines 1192-1196].
def nested (inner : TyW) : Program :=
  withMain
    [.decl { kind := .struct, name := "P", header := { generics := [{ name := "T" }] },
             site := cat 10 15,
             fields := [{ name := "item", ty := tyN "T", site := cat 16 20 },
                        { name := "rest", ty := tyN "Option" [tyN "Box" [tyN "P" [inner]]], site := cat 21 40 }] }]
#guard rejectsBy (nested (tyN "Option" [tyN "T"])) "FN-6"
#guard accepted (nested (tyN "T"))

-- FN-6 compares ordinals after FN-3 expands each group in place. Moving
-- the const past T (or past both T and G.get) leaves every per-kind index
-- unchanged. Neither function needs an instance reachable from main.
private def mixedCycle (grouped swapped : Bool) : Program :=
  let binder (t : String) : Generic :=
    if grouped then { name := "G", kind := "interface", group := some (here "G"), binders := [t] }
    else { name := t }
  let arg (t : String) := if grouped then tyN "G" [tyN t] else tyN t
  let c (n : String) : Generic := { name := n, kind := "const", ty := tyP "u64" }
  let member : MemberView :=
    { name := "get", site := cat 5 8, sig := { results := [unitResult], row := [.lit "pure"] } }
  let decls : List ItemView :=
    if grouped then [.decl (ifaceView "G" [member] (cat 3 4) [{ name := "X" }])] else []
  let gs := if swapped then [c "m", binder "U"] else [binder "U", c "m"]
  let n := cTerm (.name "n")
  let args := if swapped then [n, arg "T"] else [arg "T", n]
  constructed (decls ++
    [unitGeneric "f" [binder "T", c "n"] 100 [callStmt "g" args 102],
     unitGeneric "g" gs 200 [callStmt "f" [arg "U", cTerm (.name "m")] 202], mainWith []])

private def expectCycle (label : String) (p : Program)
    (details : Rejection → Bool := fun _ => true) : IO Unit := do
  let verdict := runProbe p
  if let .reject r := verdict then
    if r.rule == "FN-6" && r.site == cat 102 107 && details r then return
  throw (IO.userError s!"{label}: expected FN-6 at the first call, got {repr verdict}")

#guard accepted (mixedCycle false false)
#guard accepted (mixedCycle true false)
#eval expectCycle "mixed order" (mixedCycle false true)
#eval expectCycle "expanded order" (mixedCycle true true)

-- FN-6 closedness descends into the const arguments of a type. Only
-- the bare n in the second position is unchanged forwarding.
private def arrayCycle (size : CTerm) : Program :=
  constructed [unitGeneric "f" [{ name := "T" }, { name := "n", kind := "const", ty := tyP "u64" }] 100
    [callStmt "f" [tyN "Array" [tyP "u8", cTerm size], cTerm (.name "n")] 102], mainWith []]

#guard accepted (arrayCycle (.num 1))
#eval expectCycle "open array length" (arrayCycle (.name "n"))

-- Both occurrences of n refer to one operand row (CONST-1, FN-6).
private def constOpCycle (left right : CTerm) : Program :=
  constructed [unitGeneric "f" [{ name := "n", kind := "const", ty := tyP "u64" }] 100
    [callStmt "f" [cOp left "+" right] 102], mainWith []]

#guard accepted (constOpCycle (.num 1) (.num 1))

open Kernel.L3 in
#eval expectCycle "repeated const operand" (constOpCycle (.name "n") (.name "n")) fun r =>
  let a := Argument.constant (.op "+" (.param 0) (.param 0))
  let f := (DeclRef.decl rootMod "f").text
  let arg := ArgumentTable.render a
  r.payload == [f, f, arg] && r.repair.isSome && (arg.splitOn "CArg.param").length == 2

open Kernel.L3 in
#eval show IO Unit from do
  let n := Argument.constant (.param 0)
  let sum := Argument.constant (.op "+" (.param 0) (.param 0))
  let t := (ArgumentTable.closedTable [sum]).table
  let refs := (ArgumentTable.compact sum).map Prod.snd
  unless decide (t = [(sum, false), (n, false)]) && refs == [[], [0, 0]] do
    throw (IO.userError s!"FN-6 const closedness rows {repr t}, references {repr refs}")

-- The operation uses its children's results even when the supplied
-- lookup disagrees with the standalone closedness of the operands.
open Kernel.L3 in
#guard
  let sub := Argument.constant (.op "-" (.param 0) (.lit 1))
  let rev := Argument.constant (.op "-" (.lit 1) (.param 0))
  let add := Argument.constant (.op "+" (.param 0) (.lit 1))
  ArgumentTable.close sub (fun _ => true) &&
    !(ArgumentTable.close rev (fun a => decide (a = .constant (.lit 1)))) &&
    !(ArgumentTable.close sub (fun a => decide (a = .constant (.lit 1)))) &&
    (ArgumentTable.compact sub).map Prod.snd == [[], [], [0, 1]] &&
    ArgumentTable.render sub != ArgumentTable.render rev &&
    ArgumentTable.render sub != ArgumentTable.render add

-- FN-6 and DIAG-5 require the cycle, changed argument and a repair.
#eval expectCycle "cycle report" (constructed [
    unitGeneric "f" [{ name := "T" }] 100 [callStmt "g" [tyN "Option" [tyN "T"]] 102],
    unitGeneric "g" [{ name := "U" }] 200 [callStmt "f" [tyN "U"] 202], mainWith []]) fun r =>
  r.repair.isSome && r.payload.length == 4 &&
    r.payload.take 3 == (["f", "g", "f"].map fun n => (DeclRef.decl rootMod n).text)

-- FN-6 and TYPE-2. The edge A → B supplies A<n> as a type argument.
-- It contains the caller's const parameter even though it has no type
-- parameters. Replacing the inner n by 2 makes that argument closed.
private def constLayout (inner : TyW) : Program :=
  let n : Generic := { name := "n", kind := "const", ty := tyP "u64" }
  let arg := cTerm (.name "n")
  withMain
    [.decl { kind := .struct, name := "A", site := cat 10 34,
             header := { generics := [n] },
             fields := [{ name := "b", ty := tyN "B" [arg, tyN "A" [inner]], site := cat 35 48 }] },
     .decl { kind := .struct, name := "B", site := cat 50 77,
             header := { generics := [n, { name := "T" }] },
             fields := [{ name := "a", ty := tyN "A" [arg], site := cat 78 86 }] }]

-- The reference walk returns in two steps. The guarded walk records
-- the excluded field, leaving the semantic rejection to FN-6.
#guard
  let p := constLayout (cTerm (.name "n"))
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let a := Ty.named (.program bundleModule "A") [] [.param 0] []
  let b := Ty.named (.program bundleModule "B") [a] [.param 0] []
  layoutCycles inv a 2 [] a == [[(b, some "b"), (a, some "a")]] &&
    L3.LayoutSearch.search inv .belowRoot a ==
      .blocked ⟨a, 0, ⟨b, .ty a, [.program bundleModule "B"]⟩⟩

#eval show IO Unit from do
  let verdict := runProbe (constLayout (cTerm (.name "n")))
  let .reject r := verdict
    | throw (IO.userError s!"expected FN-6 on B<n, A<n>>, got {repr verdict}")
  unless r.rule == "FN-6" && r.site == cat 35 48 && r.repair.isSome do
    throw (IO.userError s!"expected FN-6 with a repair at A.b, got {repr r}")
  let names := ["A", "B", "A"].map fun n => (DeclRef.decl bundleModule n).text
  let arg := L3.Argument.nominal (.program bundleModule "A") [.constant (.param 0)]
  unless r.payload == names ++ [L3.ArgumentTable.render arg] do
    throw (IO.userError s!"expected the cycle A → B → A and the changed argument, got {repr r.payload}")

#guard match runProbe (constLayout (cTerm (.num 2))) with
  | .reject r => r.rule == "TYPE-2" && r.site == cat 35 48 && r.repair.isSome
  | _ => false

-- Closedness reaches a const operation nested in a type argument.
#guard
  let arg := fun c => L3.Argument.nominal (.prelude "Option")
    [.nominal (.prelude "Array") [.int 8 false, .constant c]]
  !(L3.admitted [.const] [.ty] 0 (arg (.op "+" (.param 0) (.lit 1)))) &&
    L3.admitted [.const] [.ty] 0 (arg (.op "+" (.lit 2) (.lit 1)))

/-! ## TYPE-8: forms with no place

TYPE-8 (lines 738-744): `Run<T>` is written only as a reference parameter's
referent; as a value parameter's type or inside a type argument it is
rejected. -/

def runParam (kind : String) : Program :=
  constructed [unitGeneric "f" [] 100 [] [{ name := "x", kind, ty := tyN "Run" [tyP "u8"] }], mainWith []]
#guard accepted (runParam "&")
#guard rejectsBy (runParam "") "TYPE-8"
#guard rejectsBy (withMain [structOf "S" [("o", tyN "Option" [tyN "Run" [tyP "u8"]])] 10]) "TYPE-8"

/-! ## SET-1: writable targets

SET-1 (lines 962, 970): the referent of a reference parameter is
writable-rooted only when its declared row writes that place. -/

def setThrough (row : List STok) : Program :=
  constructed [unitGeneric "f" [] 100
      [stmt (.assign (place "x" (cat 102 104) [.referent]) (.atom (lit "1" "u64" (cat 107 112))) true) (cat 102 113)]
      [{ name := "x", kind := "&", ty := tyP "u64" }] row,
    mainWith []]
#guard accepted (setThrough [.lit "writes", .binder "x"])
#guard rejectsBy (setThrough [.lit "pure"]) "SET-1"

/-! ## TYPE-5: typing -/

/-- `struct Pair { x: u64; y: u64; }`, `fn one() -> r: u64`, `struct Wrap<T>
{ v: T; }`, `fn take(x: u64)`, and `main` with `body`. -/
def typed (body : List StmtW) : Program :=
  constructed
    [structOf "Pair" [("x", tyP "u64"), ("y", tyP "u64")] 10,
     .decl (fnView "one" { results := [{ name := "r", ty := tyP "u64" }], row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "1" "u64" (cat 105 110))]) (cat 102 111)] (cat 100 101)),
     .decl { kind := .struct, name := "Wrap", header := { generics := [{ name := "T" }] },
             site := cat 200 205, fields := [{ name := "v", ty := tyN "T", site := cat 206 210 }] },
     unitGeneric "take" [] 300 [] [{ name := "x", ty := tyP "u64" }],
     mainWith body]

def pairP : StmtW :=
  stmt (.letE "p" (.call (callW (here "Pair") (cat 800 820)
    [("x", lit "1" "u64" (cat 805 810)), ("y", lit "2" "u64" (cat 812 817))]))) (cat 800 821)

-- A binder list whose callee declares one result is condition 5 [TYPE-5 line 950].
#guard rejectsBy (typed [stmt (.letList ["a"] (callW (here "one") (cat 805 810))) (cat 800 811)]) "TYPE-5"
-- A field suffix naming no field of its base's type is condition 3.
#guard accepted (typed [pairP, stmt (.letE "v" (.atom (rd "p" (cat 830 833) [.field "y"]))) (cat 825 834)])
#guard rejectsBy (typed [pairP, stmt (.letE "v" (.atom (rd "p" (cat 830 833) [.field "z"]))) (cat 825 834)]) "TYPE-5"
-- A construction of a generic nominal without its arguments is condition 6.
#guard accepted (typed [stmt (.letE "w" (.call { callW (here "Wrap") (cat 805 820) [("v", lit "1" "u64" (cat 810 815))]
  with bare := [tyP "u64"] })) (cat 800 821)])
#guard rejectsBy (typed [stmt (.letE "w" (.call (callW (here "Wrap") (cat 805 820)
  [("v", lit "1" "u64" (cat 810 815))]))) (cat 800 821)]) "TYPE-5"
-- An argument of another type than its parameter's is condition 4.
#guard accepted (typed [stmt (.call (callW (here "take") (cat 805 820) [("x", lit "1" "u64" (cat 810 815))])) (cat 800 821)])
#guard rejectsBy (typed [stmt (.call (callW (here "take") (cat 805 820) [("x", lit "1" "u32" (cat 810 815))]))
  (cat 800 821)]) "TYPE-5"

/-- `enum E { A(a: u8); B(b: u16); }`, `fn take(x: argTy)` and `main`, which
binds `e = E::B(b: 1_u16)` and matches it, arm A binding `a` as `v` and arm B
binding `b` as `w`; arm B passes `w` to `take`. -/
def sharedArms (w argTy : String) : Program :=
  constructed
    [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
             fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                        { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] },
     unitGeneric "take" [] 300 [] [{ name := "x", ty := tyP argTy }],
     mainWith
       [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
           (member := some "B")))) (cat 800 816),
        stmt (.matchS (.atom (rd "e" (cat 820 821))) [
          { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 822 830 },
          { head := .variant "B" [("b", w)] false, inner := 1, site := cat 831 840 }]) (cat 820 841),
        stmt (.call (callW (here "take") (cat 850 860) [("x", rd w (cat 855 856))])) (cat 850 861) [1]]]

-- An arm's field binder is seen only in its arm's body [TYPE-6 line 1010], so two
-- arms that bind one spelling bind two fresh binders [TYPE-6 line 1046, GRAM-8
-- line 440]. Arm B's binder takes its own field's `u16` [TYPE-5 line 938]
-- whatever arm A's binder is spelled, so `take(x: u16)` admits it and
-- `take(x: u8)` does not.
#guard accepted (sharedArms "w" "u16")
#guard rejectsBy (sharedArms "w" "u8") "TYPE-5"
#guard accepted (sharedArms "v" "u16")
#guard rejectsBy (sharedArms "v" "u8") "TYPE-5"
-- One that has its own field's name is not fresh: condition 2.
#guard rejectsBy (sharedArms "b" "u16") "TYPE-6"

/-! ## The view typing fills

A function's heap requirement reads the types of its parameters and of each
value its body evaluates, binds or releases, and its closure follows the calls
its body writes [MOD-17 lines 652-653]. Typing fills both into the view part
L13 reads (`Program.typed`), so they come from the declaration and its
statements alone. -/

/-- `fn keep(x: u64) -> r: unit pure` with the statements `body`, and `main`. -/
def keep (body : List StmtW) : Program :=
  let sig : Sig := { params := [{ name := "x", ty := tyP "u64" }], results := [{ name := "r", ty := tyP "unit" }],
                     row := [.lit "pure"] }
  constructed [.decl (fnView "keep" sig body (cat 100 101)), mainWith []]

def u64Ref : TyRef := Kernel.Ty.toTyRef 0 Kernel.Ty.u64

-- The parameter's `u64` is among `keep`'s types whether or not its body has a
-- statement.
#guard (derivedDecl (keep [stmt (.ret [.atom (lit "unit" "" (cat 110 114))]) (cat 105 115)]) bundleModule constructedFile
  "keep").any (·.types.contains u64Ref)
#guard (derivedDecl (keep []) bundleModule constructedFile "keep").any (·.types.contains u64Ref)

/-- `fn f() -> r: unit pure` with no statement, and a call written into its
view. Typing replaces this prefilled result with the calls the body writes. -/
def leftoverCall : Program :=
  constructed [.decl { kind := .func, name := "f", body := true, site := cat 100 101,
                       header := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] },
                       typing := [(bundleModule, { calls := [{ callee := .op .other [], site := cat 102 103 }] })] },
               mainWith []]

-- A body with no statement writes no call.
#guard (derivedDecl leftoverCall bundleModule constructedFile "f").any (·.calls.isEmpty)

-- `one();` evaluates and releases a `u64`, as `let y = one();` binds one.
#guard (derivedDecl (typed [stmt (.letE "y" (.call (callW (here "one") (cat 805 810)))) (cat 800 811)])
  bundleModule constructedFile "main").any (·.types.contains u64Ref)
#guard (derivedDecl (typed [stmt (.call (callW (here "one") (cat 805 810))) (cat 800 811)])
  bundleModule constructedFile "main").any (·.types.contains u64Ref)

/-! ## TYPE-5: binders declared below the body's own block

Each binder below is declared in a block nested in `main`'s body, and a later
call passes it to a parameter of a fixed type. The binder takes its
initializer's type [TYPE-5 line 939], an arm's field binder its field's and a
counted loop's binder `u64` [TYPE-5 line 944]; it is visible where it is read
[TYPE-6 lines 1009-1011]; and an argument of another type than its
parameter's is condition 4 [TYPE-5 lines 944, 951]. So each program is
admitted with the parameter of its binder's type and refused with another. -/

/-- `enum E { A(a: u8); B(b: u16); }`, `struct P { x: u16; }`, `fn two() ->
(a: u8, b: u16) pure`, `fn t8(x: u8)`, `fn t16(x: u16)`, `fn t64(x: u64)` and
`main` with `body`. -/
def nestedBinders (body : List StmtW) : Program :=
  constructed
    [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
             fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                        { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] },
     structOf "P" [("x", tyP "u16")] 30,
     .decl (fnView "two" { results := [{ name := "a", ty := tyP "u8" }, { name := "b", ty := tyP "u16" }],
                           row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "1" "u8" (cat 105 110)), .atom (lit "2" "u16" (cat 112 117))]) (cat 102 118)]
       (cat 100 101)),
     unitGeneric "t8" [] 300 [] [{ name := "x", ty := tyP "u8" }],
     unitGeneric "t16" [] 400 [] [{ name := "x", ty := tyP "u16" }],
     unitGeneric "t64" [] 500 [] [{ name := "x", ty := tyP "u64" }],
     mainWith body]

/-- `if 1_u8 == 1_u8 { … } else { … }` at `a`, its blocks `inner` and `other`. -/
def ifTrue (a inner other : Nat) (scope : List Nat := []) : StmtW :=
  stmt (.ifS (.infix "==" (lit "1" "u8" (cat a (a + 3))) (lit "1" "u8" (cat (a + 4) (a + 7))) (cat a (a + 7)))
    inner other) (cat a (a + 8)) scope

/-- `f(x: v);` at `a`, in the block `scope`. -/
def pass (f v : String) (a : Nat) (scope : List Nat) : StmtW :=
  stmt (.call (callW (here f) (cat a (a + 5)) [("x", rd v (cat (a + 2) (a + 3)))])) (cat a (a + 6)) scope

/-- `main` binds `e = E::B(b: 1_u16)` and, in an `if`'s then-block, matches
it: arm A binds `a` as `v` and passes it to `fa`, arm B binds `b` as `v` and
passes it to `fb`. -/
def armsBoth (fa fb : String) : Program :=
  nestedBinders
    [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
        (member := some "B")))) (cat 800 816),
     ifTrue 817 0 1,
     stmt (.matchS (.atom (rd "e" (cat 826 827))) [
       { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 828 835 },
       { head := .variant "B" [("b", "v")] false, inner := 1, site := cat 836 843 }]) (cat 826 844) [0],
     pass fa "v" 845 [0, 0],
     pass fb "v" 852 [0, 1]]

-- Each arm's `v` is its own fresh binder of its own field's type [TYPE-6
-- lines 1010, 1046], so arm A's is `u8` and arm B's `u16`, and each is read
-- in its own arm: neither takes the other's type.
#guard accepted (armsBoth "t8" "t16")
#guard rejectsBy (armsBoth "t16" "t16") "TYPE-5"
#guard rejectsBy (armsBoth "t8" "t8") "TYPE-5"

/-- `main` binds `p = P(x: 1_u16)` and, in an `if`'s then-block, writes
`let P(x: q) = p;` and passes `q` to `f`. -/
def destrNested (f : String) : Program :=
  nestedBinders
    [stmt (.letE "p" (.call (callW (here "P") (cat 800 815) [("x", lit "1" "u16" (cat 805 810))]))) (cat 800 816),
     ifTrue 817 0 1,
     stmt (.letDestr (here "P") [] [("x", "q")] false (place "p" (cat 830 831)) true) (cat 826 832) [0],
     pass f "q" 833 [0]]

#guard accepted (destrNested "t16")
#guard rejectsBy (destrNested "t8") "TYPE-5"

/-- In an `if`'s then-block, `for i in 0_u64..1_u64 { f(x: i); }`. -/
def loopNested (f : String) : Program :=
  nestedBinders
    [ifTrue 800 0 1,
     stmt (.forLoop none "i" (lit "0" "u64" (cat 810 815)) (lit "1" "u64" (cat 816 821)) 0) (cat 809 822) [0],
     pass f "i" 823 [0, 0]]

#guard accepted (loopNested "t64")
#guard rejectsBy (loopNested "t8") "TYPE-5"

/-- In an `if`'s then-block, `let (m, n) = two();` and `f(x: n);`. -/
def listNested (f : String) : Program :=
  nestedBinders
    [ifTrue 800 0 1,
     stmt (.letList ["m", "n"] (callW (here "two") (cat 810 815))) (cat 809 816) [0],
     pass f "n" 817 [0]]

#guard accepted (listNested "t16")
#guard rejectsBy (listNested "t8") "TYPE-5"

/-- In an `if`'s then-block, a value initializer binding `v`, whose block
delivers `1_u16` [GIVE-1 line 426], and `f(x: v);`. -/
def valueNested (f : String) : Program :=
  nestedBinders
    [ifTrue 800 0 1,
     stmt (.letValue "v" 0) (cat 809 812) [0],
     stmt (.give (.atom (lit "1" "u16" (cat 814 819)))) (cat 813 820) [0, 0],
     pass f "v" 821 [0]]

#guard accepted (valueNested "t16")
#guard rejectsBy (valueNested "t8") "TYPE-5"

/-! ## Where a body's binder starts

A local binding is visible after the complete statement that declares it,
and a value initializer's statement includes its block; an arm's field
binder is visible in its arm's body after the complete binder list
[TYPE-6 lines 1009-1010]. A nested declaration shadows only a competing
declaration live where it is declared [TYPE-6 line 1023]. -/

/-- The lookup of the value name `n` in `main` at statement `j`. -/
def valueLookup (p : Program) (n : String) (j : Nat) : Option (Except Miss Found) :=
  p.unitModules.head?.bind fun m => ((p.view constructedFile).decls.find? (·.name == "main")).map fun d =>
    Kernel.lookup (Kernel.NameScope.of fixtureParams l3Fixture p m constructedFile d)
      { path := here n, domain := .lexical, admits := [.value], role := "value", point := some j,
        site := cat 0 0 }

/-- `main`: `let x = value { inner }`, then `after`. -/
def ownInitializer (inner after : List StmtW) : Program :=
  constructed [mainWith ([stmt (.letValue "x" 0) (cat 800 810)] ++ inner ++ after)]

/-- `give 1_u8;` in the initializer's block. -/
def giveOne : StmtW := stmt (.give (.atom (lit "1" "u8" (cat 812 817)))) (cat 811 818) [0]

-- A delivery in the binder's own block does not find the binder.
#guard match valueLookup (ownInitializer [stmt (.give (.atom (rd "x" (cat 812 813)))) (cat 811 814) [0]] [])
    "x" 1 with
  | some (.error _) => true
  | _ => false

/-- `let x = value { give 1_u8; }` and then `let y = x;`. -/
def readAfter : Program :=
  ownInitializer [giveOne] [stmt (.letE "y" (.atom (rd "x" (cat 825 826)))) (cat 820 827)]

-- After the block a statement finds the binder.
#guard match valueLookup readAfter "x" 2 with
  | some (.ok (.local l)) => l.point == some 0
  | _ => false
#guard accepted readAfter

-- A binding of the binder's spelling in its own block shadows nothing.
#guard accepted (ownInitializer
  [stmt (.letE "x" (.atom (lit "1" "u8" (cat 812 817)))) (cat 811 818) [0],
   stmt (.give (.atom (rd "x" (cat 821 822)))) (cat 820 823) [0]] [])

-- After the block a nested binding of its spelling shadows it.
#guard rejectsBy (ownInitializer [giveOne]
  [ifTrue 820 1 2, stmt (.letE "x" (.atom (lit "2" "u8" (cat 832 837)))) (cat 831 838) [1]]) "TYPE-6"

/-- `main` binds `e = E::B(b: 1_u16)`, then `let x = value { match e {
A(a: v) => { give 1_u16; } B(b: v) => { give v; } } }`, the binder `v`
spelled `bv`. -/
def armInitializer (bv : String) : Program :=
  nestedBinders
    [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
        (member := some "B")))) (cat 800 816),
     stmt (.letValue "x" 0) (cat 817 820),
     stmt (.matchS (.atom (rd "e" (cat 826 827))) [
       { head := .variant "A" [("a", bv)] false, inner := 0, site := cat 828 835 },
       { head := .variant "B" [("b", bv)] false, inner := 1, site := cat 836 843 }]) (cat 826 844) [0],
     stmt (.give (.atom (lit "1" "u16" (cat 846 851)))) (cat 845 852) [0, 0],
     stmt (.give (.atom (rd bv (cat 854 855)))) (cat 853 856) [0, 1]]

-- An arm's field binder of the binder's spelling in its own block is fresh.
#guard accepted (armInitializer "v")
#guard accepted (armInitializer "x")

/-- A record whose statement in an arm's block precedes the `match`: `main`
binds `e`, then reads `v` in block `[0]`, then matches `e` with arms whose
blocks are `[0]` and `[1]`, each binding `v`. -/
def armBeforeMatch : Program :=
  nestedBinders
    [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
        (member := some "B")))) (cat 800 816),
     stmt (.letE "w" (.atom (rd "v" (cat 821 822)))) (cat 817 823) [0],
     stmt (.matchS (.atom (rd "e" (cat 826 827))) [
       { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 828 835 },
       { head := .variant "B" [("b", "v")] false, inner := 1, site := cat 836 843 }]) (cat 826 844)]

-- A statement before the `match` does not find its arm's binder, which is
-- visible only after the complete binder list.
#guard match valueLookup armBeforeMatch "v" 1 with
  | some (.error _) => true
  | _ => false

/-! TYPE-6 lines 1009 and 1023. The record can return to the parent
between two branches of a value initializer. Even if one branch has
delivered, the declaration is incomplete until the other branch ends. -/

def splitValue (between after : List StmtW) : List StmtW :=
  [stmt (.letValue "x" 0) (cat 800 805), ifTrue 806 0 1 [0],
   stmt (.give (.atom (lit "1" "u8" (cat 816 820)))) (cat 815 821) [0, 0]] ++ between ++
  [stmt (.give (.atom (lit "2" "u8" (cat 851 855)))) (cat 850 856) [0, 1]] ++ after

def splitRead : Program :=
  constructed [mainWith (splitValue
    [stmt (.letE "y" (.atom (rd "x" (cat 830 831)))) (cat 825 832)]
    [ifTrue 857 1 2, stmt (.letE "z" (.atom (rd "x" (cat 871 872)))) (cat 866 873) [1]])]

-- The name exists but is invisible in the gap. The later sibling block
-- [1] sees the outer binding even though the last branch also ends in 1.
#guard match valueLookup splitRead "x" 3 with
  | some (.error (.invisible [_])) => true
  | _ => false
#guard match valueLookup splitRead "x" 6 with
  | some (.ok (.local l)) => l.point == some 0
  | _ => false

-- Check the inventory alone. A destructuring's binder and an ordinary local in
-- distinct child blocks need a live competitor for condition 5.
-- A second declaration in the parent needs none for condition 4.
def nestedNames (a : Nat) : List StmtW :=
  [ifTrue a 1 2,
   stmt (.letDestr (here "P") [] [("y", "x")] false (place "p" (cat (a + 10) (a + 11))) true)
     (cat (a + 9) (a + 12)) [1],
   stmt (.letE "x" (.atom (lit "1" "u8" (cat (a + 14) (a + 18))))) (cat (a + 13) (a + 19)) [2]]

def splitConflicts (body : List StmtW) :=
  let d := mainView body (cat 780 790)
  (Kernel.recordLocalFaults fixtureParams l3Fixture [d] d).map fun r =>
    (r.site, r.rule, r.payload.take 2)

#guard splitConflicts (splitValue (nestedNames 822) []) == []
#guard splitConflicts (splitValue [] (nestedNames 857)) ==
  [(cat 866 869, "TYPE-6", ["condition 5", "x"]), (cat 870 876, "TYPE-6", ["condition 5", "x"])]
#guard splitConflicts (splitValue
  [stmt (.letE "x" (.atom (lit "1" "u8" (cat 843 847)))) (cat 842 848)] []) ==
    [(cat 842 848, "TYPE-6", ["condition 4", "x"])]

-- A loop's label exists but does not enclose an earlier jump even in a
-- descendant of the body. The same jump after the opening is valid
-- [TYPE-6 lines 1013 and 1042, condition 7].
def orderedJump (early : Bool) : Program :=
  let jump := stmt (.brk (some "outer")) (cat 820 832) [0, 1]
  let loops := [stmt (.loop (some "outer") 0) (cat 800 809), stmt (.loop none 1) (cat 810 815) [0]]
  constructed [mainWith (if early then jump :: loops else loops ++ [jump])]

#guard match runProbe (orderedJump true) with
  | .reject r => r.rule == "TYPE-6" && r.site == cat 820 832 &&
      r.payload.take 2 == ["condition 7", "outer"]
  | _ => false
#guard accepted (orderedJump false)

-- Check body visibility directly for the two sorts that LocalSort does
-- not carry [TYPE-6 lines 1012 and 1014]. The same nested scope occurs
-- before and after the opening, followed by a sibling of the body.
def blockVisibility (sort : Kernel.DeclSort) : List Bool :=
  let stmts := [ifTrue 800 3 4 [0, 1, 2], stmt (.loop none 1) (cat 810 815) [0],
                ifTrue 820 3 4 [0, 1, 2], ifTrue 830 3 4 [0, 2]]
  [0, 1, 2, 3].map (Kernel.Region.coversStmt stmts (sort.region 1 [0] 1))

#guard blockVisibility .headerInvariant == [false, false, true, false]
#guard blockVisibility .atomicBinder == [false, false, true, false]

/-! ## MOD-17: a call's result released unbound

An expression statement releases its call's results [the `expr_stmt` row,
line 499], and a function uses the heap on its own when a value its body
evaluates, binds or releases holds a type whose own storage is on the heap
[MOD-17 line 653]. The rejection names, of the first introducing component,
the first function in the breadth-first walk from the entry that uses the
heap on its own [MOD-17 line 656]. -/

/-- A span of `main.wf`. -/
def heapAt (a b : Nat) : Site := ⟨rootMain, a, b⟩

/-- `fn wipe() -> result: u8 pure { first; return 0_u8; }`, `fn mk() ->
result: Option<Box<u8>> pure { let c = wipe(); return None::<Box<u8>>(); }`
and `main`, which calls `wipe`, under an entry that states `no_heap`: `wipe`
and `mk` call each other, one component, which `main`'s walk reaches at
`wipe` first. -/
def releasesUnbound (first : StmtW) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnView "wipe" u8Sig
          [first, stmt (.ret [.atom (lit "0" "u8" (heapAt 145 149))]) (heapAt 138 150)] (heapAt 93 123)),
        .decl (fnView "mk" { results := [{ name := "result", ty := tyN "Option" [tyN "Box" [tyP "u8"]] }],
                             row := [.lit "pure"] }
          [stmt (.letE "c" (.call (callW (here "wipe") (heapAt 220 226)))) (heapAt 212 227),
           stmt (.ret [.call { callW (here "None") (heapAt 237 252) with bare := [tyN "Box" [tyP "u8"]] }])
             (heapAt 230 253)]
          (heapAt 160 205)),
        .decl (mainView
          [stmt (.letE "code" (.call (callW (here "wipe") (heapAt 300 306)))) (heapAt 290 307),
           stmt (.ret [.call (callW (here "exit_status") (heapAt 310 341) [("code", rd "code" (heapAt 335 339))])])
             (heapAt 310 342)]
          (heapAt 260 288))] }),
     (rootIface, rootInterface rootIface)]

def mod17Payload (p : Program) : Option (List String) :=
  match runProbe p with
  | .reject r => if r.rule == "MOD-17" then some r.payload else none
  | _ => none

-- `mk();` releases a value of `Option<Box<u8>>`, whose payload is a `Box`, so
-- `wipe` uses the heap on its own and is named first, as it is when it binds
-- that value.
#guard mod17Payload (releasesUnbound (stmt (.call (callW (here "mk") (heapAt 130 134))) (heapAt 130 135))) ==
  some ["main", "wipe"]
#guard mod17Payload (releasesUnbound (stmt (.letE "d" (.call (callW (here "mk") (heapAt 130 134))))
  (heapAt 126 135))) == some ["main", "wipe"]

/-! ## FN-3 and FN-5: groups and member calls -/

-- A repeated member of an interface is FN-3's condition 2 [FN-3 line 1142].
#guard rejectsBy (withMain [.decl (ifaceView "I" [i32Member "a" (cat 12 15), i32Member "a" (cat 16 19)] (cat 10 11))])
  "FN-3"

/-- `interface Pair { fn first; fn second; }`, two functions, and a binding
whose entries are `entries`. -/
def pairBinding (entries : List (String × String)) : Program :=
  withMain [.decl (ifaceView "Pair" [i32Member "first" (cat 12 15), i32Member "second" (cat 16 19)] (cat 10 11)),
    .decl (constantFn "make_first" "1" (cat 100 101) (cat 102 110)),
    .decl (constantFn "make_second" "2" (cat 200 201) (cat 202 210)),
    .decl (bindingView "B" "Pair" [] ((Modules.indexed entries).map fun (i, (m, f)) =>
      { member := m, fn := here f, site := cat (310 + 5 * i) (313 + 5 * i) }) (cat 300 305))]
-- Entries in member order are admitted; out of order is condition 4.
#guard accepted (pairBinding [("first", "make_first"), ("second", "make_second")])
#guard rejectsBy (pairBinding [("second", "make_second"), ("first", "make_first")]) "FN-3"

/-- `interface Key<K: copy> { fn hash(value: K) -> r: u64 pure; }` and
`find<interface Key<K>>(item: K) -> r: u64`, whose body returns
`Key::member(value: item)`. -/
def memberCall (member : String) : Program :=
  let u64Result : List Param := [{ name := "r", ty := tyP "u64" }]
  constructed
    [.decl (ifaceView "Key"
      [{ name := "hash", site := cat 10 20,
         sig := { params := [{ name := "value", ty := tyN "K" }], results := u64Result, row := [.lit "pure"] } }]
      (cat 5 9) [{ name := "K", bound := some "copy" }]),
     .decl (fnView "find"
      { generics := [{ name := "Key", kind := "interface", group := some (here "Key"), binders := ["K"] }],
        params := [{ name := "item", ty := tyN "K" }], results := u64Result, row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "Key") (cat 42 60) [("value", rd "item" (cat 50 54))] (member := some member))])
         (cat 41 61)]
      (cat 40 41)),
     mainWith []]
-- A qualified member call that names no member of its interface is FN-5's
-- condition 1 [FN-5 line 1176].
#guard accepted (memberCall "hash")
#guard rejectsBy (memberCall "missing") "FN-5"

/-! ## CONST-2: IDENT values, their lookup and other modules' interfaces

CONST-2 (spec/kernel-spec.md:1094): a const of a type whose Parts cell
is `none` takes a literal or an IDENT naming a const of that exact type; an
IDENT whose lookup finds no visible const fails at the use with the lookup
payload, in the resolution stage, and every other condition in the semantic
stage (lines 1102-1104). MOD-3 (line 582): a declaration of the interface
record is visible in every record of its module, and the interface closes
over its own declarations and the public declarations of the modules it may
name. MOD-4 (line 594): an alias of an interface record sees what that record
sees, and every use of an alias resolves to its target's own identity. -/

/-- `const name: ty = cvalue;` in the constructed record at `a`. -/
def constOf (name ty : String) (cv : List CVTok) (a : Nat) : ItemView :=
  .decl { kind := .constDecl, name, constTy := tyP ty, cvalue := cv, site := cat a (a + 9) }

-- An IDENT naming a const of another integer type defines no value: refused
-- at the naming const, in the semantic stage [CONST-2 line 1094].
#guard match runProbe (constructed [constOf "a" "u16" [.num 1 "u16"] 10, constOf "b" "u8" [.ident "a"] 30,
    mainWith []]) with
  | .reject r => r.rule == "CONST-2" && r.site == cat 30 39 && r.payload.head? == some "cvalue"
  | _ => false
#guard accepted (constructed [constOf "a" "u8" [.num 1 "u8"] 10, constOf "b" "u8" [.ident "a"] 30, mainWith []])
-- An IDENT naming a visible function finds no const: refused with the lookup
-- payload, not as a value of the wrong type [CONST-2 line 1102].
#guard match runProbe (constructed [unitGeneric "helper" [] 100, constOf "t" "u8" [.ident "helper"] 30,
    mainWith []]) with
  | .reject r => r.rule == "CONST-2" && r.payload.head? == some "IDENT"
  | _ => false

/-- A root module whose interface declares `public const k: u8 = 1_u8;` and
whose `main.wf` writes `const t: u8 = k;`. -/
def implReadsInterface : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [constIn rootMain false "t" (tyP "u8") [.ident "k"] 10,
         .decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 70, 79⟩)] }),
     (rootIface, { rootInterface rootIface with
        items := (rootInterface rootIface).items ++ [constIn rootIface true "k" (tyP "u8") [.num 1 "u8"] 120] })]

-- An implementation record sees its interface's consts [MOD-3 line 582].
#guard runProbe implReadsInterface == .accept

def moreFile : FileId := (["more"], "module.wfm")
def moreMod : ModId := ⟨[], ["more"]⟩

/-- Modules `more`, `data` and the root: `more`'s interface writes `public
const lim: u64 = 2_u64;`, `data`'s writes `alias lim = more::lim; public
const x: xTy = lim;`, and the root's `main.wf` writes `alias x = data::x;
const t: tTy = x;`. -/
def throughTwo (xTy tTy : String) : Program :=
  moduleProgram [[], ["data"], ["more"]] [rootMain, rootIface, graphFile, dataIface, moreFile]
    { rows := [row ["more"] [], row ["data"] [pkgP ["more"]], row [] [pkgP ["data"], stdP ["process"]]],
      entries := [entryOf "main" ["main"] false] }
    [(moreFile, { items := [constIn moreFile true "lim" (tyP "u64") [.num 2 "u64"] 0] }),
     (dataIface, { items := [pathAlias "lim" false ["more", "lim"] dataIface 0 1,
        constIn dataIface true "x" (tyP xTy) [.ident "lim"] 10] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "x" false ["data", "x"] rootMain 2 3,
         .decl { kind := .constDecl, name := "t", constTy := tyP tTy, cvalue := [.ident "x"], site := ⟨rootMain, 10, 30⟩ },
         .decl (mainView [exitWith "0" ⟨rootMain, 60, 90⟩] ⟨rootMain, 50, 59⟩)] }),
     (rootIface, rootInterface rootIface)]

-- `data`'s interface alias sees `more`'s public const, so `x` is 2 of u64
-- and the root's `t` reads it [MOD-3 line 582, MOD-4 line 594].
#guard runProbe (throughTwo "u64" "u64") == .accept
-- A root const of another type than `x`'s defines no value [CONST-2 line 1094].
#guard match runProbe (throughTwo "u64" "u8") with
  | .reject r => r.rule == "CONST-2" && r.site == ⟨rootMain, 10, 30⟩ && r.payload.head? == some "cvalue"
  | _ => false
-- With `x: u8` naming `more`'s u64 const, `data` is refused at `x` for no
-- value, and the root, whose `t` reads a const with no value, for no value.
#guard match verdict6Of (throughTwo "u8" "u8") dataMod with
  | some r => r.rule == "CONST-2" && r.site == ⟨dataIface, 10, 30⟩ && r.payload.head? == some "cvalue"
  | none => false
#guard match verdict6Of (throughTwo "u8" "u8") rootMod with
  | some r => r.rule == "CONST-2" && r.site == ⟨rootMain, 10, 30⟩ && r.payload.head? == some "cvalue"
  | none => false
#guard verdict6Of (throughTwo "u64" "u64") moreMod == none

-- An interface record's alias of its own module's const reads that const:
-- `alias w = data::q; public const q: f64 = 3.0_f64; public const pi: f64 =
-- w;` gives `pi` a value, which the root reads [MOD-4 line 594].
#guard runProbe (otherConst [pathAlias "w" false ["data", "q"] dataIface 0 1,
    constIn dataIface true "q" (tyP "f64") [.float "3.0" "f64"] 10,
    constIn dataIface true "pi" (tyP "f64") [.ident "w"] 40] [] "pi" (tyP "f64")) == .accept
-- With `w` bound to `b`, `public const a: u8 = w; public const b: u8 = a;` is
-- a dependency cycle, refused at `a`, the first const on it [CONST-2 line 1095].
#guard match verdict6Of (otherConst [pathAlias "w" false ["data", "b"] dataIface 0 1,
    constIn dataIface true "a" (tyP "u8") [.ident "w"] 10,
    constIn dataIface true "b" (tyP "u8") [.ident "a"] 40] [] "a" (tyP "u8")) dataMod with
  | some r => r.rule == "CONST-2" && r.site == ⟨dataIface, 10, 30⟩ && r.payload.head? == some "const item"
  | none => false

/-! ## CONST-1: a named const read at its value, round 2

CONST-1 (spec/kernel-spec.md:1074-1084): a term below zero leaves u64's
range (condition 4); the rejection's payload is the condition, the
spelling, and for a value the value and the range it leaves. CONST-2 (line
1096): a const on a dependency cycle defines no value and is refused. -/

-- A named const below zero inside an operation is still a term whose value
-- leaves u64's range, though `neg + 2` would be 1 [CONST-1 line 1082].
#guard rejectsBy (namedArg [constNamed "neg" "i64" [.num (-1) "i64"] 10] "i64"
  { left := .name "neg", op := some ("+", "", .num 2) }) "CONST-1"

-- Two consts that name each other have no value: CONST-2 refuses the cycle,
-- and the argument `a + 1` that reads one is not CONST-1's [CONST-2 line 1096].
#guard rejectsBy (namedArg [constNamed "a" "u64" [.ident "b"] 10, constNamed "b" "u64" [.ident "a"] 30] "u64"
  { left := .name "a", op := some ("+", "", .num 1) }) "CONST-2"

-- `const b: u8 = 200_u8;` and `h::<b + 100>()` for a `u8` parameter: 300 is
-- outside u8's range, condition 4, and the payload carries the argument's
-- spelling `b + 100` and the value 300 [CONST-1 line 1084].
#guard match runProbe (namedArg [constNamed "b" "u8" [.num 200 "u8"] 10] "u8"
    { left := .name "b", op := some ("+", "", .num 100) }) with
  | .reject r => r.rule == "CONST-1" && r.payload.head? == some "condition 4" &&
      r.payload.contains "b + 100" && r.payload.contains "300"
  | _ => false

-- The payload of a value outside P's range also names the range it leaves,
-- P's `u8` [CONST-1 line 1084].
#guard match runProbe (constArg [] "u8" (cTerm (.num 256))) with
  | .reject r => r.rule == "CONST-1" && r.payload.any (fun s => (s.splitOn "u8").length > 1)
  | _ => false

/-! ## FN-3 conditions 7 and 8, and TYPE-8 at type arguments

FN-3 (spec/kernel-spec.md:1129) says an interface's header holds no group
and no function parameter, which condition 8 (line 1150) rejects, and that the
dependency graph of the bindings is acyclic (line 1138), condition 7 (line
1149); a binding's name in any written argument list expands to its list
(line 1137). TYPE-8 (lines 740-746) writes a form whose Placement cell is
`none` only as a reference parameter's referent, and rejects it as a type
argument at any depth, once, at the complete type that writes it. -/

/-- `fn name<gs>(params) -> r: unit pure { body; return unit; }`, its header at
`cat a (a + 1)`. -/
def unitDecl (name : String) (gs : List Generic) (a : Nat) (body : List StmtW := [])
    (params : List Param := []) : DeclView :=
  fnView name { generics := gs, params, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    (body ++ [stmt (.ret [.atom (lit "unit" "" (cat (a + 22) (a + 26)))]) (cat (a + 21) (a + 27))]) (cat a (a + 1))

/-- `fn() -> r: unit pure`, a function parameter's or a member's signature. -/
def unitSig : FnSigW := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

/-- What chapter 6's argument judgments and typing give in the declaration
`d` of the constructed program `p`. -/
def argFaults (p : Program) (d : DeclView) : List Kernel.Staged :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture p
  Kernel.argumentReports sc inv (Kernel.typeDecl sc inv).1

/-- The TYPE-8 reports among those: their sites and payloads. -/
def type8Reports (p : Program) (d : DeclView) : List (Site × List String) :=
  ((argFaults p d).filter (·.2.rule == "TYPE-8")).map fun (_, r) => (r.site, r.payload)

/-- `struct S<T> {}`. -/
def sNominal : ItemView :=
  .decl { kind := .struct, name := "S", site := cat 1 6, header := { generics := [{ name := "T" }] } }

/-- `Run<u8>`, and `S<Run<u8>>`. -/
def runU8 : TyW := tyN "Run" [tyP "u8"]
def sRunU8 : TyW := tyN "S" [runU8]

/-- The payload TYPE-8 gives `Run<u8>` written as a type argument. -/
def runArgPayload : List String := ["Run<u8>", "type argument"]

/-- A written `Run<u8>` gives one semantic TYPE-8 report and determines the
program's verdict. -/
private def expectRunRejection (p : Program) (d : DeclView) (position : String)
    (site : Option Site := none) : IO Unit := do
  let expected := ["Run<u8>", position]
  let isExpected (r : Rejection) :=
    r.rule == "TYPE-8" && r.payload == expected && (site.map (· == r.site)).getD true
  let verdict := runProbe p
  let rejects := match verdict with
    | .reject r => isExpected r
    | _ => false
  let reports := (argFaults p d).filter (·.2.rule == "TYPE-8")
  let singleReport := match reports with
    | [(stage, r)] => stage == .semantic && isExpected r
    | _ => false
  unless rejects && singleReport do
    let expectedSpan := (site.map fun s => s!" at bytes {s.start}..{s.stop}").getD ""
    let actual := match verdict with
      | .accept => "accepted"
      | .reject r => s!"rejected by {r.rule} with {reprStr r.payload} at bytes {r.site.start}..{r.site.stop}"
      | .input why => s!"input failure {why}"
      | .unfinished => "unfinished"
    throw <| IO.userError
      s!"expected TYPE-8 with {reprStr expected}{expectedSpan}, got {actual}\nreports: {reprStr reports}"

-- `f::<S<Run<u8>>>()` writes `Run<u8>` once, as a type argument: one TYPE-8
-- report at the call, not one from each walk that reads the call.
def runCallMain : DeclView := mainView [callStmt "f" [sRunU8] 800, exitWith "0" (cat 900 930)] (cat 780 790)
#guard type8Reports (constructed [sNominal, .decl (unitDecl "f" [{ name := "T" }] 100), .decl runCallMain])
    runCallMain == [(cat 800 805, runArgPayload)]

-- In `x: S<Run<u8>>` the form is written once, as a type argument [TYPE-8].
def runHeader : DeclView := unitDecl "k" [] 100 [] [{ name := "x", ty := sRunU8 }]
#eval expectRunRejection (constructed [sNominal, .decl runHeader, mainWith []])
  runHeader "type argument"

/-- `fn f<fn g ...>() -> r: unit pure`, with `sig` as `g`'s signature. -/
private def runFormalDecl (sig : FnSigW) : DeclView :=
  let d := unitDecl "f" [{ name := "g", kind := "fn", fnSig := some sig }] 100
  -- The enclosing function's result precedes the formal's signature roots.
  { d with
    site := cat 100 120
    argumentSites := [((1, 0), { argument := cat 104 111 }), ((2, 0), { argument := cat 112 119 })] }

/-- `interface K` with a unit member followed by `get` with signature `sig`. -/
private def runMemberDecl (sig : FnSigW) : DeclView :=
  let d := ifaceView "K" [{ name := "empty", site := cat 112 119, sig := unitSig },
    { name := "get", site := cat 120 150, sig }] (cat 110 151)
  { d with argumentSites := [((1, 0), { argument := cat 124 131 }), ((2, 0), { argument := cat 136 143 })] }

private def runValueSig : FnSigW := { unitSig with params := [{ name := "x", ty := runU8 }] }
private def runResultSig : FnSigW :=
  { unitSig with params := [{ name := "x", ty := tyP "u8" }], results := [{ name := "r", ty := runU8 }] }

-- A bare `Run<u8>` in either kind of signature is refused at the complete
-- written type, with its value parameter or result position [TYPE-8].
#eval expectRunRejection (constructed [.decl (runFormalDecl runValueSig), mainWith []])
  (runFormalDecl runValueSig) "value parameter" (some (cat 104 111))
#eval expectRunRejection (constructed [.decl (runFormalDecl runResultSig), mainWith []])
  (runFormalDecl runResultSig) "result" (some (cat 112 119))
#eval expectRunRejection (constructed [.decl (runMemberDecl runValueSig), mainWith []])
  (runMemberDecl runValueSig) "value parameter" (some (cat 124 131))
#eval expectRunRejection (constructed [.decl (runMemberDecl runResultSig), mainWith []])
  (runMemberDecl runResultSig) "result" (some (cat 136 143))

-- The first value parameter is admitted. TYPE-8 also checks the second,
-- where `fn g(first: u8, bad: Run<u8>) -> r: unit pure` writes the form.
#guard
  let d := runFormalDecl { unitSig with params := [{ name := "first", ty := tyP "u8" }] }
  let p := constructed [.decl d, mainWith []]
  accepted p && (type8Reports p d).isEmpty

#eval do
  let d := runFormalDecl { unitSig with
    params := [{ name := "first", ty := tyP "u8" }, { name := "bad", ty := runU8 }] }
  expectRunRejection (constructed [.decl d, mainWith []]) d "value parameter" (some (cat 112 119))

/-- The second function formal returns `(r: unit, bad: Run<u8>)`. -/
private def laterFormalResult : DeclView :=
  let second := { unitSig with results := unitSig.results ++ [{ name := "bad", ty := runU8 }] }
  let d := unitDecl "f"
    [{ name := "g", kind := "fn", fnSig := some unitSig },
     { name := "h", kind := "fn", fnSig := some second }] 150
  -- The enclosing result and two ordinary formal results occupy the first three roots.
  { d with
    site := cat 150 170
    argumentSites := [((3, 0), { argument := cat 160 167 })] }

#eval expectRunRejection (constructed [.decl laterFormalResult, mainWith []])
  laterFormalResult "result" (some (cat 160 167))

-- TYPE-8 admits `&Run<u8>` in a member's parameter.
#guard
  let d := runMemberDecl { unitSig with params := [{ name := "x", kind := "&", ty := runU8 }] }
  let p := constructed [.decl d, mainWith []]
  accepted p && (type8Reports p d).isEmpty

/-- `main`, which calls `h::<fn f::<fn g::<S<Run<u8>>>>>()`: the raw
argument `fn f` at `cat 802 804`, and `fn g` inside it at `cat 806 808`. -/
def nestedRawMain : DeclView :=
  { mainView [callStmt "h" [[.fnArg (here "f") 1, .fnArg (here "g") 1] ++ sRunU8] 800, exitWith "0" (cat 900 930)]
      (cat 780 790) with rawArgSites := [(0, cat 802 804), (1, cat 806 808)] }

-- A raw function argument's arguments are type arguments at any depth: the
-- form inside `fn g`, itself inside `fn f`, is refused once, at `fn g`.
#guard type8Reports (constructed [sNominal, .decl (unitDecl "g" [{ name := "T" }] 100),
    .decl (unitDecl "f" [{ name := "p", kind := "fn", fnSig := some unitSig }] 140),
    .decl (unitDecl "h" [{ name := "q", kind := "fn", fnSig := some unitSig }] 180), .decl nestedRawMain])
    nestedRawMain == [(cat 806 808, runArgPayload)]

/-- `g<fn visit(x: &referent) -> r: unit pure>`. -/
def refFormal (referent : TyW) : DeclView :=
  unitDecl "g" [{ name := "visit", kind := "fn", fnSig := some { unitSig with
    params := [{ name := "x", kind := "&", ty := referent }] } }] 100

-- A reference parameter's referent in a function parameter's signature may be
-- the form, but not hold it as a type argument: `&S<Run<u8>>` and
-- `&Run<Run<u8>>` are refused at the declaration; `&[S<u8>]` is admitted.
#guard type8Reports (constructed [sNominal, .decl (refFormal sRunU8)]) (refFormal sRunU8) ==
  [(cat 100 101, runArgPayload)]
#guard type8Reports (constructed [.decl (refFormal (tyN "Run" [runU8]))]) (refFormal (tyN "Run" [runU8])) ==
  [(cat 100 101, runArgPayload)]
#guard
  let ref := refFormal (.run :: tyN "S" [tyP "u8"])
  let p := constructed [sNominal, .decl ref, mainWith []]
  accepted p && (type8Reports p ref).isEmpty

-- In `x: &S<Run<u8>>`, TYPE-8 locates the complete inner type. The
-- enclosing result is root zero, and `S` is token zero of the next root.
#eval do
  let ref := refFormal sRunU8
  let d := { ref with
    site := cat 100 135
    argumentSites := [((1, 0), { argument := cat 104 114 }),
      ((1, 1), { argument := cat 106 113 })] }
  expectRunRejection (constructed [sNominal, .decl d, mainWith []]) d "type argument" (some (cat 106 113))

-- In `x: &S<fn helper::<u8>, Run<u8>>`, the function argument and its
-- own type argument occupy tokens one and two. `Run<u8>` starts at three.
#eval do
  let s : DeclView := {
    kind := .struct
    name := "S"
    site := cat 1 6
    header := { generics := [{ name := "apply", kind := "fn", fnSig := some unitSig }, { name := "T" }] } }
  let helper := unitDecl "helper" [{ name := "U" }] 60
  let ref := refFormal (tyN "S" [.fnArg (here "helper") 1 :: tyP "u8", runU8])
  let d := { ref with
    site := cat 100 135
    argumentSites := [((1, 0), { argument := cat 104 131 }), ((1, 1), { argument := cat 106 121 }),
      ((1, 2), { argument := cat 118 120 }), ((1, 3), { argument := cat 123 130 })] }
  expectRunRejection (constructed [.decl s, .decl helper, .decl d, mainWith []])
    d "type argument" (some (cat 123 130))

/-- `interface K { fn get(x: &Run<Run<u8>>) -> r: unit pure; }`. -/
def runRunMember : DeclView :=
  ifaceView "K"
    [{ name := "get", site := cat 120 125,
       sig := { unitSig with params := [{ name := "x", kind := "&", ty := tyN "Run" [runU8] }] } }]
    (cat 110 111)

-- The same in a member's signature, refused at the member.
#guard type8Reports (constructed [.decl runRunMember]) runRunMember == [(cat 120 125, runArgPayload)]

/-- `fn k<T>() -> r: unit pure { f::<S<T>>(); return unit; }`. -/
def paramArgument : DeclView := unitDecl "k" [{ name := "T" }] 200 [callStmt "f" [tyN "S" [tyN "T"]] 202]

-- A type parameter as a nominal's argument is no such form.
#guard
  let p := constructed [sNominal, .decl (unitDecl "f" [{ name := "T" }] 100), .decl paramArgument, mainWith []]
  accepted p && (type8Reports p paramArgument).isEmpty

/-- `interface I<T> {}`, `interface J<T> {}`, `binding C : I<S<Run<u8>>> {}`
and `binding D : J<C> {}`. -/
def suppliedRun : DeclView := bindingView "D" "J" [tyN "C"] [] (cat 140 145)

-- The form is refused at the binding whose application writes it, and not
-- again at a binding that names that binding [DIAG-4].
#guard
  let c := bindingView "C" "I" [sRunU8] [] (cat 130 135)
  let p := constructed [sNominal, .decl (ifaceView "I" [] (cat 110 111) [{ name := "T" }]),
    .decl (ifaceView "J" [] (cat 120 121) [{ name := "T" }]), .decl c, .decl suppliedRun]
  type8Reports p c == [(cat 130 135, runArgPayload)] && (type8Reports p suppliedRun).isEmpty

/-- The FN-3 condition-8 reports of a module. -/
def cond8 (p : Program) : List Kernel.Staged :=
  (moduleReports fixtureParams l3Fixture p bundleModule).filter fun (_, r) =>
    r.rule == "FN-3" && r.payload.head? == some "condition 8"

-- A mixed header reports each forbidden parameter at its own span and
-- records the group path at its narrower span.
#guard
  let i := ifaceView "I" [] (cat 30 110)
    [{ name := "T", site := some (cat 42 43) },
     { name := "g", kind := "fn", fnSig := some unitSig, site := some (cat 45 67) },
     { name := "n", kind := "const", ty := tyP "u64", site := some (cat 69 81) },
     { name := "J", kind := "interface", group := some (here "J"), groupSite := some (cat 94 95),
       site := some (cat 84 95) }]
  let p := withMain [.decl (ifaceView "J" [] (cat 10 24)), .decl i]
  cond8 p == [(Stage.semantic, Kernel.condRej "FN-3" 8 (cat 45 67) ["I", "g"]),
              (Stage.semantic, Kernel.condRej "FN-3" 8 (cat 84 95) ["I", "J"])] &&
    i.pathSites bundleModule == [(here "J", cat 94 95)]

-- A header containing only type and const parameters is admitted.
#guard runProbe (withMain [.decl (ifaceView "I" [] (cat 30 68)
    [{ name := "T" }, { name := "n", kind := "const", ty := tyP "u64" }])]) == .accept

-- Condition 8 is the interface's: a nominal's function parameter and a
-- function's group introduction are admitted where they are written.
#guard
  let p := withMain [.decl (ifaceView "J" [] (cat 10 11)),
    .decl { kind := .struct, name := "M", site := cat 20 21,
            header := { generics := [{ name := "T" }, { name := "h", kind := "fn", fnSig := some unitSig }] } },
    .decl (unitDecl "take" [{ name := "J", kind := "interface", group := some (here "J") }] 100)]
  (cond8 p).isEmpty

/-- Whether a module's judgments hold FN-3 condition 7 at `s` with the cycle
`cycle` as its payload. -/
def cond7At (p : Program) (m : ModId) (s : Site) (cycle : List String) : Bool :=
  (moduleReports fixtureParams l3Fixture p m).contains (Stage.semantic, Kernel.condRej "FN-3" 7 s cycle)

/-- Whether a module's judgments hold FN-3 condition 7 anywhere. -/
def anyCond7 (p : Program) (m : ModId) : Bool :=
  !(bindingCycleReports fixtureParams l3Fixture p m).isEmpty

/-- `interface I<T> { fn run() -> r: unit pure; }`, `pick<T, fn g>`, `leaf`,
and two bindings: `A`, of `I<aArg>`, whose entry selects `pick::<aEntry>`,
and `B`, of `I<u8>`, whose entry selects `pick::<bEntry>`. -/
def twoBindings (aArg aEntry bEntry : TyW) : Program :=
  withMain [.decl (ifaceView "I" [{ name := "run", sig := unitSig, site := cat 12 15 }] (cat 10 11) [{ name := "T" }]),
    .decl (unitDecl "pick" [{ name := "T" }, { name := "g", kind := "fn", fnSig := some unitSig }] 100),
    .decl (unitDecl "leaf" [] 140),
    .decl (bindingView "A" "I" [aArg] [{ member := "run", fn := here "pick", targs := [aEntry], site := cat 202 206 }]
      (cat 200 201)),
    .decl (bindingView "B" "I" [tyP "u8"] [{ member := "run", fn := here "pick", targs := [bEntry], site := cat 212 216 }]
      (cat 210 211))]

-- Two bindings that name each other in their entries' arguments are on one
-- cycle, and so are two whose cycle passes through one application and one
-- entry: condition 7 at each, payload the cycle (line 1149), which
-- `BindingChecks` writes from the binding's successor back to the binding.
#guard cond7At (twoBindings (tyP "u8") (tyN "B") (tyN "A")) bundleModule (cat 200 201) ["B", "A"] &&
  cond7At (twoBindings (tyP "u8") (tyN "B") (tyN "A")) bundleModule (cat 210 211) ["A", "B"]
#guard cond7At (twoBindings (tyN "B") (tyP "u8") (tyN "A")) bundleModule (cat 200 201) ["B", "A"] &&
  cond7At (twoBindings (tyN "B") (tyP "u8") (tyN "A")) bundleModule (cat 210 211) ["A", "B"]
-- With no path back, no binding is on a cycle.
#guard !anyCond7 (twoBindings (tyP "u8") (tyN "B") (tyP "u8")) bundleModule

/-- A module `data` that publishes `interface I<T> {}` and `binding B : I<u8> {}`,
and a root module that declares `interface R { fn run() -> r: unit pure; }`,
`interface Q<T> {}`, `pick<T>` and a binding `name`: of `Q<data::B>` when
`viaApp`, else of `R` with the entry `run = pick::<data::B>`. -/
def importedName (name : String) (viaApp : Bool) : Program :=
  let dataB : TyW := [.name ⟨.ident "data", ["B"]⟩ 0]
  let own : DeclView :=
    if viaApp then { bindingView name "Q" [] [] ⟨rootMain, 60, 70⟩ with bindsTo := some (here "Q", [dataB]) }
    else bindingView name "R" [] [{ member := "run", fn := here "pick", targs := [dataB], site := ⟨rootMain, 62, 68⟩ }]
      ⟨rootMain, 60, 70⟩
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface] (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { ifaceView "I" [] ⟨dataIface, 0, 9⟩ [{ name := "T" }] with isPublic := true },
        .decl { bindingView "B" "I" [tyP "u8"] [] ⟨dataIface, 10, 20⟩ with isPublic := true }] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "data" false ["data"] rootMain 2 3,
         .decl (ifaceView "R" [{ name := "run", sig := unitSig, site := ⟨rootMain, 12, 15⟩ }] ⟨rootMain, 10, 11⟩),
         .decl (ifaceView "Q" [] ⟨rootMain, 16, 17⟩ [{ name := "T" }]),
         .decl { unitDecl "pick" [{ name := "T" }] 100 with site := ⟨rootMain, 20, 21⟩ },
         .decl own,
         .decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 72, 75⟩)] }),
     (rootIface, rootInterface rootIface)]

-- An imported binding is its own declaration: a root binding that names
-- `data::B` in its entry's or its application's arguments reaches `data::B`,
-- which names nothing, so no binding is on a cycle, whatever the root
-- binding's name.
#guard !anyCond7 (importedName "A" false) rootMod
#guard !anyCond7 (importedName "B" false) rootMod
#guard !anyCond7 (importedName "A" true) rootMod
#guard !anyCond7 (importedName "B" true) rootMod

/-! ## Types supplied by another declaration -/

/-- The type of the binding `x` in statement `i` of the outer block. -/
private def boundX (p : Program) (d : DeclView) (i : Nat) (f : FileId := constructedFile) : Option Kernel.Ty :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod f d
  let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2
  (cx.locals.lookup ("x", some i, .block [])).bind (·.mt.ownedTy?)

private def rejectsAt (p : Program) (rule : String) (condition : Nat) (s : Site) : Bool :=
  match runProbe p with
  | .reject r => r.rule == rule && r.site == s && r.payload.head? == some s!"condition {condition}"
  | _ => false

-- TYPE-5 line 939 and OWN-13 line 1277. The operand supplies the arguments
-- for its fields even though the destructuring itself writes none.
private def pairOfT : ItemView :=
  .decl { kind := .struct, name := "Pair", site := cat 10 15, header := { generics := [{ name := "T" }] },
          fields := [{ name := "a", ty := tyN "T", site := cat 16 18 }] }

private def unpack (name : String) (steps : List PStep := []) : StmtW :=
  stmt (.letDestr (here name) [] [("a", "x")] false (place "p" (cat 113 114) steps) true) (cat 102 115)

private def pairMain : DeclView :=
  let make := { callW (here "Pair") (cat 74 89) [("a", lit "1" "u8" (cat 81 84))] with bare := [tyP "u8"] }
  mainView [stmt (.letE "p" (.call make)) (cat 66 90), unpack "Pair", pass "take" "x" 120 [],
    exitWith "0" (cat 140 168)] (cat 50 65)

private def passField (ty : String) : Program :=
  constructed [pairOfT, unitGeneric "take" [] 20 [] [{ name := "x", ty := tyP ty }], .decl pairMain]

#guard boundX (passField "u8") pairMain 1 == some Kernel.Ty.u8
#guard accepted (passField "u8")
-- TYPE-5 condition 4 (line 951) reports the actual substituted type.
-- A value's mode is written by its type alone, a reference with &.
#guard match runProbe (passField "u16") with
  | .reject r => r.rule == "TYPE-5" && r.site == cat 122 123 &&
      r.payload == ["condition 4", "u16", "u8"]
  | _ => false

private def packet : ItemView :=
  .decl { kind := .struct, name := "Packet", site := cat 10 15,
          header := { generics := [{ kind := "const", name := "n", ty := tyP "u64" }] },
          fields := [{ name := "a", ty := tyN "Array" [tyP "u8", cTerm (.name "n")], site := cat 16 24 }] }

private def unpackPacket : DeclView :=
  unitDecl "read" [] 100 [unpack "Packet"] [{ name := "p", ty := tyN "Packet" [cTerm (.num 2)] }]

private def packetProgram : Program := withMain [packet, .decl unpackPacket]

#guard accepted packetProgram
#guard boundX packetProgram unpackPacket 0 == some (.named (.prelude "Array") [Kernel.Ty.u8] [.lit 2] [])

-- OWN-13 line 1277 requires the same struct. TYPE-7 lines 931–932
-- distinguish a missing referent step from a run used as a whole value.
private def unpackParam (name kind : String) (ty : TyW) (steps : List PStep) : Program :=
  withMain [pairOfT, structOf "Other" [("a", tyP "u8")] 40,
    .decl (unitDecl "read" [] 100 [unpack name steps] [{ name := "p", kind, ty }])]

private def pairU8 : TyW := tyN "Pair" [tyP "u8"]

#guard rejectsAt (unpackParam "Other" "own" pairU8 []) "TYPE-5" 4 (cat 113 114)
#guard rejectsAt (unpackParam "Pair" "&" pairU8 []) "TYPE-7" 1 (cat 113 114)
#guard accepted (unpackParam "Pair" "&" pairU8 [.referent])
#guard rejectsAt (unpackParam "Pair" "&" runU8 [.referent]) "TYPE-7" 2 (cat 113 114)

-- FN-2 line 1121 checks the written type of a const formal even when
-- there is no call. MSR-6 line 1060 gives its read that type.
private def readingConst (ty : TyW) : DeclView :=
  { unitDecl "f" [{ kind := "const", name := "n", ty }] 100
      [stmt (.letE "x" (.atom (rd "n" (cat 110 111)))) (cat 102 112)] with
    argumentSites := [((1, 0), { argument := cat 96 99 })] }

private def badFormal : DeclView := readingConst (tyN "Option")
private def goodFormal : DeclView := readingConst (tyP "u64")

#guard rejectsAt (withMain [.decl badFormal]) "FN-2" 1 (cat 96 99)
#guard (argFaults (withMain [.decl badFormal]) badFormal).any fun (stage, r) =>
  stage == .semantic && r.rule == "FN-2" && r.payload.head? == some "condition 1" && r.site == cat 96 99
#guard accepted (withMain [.decl goodFormal])
#guard boundX (withMain [.decl goodFormal]) goodFormal 0 == some Kernel.Ty.u64

-- MOD-4 line 595 and CONST-2 line 1100. The alias brings in item alone.
-- The reader's Parcel<T> cannot change the type of data's Parcel value.
private def readItem : DeclView :=
  mainView [stmt (.letE "x" (.atom (rd "item" ⟨rootMain, 82, 86⟩))) ⟨rootMain, 74, 87⟩,
    exitWith "0" ⟨rootMain, 90, 120⟩] ⟨rootMain, 60, 73⟩

private def parcelReader (localName : String) : Program :=
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [
       .decl { kind := .struct, name := "Parcel", isPublic := true, site := ⟨dataIface, 0, 14⟩,
               fields := [{ name := "size", ty := tyP "u8", site := ⟨dataIface, 15, 23⟩ }] },
       constIn dataIface true "item" (tyN "Parcel")
         [.construct (here "Parcel") [] none ["size"], .num 1 "u8"] 25] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
       [pathAlias "item" false ["data", "item"] rootMain 2 3,
        .decl { kind := .struct, name := localName, site := ⟨rootMain, 10, 26⟩,
                header := { generics := [{ name := "T" }] },
                fields := [{ name := "size", ty := tyN "T", site := ⟨rootMain, 27, 34⟩ }] },
        .decl readItem] }),
     (rootIface, rootInterface rootIface)]

#guard accepted (parcelReader "Parcel")
#guard boundX (parcelReader "Parcel") readItem 0 rootMain == some (.named (.program dataMod "Parcel") [] [] [])
#guard boundX (parcelReader "Other") readItem 0 rootMain == some (.named (.program dataMod "Parcel") [] [] [])

-- CONST-1 line 1083 compares the const term's declared type with the receiver.
#guard
  let sc := Kernel.NameScope.of fixtureParams l3Fixture (parcelReader "Parcel") rootMod rootMain readItem
  Kernel.ctermTy sc (some 0) ⟨rootMain, 82, 86⟩ (.name "item") == some (.named (.program dataMod "Parcel") [] [] [])

-- FN-1 line 1657 and TYPE-6 line 1000. The prelude function's T is its
-- own formal even when the calling module has a struct named T.
private def boxMain : DeclView :=
  let c := callW (here "box_new") (cat 310 330) [("value", lit "1" "u8" (cat 321 324))] [tyP "u8"]
  mainView [stmt (.letE "x" (.call c)) (cat 302 331), exitWith "0" (cat 340 370)] (cat 290 299)

private def boxIn (name : String) : Program :=
  constructed [structOf name [("a", tyP "u8")] 10, .decl boxMain]

#guard accepted (boxIn "S")
#guard boundX (boxIn "S") boxMain 0 == some (.named (.prelude "Box") [Kernel.Ty.u8] [] [])
#guard accepted (boxIn "T")
#guard boundX (boxIn "T") boxMain 0 == some (.named (.prelude "Box") [Kernel.Ty.u8] [] [])

-- [FN-4] checks a prelude actual against its own signature [PRE-1]:
-- box_new<u8> refines `fn(value: u8) -> Box<u8>` as a raw function argument
-- and as a binding entry, whether the calling module declares a struct S or T.
private def boxFormal : FnSigW :=
  { params := [{ name := "value", ty := tyP "u8" }], results := [{ name := "r", ty := tyN "Box" [tyP "u8"] }],
    row := [.lit "pure"] }

private def boxActual (name : String) : Program :=
  let take := unitGeneric "take" [{ name := "callback", kind := "fn", fnSig := some boxFormal }] 100
  constructed [structOf name [("a", tyP "u8")] 10, take,
    mainWith [callStmt "take" [.fnArg (here "box_new") 1 :: tyP "u8"] 800]]

private def boxEntry (name : String) : Program :=
  let entry : BindEntry := { member := "m", fn := here "box_new", targs := [tyP "u8"], site := cat 312 335 }
  constructed [structOf name [("a", tyP "u8")] 10,
    .decl (ifaceView "I" [{ name := "m", sig := boxFormal, site := cat 40 50 }] (cat 30 39)),
    .decl (bindingView "B" "I" [] [entry] (cat 300 311)), mainWith []]

#guard accepted (boxActual "S")
#guard accepted (boxActual "T")
#guard accepted (boxEntry "S")
#guard accepted (boxEntry "T")

-- [FN-4] condition 1 (spec/kernel-spec.md:1157,1165): exact types agree
-- in order. box_new<u8> is `fn(value: u8) -> Box<u8>`, so a formal differing
-- only in its result or only in its parameter is refused at the first
-- differing ordinal, whichever struct the calling module declares.
private def mismatchFormal (param result : String) : FnSigW :=
  { params := [{ name := "value", ty := tyP param }], results := [{ name := "r", ty := tyN "Box" [tyP result] }],
    row := [.lit "pure"] }

private def boxActualAgainst (name : String) (formal : FnSigW) : Program :=
  let take := unitGeneric "take" [{ name := "callback", kind := "fn", fnSig := some formal }] 100
  constructed [structOf name [("a", tyP "u8")] 10, take,
    mainWith [callStmt "take" [.fnArg (here "box_new") 1 :: tyP "u8"] 800]]

private def boxEntryAgainst (name : String) (formal : FnSigW) : Program :=
  let entry : BindEntry := { member := "m", fn := here "box_new", targs := [tyP "u8"], site := cat 312 335 }
  constructed [structOf name [("a", tyP "u8")] 10,
    .decl (ifaceView "I" [{ name := "m", sig := formal, site := cat 40 50 }] (cat 30 39)),
    .decl (bindingView "B" "I" [] [entry] (cat 300 311)), mainWith []]

private def fn4Differs (p : Program) (ordinal : String) : Bool :=
  match runProbe p with
  | .reject r => r.rule == "FN-4" && r.payload.head? == some "condition 1" && r.payload.getLast? == some ordinal
  | _ => false

#guard fn4Differs (boxActualAgainst "S" (mismatchFormal "u8" "u16")) "result 0"
#guard fn4Differs (boxActualAgainst "T" (mismatchFormal "u8" "u16")) "result 0"
#guard fn4Differs (boxEntryAgainst "S" (mismatchFormal "u8" "u16")) "result 0"
#guard fn4Differs (boxEntryAgainst "T" (mismatchFormal "u8" "u16")) "result 0"
#guard fn4Differs (boxActualAgainst "T" (mismatchFormal "u16" "u8")) "parameter 0"
#guard fn4Differs (boxEntryAgainst "T" (mismatchFormal "u16" "u8")) "parameter 0"

/-! ## Destructuring operands that are not a concrete local -/

/-- The type of the binding `n` in statement `i` of the outer block. -/
private def boundName (p : Program) (d : DeclView) (n : String) (i : Nat) : Option Kernel.Ty :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod constructedFile d
  let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2
  (cx.locals.lookup (n, some i, .block [])).bind (·.mt.ownedTy?)

-- TYPE-5 line 939 and FN-2 line 1110. Inside `fn read<U, T>(p: Pair<T>)`
-- the field `a: T` of Pair takes read's second type parameter, which the
-- operand's type supplies, not Pair's own parameter 0.
private def readGeneric : DeclView :=
  unitDecl "read" [{ name := "U" }, { name := "T" }] 100 [unpack "Pair"] [{ name := "p", ty := tyN "Pair" [tyN "T"] }]

private def genericProgram : Program := withMain [pairOfT, .decl readGeneric]

#guard boundX genericProgram readGeneric 0 == some (.param 1)
#guard accepted genericProgram

-- A reference to a generic struct, read through its referent step [TYPE-7].
private def readGenericRef : DeclView :=
  unitDecl "read" [{ name := "T" }] 100 [unpack "Pair" [.referent]]
    [{ name := "p", kind := "&", ty := tyN "Pair" [tyN "T"] }]

#guard boundX (withMain [pairOfT, .decl readGenericRef]) readGenericRef 0 == some (.param 0)
#guard accepted (withMain [pairOfT, .decl readGenericRef])

-- OWN-13 line 1278: the operand is a place of a source struct type. A type
-- parameter is not one, so TYPE-5 condition 4 reports it at the operand.
private def readParam : DeclView :=
  unitDecl "read" [{ name := "T" }] 100 [unpack "Pair"] [{ name := "p", ty := tyN "T" }]

#guard rejectsAt (withMain [pairOfT, .decl readParam]) "TYPE-5" 4 (cat 113 114)

-- TYPE-5 line 939 with a const parameter written before a type parameter.
-- Each kind is substituted by its own arguments: `a: Array<T, n>` becomes
-- `Array<u16, 3>` and `b: T` becomes `u16` for an operand of `Mixed<3, u16>`.
private def mixed : ItemView :=
  .decl { kind := .struct, name := "Mixed", site := cat 10 15,
          header := { generics := [{ kind := "const", name := "n", ty := tyP "u64" }, { name := "T" }] },
          fields := [{ name := "a", ty := tyN "Array" [tyN "T", cTerm (.name "n")], site := cat 16 24 },
                     { name := "b", ty := tyN "T", site := cat 25 28 }] }

private def unpackMixed : DeclView :=
  unitDecl "read" [] 100
    [stmt (.letDestr (here "Mixed") [] [("a", "x"), ("b", "y")] false (place "p" (cat 113 114)) true) (cat 102 115)]
    [{ name := "p", ty := tyN "Mixed" [cTerm (.num 3), tyP "u16"] }]

private def mixedProgram : Program := withMain [mixed, .decl unpackMixed]

#guard accepted mixedProgram
#guard boundName mixedProgram unpackMixed "x" 0 == some (.named (.prelude "Array") [.int 16 false] [.lit 3] [])
#guard boundName mixedProgram unpackMixed "y" 0 == some (.int 16 false)

-- TYPE-5 line 939 for a field whose declared type is itself generic, and
-- for an operand that is a field place [TYPE-5 line 946].
private def wrapOfT : ItemView :=
  .decl { kind := .struct, name := "Wrap", site := cat 30 35, header := { generics := [{ name := "T" }] },
          fields := [{ name := "inner", ty := tyN "Pair" [tyN "T"], site := cat 36 40 }] }

private def unpackWrap : DeclView :=
  unitDecl "read" [] 100
    [stmt (.letDestr (here "Wrap") [] [("inner", "x")] false (place "p" (cat 113 114)) true) (cat 102 115)]
    [{ name := "p", ty := tyN "Wrap" [tyP "u8"] }]

private def unpackInner : DeclView :=
  unitDecl "read" [] 100 [unpack "Pair" [.field "inner"]] [{ name := "p", ty := tyN "Wrap" [tyP "u16"] }]

#guard accepted (withMain [pairOfT, wrapOfT, .decl unpackWrap])
#guard boundX (withMain [pairOfT, wrapOfT, .decl unpackWrap]) unpackWrap 0 ==
  some (.named (.program rootMod "Pair") [Kernel.Ty.u8] [] [])
#guard accepted (withMain [pairOfT, wrapOfT, .decl unpackInner])
#guard boundX (withMain [pairOfT, wrapOfT, .decl unpackInner]) unpackInner 0 == some (.int 16 false)

-- FN-1 line 1657 and TYPE-6 line 1000 for a result with a const binder:
-- callers declaring structs named after slots_new's binders T and N get
-- the same Slots<u8, 4> as a caller declaring neither.
private def slotsMain : DeclView :=
  let c := callW (here "slots_new") (cat 310 330) [] [tyP "u8", cTerm (.num 4)]
  mainView [stmt (.letE "x" (.call c)) (cat 302 331), exitWith "0" (cat 340 370)] (cat 290 299)

private def slotsIn (names : List String) : Program :=
  constructed ((Modules.indexed names).map (fun (i, n) => structOf n [("a", tyP "u8")] (10 + 20 * i)) ++ [.decl slotsMain])

#guard boundX (slotsIn []) slotsMain 0 == some (.named (.prelude "Slots") [Kernel.Ty.u8] [.lit 4] [])
#guard boundX (slotsIn ["T", "N"]) slotsMain 0 == some (.named (.prelude "Slots") [Kernel.Ty.u8] [.lit 4] [])
#guard runProbe (slotsIn ["T", "N"]) == runProbe (slotsIn ["S", "M"])

/-! ## Nested function actuals (#1281)

An entry's execution closure holds every instance its checked body reaches,
each the concrete instance the call selects; an instance's body calls the
function-kind actuals it names (MOD-17, spec/kernel-spec.md:651-652),
and a function actual is itself an instance with its own type, const and
function arguments (FN-2). So a function reached only as a function actual's
own function argument is in the closure, and under a `no_heap` entry its
heap use is MOD-17's, with the call path through every instance between. -/

/-- `fn() -> result: u8 pure`: `boxed`'s signature, and every function
parameter's and member's below. -/
def u8FnSig : FnSigW := { results := [{ name := "result", ty := tyP "u8" }], row := [.lit "pure"] }

/-- `fn work() -> result: u8 pure` as a function parameter. -/
def u8Formal (name : String) : Generic := { name, kind := "fn", fnSig := some u8FnSig }

/-- `fn name<gs>() -> result: u8 pure { return c; }`, in `main.wf` at `a`. -/
def returnsCall (name : String) (gs : List Generic) (c : CallW) (a : Nat) : DeclView :=
  fnDef name rootMain a (a + 1) [stmt (.ret [.call c]) (mainAt (a + 2) (a + 9))] { u8Sig with generics := gs }

/-- `fn name<gs, fn work>() -> result: u8 pure { return work(); }`. -/
def applyDef (name : String) (a : Nat) (gs : List Generic := []) : DeclView :=
  returnsCall name (gs ++ [u8Formal "work"]) (callW (here "work") (mainAt (a + 3) (a + 8))) a

/-- `fn plain() -> result: u8 pure { return 0_u8; }`, which uses no heap. -/
def plainDef : DeclView := fnDef "plain" rootMain 30 31 [retAtom (lit "0" "u8" (mainAt 33 36)) (mainAt 32 37)]

/-- A program whose entry `small` states `no_heap`: `boxed` (which allocates),
`plain`, the given declarations, and `main`, whose body is
`let code = c; return exit_status(code: code);`. -/
def nestedProgram (decls : List DeclView) (c : CallW) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 4, exitFnAlias rootMain 5 9, .decl (boxedDef "boxed" 10 11 12),
        .decl plainDef] ++ decls.map .decl ++
        [.decl (mainDef rootMain 400 401
          [letCall "code" c (mainAt 402 420), exitWithBinder "code" (mainAt 421 440) (mainAt 430 434)])] }),
     (rootIface, rootInterface rootIface)]

/-- `main` calls `outer::<fn inner::<fn leaf>>()`. -/
def rawNested (leaf : String) : Program :=
  nestedProgram [applyDef "inner" 100, applyDef "outer" 120]
    (callW (here "outer") (mainAt 403 419) [] [[.fnArg (here "inner") 1, .fnArg (here leaf) 0]])

/-- `interface I { fn run() -> result: u8 pure; }`,
`binding B : I { run = inner::<fn boxed>; }` and `outer2<interface I>`,
whose body returns `I::run()`; `main` calls `outer2::<B>()`. -/
def entryNested : Program :=
  let run : BindEntry :=
    { member := "run", fn := here "inner", targs := [[.fnArg (here "boxed") 0]], site := mainAt 62 80 }
  nestedProgram
    [ifaceView "I" [{ name := "run", sig := u8FnSig, site := mainAt 52 58 }] (mainAt 50 51),
     bindingView "B" "I" [] [run] (mainAt 60 61),
     applyDef "inner" 100,
     returnsCall "outer2" [{ name := "I", kind := "interface", group := some (here "I") }]
       (callW (here "I") (mainAt 143 150) (member := some "run")) 140]
    (callW (here "outer2") (mainAt 403 419) [] [tyN "B"])

/-- `fwd<fn w>`, whose body returns `outer::<fn inner::<fn w>>()`; `main`
calls `fwd::<fn boxed>()`. -/
def forwardedNested : Program :=
  nestedProgram
    [applyDef "inner" 100, applyDef "outer" 120,
     returnsCall "fwd" [u8Formal "w"]
       (callW (here "outer") (mainAt 163 180) [] [[.fnArg (here "inner") 1, .fnArg (here "w") 0]]) 160]
    (callW (here "fwd") (mainAt 403 419) [] [[.fnArg (here "boxed") 0]])

/-- `inner2<T, fn work>` and `fwd2<T, fn w>`, whose body returns
`outer::<fn inner2::<T, fn w>>()`; `main` calls `fwd2::<u8, fn boxed>()`. -/
def typedNested : Program :=
  nestedProgram
    [applyDef "inner2" 100 [{ name := "T" }], applyDef "outer" 120,
     returnsCall "fwd2" [{ name := "T" }, u8Formal "w"]
       (callW (here "outer") (mainAt 163 180) []
         [[.fnArg (here "inner2") 2, .name (here "T") 0, .fnArg (here "w") 0]]) 160]
    (callW (here "fwd2") (mainAt 403 419) [] [tyP "u8", [.fnArg (here "boxed") 0]])

/-- The MOD-17 probe of a program: the call path from the entry to `boxed`. -/
def heapPath (id : String) (p : Program) (path : List String) : Probe :=
  { id, kind := .reject, rule := some "MOD-17", payload := some path, program := some p, inManifest := false }

/-- The instances of `main`'s execution closure. -/
def closureOfMain (p : Program) : List Inst :=
  (closure fixtureParams probeFuel (p.typed fixtureParams l3Fixture) (.decl rootMod "main")).map (·.1)

-- G1: `boxed`, a function actual's own function argument, is called by
-- `inner`'s instance, which `outer` calls through its function parameter.
#guard (heapPath "raw" (rawNested "boxed") ["main", "outer", "inner", "boxed"]).agrees
-- G2: the same when a binding's entry writes the nested argument.
#guard (heapPath "entry" entryNested ["main", "outer2", "inner", "boxed"]).agrees
-- G3: the same when the nested argument is `fwd`'s function parameter.
#guard (heapPath "forwarded" forwardedNested ["main", "fwd", "outer", "inner", "boxed"]).agrees
-- G5: the same when the nested actual also takes `fwd2`'s type parameter.
#guard (heapPath "typed" typedNested ["main", "fwd2", "outer", "inner2", "boxed"]).agrees
-- G4: with no heap the program is accepted, and `plain` is in the closure
-- beside `inner`.
#guard runProbe (rawNested "plain") == .accept
#guard (closureOfMain (rawNested "plain")).any (·.fn == .decl rootMod "plain")
#guard (closureOfMain (rawNested "plain")).any (·.fn == .decl rootMod "inner")

/-- A function of `main.wf`'s module. -/
def fnOf (n : String) : DeclRef := .decl rootMod n

/-- The function argument `fn n` with the arguments `xs`. -/
def fnArgument (n : String) (xs : List Kernel.L3.Argument := []) : Kernel.L3.Argument := .function (fnOf n) xs

/-- Whether `main`'s closure holds one instance of `n`, the key
`Kernel.L3.encoding` gives `n` at the arguments `xs`. -/
def keyedOnce (p : Program) (n : String) (xs : List Kernel.L3.Argument) : Bool :=
  (closureOfMain p).filter (·.fn == fnOf n) == [Kernel.L3.encoding.pack ⟨fnOf n, xs⟩]

-- The closure's keys are `Kernel.L3.encoding`'s, which keys a function
-- argument with its own at every depth.
#guard keyedOnce (rawNested "boxed") "outer" [fnArgument "inner" [fnArgument "boxed"]] &&
  keyedOnce (rawNested "boxed") "inner" [fnArgument "boxed"] && keyedOnce (rawNested "boxed") "boxed" []
#guard keyedOnce typedNested "fwd2" [.int 8 false, fnArgument "boxed"] &&
  keyedOnce typedNested "outer" [fnArgument "inner2" [.int 8 false, fnArgument "boxed"]] &&
  keyedOnce typedNested "inner2" [.int 8 false, fnArgument "boxed"]
-- G5's nested key read directly: `inner2` at `u8`, its function argument `boxed`.
#guard (closureOfMain typedNested).filter (·.fn == fnOf "inner2") ==
  [{ fn := fnOf "inner2", tys := [[.head "u8" 0]], fns := [{ fn := fnOf "boxed" }] }]
-- A root's key holds no argument, and two instances that differ only in a
-- nested function argument have two keys.
#guard Kernel.L3.encoding.pack (Kernel.L3.root (fnOf "main")) == { fn := fnOf "main" }
#guard Kernel.L3.encoding.pack ⟨fnOf "outer", [fnArgument "inner" [fnArgument "boxed"]]⟩ !=
  Kernel.L3.encoding.pack ⟨fnOf "outer", [fnArgument "inner" [fnArgument "plain"]]⟩

/-! ### Nesting at depth, by position, through bindings and on cycles

MOD-17 (spec/kernel-spec.md:651-652) calls each function-kind actual an
instance names, and FN-2 makes a function actual a full instance at every
depth; the closure holds only what a body reaches, so a function actual that
is never called is not in it. FN-3 (lines 1133, 1137) expands a binding's
name in any written list, a binding entry's list included, and an interface
application to the introduction's forwarded list. FN-6 (lines 1185-1186)
makes every function argument an edge with its complete list, and rejects an
argument on a cycle that is neither forwarded at its position nor closed. -/

/-- `main` calls `outer::<fn mid::<fn inner::<fn boxed>>>()`: two levels of
nesting. -/
def deepNested : Program :=
  nestedProgram [applyDef "inner" 100, applyDef "outer" 120, applyDef "mid" 200]
    (callW (here "outer") (mainAt 403 419) []
      [[.fnArg (here "mid") 1, .fnArg (here "inner") 1, .fnArg (here "boxed") 0]])

/-- `pick<fn skip, fn work>`, whose body returns `work()` and never calls
`skip`; `main` calls `outer::<fn pick::<fn skip, fn work>>()`. -/
def pickNested (skip work : String) : Program :=
  nestedProgram [applyDef "outer" 120, applyDef "pick" 220 [u8Formal "skip"]]
    (callW (here "outer") (mainAt 403 419) []
      [[.fnArg (here "pick") 2, .fnArg (here skip) 0, .fnArg (here work) 0]])

/-- `fwdb<fn a, fn b>`, whose body returns `outer::<fn inner::<fn b>>()`;
`main` calls `fwdb::<fn first, fn second>()`. -/
def forwardedSecond (first second : String) : Program :=
  nestedProgram
    [applyDef "inner" 100, applyDef "outer" 120,
     returnsCall "fwdb" [u8Formal "a", u8Formal "b"]
       (callW (here "outer") (mainAt 243 248) [] [[.fnArg (here "inner") 1, .fnArg (here "b") 0]]) 240]
    (callW (here "fwdb") (mainAt 403 419) [] [[.fnArg (here first) 0], [.fnArg (here second) 0]])

/-- `both`, whose body is `let first = outer::<fn inner::<fn plain>>();
return outer::<fn inner::<fn boxed>>();`: two instances of `outer` that
differ only in a nested function actual; `main` calls `both()`. -/
def bothNested : Program :=
  nestedProgram
    [applyDef "inner" 100, applyDef "outer" 120,
     fnDef "both" rootMain 260 261
       [letCall "first" (callW (here "outer") (mainAt 263 270) []
          [[.fnArg (here "inner") 1, .fnArg (here "plain") 0]]) (mainAt 262 271),
        stmt (.ret [.call (callW (here "outer") (mainAt 273 280) []
          [[.fnArg (here "inner") 1, .fnArg (here "boxed") 0]])]) (mainAt 272 281)]]
    (callW (here "both") (mainAt 403 419))

/-- `const n: u64`, a const parameter. -/
def nU64 : Generic := { name := "n", kind := "const", ty := tyP "u64" }

/-- `inner6<T, const n: u64, fn work>` and `fwd6<T, const n: u64, fn w>`,
whose body returns `outer::<fn inner6::<T, n, fn w>>()`; `main` calls
`fwd6::<u8, 3, fn boxed>()`. -/
def constNested : Program :=
  nestedProgram
    [applyDef "inner6" 100 [{ name := "T" }, nU64], applyDef "outer" 120,
     returnsCall "fwd6" [{ name := "T" }, nU64, u8Formal "w"]
       (callW (here "outer") (mainAt 303 308) []
         [[.fnArg (here "inner6") 3, .name (here "T") 0, .const { left := .name "n" }, .fnArg (here "w") 0]]) 300]
    (callW (here "fwd6") (mainAt 403 419) [] [tyP "u8", cTerm (.num 3), [.fnArg (here "boxed") 0]])

/-- `interface I`'s introduction in a generic list. -/
def iGroup : Generic := { name := "I", kind := "interface", group := some (here "I") }

/-- `interface I { fn run() -> result: u8 pure; }`. -/
def runIface : DeclView := ifaceView "I" [{ name := "run", sig := u8FnSig, site := mainAt 52 58 }] (mainAt 50 51)

/-- `outer2<interface I>`, whose body returns `I::run()`. -/
def outer2Def : DeclView := returnsCall "outer2" [iGroup] (callW (here "I") (mainAt 143 150) (member := some "run")) 140

/-- `binding B : I { run = inner::<fn boxed>; }` and
`binding C : I { run = outer2::<B>; }`, whose entry names a binding;
`main` calls `outer2::<C>()`. -/
def chainedEntries : Program :=
  let runB : BindEntry := { member := "run", fn := here "inner", targs := [[.fnArg (here "boxed") 0]], site := mainAt 62 80 }
  let runC : BindEntry := { member := "run", fn := here "outer2", targs := [tyN "B"], site := mainAt 84 98 }
  nestedProgram
    [runIface, bindingView "B" "I" [] [runB] (mainAt 60 61), bindingView "C" "I" [] [runC] (mainAt 82 83),
     applyDef "inner" 100, outer2Def]
    (callW (here "outer2") (mainAt 403 419) [] [tyN "C"])

/-- `binding B : I { run = boxed; }` and `fwdI<interface I>`, whose body
returns `outer::<fn outer2::<I>>()`, forwarding its introduction inside a
function actual; `main` calls `fwdI::<B>()`. -/
def forwardedGroup : Program :=
  let run : BindEntry := { member := "run", fn := here "boxed", site := mainAt 62 80 }
  nestedProgram
    [runIface, bindingView "B" "I" [] [run] (mainAt 60 61), applyDef "outer" 120, outer2Def,
     returnsCall "fwdI" [iGroup]
       (callW (here "outer") (mainAt 343 348) [] [[.fnArg (here "outer2") 1, .name (here "I") 0]]) 340]
    (callW (here "fwdI") (mainAt 403 419) [] [tyN "B"])

/-- Only the call through `work` returns from `k` to `f` (FN-6).
The control calls `plain` with the same signature for `k`. -/
private def nestedK (callsWork : Bool) : DeclView :=
  if callsWork then applyDef "k" 220
  else returnsCall "k" [u8Formal "work"] (callW (here "plain") (mainAt 223 228)) 220

/-- `h<fn work>`, `k<fn work>` and `g<fn work>`, by default returning `work()`, and
`f<fn w>`, whose body returns `h::<fn k::<fn f::<arg>>>()`: `f` names itself
only inside a nested function actual; `main` calls `f::<fn plain>()`. -/
def nestedRecursion (arg : TyW) (callsWork : Bool := true) : Program :=
  nestedProgram
    [applyDef "h" 200, nestedK callsWork, applyDef "g" 240,
     returnsCall "f" [u8Formal "w"]
       (callW (here "h") (mainAt 263 268) [] [[.fnArg (here "k") 1, .fnArg (here "f") 1] ++ arg]) 260]
    (callW (here "f") (mainAt 403 419) [] [[.fnArg (here "plain") 0]])

/-- The same with `f` one level up: `h::<fn f::<fn g::<fn w>>>()`. -/
def directRecursion : Program :=
  nestedProgram
    [applyDef "h" 200, applyDef "g" 240,
     returnsCall "f" [u8Formal "w"]
       (callW (here "h") (mainAt 263 268) []
         [[.fnArg (here "f") 1, .fnArg (here "g") 1, .fnArg (here "w") 0]]) 260]
    (callW (here "f") (mainAt 403 419) [] [[.fnArg (here "plain") 0]])

/-- `main` calls `f::<B>()` with `B.run = plain`. Both `f` and `g` introduce
`interface I`, whose only parameter is the function for `run`. The body of
`f` returns `h::<fn k::<fn f::<arg>>>()` and `g` calls `I::run()`. -/
def nestedGroupRecursion (arg : TyW) (callsWork : Bool := true) : Program :=
  let run : BindEntry := { member := "run", fn := here "plain", site := mainAt 62 80 }
  nestedProgram
    [runIface, bindingView "B" "I" [] [run] (mainAt 60 61), applyDef "h" 200, nestedK callsWork,
     returnsCall "g" [iGroup] (callW (here "I") (mainAt 243 248) (member := some "run")) 240,
     returnsCall "f" [iGroup]
       (callW (here "h") (mainAt 263 268) [] [[.fnArg (here "k") 1, .fnArg (here "f") 1] ++ arg]) 260]
    (callW (here "f") (mainAt 403 419) [] [tyN "B"])

/-- The type and const actuals of each instance of `n` in `main`'s closure. -/
def tysOf (p : Program) (n : String) : List (List TyRef) :=
  ((closureOfMain p).filter (·.fn == .decl rootMod n)).map (·.tys)

-- Two levels of nesting: `mid`'s own function actual `inner` carries its own,
-- `boxed`, which `inner`'s instance calls.
#guard (heapPath "deep" deepNested ["main", "outer", "mid", "inner", "boxed"]).agrees
-- A nested actual's function actuals keep their positions: `pick` calls its
-- second, so `boxed` second is reached, and `boxed` first is never called and
-- is in no closure, so the `no_heap` entry is accepted.
#guard (heapPath "pick" (pickNested "plain" "boxed") ["main", "outer", "pick", "boxed"]).agrees
#guard runProbe (pickNested "boxed" "plain") == .accept
#guard (closureOfMain (pickNested "boxed" "plain")).all (·.fn != .decl rootMod "boxed")
-- A formal inside a nested actual is the writer's, at its own position:
-- `fwdb`'s second actual reaches `inner`, its first none.
#guard (heapPath "second" (forwardedSecond "plain" "boxed") ["main", "fwdb", "outer", "inner", "boxed"]).agrees
#guard runProbe (forwardedSecond "boxed" "plain") == .accept
#guard (closureOfMain (forwardedSecond "boxed" "plain")).all (·.fn != .decl rootMod "boxed")
-- Two instances of `outer` that differ only in a nested actual are two
-- instances: the one reached second still reaches `boxed`.
#guard (heapPath "both" bothNested ["main", "both", "outer", "inner", "boxed"]).agrees
-- A forwarded type and const parameter inside a nested actual take the
-- writer's actuals, `u8` then 3, in the instance `inner6` is called at.
#guard (heapPath "const" constNested ["main", "fwd6", "outer", "inner6", "boxed"]).agrees
#guard tysOf constNested "inner6" == tysOf constNested "fwd6" && (tysOf constNested "fwd6").length == 1
-- A binding entry whose list names another binding expands it: `C`'s
-- `outer2::<B>` calls `B`'s `inner::<fn boxed>`.
#guard (heapPath "chained" chainedEntries ["main", "outer2", "outer2", "inner", "boxed"]).agrees
-- An interface application forwarded inside a function actual supplies the
-- writer's function parameters: `fwdI::<B>` reaches `B`'s `boxed`.
#guard (heapPath "group" forwardedGroup ["main", "fwdI", "outer", "outer2", "boxed"]).agrees
-- FN-6: `f` reaches `f` through the nested function argument
-- `fn f::<fn g::<fn w>>`, an edge whose argument `fn g::<fn w>` is neither
-- `f`'s parameter forwarded nor closed, so `f` would have a new instance at
-- each depth.
#guard rejectsBy (nestedRecursion [.fnArg (here "g") 1, .fnArg (here "w") 0]) "FN-6"
-- The same argument one level up is rejected.
#guard rejectsBy directRecursion "FN-6"

-- Forwarding w satisfies f → f. On f → k the argument is fn f::<fn w>,
-- which contains w, and k calls its formal, closing f → k → f (FN-6).
private def rejectsReturnThroughK (p : Program) : Bool :=
  match runProbe p with
  | .reject r =>
    r.rule == "FN-6" && r.site == mainAt 263 268 &&
    r.payload == [(fnOf "f").text, (fnOf "k").text, (fnOf "f").text,
      Kernel.L3.ArgumentTable.render (fnArgument "f" [.fnParam 0])] &&
    r.repair == some "At this use, replace expanded argument 1 with a closed argument of the required kind satisfying the callee's bounds."
  | _ => false

#guard rejectsReturnThroughK (nestedRecursion [.fnArg (here "w") 0])
#guard runProbe (nestedRecursion [.fnArg (here "plain") 0]) == .accept

-- FN-3 expands I to the caller's function parameter even with no header
-- binders. On the f → f edge, g::<I> wraps that parameter, I forwards it
-- at the same position, and g::<B> uses the closed binding (FN-6).
#guard match runProbe (nestedGroupRecursion (.fnArg (here "g") 1 :: tyN "I")) with
  | .reject r => r.rule == "FN-6" && r.site == mainAt 263 268 &&
      r.repair.isSome &&
      r.payload == [(fnOf "f").text, (fnOf "f").text, Kernel.L3.ArgumentTable.render (fnArgument "g" [.fnParam 0])]
  | _ => false
#guard rejectsReturnThroughK (nestedGroupRecursion (tyN "I"))
#guard runProbe (nestedGroupRecursion (.fnArg (here "g") 1 :: tyN "B")) == .accept

-- With no return from k, f → f still checks its own argument (FN-6).
-- Forwarding succeeds, wrapping the same formal in g fails.
#guard accepted (nestedRecursion [.fnArg (here "w") 0] false)
#guard rejectsBy (nestedRecursion [.fnArg (here "g") 1, .fnArg (here "w") 0] false) "FN-6"
#guard accepted (nestedGroupRecursion (tyN "I") false)
#guard rejectsBy (nestedGroupRecursion (.fnArg (here "g") 1 :: tyN "I") false) "FN-6"

-- relay and invoke forward a slot in a cycle. Only invoke calls the
-- formal. Two unused writers can independently supply that same slot.
private def forwardedSlots (seeded : Bool) : Program :=
  let forward (n : String) (a : Nat) :=
    callW (here n) (mainAt a (a + 5)) [] [[.fnArg (here "work") 0]]
  let relay := returnsCall "relay" [u8Formal "work"] (forward "invoke" 103) 100
  let invoke := fnDef "invoke" rootMain 120 121
    [letCall "v" (forward "relay" 123) (mainAt 122 129),
     stmt (.ret [.call (callW (here "work") (mainAt 133 138))]) (mainAt 132 139)]
    { u8Sig with generics := [u8Formal "work"] }
  let writer (name leaf : String) (a : Nat) :=
    returnsCall name [] (callW (here "relay") (mainAt (a + 3) (a + 8)) [] [[.fnArg (here leaf) 0]]) a
  let writers := if seeded then [writer "first" "plain" 200, writer "second" "boxed" 220] else []
  nestedProgram ([relay, invoke] ++ writers) (callW (here "plain") (mainAt 403 419))

private def slotSources (seeded : Bool) : Bool :=
  let p := forwardedSlots seeded
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture p [rootMod]
  let fromInvoke := es.filter fun e => e.src == fnOf "invoke"
  let through := fromInvoke.filter fun e => e.site == mainAt 133 138
  let origins := through.map fun e => (e.scope.d.name, e.origin, e.dst, e.args.length)
  fromInvoke.any (fun e => e.dst == fnOf "relay") &&
    origins == (if seeded then [("first", mainAt 203 208, fnOf "plain", 0),
      ("second", mainAt 223 228, fnOf "boxed", 0)] else [])

#guard slotSources false && slotSources true

-- The keys at depth are `Kernel.L3.encoding`'s.
#guard keyedOnce deepNested "outer" [fnArgument "mid" [fnArgument "inner" [fnArgument "boxed"]]] &&
  keyedOnce deepNested "mid" [fnArgument "inner" [fnArgument "boxed"]]
#guard keyedOnce constNested "inner6" [.int 8 false, .constant (.lit 3), fnArgument "boxed"]
#guard (closureOfMain bothNested).filter (·.fn == fnOf "outer") ==
  [Kernel.L3.encoding.pack ⟨fnOf "outer", [fnArgument "inner" [fnArgument "plain"]]⟩,
   Kernel.L3.encoding.pack ⟨fnOf "outer", [fnArgument "inner" [fnArgument "boxed"]]⟩]
-- `C`'s instance of `outer2` carries `B`'s entry inside its own.
#guard (closureOfMain chainedEntries).filter (·.fn == fnOf "outer2") ==
  [Kernel.L3.encoding.pack ⟨fnOf "outer2", [fnArgument "outer2" [fnArgument "inner" [fnArgument "boxed"]]]⟩,
   Kernel.L3.encoding.pack ⟨fnOf "outer2", [fnArgument "inner" [fnArgument "boxed"]]⟩]

/-! ## Repeated binding entries (#1281)

Each level adds one distinct instance. FN-6 needs both argument positions
on its edge. Visiting an entry again at the same call site adds no new
dependency (design decision `checking-work-never-grows-exponentially`). -/

/-- `A.run = plain`, then `B.run = pair::<A, A>`, `C.run = pair::<B, B>`
and `D.run = pair::<C, C>`. The order control replaces D's second C by A.
The body of `pair` calls each parameter once in order. -/
private def sharedDeclarations (second : String) : List DeclView :=
  let binding (name target : String) (args : List TyW) (a : Nat) :=
    let run : BindEntry := { member := "run", fn := here target, targs := args, site := mainAt (a + 2) (a + 12) }
    bindingView name "I" [] [run] (mainAt a (a + 1))
  [runIface, binding "A" "plain" [] 60, binding "B" "pair" [tyN "A", tyN "A"] 80,
     binding "C" "pair" [tyN "B", tyN "B"] 100, binding "D" "pair" [tyN "C", tyN second] 120,
     outer2Def,
     fnDef "pair" rootMain 260 261
       [letCall "first" (callW (here "left") (mainAt 263 270)) (mainAt 262 271),
        stmt (.ret [.call (callW (here "right") (mainAt 273 280))]) (mainAt 272 281)]
       { u8Sig with generics := [u8Formal "left", u8Formal "right"] }]

def sharedEntries (top second : String) : Program :=
  nestedProgram (sharedDeclarations second)
    (callW (here "outer2") (mainAt 403 419) [] [tyN top])

-- FN-6 admits a closed binding. Wrapping the same binding and the
-- caller's function parameter in pair leaves the actual open.
private def sharedCycle (top : String) (wrap : Bool) : Program :=
  let arg := if wrap then [.fnArg (here "pair") 2] ++ tyN top ++ [.fnArg (here "work") 0]
             else tyN top
  let f := returnsCall "f" [u8Formal "work"] (callW (here "f") (mainAt 303 308) [] [arg]) 300
  nestedProgram (sharedDeclarations "C" ++ [f])
    (callW (here "f") (mainAt 403 419) [] [[.fnArg (here "plain") 0]])

private def sharedLevels := ["A", "B", "C", "D"]

#guard sharedLevels.all fun top => accepted (sharedCycle top false)
#guard sharedLevels.all fun top =>
  match runProbe (sharedCycle top true) with
  | .reject r => r.rule == "FN-6" && r.site == mainAt 303 308
  | _ => false

-- Count the leaf in the changed argument required by ReportsChange.
-- Reusing a binding twice must preserve both positions without printing
-- its entire expansion twice.
private def recursiveActual (top : String) (wrap : Bool) : Option Kernel.L3.Argument := do
  let p := sharedCycle top wrap
  let (m, file, d) ← definitionOf p (fnOf "f")
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p m file d
  let (i, c) ← d.writtenCalls.head?
  let [a] ← Kernel.L3.FullArguments.read sc (some i) c.site c.targs | none
  return a

private def reportedLeaves (top : String) : Option Nat := do
  let a ← recursiveActual top true
  let .reject r := runProbe (sharedCycle top true) | none
  let [src, dst, arg] := r.payload | none
  guard (src == (fnOf "f").text && dst == src && r.repair.isSome)
  guard (arg == Kernel.L3.ArgumentTable.render a)
  return (arg.splitOn "plain").length - 1

#eval show IO Unit from do
  let counts := sharedLevels.map reportedLeaves
  unless counts == [some 1, some 1, some 1, some 1] do
    throw (IO.userError s!"FN-6 occurrences of plain in the changed argument: {repr counts}")

-- A, B, C and D need one row each. Both child slots of each pair
-- refer to the preceding row. No second copy of its subtree is needed.
#guard (recursiveActual "D" false).any fun a =>
  (Kernel.L3.ArgumentTable.compact a).map Prod.snd == [[], [0, 0], [1, 1], [2, 2]]

open Kernel.L3 in
private def closingWork (top : String) (wrap : Bool) : Option Nat := do
  let a ← recursiveActual top wrap
  let t := ArgumentTable.closedTable [a]
  let [root] := t.roots | none
  guard (ArgumentTable.check [.fn] [.fn] (ArgumentTable.get false t.table) 0 root == !wrap)
  return t.table.length

-- The wrapper adds one function and one parameter to the closed chain.
#eval show IO Unit from do
  let counts := sharedLevels.map fun top => (closingWork top false, closingWork top true)
  unless counts == [1, 2, 3, 4].map (fun n => (some n, some (n + 2))) do
    throw (IO.userError s!"FN-6 closedness computations (closed, open): {repr counts}")

-- J.see mentions Holder<C> in its signature. The introducing declaration
-- contributes this dependency even though its own body has no such use.
private def memberProgram (top : String) (left : String := "C") (right : String := "C")
    (twice : Bool := false) : Program :=
  let holder : DeclView := {
    kind := .struct, name := "Holder"
    header := { generics := [iGroup] }, site := mainAt 300 306
    fields := [{ name := "value", ty := tyP "u8", site := mainAt 307 312 }] }
  let x : Modules.Param := { name := "x", kind := "&", ty := tyN "Holder" [tyN top] }
  let params := if twice then [x, { x with name := "y" }] else [x]
  let see : MemberView := { name := "see", site := mainAt 320 330, sig := { u8FnSig with params } }
  let j := ifaceView "J" [see] (mainAt 314 315)
  let g : Generic := { name := "J", kind := "interface", group := some (here "J") }
  let f := returnsCall "f" [g] (callW (here "plain") (mainAt 343 348)) 340
  let decls := (sharedDeclarations right).map fun d =>
    if d.name == "D" then
      { d with entries := d.entries.map fun e => { e with targs := [tyN left, tyN right] } }
    else d
  nestedProgram (decls ++ [holder, j, f])
    (callW (here "plain") (mainAt 403 419))

open Kernel.L3 in
private def memberWork (top : String) : Option (Nat × Nat) := do
  let p := memberProgram top
  let (m, file, f) ← definitionOf p (fnOf "f")
  let [g] := f.header.generics | none
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p m file f
  let (_, isc) ← Kernel.groupScope sc g
  let inputs := Discovery.memberInputs FullArguments.read isc
  let (out, t) := Discovery.renamed (forwards sc 0 g) inputs
  guard (decide (Discovery.members FullArguments.read sc = out ∧ out = inputs))
  let fns := t.table.filter fun row => row.1.kind == .fn
  let holders := t.table.filter fun row => match row.1 with
    | .nominal (.program _ "Holder") [_] => true
    | _ => false
  return (fns.length, holders.length)

#eval show IO Unit from do
  for top in sharedLevels do
    let v := runProbe (memberProgram top)
    unless v == .accept do
      throw (IO.userError s!"FN-6 member signature at {top}: {repr v}")

#eval show IO Unit from do
  let counts := sharedLevels.map memberWork
  unless counts == [1, 2, 3, 4].map (fun n => some (n, 1)) do
    throw (IO.userError s!"FN-6 member substitutions (function, Holder): {repr counts}")

-- Each parameter is read separately. A single completed row alone does
-- not prevent a structural comparison of the second root against it.
-- Pointer identity is observed only here, never used to decide FN-6.
open Kernel.L3 in
private unsafe def memberLookupHits (top : String) : Option (List Bool) := do
  let p := memberProgram top (twice := true)
  guard (accepted p)
  let (m, file, f) ← definitionOf p (fnOf "f")
  let [g] := f.header.generics | none
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p m file f
  let (_, isc) ← Kernel.groupScope sc g
  let inputs := Discovery.memberInputs FullArguments.read isc
  let (out, t) := Discovery.renamed (forwards sc 0 g) inputs
  let isHolder (a : Argument) := match a with
    | .nominal (.program _ "Holder") [_] => true
    | _ => false
  guard (decide (Discovery.members FullArguments.read sc = out ∧ out = inputs))
  let [key] := (t.table.map Prod.fst).filter isHolder | none
  let queries := t.roots.filter isHolder
  guard (decide (queries = [key, key]))
  return queries.map fun a => ptrEq a key

#eval show IO Unit from do
  let hits := sharedLevels.map memberLookupHits
  unless hits == sharedLevels.map (fun _ => some [true, true]) do
    throw (IO.userError s!"FN-6 member lookup keys sharing the Holder row: {repr hits}")

-- Check the actual renamed tree against independently constructed terms,
-- including both orders of unequal children and repeated positions.
open Kernel.L3 in
private def orderedMember (left right : String) (children : List Argument) : Bool := Id.run do
  let p := memberProgram "D" left right
  let some (m, file, f) := definitionOf p (fnOf "f") | return false
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p m file f
  let expected := fnArgument "pair" children
  let actual := Discovery.members FullArguments.read sc
  let holder := Argument.nominal (.program rootMod "Holder") [expected]
  return decide (holder ∈ actual) &&
    (WrittenGraph.edgesOf sc).any (fun e => e.dst == fnOf "Holder" && decide (e.args = [expected]))

open Kernel.L3 in
#guard
  let a := fnArgument "plain"
  let b := fnArgument "pair" [a, a]
  let c := fnArgument "pair" [b, b]
  let ca := fnArgument "pair" [c, a]
  let ac := fnArgument "pair" [a, c]
  orderedMember "C" "C" [c, c] && orderedMember "C" "A" [c, a] && orderedMember "A" "C" [a, c] &&
    (ArgumentTable.compact ca).map Prod.snd == [[], [0, 0], [1, 1], [2, 0]] &&
    (ArgumentTable.compact ac).map Prod.snd == [[], [0, 0], [1, 1], [0, 2]] &&
    ArgumentTable.render ca != ArgumentTable.render ac

-- The same interface parameter X is T at offset zero or one in f.
open Kernel.L3 in
private def memberOffset (preceding : Bool) : Bool :=
  let param : Modules.Param := { name := "x", ty := tyN "X" }
  let member : MemberView := { name := "pick", site := cat 15 24, sig := { params := [param] } }
  let iface := ifaceView "Pick" [member] (cat 10 14) [{ name := "X" }]
  let g : Generic := { name := "Pick", kind := "interface", group := some (here "Pick"), binders := ["T"] }
  let gs := if preceding then [{ name := "U" }, g] else [g]
  let f := fnView "apply" { generics := gs } [] (cat 25 31)
  let p := constructed [.decl iface, .decl f]
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile f
  decide (Discovery.members FullArguments.read sc = [.typeParam (if preceding then 1 else 0)])

#guard memberOffset false && memberOffset true

open Kernel.L3 in
#guard
  let missing := fnArgument "pair" [.fnParam 0, .fnParam 0]
  let present := fnArgument "plain"
  let (out, t) := Discovery.renamed [] [missing, present, missing]
  t.table.length == 3 && decide (out = [present])

/-- Count the edges to `plain` and the arities of the edges to `pair` in
`main`. Distinct entries naming the same function still need separate edges. -/
def sharedEdges (top : String) : Nat × List Nat :=
  let p := sharedEntries top "C"
  match definitionOf p (fnOf "main") with
  | none => (0, [])
  | some (m, f, d) =>
    let es := Kernel.L3.WrittenGraph.edgesOf (Kernel.NameScope.of fixtureParams l3Fixture p m f d)
    ((es.filter (·.dst == fnOf "plain")).length, (es.filter (·.dst == fnOf "pair")).map (·.args.length))

#eval show IO Unit from do
  let counts := ["A", "B", "C", "D"].map sharedEdges
  unless counts == [(1, []), (1, [2]), (1, [2, 2]), (1, [2, 2, 2])] do
    throw (IO.userError s!"FN-6 edges for A through D (plain count, pair arities): {repr counts}")

/-- Inspect D's two calls before the execution closure removes duplicates
(FN-2, MOD-17). -/
def pairTargets (second : String) : List DeclRef :=
  let p := sharedEntries "D" second
  match (closureOfMain p).find? (·.fn == fnOf "pair") with
  | none => []
  | some i => (callsOf fixtureParams (p.typed fixtureParams l3Fixture) i).filterMap fun
    | .inst j _ => some j.fn
    | _ => none

#guard runProbe (sharedEntries "D" "C") == .accept
#guard pairTargets "C" == [fnOf "pair", fnOf "pair"]
#guard pairTargets "A" == [fnOf "pair", fnOf "plain"]

/-- Two members of one binding both select `inner` with different arguments.
Only the second is called. Reusing the first member for the second would
omit the heap call (FN-3, MOD-17). -/
def distinctMembers : Program :=
  let member (name : String) (a : Nat) : MemberView := { name, sig := u8FnSig, site := mainAt a (a + 4) }
  let entry (member leaf : String) (a : Nat) : BindEntry :=
    { member, fn := here "inner", targs := [[.fnArg (here leaf) 0]], site := mainAt a (a + 7) }
  nestedProgram
    [ifaceView "I" [member "left" 52, member "right" 57] (mainAt 50 51),
     bindingView "B" "I" [] [entry "left" "plain" 64, entry "right" "boxed" 72] (mainAt 62 63),
     applyDef "inner" 100, applyDef "pick" 220 [u8Formal "skip"]]
    (callW (here "pick") (mainAt 403 419) [] [tyN "B"])

#guard (heapPath "members" distinctMembers ["main", "pick", "inner", "boxed"]).agrees

/-- Count completed expansions, projected members and substituted actuals
for the same call. Each construction pushes its result onto its memo, so
recomputing a child and removing duplicate edges later would still fail. -/
def sharedWork (top : String) : Nat × Nat × Nat :=
  let p := sharedEntries top "C"
  match definitionOf p (fnOf "main") with
  | none => (0, 0, 0)
  | some (m, f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f d
    let (result, bindings) := (Kernel.resolveFns sc (some 0) (mainAt 403 419) [tyN top]).run []
    let (args, members) := (Kernel.fnArgsOf 0 (result.getD [])).run []
    let caller : Inst := { fn := fnOf "main" }
    let (_, actuals) := (fnActualsWith caller (ShareCommon.shareCommon' args)).run []
    ((bindings.filter (·.2.isSome)).length, members.length, actuals.length)

#guard ["A", "B", "C", "D"].map sharedWork == [(1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4)]

/-! ## FN-6 across unlike headers and indirect calls -/

-- U is the second type in f but supplies the first type in g. Its full
-- ordinal stays at 1. T would move from 0 to 1 (FN-6, lines 1188–1196).
private def unlikeHeaders (arg : String) : Program :=
  withMain [
    unitGeneric "f" [{ name := "T" }, { name := "U" }] 100
      [callStmt "g" [cTerm (.num 1), tyN arg] 102],
    unitGeneric "g" [nU64, { name := "V" }] 200
      [callStmt "f" [tyP "u8", tyP "u8"] 202]]

#eval show IO Unit from do
  let v := runProbe (unlikeHeaders "U")
  unless v == .accept do throw (IO.userError s!"unchanged second argument: {repr v}")

#eval show IO Unit from do
  let v := runProbe (unlikeHeaders "T")
  if let .reject r := v then
    if r.rule == "FN-6" && r.site == cat 102 107 then return
  throw (IO.userError s!"displaced first argument: {repr v}")

-- The only writer of bounce::<Array<u8, n>> is outside the component.
-- The second slot travels through relay to invoke as the group I. Only
-- calling I::run closes the cycle (FN-3, lines 1132–1134 and FN-6).
private def indirectArray (length : CTerm) (runSecond : Bool) : Program :=
  let gs := [u8Formal "skip", iGroup]
  let plain : TyW := [.fnArg (here "plain") 0]
  let writer := returnsCall "writer" [nU64]
    (callW (here "relay") (mainAt 103 108) []
      [plain, .fnArg (here "bounce") 1 :: tyN "Array" [tyP "u8", cTerm length]]) 100
  let relay := returnsCall "relay" gs
    (callW (here "invoke") (mainAt 123 128) [] [[.fnArg (here "skip") 0], tyN "I"]) 120
  let invoke := returnsCall "invoke" gs
    (if runSecond then callW (here "I") (mainAt 143 148) (member := some "run")
     else callW (here "skip") (mainAt 143 148)) 140
  let bounce := returnsCall "bounce" [{ name := "T" }]
    (callW (here "relay") (mainAt 163 168) [] [plain, plain]) 160
  nestedProgram [runIface, writer, relay, invoke, bounce] (callW (here "plain") (mainAt 403 419))

#guard accepted (indirectArray (.name "n") false)
#guard accepted (indirectArray (.num 1) true)

-- The direct edge from writer is acyclic. Check the indirect edge's
-- route, the supplier's site and the three rows of the argument by hand.
#eval show IO Unit from do
  let v := runProbe (indirectArray (.name "n") true)
  let rows : List (Kernel.L3.Argument × List Nat) :=
    [(.int 8 false, []), (.constant (.param 0), []), (.nominal (.prelude "Array") [], [0, 1])]
  let cycle := ["invoke", "bounce", "relay", "invoke"].map fun n => (fnOf n).text
  if let .reject r := v then
    if r.rule == "FN-6" && r.site == mainAt 103 108 && r.repair.isSome &&
        r.payload == cycle ++ [reprStr rows] then return
  throw (IO.userError s!"indirect FN-6 at writer: {repr v}")

-- struct P<T> { item: T; rest: Box<P<Option<T>>>; }
-- P<Option<T>> supplies the changed argument. DIAG-1 (lines 2171–2172)
-- and FN-6 (line 1205) select that type inside the field.
private def recursiveField : Program :=
  let p : DeclView :=
    { kind := .struct, name := "P", site := cat 7 8
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "item", ty := tyN "T", site := cat 14 22 },
        { name := "rest", ty := tyN "Box" [tyN "P" [tyN "Option" [tyN "T"]]], site := cat 23 47 }]
      argumentSites := [((0, 0), { argument := cat 20 21 }), ((1, 0), { argument := cat 29 46 }),
        ((1, 1), { argument := cat 33 45 }), ((1, 2), { argument := cat 35 44 }),
        ((1, 3), { argument := cat 42 43 })] }
  withMain [.decl p]

#eval show IO Unit from do
  let v := runProbe recursiveField
  if let .reject r := v then
    if r.rule == "FN-6" && r.site == cat 33 45 then return
  throw (IO.userError s!"FN-6 at P<Option<T>>: {repr v}")

#eval show IO Unit from do
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture recursiveField [bundleModule]
  let origins := (es.filter fun e => e.src == .decl bundleModule "P" && e.dst == e.src).map
    fun e => (e.site, e.origin)
  unless origins == [(cat 23 47, cat 33 45)] do
    throw (IO.userError s!"FN-6 enclosing field and supplying type: {repr origins}")

-- The same Pair<T> is written in apply's header and in an introduced
-- member as Pair<X>. The member's X becomes T at index 1 (FN-3, FN-6).
#eval show IO Unit from do
  let x : Modules.Param := { name := "x", ty := tyN "Pair" [tyN "X"] }
  let member : MemberView := { name := "pick", site := cat 30 56, sig := { params := [x] } }
  let iface := { ifaceView "Pick" [member] (cat 20 24) [{ name := "X" }] with
    argumentSites := [((0, 0), { argument := cat 42 49 })] }
  let g : Generic := { name := "Pick", kind := "interface", group := some (here "Pick"), binders := ["T"] }
  let y : Modules.Param := { name := "y", ty := tyN "Pair" [tyN "T"] }
  let f := { fnView "apply" { generics := [{ name := "U" }, g], params := [y] } [] (cat 60 65) with
    argumentSites := [((0, 0), { argument := cat 83 90 })] }
  let p := constructed [pairOfT, .decl iface, .decl f]
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture p [bundleModule]
  let sites := (es.filter fun e => e.src == .decl bundleModule "apply" &&
    e.dst == .decl bundleModule "Pair" && decide (e.args = [.typeParam 1])).map
    fun e => (e.site, e.origin)
  unless sites.length == 2 && sites.contains (f.site, cat 42 49) &&
      sites.contains (f.site, cat 83 90) do
    throw (IO.userError s!"FN-6 member and header: {repr sites}")

-- Holder<fn work> supplies the function inside Box. Both the nominal
-- and the function dependency retain the supplying type (FN-6).
#eval show IO Unit from do
  let action : Generic := { kind := "fn", name := "action", fnSig := some (i32Member "action" default).sig }
  let holder : DeclView :=
    { kind := .struct, name := "Holder", site := cat 10 16
      header := { generics := [action] } }
  let ty := tyN "Box" [tyN "Holder" [[.fnArg (here "work") 0]]]
  let host : DeclView :=
    { kind := .struct, name := "Host", site := cat 41 45
      fields := [{ name := "x", ty, site := cat 48 72 }]
      argumentSites := [((0, 0), { argument := cat 51 71 }), ((0, 1), { argument := cat 55 70 })] }
  let p := constructed [.decl holder, .decl (constantFn "work" "0" (cat 21 25) (cat 30 31)), .decl host]
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture p [bundleModule]
  let deps := (es.filter fun e => e.src == .decl bundleModule "Host").map
    fun e => (e.dst.name, e.site, e.origin)
  unless deps.length == 2 && ["Holder", "work"].all (fun n => deps.contains (n, cat 48 72, cat 55 70)) do
    throw (IO.userError s!"FN-6 function supplied by a type: {repr deps}")

-- In Box<Result<P<Option<T>>, P<Option<T>>>> both occurrences supply
-- a changed argument (FN-6, DIAG-1). Replacing the second with P<T>
-- keeps its dependency but removes just its rejection.
private def fieldOccurrences (both : Bool) : Program :=
  let t := tyN "T"
  let growing := tyN "P" [tyN "Option" [t]]
  let other := if both then growing else tyN "P" [t]
  let stop := if both then 69 else 61
  let spans := [cat 29 (stop - 1), cat 33 (stop - 2), cat 40 52, cat 42 51, cat 49 50] ++
    (if both then [cat 54 66, cat 56 65, cat 63 64] else [cat 54 58, cat 56 57])
  let p : DeclView :=
    { kind := .struct, name := "P", site := cat 7 8
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "item", ty := t, site := cat 14 22 },
        { name := "rest", ty := tyN "Box" [tyN "Result" [growing, other]], site := cat 23 stop }]
      argumentSites := ((0, 0), { argument := cat 20 21 }) ::
        (indexed spans).map fun (i, s) => ((1, i), { argument := s }) }
  withMain [.decl p]

private def checkFieldOccurrences (both : Bool) : IO Unit := do
  let p := fieldOccurrences both
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture p [bundleModule]
  let edges := es.filter fun e => e.src == .decl bundleModule "P" && e.dst == e.src
  let sites := edges.map fun e => (e.site, e.origin)
  let reports := (moduleReports fixtureParams l3Fixture p bundleModule).filterMap
    fun (_, r) => if r.rule == "FN-6" then some r.site else none
  let parent := cat 23 (if both then 69 else 61)
  let second := cat 54 (if both then 66 else 58)
  unless sites.length == 2 && sites.contains (parent, cat 40 52) &&
      sites.contains (parent, second) && reports.contains (cat 40 52) &&
      reports.length == (if both then 2 else 1) && reports.contains second == both do
    throw (IO.userError s!"FN-6 repeated types ({both}): edges {repr sites}, reports {repr reports}")

#eval checkFieldOccurrences true
#eval checkFieldOccurrences false

/-- The FN-6 report sites `moduleReports` gives, and the sites and origins
of the graph's edges from `src` to `dst`. -/
private def fn6Sites (p : Program) (src dst : String) : List Site × List (Site × Site) :=
  let es := Kernel.L3.WrittenGraph.build fixtureParams l3Fixture p [bundleModule]
  let reports := (moduleReports fixtureParams l3Fixture p bundleModule).filterMap
    fun (_, r) => if r.rule == "FN-6" then some r.site else none
  (reports, (es.filter fun e => e.src == .decl bundleModule src && e.dst == .decl bundleModule dst).map
    fun e => (e.site, e.origin))

-- struct A<T> { b: Box<B<T>>; }  struct B<T> { a: Box<A<Option<T>>>; }
-- Only B's edge to A changes its argument, so the one report is the
-- supplying A<Option<T>> inside B's field; A's forwarding B<T> keeps its
-- own origin and is not reported (FN-6 line 1205, DIAG-1).
private def mutualFields : Program :=
  let t := tyN "T"
  let a : DeclView :=
    { kind := .struct, name := "A", site := cat 7 8
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "b", ty := tyN "Box" [tyN "B" [t]], site := cat 14 28 }]
      argumentSites := [((0, 0), { argument := cat 17 26 }), ((0, 1), { argument := cat 21 25 }),
        ((0, 2), { argument := cat 23 24 })] }
  let b : DeclView :=
    { kind := .struct, name := "B", site := cat 40 41
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "a", ty := tyN "Box" [tyN "A" [tyN "Option" [t]]], site := cat 47 70 }]
      argumentSites := [((0, 0), { argument := cat 50 69 }), ((0, 1), { argument := cat 54 68 }),
        ((0, 2), { argument := cat 56 67 }), ((0, 3), { argument := cat 63 64 })] }
  withMain [.decl a, .decl b]

#eval show IO Unit from do
  let (reports, back) := fn6Sites mutualFields "B" "A"
  let (_, forth) := fn6Sites mutualFields "A" "B"
  unless reports == [cat 54 68] && back == [(cat 47 70, cat 54 68)] && forth == [(cat 14 28, cat 21 25)] do
    throw (IO.userError s!"FN-6 across two structs: reports {repr reports}, B→A {repr back}, A→B {repr forth}")

-- enum E<T> { Leaf, Node(Box<E<Option<T>>>) }
-- A variant's payload field supplies the argument as a struct field does.
private def recursiveVariant : Program :=
  let e : DeclView :=
    { kind := .enum, name := "E", variants := ["Leaf", "Node"], site := cat 5 6
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "next", variant := some "Node", site := cat 23 41
                   ty := tyN "Box" [tyN "E" [tyN "Option" [tyN "T"]]] }]
      argumentSites := [((0, 0), { argument := cat 23 40 }), ((0, 1), { argument := cat 27 39 }),
        ((0, 2), { argument := cat 29 38 }), ((0, 3), { argument := cat 36 37 })] }
  withMain [.decl e]

#eval show IO Unit from do
  let (reports, edges) := fn6Sites recursiveVariant "E" "E"
  unless reports == [cat 27 39] && edges == [(cat 23 41, cat 27 39)] do
    throw (IO.userError s!"FN-6 in a variant payload: reports {repr reports}, edges {repr edges}")

-- struct Holder<fn action: fn() -> i32> {}  struct S<T> { h: Holder<fn f::<T>>; }
-- fn f<T>() -> i32 { g::<S<Option<T>>>(); return 0; }
-- The cycle is f → S → f. S forwards T, and f's S<Option<T>> inside the
-- call's type argument changes it, so FN-6 reports that type, not the
-- call to g, which supplies only the enclosing argument (line 1205).
private def callTypeArgument : Program :=
  let action : Generic := { kind := "fn", name := "action", fnSig := some (i32Member "action" default).sig }
  let holder : DeclView :=
    { kind := .struct, name := "Holder", site := cat 10 16
      header := { generics := [action] } }
  let s : DeclView :=
    { kind := .struct, name := "S", site := cat 40 41
      header := { generics := [{ name := "T" }] }
      fields := [{ name := "h", ty := tyN "Holder" [.fnArg (here "f") 1 :: tyN "T"], site := cat 47 67 }]
      argumentSites := [((0, 0), { argument := cat 50 66 }), ((0, 2), { argument := cat 64 65 })] }
  let sig : Sig := { generics := [{ name := "T" }], results := [{ name := "result", ty := tyP "i32" }], row := [.lit "pure"] }
  let f := fnView "f" sig
    [callStmt "g" [tyN "S" [tyN "Option" [tyN "T"]]] 100, stmt (.ret [.atom (lit "0" "i32" (cat 130 131))]) (cat 125 132)]
    (cat 90 91)
  let f := { f with argumentSites := [((1, 1), { argument := cat 104 116 }),
    ((1, 2), { argument := cat 106 115 }), ((1, 3), { argument := cat 113 114 })] }
  withMain [.decl holder, .decl s, .decl f, unitGeneric "g" [{ name := "T" }] 200]

#eval show IO Unit from do
  let (reports, edges) := fn6Sites callTypeArgument "f" "S"
  let (_, back) := fn6Sites callTypeArgument "S" "f"
  unless reports == [cat 104 116] && edges == [(cat 100 105, cat 104 116)] &&
      back == [(cat 47 67, cat 50 66)] do
    throw (IO.userError s!"FN-6 in a call's type argument: reports {repr reports}, f→S {repr edges}, S→f {repr back}")

/-! ## FN-2 argument laws -/

-- An empty interface between two type parameters contributes no
-- position. The later parameters keep their written indices.
open Kernel.L3 in
#guard
  let empty := ifaceView "I" [] default
  let d := { outer2Def with header := { outer2Def.header with
    generics := [{ name := "T" }, iGroup, u8Formal "w", nU64, { name := "U" }] } }
  let p := bundleProgram rootMain { items := [.decl empty, .decl d] }
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule rootMain d
  (groupScope sc iGroup).isSome &&
    parameters sc == [(⟨0, .ty, 0⟩, 0, 0), (⟨1, .fn, 0⟩, 2, 0),
      (⟨2, .const, 0⟩, 3, 0), (⟨3, .ty, 1⟩, 4, 0)] &&
    ordinal? (header sc) .ty 1 == some 3 && ordinal? (header sc) .ty 2 == none

open Kernel.L3 in
#guard
  let xs : List Argument := [.unit, .function (fnOf "g") [], .constant (.lit 2), .int 8 false]
  let arg := Argument.function (fnOf "f") [.fnParam 0, .nominal (.prelude "Array")
    [.typeParam 1, .constant (.op "+" (.param 0) (.lit 1))]]
  (match substitute xs arg with
   | some (.function f [.function g [], .nominal (.prelude "Array") [.int 8 false, .constant (.lit 3)]]) =>
     f == fnOf "f" && g == fnOf "g"
   | _ => false) && (substitute xs (.function (fnOf "f") [.typeParam 2])).isNone

-- FN-2 condition 1 requires Cap's const argument. TYPE-12 gives Array
-- both a runtime spelling and one with an explicit capacity.
#guard
  let inv := Inventory.of [("Cap", { cparams := 1 })]
  let id := Kernel.DeclId.program bundleModule "Cap"
  match instantiationFaults inv [] default (.named id [] [] []) with
  | [r] => r.rule == "FN-2" && r.payload.head? == some "condition 1"
  | _ => false
#guard
  let inv := Inventory.of [("Cap", { cparams := 1 })]
  let id := Kernel.DeclId.program bundleModule "Cap"
  (instantiationFaults inv [] default (.named id [] [.lit 1] [])).isEmpty &&
    (instantiationFaults inv [] default (.named (.prelude "Array") [.unit] [] [])).isEmpty &&
    (instantiationFaults inv [] default (.named (.prelude "Array") [.unit] [.lit 1] [])).isEmpty

-- TYPE-12 gives Slots and Ring the same two forms. Neither accepts
-- a second capacity or an omitted element type [FN-2 condition 1].
#guard ["Slots", "Ring"].all fun name =>
  let check := fun ts cs fs => instantiationFaults (Inventory.of []) [] default (.named (.prelude name) ts cs fs)
  (check [.unit] [] []).isEmpty && (check [.unit] [.lit 0] []).isEmpty &&
    [check [] [] [], check [.unit] [.lit 0, .lit 1] []].all fun rs =>
      match rs with
      | [r] => r.rule == "FN-2" && r.payload.head? == some "condition 1"
      | _ => false

-- FN-2 condition 1 locates the missing const at the type that writes
-- the instantiation. DIAG-4 gives one rejection for this occurrence.
-- The module beside `struct Cap<const n: u64> {}` gives one such
-- report at each site, in order, and no other FN-2 report.
private def checkCapReports (items : List ItemView) (sites : List Site) : IO Unit := do
  let cap : DeclView := {
    kind := .struct, name := "Cap", site := cat 2 30, header := { generics := [nU64] } }
  let p := constructed (.decl cap :: items)
  let reports := (moduleReports fixtureParams l3Fixture p bundleModule).filterMap fun (stage, r) =>
    if r.rule == "FN-2" then some (stage, r.site, r.payload.head?) else none
  let expected := sites.map fun s => (Stage.semantic, s, some "condition 1")
  unless reports == expected do
    throw (IO.userError s!"Expected {reprStr expected}\nGot {reprStr reports}")

private def checkCapSite (inner : String) (extra : List ItemView) (site : Site) : IO Unit := do
  let holder : DeclView := {
    kind := .struct, name := "Holder", site := cat 32 70,
    fields := [{ name := "item", ty := tyN "Option" [tyN inner], site := cat 48 66 }],
    argumentSites := [((0, 0), { argument := cat 54 65 }), ((0, 1), { argument := cat 61 64 })] }
  checkCapReports (.decl holder :: extra) [site]

-- In Option<Cap>, only Cap fails.
#eval checkCapSite "Cap" [] (cat 61 64)

-- In Option<Arg>, the only Cap is in the binding Arg : I<Cap>.
-- Expanding Arg at the field cannot move Cap's rejection there.
#eval show IO Unit from do
  let i := ifaceView "I" [] (cat 72 90) [{ name := "T" }]
  let b := { bindingView "Arg" "I" [tyN "Cap"] [] (cat 92 116) with
    argumentSites := [((0, 0), { argument := cat 106 112 }), ((0, 1), { argument := cat 108 111 })] }
  checkCapSite "Arg" [.decl i, .decl b] (cat 108 111)

-- A function's parameter and result types are header roots 0 and 1
-- of its written applications, as a field's is.
private def capFn (params results : List Param) (sites : List ((Nat × Nat) × ArgumentSites)) :
    DeclView := {
  kind := .func, name := "f", body := true, site := cat 32 70,
  header := { params, results, row := [.lit "pure"] }, argumentSites := sites }

-- `fn f(x: Cap)`: the report is at the written `Cap`, not at `f`.
#eval checkCapReports [.decl (capFn [{ name := "x", ty := tyN "Cap" }] []
  [((0, 0), { argument := cat 43 46 })])] [cat 43 46]

-- `fn f() -> r: Cap`: likewise at the result's `Cap`.
#eval checkCapReports [.decl (capFn [] [{ name := "r", ty := tyN "Cap" }]
  [((0, 0), { argument := cat 50 53 })])] [cat 50 53]

-- `fn f(x: Option<Arg>)` with `binding Arg : I<Cap> {}`: only the
-- binding writes `Cap`, so `f` gets no report of its own.
#eval show IO Unit from do
  let i := ifaceView "I" [] (cat 72 90) [{ name := "T" }]
  let b := { bindingView "Arg" "I" [tyN "Cap"] [] (cat 92 116) with
    argumentSites := [((0, 0), { argument := cat 106 112 }), ((0, 1), { argument := cat 108 111 })] }
  let f := capFn [{ name := "x", ty := tyN "Option" [tyN "Arg"] }] []
    [((0, 0), { argument := cat 43 54 }), ((0, 1), { argument := cat 50 53 })]
  checkCapReports [.decl f, .decl i, .decl b] [cat 108 111]

-- FN-2 compares kinds in order. The key separates types from consts,
-- so it cannot distinguish these two orders inside a nominal argument.
private def arrayArgs (xs : List Kernel.L3.Argument) : List Kernel.L3.Argument :=
  [.nominal (.prelude "Array") xs]

#guard
  let xs := arrayArgs [.unit, .constant (.lit 1)]
  let ys := arrayArgs [.constant (.lit 1), .unit]
  Kernel.L3.encoding.pack ⟨fnOf "f", xs⟩ == Kernel.L3.encoding.pack ⟨fnOf "f", ys⟩ &&
    Kernel.L3.closedArgs xs && Kernel.L3.closedArgs ys
#guard !Kernel.L3.sameKinds (arrayArgs [.unit, .constant (.lit 1)]) (arrayArgs [.constant (.lit 1), .unit])

-- Follow a callback through a second nominal. A function position inside
-- the nominal is compared as the others are [FN-2]. Different declarations and the two
-- capacity forms can already be distinguished by the type projection.
open Kernel.L3 in
#guard
  let left : Argument := .nominal (.prelude "Array") [.unit, .constant (.lit 1)]
  let right : Argument := .nominal (.prelude "Array") [.constant (.lit 1), .unit]
  let outer := fun x => Argument.function (fnOf "g") [.nominal (.prelude "Box") [x]]
  !sameKinds [outer left] [outer right] &&
    sameKinds [left] (arrayArgs [.unit]) &&
    sameKinds [left] [.nominal (.program rootMod "S") [.constant (.lit 1), .unit]] &&
    !sameKinds [.nominal (.program rootMod "S") [.unit, .function (fnOf "f") []]]
      [.nominal (.program rootMod "S") [.function (fnOf "g") [.unit], .unit]]

-- A nominal's function argument is part of the key [FN-2], so lists of
-- two lengths have two keys and need no comparison of their kinds.
open Kernel.L3 in
#guard
  let wrap := fun xs => [fnArgument "g" [.nominal (.program rootMod "S") xs]]
  let xs := wrap [.unit, fnArgument "h", .constant (.lit 0)]
  let ys := wrap [.constant (.lit 0), .unit]
  let zs := wrap [.unit, .constant (.lit 0)]
  let key := fun args => encoding.pack ⟨fnOf "f", args⟩
  key xs != key ys && key xs != key zs && sameKinds xs zs && sameKinds xs ys && !sameKinds ys zs

-- The expansion law quantifies over arbitrary scopes, including one
-- reading a different interface record from the module's inventory.
-- The interface sees the second B, whose entry reads the first B in
-- main.wf. Both have the same module and spelling.
private def repeatedBindingScope : NameScope :=
  let first := bindingView "B" "I" []
    [{ member := "run", fn := here "plain", site := mainAt 62 65 }] (mainAt 60 61)
  let second := bindingView "B" "I" []
    [{ member := "run", fn := here "outer2", targs := [tyN "B"], site := mainAt 82 88 }] (mainAt 80 81)
  let p := moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootIface, {}), (dataIface, { items := [.decl second] }),
     (rootMain, { items := [runIface, plainDef, outer2Def, first, second].map ItemView.decl })]
  NameScope.of fixtureParams l3Fixture p rootMod dataIface second

#guard
  match Kernel.L3.FullArguments.read repeatedBindingScope none default [tyN "B"] with
  | some [.function f [.function g []]] => f == fnOf "outer2" && g == fnOf "plain"
  | _ => false
#guard
  match expandArgs repeatedBindingScope none default [tyN "B"] with
  | (some [.entry f [.entry g [] _] _], []) => f == fnOf "outer2" && g == fnOf "plain"
  | _ => false

-- The first B here supplies u8 and the second supplies unit. Reading
-- C's application must use the B visible in C's own declaration.
private def repeatedTypeScope : NameScope :=
  let i := ifaceView "I" [] (mainAt 50 51) [{ name := "T" }]
  let first := bindingView "B" "I" [tyP "u8"] [] (mainAt 60 61)
  let second := bindingView "B" "I" [tyP "unit"] [] (mainAt 80 81)
  let c := bindingView "C" "I" [tyN "B"] [] (mainAt 90 91)
  let p := moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootIface, {}), (dataIface, { items := [.decl second, .decl c] }),
     (rootMain, { items := [i, first, second, c].map ItemView.decl })]
  NameScope.of fixtureParams l3Fixture p rootMod dataIface second

private def repeatedTypeItems := [tyN "Result" [tyN "B", tyN "C"]]

#guard
  match Kernel.L3.FullArguments.read repeatedTypeScope none default repeatedTypeItems with
  | some [.nominal (.prelude "Result") [.unit, .int 8 false]] => true
  | _ => false
#guard
  match expandArgs repeatedTypeScope none default repeatedTypeItems with
  | (some [.ty (.named (.prelude "Result") [.unit, .int 8 false] [] [])], []) => true
  | _ => false

-- FN-3 admits an empty binding but forbids publishing a group with
-- an extra member (condition 4). Before inventory validation the same
-- reference and site can accompany either declaration in one program.
private def emptyBindingPair : NameScope × DeclView × DeclView :=
  let i := ifaceView "I" [] (cat 2 9)
  let good := bindingView "B" "I" [] [] (cat 10 39)
  let bad := { good with entries := [{ member := "extra", fn := here "f", site := cat 24 34 }] }
  let p := constructed [.decl i, .decl good, .decl bad]
  (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile good, good, bad)

-- A cached empty application cannot validate the other declaration.
#guard
  let (sc, good, bad) := emptyBindingPair
  let read := bindingShapes 2 sc (.decl bundleModule "B")
  match (read good).run [], (read bad).run [] with
  | .ok ([], memo), .error none =>
    match (read bad).run memo with
    | .error none => true
    | _ => false
  | _, _ => false

-- The entry reader caches failures too. Check both visit orders.
#guard
  let (sc, good, bad) := emptyBindingPair
  let read := bindingArgsAt 2 sc (.decl bundleModule "B")
  match (read good).run [], (read bad).run [] with
  | (some [], success), (none, failure) =>
    match (read bad).run' success, (read good).run' failure with
    | none, some [] => true
    | _, _ => false
  | _, _ => false

-- A hand-built bundle also lists the standard module's file. In each
-- module A, B and C lead to X. The bundle's X selects std::A and the
-- standard module's X ends the chain. Six stored declarations thus give
-- eight distinct binding visits, through applications or through entries.
private def sharedFileScope (entries : Bool) : NameScope :=
  let file : FileId := (["lib"], "module.wfm")
  let iface := if entries then runIface else ifaceView "I" [] default [{ name := "T" }]
  let link := fun (name : String) (args : List TyW) =>
    if entries then bindingView name "I" []
      [{ member := "run", fn := here "swap", targs := args, site := default }] default
    else bindingView name "I" args [] default
  let first := link "A" [tyN "B"]
  let bridge := link "X" [[.name (stdP ["A"]) 0]]
  let last := link "X" (if entries then [] else [tyP "unit"])
  let ds := [iface, first, link "B" [tyN "C"], link "C" [tyN "X"], last]
  let p : Program :=
    { host := { files := [file] }, stdRoot := ["lib"],
      main := .bundle [rootMain, file], graphs := [(["lib"], { rows := [row [] []] })],
      records := [(rootMain, { items := [.decl bridge] }), (file, { items := ds.map ItemView.decl })] }
  NameScope.of fixtureParams l3Fixture p rootMod rootMain bridge

#guard
  let sc := sharedFileScope false
  (sc.p.records.map (·.2.decls.length)).sum == 6 &&
    (match Kernel.L3.FullArguments.read sc none default [tyN "A"] with
    | some [.unit] => true
    | _ => false)
#guard
  let sc := sharedFileScope false
  match groupTarget sc none default (here "A") with
  | some (.binding r b) => ((bindingShapes 8 sc r b).run []).toOption.isSome
  | _ => false
-- A completed value is available even when the remaining depth
-- would be insufficient to compute it from scratch.
#guard
  let sc := sharedFileScope false
  match groupTarget sc none default (here "A") with
  | some (.binding r b) =>
    let shallow := bindingShapes 1 sc r b
    match (bindingShapes 8 sc r b).run [], shallow.run [] with
    | .ok ([.ty .unit], memo), .error none =>
      match shallow.run memo with
      | .ok ([.ty .unit], _) => true
      | _ => false
    | _, _ => false
  | _ => false
#guard
  match expandArgs (sharedFileScope false) none default [tyN "A"] with
  | (some [.ty .unit], []) => true
  | _ => false
#guard
  let sc := sharedFileScope true
  (sc.p.records.map (·.2.decls.length)).sum == 6 && (Kernel.L3.FullArguments.read sc none default [tyN "A"]).isSome &&
    ((expandArgsAt 8 sc none default [tyN "A"]).run' []).1.isSome
#guard (expandArgs (sharedFileScope true) none default [tyN "A"]).1.isSome

-- FN-3 needs eight binding visits here. A completed expansion can
-- serve another occurrence with one visit, but zero permits no lookup.
#guard
  let sc := sharedFileScope true
  let read := fun depth => expandArgsAt depth sc none default [tyN "A"]
  match (read 7).run' [], (read 8).run [] with
  | (none, []), ((some [.entry f _ _], []), memo) =>
    match (read 0).run' memo, (read 1).run memo with
    | (none, []), ((some [.entry g _ _], []), after) =>
      f == g && after.length == memo.length
    | _, _ => false
  | _, _ => false

-- FN-3 nesting consumes a level per raw function on a path. A sibling
-- starts at the original level, and a failed child loses the whole list.
#guard
  let sc := NameScope.of fixtureParams l3Fixture repeatedBindingScope.p rootMod rootMain outer2Def
  let nested := fun name => XArg.raw (here "outer2") [[.fnArg (here name) 0]]
  let read := fun fuel name => (resolveFnsAt 0 sc none default fuel
    [.formal 3, nested "plain", nested name]).run' []
  match read 1 "plain", read 2 "plain", read 2 "missing" with
  | none, some [.formal 3, .entry f [.entry g [] none] none, .entry h [.entry i [] none] none], none =>
    f == fnOf "outer2" && h == f && g == fnOf "plain" && i == g
  | _, _, _ => false

-- FN-2 and FN-3 preserve argument positions within each kind. The
-- child reappears as a sibling before another member of the same group.
#guard
  let key : EntryId := (fnOf "B", 0)
  let other : EntryId := (fnOf "B", 1)
  let child := XArg.entry (fnOf "g") [.formal 2] (some key)
  let parent := XArg.entry (fnOf "f") [.c (.param 1), child, .ty (.param 0), .formal 4] none
  let last := XArg.entry (fnOf "h") [] (some other)
  let g := FnArg.ref (fnOf "g") [] [.formal 2]
  let f := FnArg.ref (fnOf "f") [[.param 0], [.param 4]] [g, .formal 4]
  let h := FnArg.ref (fnOf "h") [] []
  let (args, memo) := (Kernel.fnArgsOf 3 [parent, child, .formal 1, last]).run []
  args == [f, g, .formal 1, h] && memo == [(other, h), (key, g)]

-- Compare the host identity with Lean's String.splitOn, including
-- non-source strings in the domain of DeclId.toRef.
#guard
  ["", "std", "::", "std::process::ExitStatus", "::a::", "std::a::::b",
   "std:::x:y::z", "std::λ:::::\u540d"].all fun path =>
    let parts := (path.splitOn "::").drop 1
    (DeclId.host path).toRef ["lib"] == .decl ⟨["lib"], parts.dropLast⟩ (parts.getLast?.getD "")

-- Named consts follow the same shared file. In the bundle a leads to b,
-- c and the bundle's own x, which reads the standard module's a through
-- an alias. There the chain ends at the file's x. Five stored declarations
-- give eight distinct steps, so CONST-2's value needs a depth that counts
-- each module a file belongs to.
private def sharedConstChain (closed : Bool) : NameScope × DeclView :=
  let file : FileId := (["lib"], "module.wfm")
  let const := fun (name : String) (v : List CVTok) (a : Nat) =>
    ({ kind := .constDecl, name, constTy := tyP "u64", cvalue := v, site := ⟨file, a, a + 9⟩ } : DeclView)
  -- The alias binds a const of another module only if it is public [MOD-4].
  let first := { const "a" [.ident "b"] 0 with isPublic := true }
  let last := const "x" (if closed then [.num 7 ""] else [.ident "a"]) 30
  let ds := [first, const "b" [.ident "c"] 10, const "c" [.ident "x"] 20, last]
  let bridge : DeclView :=
    { kind := .constDecl, name := "x", constTy := tyP "u64", cvalue := [.ident "y"], site := ⟨rootMain, 10, 19⟩ }
  let alias : AliasView := { name := "y", upper := false, path := stdP ["a"], site := ⟨rootMain, 0, 9⟩ }
  let p : Program :=
    { host := { files := [file] }, stdRoot := ["lib"],
      main := .bundle [rootMain, file], graphs := [(["lib"], { rows := [row [] []] })],
      records := [(rootMain, { items := [.aliasItem alias, .decl bridge] }),
                  (file, { items := ds.map ItemView.decl })] }
  (NameScope.of fixtureParams l3Fixture p rootMod file first, first)

#guard
  let (sc, first) := sharedConstChain true
  (sc.p.records.map (·.2.decls.length)).sum == 5 &&
    namedConstInt sc (.decl rootMod "a") first == some 7

-- A chain that returns to its start has no value at any depth.
#guard
  let (sc, first) := sharedConstChain false
  namedConstInt sc (.decl rootMod "a") first == none &&
    namedConstValue sc 100 (.decl rootMod "a") first == none

-- A const position is followed through bindings by its place. B = I<C>
-- passes each of its places to the same place of C. C = J<5, B> has 5
-- first and passes each later place to B one place lower. From B's last
-- place the chain alternates between B and C and reaches the 5 after twice
-- the width of I. The width only lengthens the headers, so the program's
-- key count is the same at every width; take the width equal to it. A
-- chain reads each binding once, so the cycle has no value at either fuel.
-- Without C's reference to B the chain ends at C at both fuels.
private def bindingPair (cyclic : Bool) (width : Nat) : NameScope :=
  let consts := fun (pre : String) (n : Nat) =>
    (List.range n).map fun i => ({ kind := "const", name := s!"{pre}{i}", ty := tyP "u64" } : Generic)
  let five : TyW := [.const { left := .num 5 }]
  let seven : TyW := [.const { left := .num 7 }]
  let i := ifaceView "I" [] (cat 0 9) (consts "a" width)
  let j := ifaceView "J" [] (cat 10 19) (consts "b" (width + 1))
  let b := bindingView "B" "I" [tyN "C"] [] (cat 20 29)
  let c := bindingView "C" "J" (five :: if cyclic then [tyN "B"] else List.replicate width seven) [] (cat 30 39)
  let p := constructed [.decl i, .decl j, .decl b, .decl c]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b

#guard
  let n := Kernel.L3.FullArguments.bound (bindingPair true 0).p
  let sc := bindingPair true n
  Kernel.L3.FullArguments.bound sc.p == n && (bindingConst n sc (n - 1)).isNone &&
    (bindingConst (2 * n + 2) sc (n - 1)).isNone

#guard
  let n := Kernel.L3.FullArguments.bound (bindingPair false 0).p
  let sc := bindingPair false n
  let read := fun fuel j => (bindingConst fuel sc j).map fun x => (x.1.d.name, x.2.2)
  let five : ConstW := { left := .num 5 }
  let seven : ConstW := { left := .num 7 }
  2 ≤ n && read n (n - 1) == some ("C", seven) && read (2 * n + 2) (n - 1) == some ("C", seven) &&
    read n 0 == some ("C", five) && read (2 * n + 2) 0 == some ("C", five)

-- The other consumers of the same binding paths need all eight visits too.
-- Interface lookup checks A's complete application before selecting a member.
#guard
  let sc := sharedFileScope false
  match groupTarget sc none default (here "A") with
  | some (.binding r b) => (bindingInterface sc r b).isSome
  | _ => false

-- TYPE-9 keeps the site of the type after the expanded function argument.
#guard
  let sc := sharedFileScope true
  let c := callW (here "f") (cat 10 20) [] [tyN "A", tyP "u8"]
  callTypeSites { sc, inv := Inventory.of [], bounds := [] } 0 c id == [(Ty.u8, c.site)]

private def aRun : Modules.Path := ⟨.here, ["A", "run"]⟩

-- FN-6 follows the selected entry of A.run to swap.
#guard
  let sc := sharedFileScope true
  let d := fnView "caller" {} [callStmt "f" [[.fnArg aRun 0]] 50] default
  let edges := Kernel.L3.WrittenGraph.edgesOf (NameScope.of sc.pr sc.l3 sc.p sc.m sc.f d)
  edges.head?.any (·.dst == .prel "swap")

-- FN-4 reads A while expanding the list, or A.run while resolving a raw
-- function. The last actual in each list (box_new or the selected swap)
-- has parameters and disagrees with fn work() -> unit.
private def deepRefinement (group : Bool) : Bool :=
  let sc := sharedFileScope true
  let work : Generic := { name := "work", kind := "fn", fnSig := some unitSig }
  let gs := if group then [u8Formal "first", work] else [work]
  let receiver := NameScope.of sc.pr sc.l3 sc.p sc.m sc.f (unitDecl "f" gs 100)
  let site := cat 30 40
  let args : List (TyW × Site) := if group then
      [(tyN "A", cat 20 21), (.fnArg (here "box_new") 1 :: tyP "u8", site)]
    else [([.fnArg aRun 0], site)]
  match refineArguments sc receiver none args with
  | [(.semantic, r)] => r.rule == "FN-4" && r.payload.head? == some "condition 1" && r.site == site
  | _ => false

#guard deepRefinement true
#guard deepRefinement false

/-! ## FN-2 report sites of condition 2 and nested condition 1 -/

-- FN-2 conditions 1 and 2 are reported "at the call or the type that
-- writes the instantiation", once each [DIAG-4]. These cases sit
-- beside `struct N<T: Int> {}` and `struct K<const n: u64> {}`.
private def checkFn2Sites (items : List ItemView) (expected : List (Site × String)) : IO Unit := do
  let n : DeclView := {
    kind := .struct, name := "N", site := cat 2 14, header := { generics := [{ name := "T", bound := some "Int" }] } }
  let k : DeclView := {
    kind := .struct, name := "K", site := cat 15 30, header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] } }
  let p := constructed (.decl n :: .decl k :: items)
  let reports := (moduleReports fixtureParams l3Fixture p bundleModule).filterMap fun (stage, r) =>
    if r.rule == "FN-2" then some (stage, r.site, r.payload.head?) else none
  let want := expected.map fun (s, c) => (Stage.semantic, s, some c)
  unless reports == want do
    throw (IO.userError s!"Expected {reprStr want}\nGot {reprStr reports}")

-- `struct H { item: Option<N<f64>> }`: N<f64> is written at [61,70).
#eval checkFn2Sites [.decl {
    kind := .struct, name := "H", site := cat 32 76,
    fields := [{ name := "item", ty := tyN "Option" [tyN "N" [tyP "f64"]], site := cat 48 72 }],
    argumentSites := [((0, 0), { argument := cat 54 71 }), ((0, 1), { argument := cat 61 70 }),
      ((0, 2), { argument := cat 63 67 })] }]
  [(cat 61 70, "condition 2")]

-- `fn f(x: N<f64>) pure {}`: at the written N<f64>, not at f.
#eval checkFn2Sites [.decl {
    kind := .func, name := "f", body := true, site := cat 32 70,
    header := { params := [{ name := "x", ty := tyN "N" [tyP "f64"] }], row := [.lit "pure"] },
    argumentSites := [((0, 0), { argument := cat 43 50 }), ((0, 1), { argument := cat 45 49 })] }]
  [(cat 43 50, "condition 2")]

-- `interface I<T> {}` and `binding Arg : I<N<f64>> {}`: the binding
-- writes N<f64> at [108,115), so it is rejected there, used or not.
private def badBinding : List ItemView :=
  let i := ifaceView "I" [] (cat 72 90) [{ name := "T" }]
  let b := { bindingView "Arg" "I" [tyN "N" [tyP "f64"]] [] (cat 92 120) with
    argumentSites := [((0, 0), { argument := cat 106 116 }), ((0, 1), { argument := cat 108 115 }),
      ((0, 2), { argument := cat 110 114 })] }
  [.decl i, .decl b]

#eval checkFn2Sites badBinding [(cat 108 115, "condition 2")]

-- `struct H { item: Option<Arg> }` writes no N<f64> of its own.
#eval checkFn2Sites (.decl {
    kind := .struct, name := "H", site := cat 32 70,
    fields := [{ name := "item", ty := tyN "Option" [tyN "Arg"], site := cat 48 66 }],
    argumentSites := [((0, 0), { argument := cat 54 65 }), ((0, 1), { argument := cat 61 64 })] } ::
  badBinding) [(cat 108 115, "condition 2")]

-- `struct H { item: Option<Option<K>> }`: only the innermost K, at
-- [68,69), misses its const argument [FN-2 condition 1].
#eval checkFn2Sites [.decl {
    kind := .struct, name := "H", site := cat 32 76,
    fields := [{ name := "item", ty := tyN "Option" [tyN "Option" [tyN "K"]], site := cat 48 72 }],
    argumentSites := [((0, 0), { argument := cat 54 71 }), ((0, 1), { argument := cat 61 70 }),
      ((0, 2), { argument := cat 68 69 })] }]
  [(cat 68 69, "condition 1")]

-- `struct H<T: Int> { item: Option<N<T>> }`: the forwarded T is judged
-- by its own bound, which admits it [FN-2 condition 2].
#eval checkFn2Sites [.decl {
    kind := .struct, name := "H", site := cat 32 76,
    header := { generics := [{ name := "T", bound := some "Int" }] },
    fields := [{ name := "item", ty := tyN "Option" [tyN "N" [tyN "T"]], site := cat 48 72 }],
    argumentSites := [((0, 0), { argument := cat 54 71 }), ((0, 1), { argument := cat 61 70 }),
      ((0, 2), { argument := cat 63 64 })] }] []

-- `fn f<T>()` and `fn g() { f::<N<f64>>(); }`: N<f64> is written at
-- [210,216) inside the call's type arguments, root 1 after g's result.
#eval show IO Unit from do
  let .decl g := unitGeneric "g" [] 200 [callStmt "f" [tyN "N" [tyP "f64"]] 202]
    | throw (IO.userError "g is a declaration")
  checkFn2Sites [unitGeneric "f" [{ name := "T" }] 100,
      .decl { g with argumentSites := [((1, 1), { argument := cat 210 216 })] }]
    [(cat 210 216, "condition 2")]

-- `struct H { item: Option<N<f64, f64>> }`: two type arguments for one
-- parameter are condition 1 alone. No f64 is paired with T's bound.
#eval checkFn2Sites [.decl {
    kind := .struct, name := "H", site := cat 32 80,
    fields := [{ name := "item", ty := tyN "Option" [tyN "N" [tyP "f64", tyP "f64"]], site := cat 48 78 }],
    argumentSites := [((0, 0), { argument := cat 54 77 }), ((0, 1), { argument := cat 61 76 }),
      ((0, 2), { argument := cat 63 67 }), ((0, 3), { argument := cat 69 73 })] }]
  [(cat 61 76, "condition 1")]

-- `struct H<const n: N<f64>> {}`: the const formal's type is a root
-- after the applications. Its own argument violates T's Int bound.
#eval checkFn2Sites [.decl {
    kind := .struct, name := "H", site := cat 32 60,
    header := { generics := [{ name := "n", kind := "const", ty := tyN "N" [tyP "f64"] }] },
    argumentSites := [((0, 0), { argument := cat 50 56 }), ((0, 1), { argument := cat 52 55 })] }]
  [(cat 50 56, "condition 2")]

end Kernel.Modules.Fixtures.Chapter6Testing
