import Fixtures.Chapter6Testing
import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# A call where a binding has a named constant's name (`unformedCalls`)

TYPE-6 of the specification: a binding may not take the spelling of a named constant of
its module, wherever the constant is declared. `type6-neg-local-beside-const`
is the conformance case. So no such call is formed, whether or not the callee's
clauses read the name. TYPE-6 also says what stays accepted, and no call of it
may be refused: a binding with a function's spelling
(`type6-pos-value-beside-function`), one with the spelling of a callee's result
binder, and disjoint scopes that use one spelling.

The setting's constants are given by name, since the fixtures' own setting has
none.
-/

namespace ConstantBindingsTesting

open Kernel Fixture DeclaredPlaces

/-- The fixtures' setting with the constants `names`, each 3 of type `u64`. -/
def withConstants (names : List String) (d : TypeDecls) : StateSetting :=
  { sourceStateSettingOf d with
    constant := fun x => if names.contains x then some (.int .u64, some 3) else none }

instance (names : List String) (d : TypeDecls) : DecidableEq (withConstants names d).Ty :=
  inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- What the symbolic code reads of a tree, under that setting. -/
def paramsWith (names : List String) (tree : Tree) :
    SourceStateParams (withConstants names (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  { entry := fun f => (sp.entry f).map fun s =>
      { fn := s.fn, params := s.params, contract := s.contract, ctx := {}, ranges := s.ranges }
    declared := fun f => (sp.declared f).map fun g =>
      { params := g.params, contract := g.contract, resultTy := g.resultTy
        ctx := { params := g.ctx.params, results := g.ctx.results } }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := sp.stateOf
    headerInvariants := sp.headerInvariants
    localInvariant := sp.localInvariant
    separation := sp.separation
    rowReading := fun _ _ _ => none }

/-- The calls and starts that are not formed, each by its statement and its
callee, or nothing where the syntactic stages reject the text. -/
def unformed (names : List String) (text : String) : Option (List (SPos × String)) :=
  (treeOf text).map fun tree =>
    let c := Kernel.srcCode DeclaredPlaces.params (paramsWith names tree) (readSource tree)
    (unformedCalls c (Kernel.statesOf c ObligationProblem.derives)).map fun (p, f) => (p.pos, f)

/-- `take` reads no constant. `below` requires that its argument is not past
one. -/
def decls := "fn take(v: u64) -> out: u64 pure waits {\n  return v;\n}\n\n" ++
  "fn below(v: u64) -> out: u64 pure contract {\n  requires v <= limit;\n} {\n  return v;\n}\n\n"

structure Case where
  what : String
  body : List String
  refuses : List (SPos × String) := []
  names : List String := ["limit"]

def exitCall : SPos × String := ([2], "std::process::exit_status")

def cases : List Case := [
  -- Refused: a binding in scope at the call has the constant's name.
  { what := "a call given the binding", body := ["  let limit = 1_u64;", "  let r = take(v: limit);"]
    refuses := [([1], "take"), exitCall] },
  { what := "a call given another value", body := ["  let limit = 1_u64;", "  let r = take(v: 2_u64);"]
    refuses := [([1], "take"), exitCall] },
  { what := "a call whose requirement names the constant", body := ["  let limit = 1_u64;", "  let r = below(v: 2_u64);"]
    refuses := [([1], "below"), exitCall] },
  { what := "a start", body := ["  let limit = 1_u64;", "  spawn take(v: 2_u64);"]
    refuses := [([1], "take"), exitCall] },
  { what := "a loop's binder", body := ["  for (limit in 0_u64..2_u64) {", "    let r = take(v: 2_u64);", "  }"]
    refuses := [([0, 0, 0], "take")] },
  -- Formed: what TYPE-6 accepts.
  { what := "no binding of the name", body := ["  let b = 1_u64;", "  let r = take(v: b);", "  let q = below(v: b);"] },
  { what := "a function's spelling", body := ["  let take = take(v: 1_u64);", "  let r = take(v: take);"] },
  { what := "the callee's result binder's spelling", body := ["  let out = take(v: 1_u64);", "  let r = take(v: out);"] },
  { what := "the callee's parameter's spelling", body := ["  let v = 1_u64;", "  let r = take(v: v);"] },
  { what := "one spelling in two scopes"
    body := ["  if 1_u64 == 1_u64 {", "    let b = 1_u64;", "    let r = take(v: b);", "  } else {", "    let b = 2_u64;",
      "    let r = take(v: b);", "  }"] },
  { what := "the same bindings under a setting without the constant", names := []
    body := ["  let limit = 1_u64;", "  let r = take(v: limit);"] },
  -- Not past its scope, though TYPE-6 refuses the program at the declaration:
  -- the state of a call has the bindings in scope there alone.
  { what := "calls before and after the binding's scope"
    body := ["  let r = take(v: 1_u64);", "  if r == 1_u64 {", "    let limit = 1_u64;", "  }", "  let q = take(v: r);"] }]

#eval show IO Unit from do
  let bad := cases.flatMap fun t =>
    let found := unformed t.names (program decls t.body)
    if found.any fun got => got.all t.refuses.contains && t.refuses.all got.contains then [] else [s!"{t.what}: found {repr found}"]
  unless bad.isEmpty do throw (IO.userError ("bindings beside constants:\n" ++ "\n".intercalate bad))

/-! ## A constant that does not compete with the binding

A const generic is live in its own function alone, so another function's
binding may have its spelling [TYPE-6: declarations of unrelated owners never
compete]. `ChapterInput.consts` gives the const generics by name beside the
named constants, and `unformedCalls` compares names alone. A reader that gives
one under its bare spelling would refuse this program's calls. -/

open Kernel.Modules.Fixtures Kernel.Modules.Fixtures.Chapter6Testing in
#guard accepted (constructed [unitGeneric "f" [nU64] 100,
  mainWith [stmt (.letE "n" (.atom (lit "1" "u64" (cat 800 805)))) (cat 800 806)]])

end ConstantBindingsTesting
