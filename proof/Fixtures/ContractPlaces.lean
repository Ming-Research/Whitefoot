import Fixtures.Chapter6Testing
import Fixtures.Calls

/-!
# FN-4's conditions 4 and 5

A repeatable formal takes a repeatable function alone. A supplied function's requirements and postconditions read only places that
the formal's row or contract names. `Fixtures/ActualPostcondition.lean` shows
why; the programs here meet the judgment, as a raw function argument and as
an interface binding's entry. The last section compares the places the
judgment reads from written clauses with part L6's `footprint` of the same
clauses.
-/

namespace Kernel.Modules.Fixtures.ContractPlacesTesting

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-! ## Programs -/

private def refTo (name : String) (ty : TyW) : Param := { name, kind := "&", ty }

/-- `(p: &Pair, q: &u64) -> r: unit writes(p.left), writes(q) contract { cs }`. -/
private def writing (p q : String) (cs : List Clause) : FnSigW :=
  { params := [refTo p (tyN "Pair"), refTo q (tyP "u64")], results := [{ name := "r", ty := tyP "unit" }],
    row := [.lit "writes", .binder p, .lit ".left", .lit "writes", .binder q], clauses := cs }

private def rightOf (p : String) : List STok := [.binder p, .lit "^", .lit ".right"]
/-- `ensures p^.right == entry(p)^.right`. -/
private def keeps (p : String) : Clause :=
  .ensures (rightOf p ++ [.lit "==", .lit "entry", .lit "(", .binder p, .lit ")", .lit "^", .lit ".right"])
/-- `requires p^.right <= 9`. -/
private def bounded (p : String) : Clause := .requires (rightOf p ++ [.lit "<=", .lit "9_u64"])

private def declared (name : String) (s : FnSigW) (a : Nat) : ItemView :=
  .decl (fnView name { params := s.params, results := s.results, row := s.row, repeatable := s.repeatable,
      clauses := s.clauses }
    [stmt (.ret [.atom (lit "unit" "" (cat (a + 3) (a + 6)))]) (cat (a + 2) (a + 7))] (cat a (a + 1)))

private def pair : ItemView := structOf "Pair" [("left", tyP "u64"), ("right", tyP "u64")] 10

/-- `apply<fn touch formal>()` called at `act`. -/
private def raw (formal actual : FnSigW) : Program :=
  constructed [pair, declared "act" actual 40, unitGeneric "apply" [{ name := "touch", kind := "fn", fnSig := some formal }] 100,
    mainWith [callStmt "apply" [[.fnArg (here "act") 0]] 800]]

/-- `binding B : I { m = act; }` of `interface I { fn m formal; }`. -/
private def bound (formal actual : FnSigW) : Program :=
  constructed [pair, declared "act" actual 40,
    .decl (ifaceView "I" [{ name := "m", sig := formal, site := cat 100 110 }] (cat 90 99)),
    .decl (bindingView "B" "I" [] [{ member := "m", fn := here "act", site := cat 312 335 }] (cat 300 311)), mainWith []]

private def unnamed (place : String) (p : Program) : Bool :=
  match runProbe p with
  | .reject r => r.rule == "FN-4" && r.payload.head? == some "condition 5" && r.payload.getLast? == some place
  | _ => false

private def refusedBoth (place : String) (formal actual : FnSigW) : Bool :=
  unnamed place (raw formal actual) && unnamed place (bound formal actual)
private def acceptedBoth (formal actual : FnSigW) : Bool :=
  Chapter6Testing.accepted (raw formal actual) && Chapter6Testing.accepted (bound formal actual)

-- A repeatable formal needs a repeatable actual; a formal that is not takes either.
private def unrepeatable (p : Program) : Bool :=
  match runProbe p with
  | .reject r => r.rule == "FN-4" && r.payload.head? == some "condition 4"
  | _ => false
private def repeats (s : FnSigW) : FnSigW := { s with repeatable := true }
#guard unrepeatable (raw (repeats (writing "a" "b" [])) (writing "p" "q" [])) &&
  unrepeatable (bound (repeats (writing "a" "b" [])) (writing "p" "q" []))
#guard acceptedBoth (writing "a" "b" []) (repeats (writing "p" "q" []))
#guard acceptedBoth (repeats (writing "a" "b" [])) (repeats (writing "p" "q" []))

-- `act` states a postcondition, or a requirement, of a place `touch` does not name.
#guard refusedBoth "parameter 0.right" (writing "a" "b" []) (writing "p" "q" [keeps "p"])
#guard refusedBoth "parameter 0.right" (writing "a" "b" []) (writing "p" "q" [bounded "p"])
-- Each repair: the clause in the formal, under the formal's names, or no clause.
#guard acceptedBoth (writing "a" "b" [keeps "a"]) (writing "p" "q" [keeps "p"])
#guard acceptedBoth (writing "a" "b" [bounded "a"]) (writing "p" "q" [bounded "p"])
#guard acceptedBoth (writing "a" "b" []) (writing "p" "q" [])
-- The formal's row names the place too, at it or above it, and no other path does.
private def reading (path : List STok) : FnSigW :=
  let s := writing "a" "b" []
  { s with row := .lit "reads" :: path ++ s.row }
#guard acceptedBoth (reading [.binder "a", .lit ".right"]) (writing "p" "q" [keeps "p"])
#guard acceptedBoth (reading [.binder "a"]) (writing "p" "q" [keeps "p"])
#guard refusedBoth "parameter 0.right" (reading [.binder "b"]) (writing "p" "q" [keeps "p"])
#guard refusedBoth "parameter 0.right" (reading [.binder "a", .lit ".right", .lit ".low"]) (writing "p" "q" [keeps "p"])
-- A definition is read where a clause uses it.
#guard refusedBoth "parameter 0.right" (writing "a" "b" [])
  (writing "p" "q" [.define "v" (rightOf "p"), .requires [.binder "v", .lit "<=", .lit "9_u64"]])
#guard acceptedBoth (writing "a" "b" []) (writing "p" "q" [.define "v" (rightOf "p")])

-- A page count reads the length word [OP-15], so either name covers it.
private def paged (row : List STok) (cs : List Clause) : FnSigW :=
  { params := [refTo "p" (tyN "Paged" [tyP "u64"])], results := [{ name := "r", ty := tyP "unit" }], row, clauses := cs }
private def pages : Clause := .requires [.binder "p", .lit "^", .lit ".pages", .lit ".len", .lit "<=", .lit "4_u64"]
private def length : Clause := .requires [.binder "p", .lit "^", .lit ".len", .lit "<=", .lit "4_u64"]
#guard acceptedBoth (paged [.lit "reads", .binder "p", .lit ".len"] []) (paged [.lit "pure"] [pages])
#guard acceptedBoth (paged [.lit "pure"] [length]) (paged [.lit "pure"] [pages])
#guard acceptedBoth (paged [.lit "pure"] [pages]) (paged [.lit "pure"] [length])
#guard refusedBoth "parameter 0.len" (paged [.lit "reads", .binder "p", .lit ".cap"] []) (paged [.lit "pure"] [pages])

-- The length of a range reference is captured where the reference is formed, so
-- no formal names it; the length of the storage itself is a place.
private def lengthOf (ty : TyW) (cs : List Clause) : FnSigW :=
  { params := [refTo "p" ty], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"], clauses := cs }
#guard acceptedBoth (lengthOf (.run :: tyP "u64") []) (lengthOf (.run :: tyP "u64") [length])
#guard acceptedBoth (lengthOf (tyN "Run" [tyP "u64"]) []) (lengthOf (tyN "Run" [tyP "u64"]) [length])
#guard refusedBoth "parameter 0.len" (lengthOf (tyN "Paged" [tyP "u64"]) []) (lengthOf (tyN "Paged" [tyP "u64"]) [length])

-- A generic binder is the argument it stands for, and a constant's name is one
-- constant in one file.
private def atIndex (t : STok) : Clause :=
  .requires [.binder "p", .lit "^", .lit ".items", .lit "[", t, .lit "]", .lit "==", .lit "0_u64"]
private def placesAt (arg file : String) (t : STok) : List NamedPlace :=
  contractPlaces [refTo "p" (tyN "Pair")] [("n", arg)] file [atIndex t]
#guard placesAt "4" "a" (.binder "n") == placesAt "4" "b" (.binder "n")
#guard placesAt "4" "a" (.binder "n") != placesAt "3" "a" (.binder "n")
#guard placesAt "4" "a" (.path (here "C")) == placesAt "3" "a" (.path (here "C"))
#guard placesAt "4" "a" (.path (here "C")) != placesAt "4" "b" (.path (here "C"))

/-! ## The places of a clause, as written and as part L7 reads them -/

section
open Probe.Calls (relCallee relReq relAll relEns)

/-- The parameters of `relCallee`: `h(a: &u8, b: &u8, i: u64)`. -/
private def written : List Param := [refTo "a" (tyP "u8"), refTo "b" (tyP "u8"), { name := "i", ty := tyP "u64" }]

/-- A step of a footprint path in the written form, a position by its parameter. -/
private def writtenStep : RStep → List STok
  | .field f | .measure f => [.lit ("." ++ f)]
  | .index i => .lit "[" :: byPosition written [] "" [.binder i] ++ [.lit "]"]
  | _ => []

private def footPlaces (reqs ens : List RelClause) : List NamedPlace :=
  (selfFootprint (relCallee reqs ens)).map fun e => ⟨e.arg, e.access.path.steps.map writtenStep⟩

private def item (at' : String) : List STok := [.binder "b", .lit "^", .lit ".items", .lit "[", .binder at', .lit "]"]
private def isZero (at' : String) : List STok := item at' ++ [.lit "==", .lit "0_u64"]
private def every : List STok :=
  ([.lit "forall", .binder "all", .lit "(", .binder "k", .lit "in", .lit "0_u64", .lit "..", .binder "i", .lit ")",
    .lit "{"] : List STok) ++ isZero "k" ++ [.lit "}"]

private def items : List STok := [.lit ".items"]
private def atI : List STok := [.lit "[", .binder "#2", .lit "]"]

-- A by-value parameter's position is kept; a clause-bound one and the result's end the path above.
#guard contractPlaces written [] "" [.requires (isZero "i")] == [⟨1, [items, atI]⟩]
#guard contractPlaces written [] "" [.requires every] == [⟨1, [items]⟩]
#guard contractPlaces written [] "" [.ensures (isZero "r")] == [⟨1, [items]⟩]
#guard footPlaces [relReq] [] == contractPlaces written [] "" [.requires (isZero "i")]
#guard footPlaces [relAll] [] == contractPlaces written [] "" [.requires every]
#guard footPlaces [] [relEns] == contractPlaces written [] "" [.ensures (isZero "r")]

-- A position read from storage is kept in a requirement and ends the path in a
-- postcondition, and its own read is a place of the clause in both.
private def through : List STok :=
  [.binder "b", .lit "^", .lit ".items", .lit "[", .binder "a", .lit "^", .lit ".at", .lit "]", .lit "==", .lit "0_u64"]
#guard contractPlaces written [] "" [.requires through] ==
  [⟨1, [items, [.lit "[", .binder "#0", .lit "^", .lit ".at", .lit "]"]]⟩, ⟨0, [[.lit ".at"]]⟩]
#guard contractPlaces written [] "" [.ensures through] == [⟨1, [items]⟩, ⟨0, [[.lit ".at"]]⟩]
private def next : List STok :=
  [.binder "b", .lit "^", .lit ".items", .lit "[", .binder "i", .lit "+", .lit "1_u64", .lit "]", .lit "==", .lit "0_u64"]
#guard contractPlaces written [] "" [.ensures next] == contractPlaces written [] "" [.requires next]

end

end Kernel.Modules.Fixtures.ContractPlacesTesting
