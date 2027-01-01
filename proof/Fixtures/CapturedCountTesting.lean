import Fixtures.ChapterSetting
import Fixtures.Calls
import Fixtures.StateJudgmentsTesting
import Whitefoot.TypeProof.ActualCells
import Whitefoot.ViewsAgree

/-!
# Contracts that read the length of a range, judged from the specification

REF-4 fixes the length of a range where its reference is formed, MSR-3 has a
postcondition read a parameter at its value at entry, and REL-4 owes each read
of a later range's endpoint under the ranges before it. The programs vary what
`CapturedReturn.lean` and `ScopedCountExit.lean` hold fixed: the endpoint the
length is in, the version it is read at, a second range, a route, a parameter
the body binds again, a false claim and an earlier endpoint with no value.
Nothing here names a definition that reads a captured length, so the file also
builds on a model without one.
-/

namespace CapturedCountTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe StateJudgmentsTesting

/-! ## Exits [REL-4, REL-6] -/

def one : String := "of(r: &[u64]) -> made: u64 pure"
def two : String := "of(q: &[u64], r: &[u64]) -> made: u64 pure"
def besideArray : String := "of(r: &[u64], v: &Array<u64, 4>, k: u64) -> made: u64 reads(v)"
def plainly : List String := ["return 4_u64;"]

/-- A body that binds the parameter again, to its first element alone. -/
def again : List String := ["let part = &r^[0_u64..1_u64];", "set r = part;", "return 4_u64;"]

def ordered (first last : String) (says : String := "i <= j") : String :=
  s!"ensures forall ordered(i in {first}, j in {last}): {says}"

/-- `i in 0..1, j in m..r^.len`, `m` the field a route binds. -/
def fromField : List Binder :=
  [{ var := "i", lo := .lit 64 false 0, hi := .lit 64 false 1 },
   { var := "j", lo := .name "m", hi := .measure (.deref (.name "r")) "len" }]

/-- `when Taken(amount: m)`: what `op` says of `m` and each `j` from it to the length of `r`. -/
def onRoute (op : Cmp) : List (String × Ensures) :=
  let says : Rel := .cmp op (.name "m") (.name "j")
  let route : Route := { result := none, variant := "Taken", binds := [{ bound := "m", field := "amount" }] }
  [("of", { route := some route, body := .range { name := "later", binders := fromField, guards := [], concl := [says] } })]

def routed : String := "of(r: &[u64]) -> made: Choice pure"
def taken : List String := ["return Taken(amount: 1_u64, spare: 2_u64);"]

def accepted : List Asked := [
  asked "a length that ends both ranges" one [ordered "0_u64..r^.len" "i..r^.len"] plainly [],
  asked "a length that starts the later range" one ["requires r^.len <= 4_u64", ordered "0_u64..2_u64" "r^.len..4_u64" "r^.len <= j"]
    plainly [],
  asked "a length in a sum that ends the later range" one ["requires r^.len <= 4_u64", ordered "0_u64..1_u64" "i..r^.len + 1_u64"]
    plainly [],
  asked "a length at entry that ends the later range" "of(r: &[u64]) -> made: u64 writes(r)"
    ["requires 1_u64 <= r^.len", ordered "0_u64..1_u64" "i..entry(r)^.len"] ["set r^[0_u64] = 9_u64;", "return 4_u64;"] [],
  asked "the lengths of two ranges as the ends of the later one" two [ordered "0_u64..1_u64" "q^.len..r^.len" "q^.len <= j"] plainly [],
  asked "the later range of a second clause" one ["requires r^.len == 2_u64", "ensures r^.len == 2_u64", ordered "0_u64..1_u64" "i..r^.len"]
    plainly [],
  asked "a later range at each of two exits" "of(r: &[u64], a: u64) -> made: u64 pure" [ordered "0_u64..1_u64" "i..r^.len"]
    ["if a >= 1_u64 {", "  return 9_u64;", "}", "return 1_u64;"] [],
  asked "a later range after an endpoint the requirement defines" besideArray
    ["requires k <= 3_u64", ordered "0_u64..v^[k]" "i..r^.len"] plainly [],
  asked "a later range of a parameter bound again" one ["requires r^.len == 2_u64", ordered "0_u64..1_u64" "i..r^.len" "j <= 1_u64"]
    again [],
  asked "a later range on the route returned" routed [] taken [] (decls := choiceDecl) (routed := onRoute .le)]

#eval FirstCaseCorners.expectNone "an exit whose later range reads a length" (accepted.flatMap (·.problems))

/-- What an exit owes and cannot give, and beside it what nothing owes there. -/
def refused : List Asked := [
  asked "a false claim of the later range" one ["requires r^.len == 2_u64", ordered "0_u64..1_u64" "i..r^.len" "j <= i"] plainly ["exit"],
  asked "a later range after an endpoint with no value" besideArray [ordered "0_u64..v^[k]" "i..r^.len"] plainly ["exit"],
  asked "a length another range has" two ["requires q^.len == 2_u64", "ensures r^.len == 2_u64"] plainly ["exit"],
  -- MSR-3: the clause reads the argument, and the body's new binding has one element.
  asked "the length of a parameter bound again, as the binding's" one ["requires r^.len == 2_u64", "ensures r^.len == 1_u64"] again ["exit"],
  asked "the length of a parameter bound again, as the argument's" one ["requires r^.len == 2_u64", "ensures r^.len == 2_u64"] again [],
  asked "a false claim of the later range on the route returned" routed ["requires r^.len == 3_u64"] taken ["exit"]
    (decls := choiceDecl) (routed := onRoute .ge),
  asked "the same claim on a route no exit takes" routed ["requires r^.len == 3_u64"] ["return Missing();"] []
    (decls := choiceDecl) (routed := onRoute .ge)]

#eval FirstCaseCorners.expectNone "an exit that claims too much of a length" (refused.flatMap (·.problems))

/-! ## What a caller has of the length after the array is gone [REF-2, REF-4, CALL-6]

The callee writes the whole array, which ends the range passed beside it, and
its contract gives the length the range had. The machine's run is the oracle:
`DeclaredPlaces.problems` decides at each arrival that every fact holds. -/

/-- A call of `f` with the range `arg` of `a` and all of `a`, and what `main` then says of the result. -/
def replacing (body forming : List String) (arg : String) (length : Nat) : String :=
  program ("fn f(r: &[u64], v: &Array<u64, 3>) -> made: u64 writes(v) contract {\n" ++
      "  ensures made == r^.len;\n  ensures forall ordered(i in 0_u64..r^.len, j in i..r^.len): j < made;\n} {\n" ++
      "".intercalate (body.map ("  " ++ · ++ "\n")) ++
      "  let fresh = array_filled::<u64, 3>(value: 9_u64);\n  set v^ = fresh;\n  return n;\n}\n\n")
    (["  let a = array_filled::<u64, 3>(value: 1_u64);"] ++ forming ++
      [s!"  let got = f(r: {arg}, v: &a);", s!"  invariant length: got == {length}_u64;", "  let after = got;"])

def measured : List String := ["let n = r^.len;"]

/-- The way the range is formed, and the length it has. -/
def passed : List (String × List String × List String × String × Nat) := [
  ("a range", measured, [], "&a[0_u64..2_u64]", 2),
  ("an empty range", measured, [], "&a[1_u64..1_u64]", 0),
  ("the whole array as a range", measured, [], "&a[0_u64..3_u64]", 3),
  ("a range of a range", measured, ["  let part = &a[0_u64..3_u64];", "  let sub = &part^[1_u64..2_u64];"], "sub", 1),
  ("a range the callee binds again", measured ++ ["let part = &r^[0_u64..0_u64];", "set r = part;"], [], "&a[0_u64..2_u64]", 2)]

#eval FirstCaseCorners.expectNone "the length a call gives after the array is replaced" <|
  passed.flatMap fun (what, body, forming, arg, n) =>
    problems what (replacing body forming arg n) ++
    ({ what, text := replacing body forming arg n, refused := [] } : Asked).problems

#eval FirstCaseCorners.expectNone "another length than the one a call gives" <|
  passed.flatMap fun (what, body, forming, arg, n) =>
    ({ what := what ++ ", one more", text := replacing body forming arg (n + 1), refused := ["invariant"] } : Asked).problems

end CapturedCountTesting

/-! ## The reads a range clause gives a call to compare [EFF-5]

"After definitions expand it includes range clauses with their binder bounds,
guards and conclusions, entry-state reads", and the length of either kind of
range is no place read there. The callee's row writes all of `owner`, and one
place is passed for both parameters. -/

namespace CapturedCountTesting.Compared

open Kernel Probe.Calls

local instance : DecidableEq Ty := Ty.decEq

private def lengthOf (t : Term) : Term := .measure (.deref t) "len"

/-- `forall c(i in 0..r^.len, j in i..entry(r)^.len) when g: says`. -/
private def clause (guards : List Rel) (says : Rel) : Stated :=
  .range { name := "c", guards, concl := [says]
           binders := [{ var := "i", lo := .lit 64 false 0, hi := lengthOf (.name "r") },
                       { var := "j", lo := .name "i", hi := lengthOf (.entry (.name "r")) }] }

private def callee (ty : Ty) (s : Stated) : Boundary Ty RelClause :=
  { params := [l3Param "r" ty .rangeRef, l3Param "owner" arrayU8x4]
    results := [], row := [ent .writes "owner" []], waits := false, requires := []
    ensures := [RelClause.ofEnsures emptyBlock [] [] { route := none, body := s }], supplied := false }

private def state : OverlapAt Ty :=
  { tc := L3.actualCells (Inventory.of []) L3.segmentsLengths, pr := fun _ => false
    resolve := fun p => some (.path ⟨p.root, []⟩), opened := [] }

private def compares (ty : Ty) (s : Stated) (owner : String := "x") : Bool :=
  (eff5Check state (callee ty s) { callee := "f", args := [.ref [loc "x"], .ref [loc owner]] }).isNone

private def cutCompares (ty : Ty) (s : Stated) (owner : String := "x") : Bool :=
  cutCallOk (callee ty s) state [] { callee := "f", args := [.ref [loc "x"], .ref [loc owner]] }

/-- `forall c(i in 0..1, j in i..r^[at]): i <= j`. -/
private def toElement (at_ : String) : Stated :=
  .range { name := "c", guards := [], concl := [.cmp .le (.name "i") (.name "j")]
           binders := [{ var := "i", lo := .lit 64 false 0, hi := .lit 64 false 1 },
                       { var := "j", lo := .name "i", hi := .index (.deref (.name "r")) (.name at_) }] }

private def inOrder : Rel := .cmp .le (.name "i") (.name "j")
private def small (i : String) : Rel := .cmp .le (.index (.deref (.name "r")) (.name i)) (.lit 8 false 9)
private def entries : Ty := .named (.prelude "Entries") [Ty.u8] [] []

-- The lengths alone, in both ranges and at both versions.
#guard [false, true].all fun paged => compares (.run paged Ty.u8) (clause [] inOrder)
-- An element in a guard or in a conclusion is read beside the same lengths.
#guard [false, true].all fun paged => !compares (.run paged Ty.u8) (clause [small "i"] inOrder)
#guard [false, true].all fun paged => !compares (.run paged Ty.u8) (clause [] (small "j"))
#guard [false, true].all fun paged => compares (.run paged Ty.u8) (clause [] (small "j")) "y"
-- So is an element that ends the later range, in both views of the call: the
-- write ends it before the contract reads it at the exit.
#guard [false, true].all fun paged => !compares (.run paged Ty.u8) (toElement "i")
#guard [false, true].all fun paged => compares (.run paged Ty.u8) (toElement "i") "y"
#guard [false, true].all fun paged => cutCompares (.run paged Ty.u8) (clause [] inOrder)
#guard [false, true].all fun paged => !cutCompares (.run paged Ty.u8) (toElement "i")
#guard [false, true].all fun paged => cutCompares (.run paged Ty.u8) (toElement "i") "y"
-- The length of entries a key set selects is read in either range.
#guard !compares entries (clause [] inOrder)
#guard compares entries (clause [] inOrder) "y"

end CapturedCountTesting.Compared
