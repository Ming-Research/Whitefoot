import Whitefoot.HeaderPaths
import Fixtures.StateCounterexamples
import Fixtures.Lowering
import Whitefoot.StateAnswers

/-!
# A loop head's identities in both views (REF-1, parts L4, L8 and L9, #1205)

A loop whose body may rebind `r` to another range of `xs`. Chapter 7's
analysis of the body describes `r` at the head as `xs` followed by a range
whose two ends are the head's identities, and chapter 8's state at the head
holds a summary that saved the run `r` has. A re-slice of `r` up to
`hi` asks whether `hi` is at most the length of the described range. The state
answers it from the loop's bound on `r^.len`, and answers no without that
bound.
-/

namespace HeaderIdentity

open Kernel RelProbe StateProbe StateCounter
open StateCounter.EqualExtents (operands refTy whole)

/-! ## Chapter 7's view -/

/-- `r = &xs[lo..up]`, then a loop that re-slices `r` up to `hi` and forms
`r` again. -/
def body : Body String :=
  let xs : RPlace String := ⟨.binding "xs", []⟩
  let node (evs : List (Ev String)) (succ : List Nat) (back : Option Nat := none) : Node String :=
    { evs, succ, back, counted := none }
  { locals := [("xs", "Array<u64>", .own), ("lo", "u64", .own), ("up", "u64", .own), ("hi", "u64", .own),
      ("more", "bool", .own), ("r", "Range<u64>", .ref), ("s", "Range<u64>", .ref)]
    syms := [(0, "lo"), (1, "up"), (2, "lo"), (3, "up"), (4, "lo"), (5, "hi")]
    nodes := [
      node [.init "xs" (.leaf (OwnFixture.lit (.int 64 false 0))), .init "lo" (.leaf (OwnFixture.lit (.int 64 false 0))),
        .init "up" (.leaf (OwnFixture.lit (.int 64 false 2))), .init "hi" (.leaf (OwnFixture.lit (.int 64 false 1))),
        .init "more" (.leaf (OwnFixture.lit (.int 1 false 1)))] [1],
      node [.formRange "r" xs 0 1] [2],
      node [.branch ⟨.binding "more", []⟩] [3, 5],
      node [.formRange "s" ⟨.binding "r", [.deref]⟩ 4 5] [4],
      node [.formRange "r" xs 2 3, .scopeExit [["s"]]] [] (some 2),
      node [.scopeExit [["xs", "lo", "up", "hi", "more", "r"]]] []] }

/-- An end of the range the head describes. -/
def identity (e : Nat) : Sym := .header 2 "r" (.binding "xs") [.range] e

/-- The one location the analysis gives `r` on entry to a node. -/
def described (j : Nat) : Option (RPlace String) := do
  let st ← ((analyzeBody OwnFixture.cells (fun _ _ => true) body).pass.ins[j]?).join
  let g ← st.holders.find? (·.name == "r")
  match g.targets with
  | [.path p] => some p
  | _ => none

def range : RPlace String := ⟨.binding "xs", [.range "Array<u64>" (identity 0) (identity 1)]⟩

#guard described 2 == some range && described 3 == some range
#guard described 4 == some range

/-! ## The state's view -/

/-- The state on entering the loop, below a test that `hi` is less than the
length of `r`. -/
def entering : Cx :=
  let seed := operands.applyAll
    [.declare "hi" "hi" "i1" "hi0", .formRange "first" "size" "xs" [] refTy whole (lit 2),
     .declare "r" "r" "first" "r0"]
  let (st, m) := seed.valuesFor ["r"]
  st.applyAll [.row "c" "<" ["i1", (m.length "r").getD ""] T.bool, .branch "c" true "if"]

/-- The loop, whose bound on `hi` may be left out. -/
def loop (bounded : Bool) : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })],
    summaries := [("r", [{ root := "xs", steps := [.run .range], mode := some .contiguous }])],
    invariants := if bounded then [.rel "bound" (.cmp .le (n "hi") (len (deref "r")))] else [] }

def head (bounded : Bool) : Cx := header cx ObligationProblem.derives entering (loop bounded)

/-- The state after a step of the body that forms another range and binds
`r` to it. -/
def later (bounded : Bool) : Cx := (head bounded).applyAll
  [.formRange "next" "size2" "xs" [] refTy EqualExtents.left (lit 1), .write "r" [] (.value "next") "r1"]

#guard entering.WellFormed && (loop true).formedIn entering [later true] && (head true).WellFormed
#guard (head false).WellFormed && (later true).WellFormed

def heads : Nat → Nat → Option String := fun fn l => if fn == 0 && l == 2 then some "H" else none

/-! ## The identities as values -/

def ends (st : Cx) : List (Option String) := [0, 1].map fun e => identityIn (heads 0) st (identity e)

-- The summary holds the run as one reference, whose two ends have no value.
#guard ends (head true) == [none, none] && ends (later true) == [none, none]
#guard (rangeLength (heads 0) (head true) range).isSome
#guard rangeLength (heads 0) (later true) range == rangeLength (heads 0) (head true) range
-- Another variable, loop, root or step kind has no length here, nor has a key set.
def lengthOf (l : Nat) (g : String) (root : SRoot) (tag : StepTag) : Option String :=
  let id := Sym.header l g root [tag]
  rangeLength (heads 0) (head true) ⟨root, [.range "Array<u64>" (id 0) (id 1)]⟩
#guard lengthOf 2 "r" (.binding "xs") .range == rangeLength (heads 0) (head true) range
#guard (lengthOf 3 "r" (.binding "xs") .range).isNone && (lengthOf 2 "s" (.binding "xs") .range).isNone
#guard (lengthOf 2 "r" (.binding "ys") .range).isNone && (lengthOf 2 "$keys" (.binding "xs") .range).isNone
#guard (lengthOf 2 "r" (.binding "xs") .page).isNone

/-! ## The answers -/

/-- The answer at the node that re-slices `r`, in a state. -/
def answer (st : Cx) (q : Query String) : Bool :=
  prOfStates ObligationProblem.derives heads [body] (fun _ _ => some st) 0 3 q

#guard answer (head true) (.leLen 5 range)
#guard answer (later true) (.leLen 5 range)
#guard !answer (head false) (.leLen 5 range)
#guard !answer (head true) (.ltLen 5 range)
#guard !prOfStates ObligationProblem.derives noHeads [body] (fun _ _ => some (head true)) 0 3 (.leLen 5 range)

/-! ## A subscript the loop rebinds

`r = &xs[i]`, formed again in the body. The path gives the place, and its
subscript is a value of the head's state. -/

namespace Element

def entering : Cx :=
  operands.applyAll [.form "first" "xs" [.index "i0"] (T.ref u64) none, .declare "r" "r" "first" "r0"]
def loop : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })],
    summaries := [("r", [{ root := "xs", steps := [.place (.index "*")] }])] }
def head : Cx := header cx ObligationProblem.derives entering loop
def later : Cx := head.applyAll
  [.form "next" "xs" [.index "i1"] (T.ref u64) none, .write "r" [] (.value "next") "r1"]

#guard loop.formedIn entering [later] && head.WellFormed && later.WellFormed

def subscript (l : Nat := 2) (g : String := "r") (root : SRoot := .binding "xs") : Sym :=
  .header l g root [.index] 0

#guard identityIn (heads 0) head subscript == (loop.indexPath "r" "xs" [.index "*"]).subscripts.head?
#guard (identityIn (heads 0) head subscript).isSome
#guard identityIn (heads 0) later subscript == identityIn (heads 0) head subscript
-- Another loop, variable or root has no value here, nor has a key set's identity.
#guard (identityIn (heads 0) head (subscript (l := 3))).isNone
#guard (identityIn (heads 0) head (subscript (g := "s"))).isNone
#guard (identityIn (heads 0) head (subscript (root := .binding "ys"))).isNone
#guard (identityIn (heads 0) head (subscript (g := "$keys"))).isNone

#guard answer head (.le subscript subscript)
#guard !answer head (.ne subscript subscript)

end Element

namespace MixedRoots

-- REF-1 gives each root its own index even when every step kind
-- agrees and the alternatives arrive in a different order.
def roots : List String :=
  ["xs", referentName "left", referentName "right", State.constRootName "table"]

def publish (rs : List String) : Cx :=
  let h := { Element.loop with summaries := [("r", rs.map fun x =>
    { root := x, steps := [.place (.index "*")] })] }
  headerSummaries Element.entering h

def reads (r : SRoot) (x : String) : Bool :=
  let expected := (Element.loop.indexPath "r" x [.index "*"]).subscripts.head?
  expected.isSome && [roots, roots.reverse].all fun rs =>
    identityIn (heads 0) (publish rs) (Element.subscript (root := r)) == expected

#guard reads (.binding "xs") "xs" && reads (.constant "table") (State.constRootName "table")
#guard reads (.state "left") (referentName "left") && reads (.state "right") (referentName "right")
#guard (identityIn (heads 0) (publish roots)
  (Element.subscript (root := .binding (State.constRootName "table")))).isNone

end MixedRoots

namespace ThreeLoops
open OwnFixture (nd B)

-- REF-1 structural reachability. From 6 the route to 0 goes through
-- both inner backedges (6 → 3 → 4 → 1 → 2 → 0). Node 7 only exits.
def graph : Body String :=
  { body with nodes := [
      nd [] [1], nd [] [2, 3], nd [] [] (some 0),
      nd [] [4, 5], nd [] [] (some 1), nd [] [6, 7],
      nd [.formRef "r" (B "xs")] [] (some 3),
      nd [.formRef "s" (B "xs")] [] ] }

#guard reboundAt graph 3 == ["r"] && (reboundAt graph 4).isEmpty
#guard reboundAt graph 0 == ["r"]

end ThreeLoops

/-! ## An indexed path from the state of an atomic statement

The state has its own root (`stateBinds`, `SRoot.state`). On entry `r`
selects slot zero and on return it selects slot one. These are local
header inputs, with no assumption about execution after either visit. -/

namespace Opened

def root := referentName "cell"
def obj : Place := ⟨.state ([], 0), []⟩
def data := EqualExtents.storage 7
def seed : Cx := ({} : Cx).applyAll
  [.atomic root "state0" T.wordStorage "open", .lit "i0" (u 0) u64, .lit "i1" (u 1) u64,
   .form "first" root [.index "i0"] (T.ref u64) none, .declare "r" "r" "first" "r0"]
def info : HeaderInfo :=
  { Element.loop with summaries := [("r", [{ root, steps := [.place (.index "*")] }])] }
def published := headerSummaries seed info
def back := (header cx ObligationProblem.derives seed info).applyAll
  [.form "next" root [.index "i1"] (T.ref u64) none, .write "r" [] (.value "next") "r1"]

def visit (i : Nat) : ArrivalAt cx :=
  let store : Store := { roots := [(obj.root, .owned data), (rootOf "cell", .ref obj),
    (rootOf "r", .ref (obj.below [Layout.slots, i]))] }
  { store, entry := storeOf [], history := [rootOf "cell", rootOf "r"],
    place := fun r => some (if r == root then obj else pl r), took := fun _ => none }

def publish (input : Cx) (a : ArrivalAt cx) (v : SValuation) :=
  info.atArrival seed input a v (info.indexValues input v)

def path : RPlace String :=
  (⟨.state "cell", [.index "Array<u64>" 0]⟩ : RPlace String).atHeader 2 "r"
def selects (i k : Nat) :=
  holderSelected OwnFixture.cells (fun _ => k) (visit i).store act0 { name := "r", targets := [.path path] }

#guard seed.WellFormed && info.formedIn seed [back] && published.WellFormed && back.WellFormed
#guard
  let first := publish seed (visit 0) (val (visit 0) [("state0", data)])
  let second := publish back (visit 1) first
  summaryAgreement cx seed info first (visit 0) && summaryAgreement cx seed info second (visit 1) &&
    selects 0 0 && selects 1 1 && !selects 1 0 && !summaryAgreement cx seed info first (visit 1)

-- Both visits read the selected offset through the same header identity.
#guard
  match published.summaryOf (info.summaryName "r") with
  | [t] =>
    match (path.steps.flatMap StepR.syms).zip t.path.subscripts with
    | [(i, x)] => t.root == root && t.capture == .plain && published.isVal x &&
        i == Element.subscript (root := .state "cell") && identityIn (heads 0) published i == some x &&
        (let first := publish seed (visit 0) (val (visit 0) [("state0", data)])
         let second := publish back (visit 1) first
         identityVal (heads 0) published first (fun _ => 9) i == 0 &&
         identityVal (heads 0) published second (fun _ => 9) i == 1)
    | _ => false
  | _ => false

#guard answer published (.le (Element.subscript (root := .state "cell")) (Element.subscript (root := .state "cell")))
#guard !answer published (.ne (Element.subscript (root := .state "cell")) (Element.subscript (root := .state "cell")))

def formalView : Cx :=
  let d : FormalReads :=
    { parameter := "cell", capture := "entry", mode := none, params := [], byValue := [],
      result := "", reads := [], writes := [], requirements := [], postconditions := [] }
  { published with names := [], known := [(root, d)] }

def indexOf (st : Cx) (r : SRoot) := identityIn (heads 0) st (Element.subscript (root := r))

#guard (indexOf formalView (.refParam "cell")).isSome && (indexOf formalView (.state "cell")).isNone
#guard [SRoot.state "other", .refParam "cell", .binding root, .constant "cell"].all fun r =>
  (indexOf published r).isNone

-- A listed holder whose lifetime ended still holds the reference.
#guard
  let a := { visit 0 with history := [] }
  let first := publish seed a (val a [("state0", data)])
  let ts := published.targetsOf published.nodes.length (info.summaryName "r")
  !cx.refValid a.history (rootOf "r") && summaryAgreement cx seed info first a &&
    !ts.isEmpty && (ts.filter (RefTarget.selected first (evalAll cx first published))).isEmpty

end Opened

/-! ## Same field tag, different target

On entry the second alternative is unselected, so changing just its
field in the ownership description first matters on the back edge.
The fields even hold equal values. -/

namespace Fields

def seed : Cx := ({} : Cx).applyAll
  [.lit "pair" (pairV 3 3 0) T.pair, .declare "x" "x" "pair" "x0", .declare "y" "y" "pair" "y0",
   .form "first" "x" [.field "lo"] (T.ref u64) none, .declare "r" "r" "first" "r0"]
def info : HeaderInfo :=
  { Element.loop with summaries := [("r", [{ root := "x", steps := [.place (.field "lo")] },
    { root := "y", steps := [.place (.field "hi")] }])] }
def back := (header cx ObligationProblem.derives seed info).applyAll
  [.form "next" "y" [.field "hi"] (T.ref u64) none, .write "r" [] (.value "next") "r1"]

def visit (r : String) (i : Nat) : ArrivalAt cx :=
  { arriveCx [("x", .owned (pairV 3 3 0)), ("y", .owned (pairV 3 3 0)),
      ("r", .ref ((pl r).below [i]))] with history := [rootOf "r"] }

def selects (a : ArrivalAt cx) (i : Nat) :=
  holderSelected OwnFixture.cells (fun _ => 0) a.store act0
    { name := "r", targets := [.path ⟨.binding "x", [.field 0]⟩, .path ⟨.binding "y", [.field i]⟩] }

#guard seed.WellFormed && info.formedIn seed [back] && back.WellFormed
#guard
  let a := visit "x" 0
  let b := visit "y" 1
  let first := info.withSummaries seed a (val a [])
  let second := info.withSummaries back b first
  summaryAgreement cx seed info first a && summaryAgreement cx seed info second b &&
    selects a 0 && selects a 1 && selects b 1 && !selects b 0
#guard (SStep.field "hi").hasTag (.field 0) && (SStep.field "hi").hasTag (.field 1)

abbrev Paired := HeaderPaths.Steps cx OwnFixture.cells (fun _ => none)

example : Paired T.pair [.place (.field "hi")] [.field 1] :=
  .field rfl .nil

example : ¬ Paired T.pair [.place (.field "hi")] [.field 0] := by
  intro h
  have bad : some (1 : Nat) = some 0 := HeaderPaths.Steps.fieldNumber h
  cases bad

example : Paired T.insn [.place (.payload "Branch" "t")] [.payload 1 0] :=
  .payload rfl rfl rfl .nil

example : ¬ Paired T.insn [.place (.payload "Branch" "t")] [.payload 0 0] := by
  intro h
  have bad : some (1 : Nat) = some 0 := HeaderPaths.Steps.variantNumber h
  cases bad

end Fields

/-! ## Two reads of one length -/

/-- A second test of `r^.len` in the body. The head's bound and this one read
one length, each through a selection of its own. -/
def tested : Cx :=
  let (st, m) := (head true).valuesFor ["r"]
  let st := st.addFact "tested" [] (.rel (.cmp .le (n ((m.length "r").getD "")) (lit 5))) .branch
  st

#guard tested.WellFormed
#guard ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (len (deref "r")) (lit 5))) none)
#guard ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (n "hi") (len (deref "r")))) none)
#guard !ObligationProblem.derives tested (.holds .localInvariant 0 (.rel (.cmp .le (len (deref "r")) (lit 4))) none)
#guard answer tested (.leLen 5 range)

-- The invariant's range read is defined by the reference, and a read of a
-- name that holds no range is not.
#guard ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "r"))
#guard !ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "hi"))
#guard !ObligationProblem.derives entering (.defined .headerInvariant 0 (deref "absent"))

end HeaderIdentity

namespace HeaderIdentity
open Kernel RelProbe StateProbe StateCounter

/-! ## The index above a saved tail stays paired on return. -/
namespace Opened

def savedLoc : HeaderLoc := { root, steps := [.place (.index "*")], cover := true }
def savedInfo := { info with summaries := [("r", [savedLoc])] }

#guard
  let first := publish seed (visit 0) (val (visit 0) [("state0", data)])
  let second := savedInfo.atArrival seed back (visit 1) first (savedInfo.indexValues back first)
  let st := headerSummaries seed savedInfo
  let i := Element.subscript (root := .state "cell")
  let t := savedInfo.target (headerBases seed savedInfo) "r" savedLoc
  t.capture == .saved savedLoc && t.path.subscripts.length == 1 &&
    summaryAgreement cx seed savedInfo second (visit 1) &&
    identityVal (heads 0) st second (fun _ => 9) i == 1 &&
    identityVal (heads 0) st second (fun _ => 9) i != identityVal (heads 0) published first (fun _ => 9) i &&
    contentIn (evalAll cx second st) (savedInfo.choiceName "r" root) == (visit 1).store.get? (pl "r")

end Opened

-- Keep the actual field in the name even though both steps pass the field tag.
def fieldIndex (f : String) :=
  (Element.loop.indexPath "r" "xs" [.field f, .index "*"]).subscripts

#guard (fieldIndex "lo").length == 1 && fieldIndex "lo" != fieldIndex "hi"

#guard
  let a := Fields.visit "x" 0
  let b := Fields.visit "y" 1
  let first := Fields.info.withSummaries Fields.seed a (val a [])
  let second := Fields.info.withSummaries Fields.back b first
  let old := Fields.info.choiceName "r" "x"
  let new := Fields.info.choiceName "r" "y"
  let wrong := second.supply [(old, b.store.get? (pl "r")), (new, none)]
  first.own old == a.store.get? (pl "r") && second.own new == b.store.get? (pl "r") &&
    (second.own old).isNone && !summaryAgreement cx Fields.seed Fields.info wrong b

/-! ## A ring and a captured range give different orders. -/
def layoutCheck : Bool :=
  let p := pl "xs"
  let s := storeOf [("xs", .owned (OwnFixture.storage 2 2 1 [some (u 2), some (u 3)]))]
  let atSlot := fun i => p.below [Layout.slots, i]
  let ring := StepR.index "Ring<u64>" 0
  let array := StepR.index "Array<u64>" 0
  let elems := Sel.elems p.run [atSlot 1, atSlot 0]
  let atIndex := fun i => formationStep OwnFixture.cells (fun _ => i) s
  let typed := fun step => RowEdit.slotBase OwnFixture.cells s (fun _ => some "Ring<u64>") (.one p) step
  let single := fun (z : Option Sel) => z.map (·.capture [])
  single (atIndex 1 (.one p) ring) == some (.ref (atSlot 0)) &&
    single (atIndex 1 (.one p) array) == some (.ref (atSlot 1)) && typed ring && !typed array &&
    (atIndex 2 (.one p) ring).isNone && single (atIndex 0 elems array) == some (.ref (atSlot 1)) &&
    (atIndex 2 elems array).isNone

#guard layoutCheck

-- A vacant final field still has a place. It cannot supply a further part.
#guard
  let pair := Owned.agg false 0 (Parts.ofList [some (u 1), none])
  let s := storeOf [("x", .owned pair)]
  let atPath := selectedPlace cx s (fun _ => none) T.pair (.ref (pl "x"))
  atPath [.field "hi"] == some ((pl "x").below [1]) && (atPath [.field "hi", .field "lo"]).isNone

/-! ## A path through an inner backedge contributes to the outer summary.
The inner continuation is numbered after the outer one (#2283). -/
namespace Outer
open OwnFixture (nd B at_)

def nested : Body String :=
  { locals := [("xs", "Array<u64>", .own), ("y", "u64", .own), ("r", "u64", .ref),
      ("i", "u64", .own), ("more", "bool", .own)]
    syms := [(7, "i")]
    nodes := [
      nd [.init "xs" (.leaf (OwnFixture.lit (.fullArray [u 2, u 3]))),
          .init "y" (.leaf (OwnFixture.lit (u 4))), .init "i" (.leaf (OwnFixture.lit (u 0))),
          .init "more" (.leaf (OwnFixture.lit (.int 1 false 1))), .formRef "r" (B "y")] [1],
      nd [] [2], nd [.branch (B "more")] [3, 4], nd [.scopeExit []] [] (some 1),
      nd [.formRef "r" (at_ "xs" [.index "Array<u64>" 7])] [5], nd [.scopeExit []] [] (some 2)] }

def outerPath := (at_ "xs" [.index "Array<u64>" 7]).atHeader 1 "r"

#guard
  let pass := analyzeBody OwnFixture.cells (fun _ _ => true) nested
  pass.converged && ((pass.pass.ins[1]?).bind id).any fun a =>
    a.holders.any fun g => g.name == "r" && HeaderPaths.required (reboundAt nested 1) g &&
      g.targets.contains (.path outerPath) && g.targets.contains (.path (B "y"))

end Outer
end HeaderIdentity
