import Fixtures.ClauseReadTesting
import Whitefoot.SafetyPremises

/-!
# Testing what a separation certificate's steps read (#2109)

PRF-1 judges the steps of a counted loop's separation certificate for any two
of its iterations, in the loop's state after its endpoints. A binding a step
reads is live there [OWN-17] and a reference it reads through is valid [REF-2],
which at a loop's header takes the entering edge and every edge going round
[REF-1].

`Loops` has programs with their bodies. In each a loop's certificate reads `x`
or reads through `r`, a reference into `x`, and one statement ends what it
reads: before the loop, in its body, or after it. What `InvariantReadsListed`
asks of the symbolic code of the source text is compared with the reads those
rules give, and chapter 7 judges the body with these reads listed.

The conformance cases these stand for are named beside them. They move a box and
clear a window, which the fixtures' own parameters do not read from source, so
the texts here move a struct and write a whole struct instead. `Slot` has the
window by its body alone.

`Certified` has the premise that the certificates acceptance judges are those
the source writes.
-/

namespace CertificateReadTesting

open Kernel OwnFixture
open ClauseReadCounterexamples.InBody (rules ok pair)
open ClauseReadTesting

namespace Loops

/-- What ends the reading: `write` writes the whole of `x`, which ends `r`
[REF-2], and `move` consumes `x`, which ends both [OWN-17, REF-2]. -/
inductive Event where
  | write
  | move
  deriving DecidableEq

/-- Where the event stands. -/
inductive At where
  | before
  | inside
  | after
  deriving DecidableEq

def Event.decls : Event → String
  | .write => DeclaredPlaces.pairDecl
  | .move => "nocopy struct Inner {\n  count: u64;\n}\n\n" ++
      "nocopy struct Outer {\n  inner: Inner;\n  mark: u64;\n}\n\n" ++
      "fn make_outer(first: u64) -> made: Outer pure {\n  let made_inner = Inner(count: first);\n" ++
      "  return Outer(inner: move made_inner, mark: 2_u64);\n}\n\n"

def Event.start : Event → String
  | .write => "Pair(left: 1_u64, right: 2_u64)"
  | .move => "make_outer(first: 1_u64)"

/-- The field `r` refers to. -/
def Event.field : Event → String
  | .write => "right"
  | .move => "mark"

def Event.stmt : Event → String
  | .write => "set x = Pair(left: 3_u64, right: 4_u64);"
  | .move => "let q = move x;"

def text (e : Event) (stands : At) (steps : List String) : String :=
  let stmt := fun (here : At) (idle : String) => if stands = here then e.stmt else s!"let {idle} = 0_u64;"
  DeclaredPlaces.program e.decls ([
    s!"  let x = {e.start};",
    "  let y = 2_u64;",
    s!"  let r = &x.{e.field};",
    "  " ++ stmt .before "k",
    "  for (",
    "    i in 0_u64..2_u64,",
    "    apart(a, b) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {",
    "    " ++ stmt .inside "m",
    "  }",
    "  " ++ stmt .after "n",
    "  let e = y;"])

def x := binderName "x" [0]
def y := binderName "y" [1]
def r := binderName "r" [2]
def i := binderName "i" [4, 0]
/-- The loop's endpoints, each in a binding of its own. -/
def lower := hiddenName "lower" [4]
def upper := hiddenName "upper" [4]

def ps : List (SPos × Nat) :=
  [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([4], 2), ([4, 0, 0], 0), ([4], 3), ([4], leavePhase 1),
    ([5], 0), ([6], 0), ([7], 0)]

def Event.ty : Event → T
  | .write => "Pair"
  | .move => "Outer"

def Event.value : Event → Src T
  | .write => pair 1 2
  | .move => .leaf (lit (strct [strct [u 1], u 2]))

def Event.ev : Event → Ev T
  | .write => .assign (B x) (pair 3 4)
  | .move => .init "q" (.leaf (mv (B x)))

/-- `main`, a node for each point of `ps`. Node 5 is the loop's head. -/
def body (e : Event) (stands : At) : Lowered :=
  let evs := fun (here : At) => if stands = here then [e.ev] else []
  { prog := [{
    locals := [(x, e.ty, .own), (y, "u64", .own), (r, "u64", .ref), (i, "u64", .own), ("c", "bool", .own),
      ("q", e.ty, .own), (lower, "u64", .own), (upper, "u64", .own)],
    nodes := [
      nd [.init x e.value] [1],
      nd [.init y (.leaf (lit (u 2))), .init "c" (.leaf (lit (bool false)))] [2],
      nd [.formRef r (at_ x [.field 1])] [3],
      nd (evs .before) [4],
      nd [.init lower (.leaf (lit (u 0))), .init upper (.leaf (lit (u 2))), .init i (.leaf (lit (u 0)))] [5],
      nd [.branch (B "c")] [6, 8] none (some i),
      nd (evs .inside) [7],
      nd [] [] (some 5),
      nd [.scopeExit [[i, upper, lower]]] [9],
      nd (evs .after) [10],
      nd [] [11],
      nd [.scopeExit [if e = .move ∧ stands ≠ .inside then [x, y, r, "c", "q"] else [x, y, r, "c"]]] [12],
      nd [retStatus 0] []] }] }

/-- A certificate's steps and the bindings they read by the specification's rules, each
with whether it is read through. -/
structure Steps where
  written : List String
  reads : List (String × Bool)

/-- A named step and a comparison, each through `r` alone. -/
def namedThrough : Steps := { written := ["use kept(r^);"], reads := [(r, true)] }
def comparedThrough : Steps := { written := ["use (r^ <= r^);"], reads := [(r, true)] }
/-- The multiplicity is a read of its own [PRF-1]. The two iterations' names
are no bindings, and no step reads the loop's binder. -/
def multiplied : Steps :=
  { written := ["use y times (a + 1_u64 <= b);", "use y times (r^ <= 9_u64);"], reads := [(y, false), (r, true)] }
/-- The same two forms of a read of `x` itself. -/
def namedOwner : Steps := { written := ["use kept(x.mark);"], reads := [(x, false)] }
def comparedOwner : Steps := { written := ["use (x.mark <= x.mark);"], reads := [(x, false)] }

def Steps.places (s : Steps) : List (RPlace T) := s.reads.map fun (b, through) => if through then via b else B b

/-- What the loop itself reads at its header, its endpoints and its counter
[STATE-5]. -/
def own : List (RPlace T) := [B lower, B upper, B i]
def ownAtHead : List (Nat × ClauseRead T) := own.map fun p => (5, { place := p })

/-- The steps' reads listed at the loop's head, and after the node that evaluates its
endpoints. -/
def Steps.atHead (s : Steps) : List (Nat × ClauseRead T) := s.places.map fun p => (5, { place := p })
def Steps.afterEndpoints (L : Lowered) (s : Steps) : List (Nat × ClauseRead T) :=
  s.places.map fun p => (4, { place := p, after := ((L.prog.head?).bind (·.nodes[4]?)).elim 0 (·.evs.length) })

def entering : String := "[4].0>[4].2"
def goingRound : String := "[4].3>[4].2"
def ownAskedOn (edge : String) : List Asked := [lower, upper, i].map fun b => (edge, 0, b, false)

/-- The premise asks for each read on the edge that enters the loop and on the
one that goes round to it. -/
def Steps.askedOn (s : Steps) (edge : String) : List Asked := s.reads.map fun (b, through) => (edge, 0, b, through)

/-- What a program asks for beyond the body's list, which has `reads` and the
loop's own. -/
def missing (e : Event) (stands : At) (s : Steps) (reads : List (Nat × ClauseRead T)) : Option (List Asked) :=
  let L := withReads (body e stands) (reads ++ ownAtHead)
  (DeclaredPlaces.treeOf (text e stands s.written)).map fun tree =>
    unlisted (codeOf tree) (readSource tree).fns (points "main" ps) L.prog

/-- What is wrong with a program whose rejections, with the steps' reads at the
head, are to be `expected`. -/
def wrong (e : Event) (stands : At) (s : Steps) (expected : List (String × Nat)) : List String :=
  let L := body e stands
  differencesOf (text e stands s.written) "main" ps L (s.atHead ++ ownAtHead)
    ([entering, goingRound].flatMap fun edge => s.askedOn edge ++ ownAskedOn edge) ++
  -- The steps' reads are what refuses: without them each body is accepted.
  (let L := withReads L ownAtHead
   if ok L then [] else [s!"refused without the steps' reads: {rules L}"]) ++
  (let found := rules (withReads L (s.atHead ++ ownAtHead))
   if found == expected then [] else [s!"rejections {found} in place of {expected}"]) ++
  -- After the endpoints the reads are judged on the entering edge alone.
  match missing e stands s (s.afterEndpoints L) with
  | none => ["the source does not parse"]
  | some left => if same left (s.askedOn goingRound) then [] else [s!"listed after the endpoints, still asked: {left}"]

-- `own1-neg-apart-use-argument-reads-a-moved-owner`, and
-- `own17-neg-a-certificate-comparison-reads-a-moved-variable` with its twin
-- `own17-pos-a-certificate-comparison-reads-a-variable-moved-later`.
#eval report "a named step reads a moved binding" (wrong .move .before namedOwner [("OWN-17", 5)])
#eval report "a named step reads a binding moved later" (wrong .move .after namedOwner [])
#eval report "a comparison reads a moved binding" (wrong .move .before comparedOwner [("OWN-17", 5)])
#eval report "a comparison reads a binding moved later" (wrong .move .after comparedOwner [])

-- `ref2-neg-apart-use-argument-through-a-moved-owner` and
-- `ref2-pos-apart-use-argument-before-the-owner-moves`;
-- `ref2-neg-a-certificate-comparison-reads-through-a-moved-owner` and
-- `ref2-pos-a-certificate-comparison-reads-through-an-owner-moved-later`.
#eval report "a named step through a moved owner" (wrong .move .before namedThrough [("REF-2", 5)])
#eval report "a named step before the owner moves" (wrong .move .after namedThrough [])
#eval report "a comparison through a moved owner" (wrong .move .before comparedThrough [("REF-2", 5)])
#eval report "a comparison before the owner moves" (wrong .move .after comparedThrough [])

-- A write of the whole struct before the loop.
#eval report "a named step through an ended reference" (wrong .write .before namedThrough [("REF-2", 5)])
#eval report "a comparison through an ended reference" (wrong .write .before comparedThrough [("REF-2", 5)])
#eval report "a multiplied step through an ended reference" (wrong .write .before multiplied [("REF-2", 5)])

-- `ref2-neg-apart-use-argument-through-a-reference-the-body-ends` and
-- `ref2-pos-apart-use-argument-through-a-reference-ended-after-the-loop`;
-- `ref2-neg-a-certificate-comparison-reads-through-a-reference-the-body-ends` and
-- `ref2-pos-a-certificate-comparison-reads-through-a-reference-ended-after-the-loop`.
-- The reference is valid where the loop is entered.
#eval report "a named step, the body ends the reference" (wrong .write .inside namedThrough [("REF-2", 5)])
#eval report "a named step, the reference ends later" (wrong .write .after namedThrough [])
#eval report "a comparison, the body ends the reference" (wrong .write .inside comparedThrough [("REF-2", 5)])
#eval report "a comparison, the reference ends later" (wrong .write .after comparedThrough [])
#eval report "a multiplied step, the body ends the reference" (wrong .write .inside multiplied [("REF-2", 5)])
#eval report "a multiplied step, the reference ends later" (wrong .write .after multiplied [])

-- Listed after the endpoints alone, the body that ends the reference would be
-- accepted: the head is where the edge going round counts.
#guard ok (withReads (body .write .inside) (comparedThrough.afterEndpoints (body .write .inside)))

/-- The certificate as the source writes it. -/
def stepsWritten (s : Steps) : Option (String × String × Nat) := do
  let tree ← DeclaredPlaces.treeOf (text .write .after s.written)
  let f ← (readSource tree).fns.find? (·.name == "main")
  let c ← RelRead.separation (← stmtAt f.body [4]).stmt
  return (c.lower, c.higher, c.steps.length)

#guard [namedThrough, comparedThrough, multiplied].map stepsWritten ==
  [some ("a", "b", 1), some ("a", "b", 1), some ("a", "b", 2)]

end Loops

/-! ## A slot of a window

`ref2-neg-a-certificate-comparison-reads-through-a-cleared-slot` and
`ref2-pos-a-certificate-comparison-reads-through-a-slot-cleared-later`, with an
end take in place of the clear. -/

namespace Slot

def body (early : Bool) (reads : List (ClauseRead T)) : Lowered :=
  let ev := fun (on : Bool) => if on then [Ev.pop (B "w") "t"] else []
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "u64", .ref), ("t", "u64", .own), ("c", "bool", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2]))), .init "c" (.leaf (lit (bool false)))] [1],
        nd [.formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd (ev early) [3],
        { evs := [.branch (B "c")], succ := [4, 5], reads },
        nd [] [] (some 3),
        nd (ev (!early)) [6],
        nd [.scopeExit [["w", "r", "t", "c"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 1 (B "w"))] }

#guard ok (body true [])
#guard rules (body true [{ place := via "r" }]) == [("REF-2", 3)]
#guard ok (body false [{ place := via "r" }])

end Slot

/-! ## The certificates acceptance judges -/

namespace Certified

/-- `use (r^ <= r^);`, the one step the source's certificate has. -/
def written : SeparationCertificate :=
  { lower := "a", higher := "b", steps := [.cmp .le (.deref (.name "r")) (.deref (.name "r"))] }

def stmt : Tree := .node "for_stmt" []

/-- A function whose one statement is a loop. -/
def fn_ : SourceFn := { name := "f", params := [], results := [], body := [stmt] }

def reading : SourceStateParams firstCaseStateSetting :=
  { stateParamsOf firstCaseParams firstCaseSource with separation := fun _ _ => some written }

def loop (steps : List ProofUse) : CertifiedLoop Unit := { iteration := { accesses := [] }, steps, location := "loop" }

theorem statements : statementsOf fn_ = [([0], stmt)] := rfl

/-- The premise holds of a reader that judges the source's own steps. -/
theorem holds_written : CertifiedStepsWritten reading [fn_] [loop written.steps] := by
  intro l hl
  obtain rfl := List.mem_singleton.1 hl
  exact ⟨fn_, List.mem_singleton.2 rfl, ([0], stmt), by rw [statements]; exact List.mem_singleton.2 rfl, written,
    rfl, rfl⟩

/-- It fails of one that judges a step the source does not write, whose reads no
body is asked to list. -/
theorem fails_unwritten :
    ¬ CertifiedStepsWritten reading [fn_] [loop (written.steps ++ [.named "kept" [.deref (.name "s")]])] := by
  intro h
  obtain ⟨_, _, _, _, c, hc, eq⟩ := h _ (List.mem_singleton.2 rfl)
  obtain rfl : written = c := Option.some.inj hc
  exact absurd (congrArg List.length eq) (by decide)

end Certified

end CertificateReadTesting
