import Fixtures.OwnershipCounterexamples

/-!
# Tests of references to a storage's measures [TYPE-2, REF-1, MSR-1]

The reference is the draft: a measure is never the target of an assignment
nor an argument at a parameter whose row writes it (TYPE-2, condition 3; the
measures' section of WIN-1), a loop head's description retains every readonly
restriction crossed at formation (REF-1), and a reference to a measure is read
as any other reference is. Each program that only reads one is to be accepted,
to meet every premise, to realize every step and to agree at every machine;
each that writes through one is to be refused by TYPE-2 at the node of the
write and nowhere else. The forms here are those `Fixtures/MeasureReferences.lean`
does not hold: a self-tail call, an update and a second parameter that take the
reference, an alias, a storage below a field, an element, a payload, a shared
object or a constant, a storage the holder's own function changes, a loop with
a measure on one side only, and a write inside the loop.
-/

namespace MeasureReferencesTesting

open Kernel OwnFixture OwnCounter

def window : Ev T := .init "w" (.leaf (lit (full [u 1, u 2])))
def ring : Ev T := .init "w" (.leaf (lit (storage 2 2 1 [some (u 1), some (u 2)])))
def seven : Ev T := .init "x" (.leaf (lit (u 7)))
def more (b : Bool) : Ev T := .init "more" (.leaf (lit (bool b)))
def length : RPlace T := at_ "w" [.measure Layout.len]
def capacity : RPlace T := at_ "w" [.measure Layout.cap]
def head : RPlace T := at_ "w" [.measure Layout.head]
def slot (t : T) : RPlace T := at_ "w" [.index t 0]
def writeR : Ev T := .assign (via "r") (.leaf (lit (u 1)))
def readR : Ev T := .read (via "r")

/-- What a program is judged and run to be: its rejections, the premises it
misses, whether its nodes are formed and its consumed arguments apart, its
exit and its first findings. -/
def outcome (L : Lowered) : List String × List String × Bool × Option Nat × List Finding :=
  let r := checkRun L
  (rejectionsOf L, premisesMissed L, programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog,
    r.exit, r.findings.take 3)

/-- Fails unless the program is accepted and covered to its end. -/
def expectCovered (what : String) (L : Lowered) : IO Unit :=
  expectEq what (outcome L) ([], [], true, some 0, [])

/-- Fails unless TYPE-2 at node `n` is the one rejection of a formed program. -/
def expectWritten (what : String) (n : Nat) (L : Lowered) : IO Unit :=
  expectEq what (rejectionsOf L, programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog)
    ([s!"TYPE-2 at node {n}"], true)

/-- `main` with a storage `w` of type `t`, `x` = 7 and references `r` and `s`,
running `rows` one node each. -/
def mainOf (t : T) (start : Ev T) (rows : List (List (Ev T))) (others : List (Body T) := [])
    (facts : List (Nat × Query T) := []) : Lowered :=
  let n := rows.length
  { prog := { locals := [("w", t, .own), ("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref),
                ("s", "u64", .ref)],
              nodes := [nd [start, seven] [1]] ++
                ((List.range n).zip rows).map (fun (i, evs) => nd evs [i + 2]) ++
                [nd [.scopeExit [["w", "x", "y", "r", "s"]]] [n + 2], nd [retStatus 0] []] } :: others,
    facts }

/-- Reads its parameter. -/
def reader : Body T :=
  { params := [("p", "u64", .ref)], row := [rowReads "p"],
    nodes := [nd [.read (via "p"), .scopeExit []] [1], nd [retUnit] []] }

/-- Writes `p` and reads `q`. -/
def writesReads : Body T :=
  { params := [("p", "u64", .ref), ("q", "u64", .ref)], row := [rowWrites "p", rowReads "q"],
    nodes := [nd [.read (via "q")] [1], nd [.assign (via "p") (.leaf (lit (u 9))), .scopeExit []] [2],
      nd [retUnit] []] }

/-- Returns `old`, and reads `p`, or writes it. -/
def updater (writes : Bool) : Body T :=
  { params := [("old", "u64", .own), ("p", "u64", .ref)], result := some "u64",
    row := [if writes then rowWrites "p" else rowReads "p"],
    nodes := [nd [if writes then .assign (via "p") (.leaf (lit (u 9))) else .read (via "p"), .scopeExit []] [1],
      nd [.ret (some (.leaf (bare (B "old")))) none] []] }

/-! ## Self-tail calls -/

/-- `f(true, &w, first)`, where `f(more, p, q)` reads `q^`, or writes it, and
calls itself in tail position with `next` for `q`. -/
def tail (first next : RPlace T) (writes : Bool := false) (named : Bool := false) : Lowered :=
  let exit : Ev T := .scopeExit [["more", "p", "q", "r"]]
  let wr := fun (p : RPlace T) => if writes then [p] else []
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [ring, seven] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "w"), .ref first] (wr first) none false] [2],
        nd [.scopeExit [["w", "x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Ring<u64>", .ref), ("q", "u64", .ref)],
      locals := [("r", "u64", .ref)],
      row := [rowReads "p", if writes then rowWrites "q" else rowReads "q"],
      nodes := [
        nd (if writes then [.assign (via "q") (.leaf (lit (u 1))), .scopeExit []] else [.read (via "q")]) [1],
        nd [.branch (B "more")] [2, 5],
        nd (if named then [.formRef "r" next] else []) [3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "p"), .ref (if named then via "r" else next)]
          (wr next) none true, exit] [4],
        nd [.transfer 1 3] [],
        nd [exit] [6],
        nd [retUnit] []] }] }

def belowP : RPlace T := via "p" [.measure Layout.len]

#eval expectCovered "a self-tail call passes its measure reference on" (tail length (via "q"))
#eval expectCovered "a self-tail call forms the measure reference below its parameter" (tail length belowP)
#eval expectCovered "a self-tail call takes a variable that names the measure" (tail length belowP (named := true))
#eval expectCovered "a self-tail call goes from an ordinary place to a measure" (tail (B "x") belowP)
#eval expectWritten "a self-tail call passes a measure at a parameter it writes" 3 (tail (B "x") belowP true)

/-! ## Calls and updates -/

#eval expectCovered "a measure at the parameter that is read, an ordinary place at the one that is written"
  (mainOf "Slots<u64>" window [[.call 1 [.ref (B "x"), .ref length] [B "x"] none false]] [writesReads])
#eval expectWritten "a measure at the parameter that is written, an ordinary place at the one that is read" 1
  (mainOf "Slots<u64>" window [[.call 1 [.ref length, .ref (B "x")] [length] none false]] [writesReads])
#eval expectCovered "an update of a local that reads a measure"
  (mainOf "Slots<u64>" window [[.formRef "r" length], [.update (B "x") 1 [.ref (via "r")] []], [readR]] [updater false])
#eval expectCovered "an update of an element that reads the length of its window"
  (mainOf "Slots<u64>" window [[.update (slot "Slots<u64>") 1 [.ref length] []]] [updater false]
    [(0, .ltLen 0 (B "w"))])
#eval expectWritten "an update whose callee writes its reference argument" 1
  (mainOf "Slots<u64>" window [[.update (B "x") 1 [.ref length] [length]]] [updater true])

/-! ## Aliases -/

#eval expectCovered "an alias of a measure reference, read by a callee"
  (mainOf "Slots<u64>" window [[.formRef "s" length], [.formRef "r" (via "s")], [.formRef "s" (B "x")],
    [.call 1 [.ref (via "r")] [] none false], [.assign (via "s") (.leaf (lit (u 3))), .scopeExit []]] [reader])
#eval expectWritten "a write through an alias of a measure reference" 3
  (mainOf "Slots<u64>" window [[.formRef "s" capacity], [.formRef "r" (via "s")], [writeR]])
#eval expectWritten "an exchange whose first operand is a measure reference" 2
  (mainOf "Slots<u64>" window [[.formRef "r" capacity], [.swap (via "r") (B "x")]])

/-! ## The storage changes beside the reference -/

#eval expectCovered "an element is written through another reference"
  (mainOf "Ring<u64>" ring [[.formRef "r" length], [.formRef "s" (slot "Ring<u64>")],
    [.assign (via "s") (.leaf (lit (u 5))), .scopeExit []], [readR]] [] [(0, .ltLen 0 (B "w"))])
#eval expectCovered "the storage is replaced and the reference formed again"
  (mainOf "Slots<u64>" window [[.formRef "r" length], [readR],
    [.assign (B "w") (.leaf (lit (full [u 4]))), .scopeExit []], [.formRef "r" length], [readR]])
#eval expectEq "the storage is replaced and the old reference read"
  (rejectionsOf (mainOf "Slots<u64>" window [[.formRef "r" length],
    [.assign (B "w") (.leaf (lit (full [u 4])))], [readR]])) ["REF-2 at node 3"]

/-- `f(&w)`, where `f` writes its parameter: it holds `r = &p^.len` across an
end take, reads it, passes it to a reader and then runs `last`. -/
def takesBelow (last : Ev T) : Lowered :=
  mainOf "Ring<u64>" ring [[.call 1 [.ref (B "w")] [B "w"] none false]]
    [{ params := [("p", "Ring<u64>", .ref)], locals := [("r", "u64", .ref), ("t", "u64", .own)],
       row := [rowWrites "p"],
       nodes := [
         nd [.formRef "r" belowP] [1],
         nd [.pop (via "p") "t"] [2],
         nd [readR] [3],
         nd [.call 2 [.ref (via "r")] [] none false] [4],
         nd [last] [5],
         nd [.scopeExit [["r", "t"]]] [6],
         nd [retUnit] []] }, reader]

#eval expectCovered "below a parameter that is written, across an end take" (takesBelow readR)
#eval expectWritten "a write through a reference below a parameter that is written" 4 (takesBelow writeR)
#eval expectWritten "a write of a measure below a parameter that is written" 4
  (takesBelow (.assign belowP (.leaf (lit (u 1)))))

/-! ## Where the storage lies -/

/-- `main` holds `b` of type `t`, binds `r` to a length and runs `evs`. -/
def lies (t : T) (v : Owned) (steps : List (StepR T)) (evs : List (Ev T)) (facts : List (Nat × Query T) := []) :
    Lowered :=
  { prog := [{ locals := [("b", t, .own), ("t", "u64", .own), ("r", "u64", .ref)],
               nodes := [nd [.init "b" (.leaf (lit v))] [1],
                 nd [.formRef "r" (at_ "b" (steps ++ [.measure Layout.len]))] [2],
                 nd evs [3], nd [readR] [4],
                 nd [.scopeExit [["b", "t", "r"]]] [5], nd [retStatus 0] []] }], facts }

def shelf : Owned := strct [full [u 1, u 2]]
def nest : Owned := storage 1 1 0 [some (full [u 1, u 2])]
def choice : Owned := .agg false 0 (Parts.ofList [some (full [u 1, u 2])])
def nestFacts : List (Nat × Query T) := [(0, .ltLen 0 (B "b"))]
def choiceFacts : List (Nat × Query T) := [(0, .variant (B "b") 0)]

#eval expectCovered "a storage in a field, across its end take"
  (lies "Shelf" shelf [.field 0] [.pop (at_ "b" [.field 0]) "t"])
#eval expectCovered "a storage in an element"
  (lies "Ring<Slots<u64>>" nest [.index "Ring<Slots<u64>>" 0] [readR] nestFacts)
#eval expectCovered "a storage in a payload" (lies "SlotChoice" choice [.payload 0 0] [readR] choiceFacts)
#eval expectCovered "an array" (lies "Array<u64>" (full [u 1, u 2]) [] [readR])
#eval expectWritten "a write, the storage in an element" 2
  (lies "Ring<Slots<u64>>" nest [.index "Ring<Slots<u64>>" 0] [writeR] nestFacts)
#eval expectWritten "a write, the storage in a payload" 2 (lies "SlotChoice" choice [.payload 0 0] [writeR] choiceFacts)

/-- `r` names the length of the constant `K` and is read here and by a callee. -/
def ofConstant : Lowered :=
  { prog := [{ consts := [("K", "Array<u64>")], locals := [("r", "u64", .ref)],
               nodes := [nd [.formRef "r" ⟨.constant "K", [.measure Layout.len]⟩] [1], nd [readR] [2],
                 nd [.call 1 [.ref (via "r")] [] none false] [3], nd [.scopeExit [["r"]]] [4],
                 nd [retStatus 0] []] }, reader],
    consts := [("K", full [u 1, u 2])] }

#eval expectCovered "a constant" ofConstant

/-- An atomic statement over a shared window binds `r = &v^.len`, runs `e`,
and takes the last element before it reads `r^` again. -/
def ofState (e : Ev T) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref), ("r", "u64", .ref), ("t", "u64", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.formRef "r" (via "v" [.measure Layout.len])] [3],
        nd [e] [4],
        nd [.pop (via "v") "t"] [5],
        nd [readR] [6],
        nd [.atomicEnd "v"] [7],
        nd [.scopeExit [["v"]]] [8],
        nd [.scopeExit [["h", "r", "t"]]] [9],
        nd [retStatus 0] []] }, reader] }

#eval expectCovered "a shared object's window" (ofState (.call 1 [.ref (via "r")] [] none false))
#eval expectWritten "a write, the storage a shared object's window" 3 (ofState writeR)

/-! ## Loops -/

/-- `r = &first`; a loop that runs `body` twice at most; then `last`. The
loop's body is node 4 and `last` node 6. -/
def looped (first : RPlace T) (body : List (Ev T)) (last : Ev T) : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own), ("more", "bool", .own), ("r", "u64", .ref),
        ("s", "u64", .ref)],
      nodes := [
        nd [ring, seven, more true] [1],
        nd [.formRef "r" first] [2],
        nd [.formRef "s" (B "x")] [3],
        nd [.branch (B "more")] [4, 6],
        nd body [5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [last] [7],
        nd [.scopeExit [["w", "x", "more", "r", "s"]]] [8],
        nd [retStatus 0] []] }, reader],
    facts := [(0, .ltLen 0 (B "w"))] }

def element : RPlace T := slot "Ring<u64>"

-- The head's cover stands for one measure, on either side of the join.
#guard coveredAt (looped element [.formRef "r" length] readR) 0 6 "r"
#eval expectCovered "an element, then a measure in the loop, read" (looped element [.formRef "r" length] readR)
#eval expectCovered "a measure, then an element in the loop, read" (looped length [.formRef "r" element] readR)
#eval expectCovered "a loop's description passed to a reader"
  (looped length [.formRef "r" head] (.call 1 [.ref (via "r")] [] none false))
#eval expectWritten "an element, then a measure in the loop, written" 6 (looped element [.formRef "r" length] writeR)
#eval expectWritten "a measure, then an element in the loop, written" 6 (looped length [.formRef "r" element] writeR)
#eval expectWritten "a write in the loop before the measure is bound for the next round" 4
  (looped (B "x") [writeR, .formRef "r" length] readR)
#eval expectWritten "a write through an alias formed from a loop's description" 6
  (let L := looped length [.formRef "r" head] (.assign (via "s") (.leaf (lit (u 1))));
   { L with prog := L.prog.map fun b =>
      { b with nodes := b.nodes.map fun n =>
          if n.succ == [7] then { n with evs := .formRef "s" (via "r") :: n.evs } else n } })
-- The restriction is of the description, not of the variable: a rebinding in
-- the loop ends it, though the head's cover has it.
#eval expectCovered "rebound in the loop to an ordinary place, written, and bound to a measure again"
  (looped length [.formRef "r" (B "x"), writeR, .formRef "r" head, .scopeExit []] readR)
#eval expectCovered "rebound after the loop to an element and written"
  (let L := looped length [.formRef "r" head] writeR;
   { L with prog := L.prog.map fun b =>
      { b with nodes := b.nodes.map fun n =>
          if n.succ == [7] then { n with evs := .formRef "r" element :: n.evs ++ [.scopeExit []] } else n } })

/-- `f(&w, q)`: `r = &q^`, a loop that binds `r = &p^.head`, then `r^` read. -/
def loopedParam (q : RPlace T) : Lowered :=
  mainOf "Ring<u64>" ring [[.call 1 [.ref (B "w"), .ref q] [] none false]]
    [{ params := [("p", "Ring<u64>", .ref), ("q", "u64", .ref)], locals := [("r", "u64", .ref), ("more", "bool", .own)],
       row := [rowReads "p", rowReads "q"],
       nodes := [
         nd [more true] [1],
         nd [.formRef "r" (via "q")] [2],
         nd [readR, .branch (B "more")] [3, 5],
         nd [.formRef "r" (via "p" [.measure Layout.head])] [4],
         nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
         nd [readR] [6],
         nd [.scopeExit [["more", "r"]]] [7],
         nd [retUnit] []] }]

#eval expectCovered "a loop over two parameters, one passed an ordinary place" (loopedParam (B "x"))
#eval expectCovered "a loop over two parameters, one passed a measure" (loopedParam length)

end MeasureReferencesTesting
