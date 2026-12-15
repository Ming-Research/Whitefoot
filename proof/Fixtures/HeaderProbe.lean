import Fixtures.OwnershipCases

/-!
Temporary probe of item 1149's research: what the header identities change.
It reports through one failing `#eval` per line of results, and is deleted
with the experiment.
-/

namespace HeaderProbe

open Kernel OwnFixture

def rej (L : Lowered) : List String :=
  (checkOwnership cells L.pr L.prog).map fun r => s!"{r.rule}@{r.node}"

def found (L : Lowered) : List String :=
  ((checkRun L).findings.map fun (k, w) => s!"{k}@{w}").take 5

def headAt (L : Lowered) (k : Nat) : String :=
  match L.prog[0]? with
  | some b =>
    match ((analyzeBody cells (L.pr 0) b).pass.ins[k]?).bind id with
    | some a => toString (a.holders.map fun h =>
        (h.name, h.invalid.isSome, h.targets.map fun l => (l.known.steps.length, (l.known.steps.flatMap StepR.syms).map toString)))
    | none => "none"
  | none => "none"

def recaptured : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own), ("more", "bool", .own),
        ("again", "bool", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "y" (.leaf (lit (u 0)))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "more" (.leaf (lit (bool true)))] [4],
        nd [.init "again" (.leaf (lit (bool true)))] [5],
        nd [.formRef "r" (B "y")] [6],
        nd [.branch (B "more")] [7, 11],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [8],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [9],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [10],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
        nd [.scopeExit [["x", "y", "i", "more", "again", "r"]]] [12],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

/-- `staleAlias` with the write of `x[j]` and the read of `q^` in the order
`first` gives: `true` the read first. -/
def alias (readFirst : Bool) : Lowered :=
  let write : Node T := nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [11]
  let read : Node T := nd [.read (via "q")] [11]
  { prog := [{
      locals := [("x", "Slots<Box<u64>>", .own), ("y", "Box<u64>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("r", "u64", .ref), ("q", "u64", .ref)],
      syms := [(0, "i"), (1, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [boxed (u 1), boxed (u 2), boxed (u 3)])))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 0))))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "j" (.leaf (lit (u 2)))] [4],
        nd [.init "more" (.leaf (lit (bool true)))] [5],
        nd [.init "again" (.leaf (lit (bool true)))] [6],
        nd [.formRef "r" (at_ "y" [.field 0])] [7],
        nd [.branch (B "more")] [8, 16],
        nd [.formRef "q" (via "r")] [9],
        (if readFirst then { read with succ := [10] } else nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [10]),
        (if readFirst then nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [11] else write),
        (if readFirst then { write with succ := [12] } else { read with succ := [12] }),
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [13],
        nd [.assign (B "j") (.leaf (lit (u 0))), .scopeExit []] [14],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [15],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit [["q"]]] [] (some 7),
        nd [.scopeExit [["x", "y", "i", "j", "more", "again", "r"]]] [17],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "x")), (0, .ltLen 1 (B "x")), (0, .ne 0 1)] }

def say (s : String) : IO Unit := throw (IO.userError s)

#eval say s!"P1 disagreeing={disagreeing} unclean={unclean.length}"
#eval say s!"P2 recaptured rej={rej recaptured} found={found recaptured} exit={(checkRun recaptured).exit}"
#eval say s!"P3 recaptured head6={headAt recaptured 6}"
#eval say s!"P4 alias-writeFirst rej={rej (alias false)} head7={headAt (alias false) 7}"
#eval say s!"P5 alias-readFirst rej={rej (alias true)} found={found (alias true)} exit={(checkRun (alias true)).exit}"

end HeaderProbe
