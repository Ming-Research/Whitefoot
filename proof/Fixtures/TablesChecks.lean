import Whitefoot.SyntaxProof.TablesCert

/-!
# Checks of the grammar's table certificate

Each deletion clears one bit required by a production of GRAM-2 or GRAM-5.
The arm checks use a single decision so that a conflict has just one cause.
-/

namespace TablesChecks

open Kernel Kernel.TablesProof

def firstOK (xs : List Nat) : Bool :=
  checkFirst nLaLit namesLit.length rulesNats xs

def followOK (xs : List Nat) : Bool :=
  checkFollow nLaLit namesLit.length rulesNats firstNats xs startsLit

def armsOK (rules extra : List Nat) : Bool :=
  checkArms nLaLit rules firstNats followNats overlapLit extra

#guard firstOK firstNats
#guard followOK followNats
#guard armsOK rulesNats extraNats

/-- Clear bit `k` of a mask in the three-number encoding of a set. -/
def clearBit (xs : List Nat) (name : String) (field k : Nat) : List Nat :=
  let i := 3 * ntIndex name + field
  let mask := xs.getD i 0
  xs.set i (mask - (mask &&& bit k))

def lit : Nat := termIndex .literal
def unitAtom : Nat := termIndex (.fixed "unit")
def pairBit (i j : Nat) : Nat := nLaLit * i + j

-- atom := literal | …   and   heap_decl := "program" "no_heap" ";"
#guard !firstOK (clearBit firstNats "atom" 1 lit)
#guard !firstOK (clearBit firstNats "heap_decl" 2
  (pairBit (termIndex (.fixed "program")) (termIndex (.fixed "no_heap"))))

-- program := item* permits the last item to be followed by SOURCE_END twice.
#guard !followOK (clearBit followNats "item" 2 (pairBit eofIndex eofIndex))
#guard !followOK (clearBit followNats "program" 2 (pairBit eofIndex eofIndex))

/-- The two alternatives have the same left side and the same continuation. -/
def twoArms (i j : Nat) : List Nat :=
  let a := ntIndex "program"
  encodeRules [(a, [.t i]), (a, [.t j])]

#guard armsOK (twoArms unitAtom (termIndex (.fixed "program"))) extraNats
#guard !armsOK (twoArms unitAtom unitAtom) extraNats
#guard !armsOK (twoArms unitAtom lit) extraNats
#guard !armsOK (encodeRules [(0, [.t lit, .t unitAtom]), (0, [.t lit, .t lit])]) extraNats

-- Drop only the directed overlap from "unit" to literal. The actual grammar
-- has disjoint arms, so only the comparison with the masks can reject it.
def missingPair : List Nat :=
  (flatPairs extraNats).flatMap fun p => if p == (unitAtom, lit) then [] else [p.1, p.2]

#guard !armsOK rulesNats missingPair

-- With no rules the only failing condition is the range of the mask.
#guard !checkFirst nLaLit 1 [] [0, bit nLaLit, 0]
#guard !checkFirst nLaLit 1 [] [0, 0, bit (nLaLit * nLaLit)]

-- A terminal cannot be SOURCE_END. A nonterminal index must name a set.
#guard !checkFirst 2 1 (encodeRules [(0, [.t 1])]) [0, 2, 0]
#guard !checkFirst 2 1 (encodeRules [(0, [.n 1])]) [0, 0, 0]
#guard !checkFirst 2 1 [] [0, 0]
#guard !checkFollow 2 1 [] [0, 0, 0] [0, 0, 0, 0] []

end TablesChecks

set_option Elab.async false

open Lean Elab Command

elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logError m!"{tag.getId} took {stop - start} ms"

run_cmd do
  let cpu ← IO.FS.readFile "/proc/cpuinfo"
  logError m!"{(cpu.splitOn "\n").find? (·.startsWith "model name")}"

namespace Kernel.TablesProof

def runsK : List (Nat × List Nat) → Nat → Bool
  | [], _ => true
  | r :: rs, last => last ≤ r.1 && runsK rs r.1

def byRunsK (w cm : Nat) (extra : List (Nat × Nat)) (first follow : List PSet) :
    List (Nat × List Nat) → Nat → List Nat → Bool
  | [], _, _ => true
  | r :: rs, cur, prev =>
    seqK w first r.2 fun s => getK follow r.1 fun fa => forceNat (s.cat fa).two fun x =>
      forceNat (widenP w cm extra x) fun xw =>
        if cur == r.1 + 1 then
          prev.all (fun p => p &&& xw == 0) && byRunsK w cm extra first follow rs cur (x :: prev)
        else byRunsK w cm extra first follow rs (r.1 + 1) [x]

def checkRuns (w : Nat) (rulesL firstL followL ov extraL : List Nat) : Bool :=
  forceNat w fun w => forceNat (colMaskGo w w 0) fun cm =>
    rulesK rulesL.length rulesL fun rules => unpackK w firstL fun first => unpackK w followL fun follow =>
      extraL.all (fun i => decide (i < w)) && ovK (flatPairs extraL) 0 ov &&
        runsK rules 0 && byRunsK w cm (flatPairs extraL) first follow rules 0 []

set_option maxHeartbeats 4000000

#ms first in
theorem timedFirst : checkFirst nLaLit namesLit.length rulesNats firstNats = true := by decide +kernel

#ms follow in
theorem timedFollow : checkFollow nLaLit namesLit.length rulesNats firstNats followNats startsLit = true := by
  decide +kernel

#ms runs in
theorem timedRuns : checkRuns nLaLit rulesNats firstNats followNats overlapLit extraNats = true := by
  decide +kernel

#ms allPairs in
theorem timedPairs : checkArms nLaLit rulesNats firstNats followNats overlapLit extraNats = true := by
  decide +kernel

end Kernel.TablesProof

open TablesChecks
#guard firstOK (clearBit Kernel.firstNats "atom" 1 lit)
