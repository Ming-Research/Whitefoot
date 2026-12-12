import Whitefoot.SyntaxProof.TablesCert

/-!
# Checks of the grammar's table certificate

Each deletion clears one bit required by a production of GRAM-2 or GRAM-5.
The arm checks use a single decision so that a conflict has just one cause.
-/

namespace TablesChecks

open Kernel Kernel.TablesProof

def firstOK (xs : List Nat) : Bool :=
  checkFirst nLaLit namesLit.length rulesNats xs (helpers nLaLit xs)

def followOK (xs : List Nat) : Bool :=
  checkFollow nLaLit namesLit.length rulesNats firstNats xs startsLit firstAux (helpers nLaLit xs)

def armsOK (rules extra : List Nat) : Bool :=
  checkArms nLaLit rules firstNats followNats overlapLit extra firstAux followAux

#guard firstOK firstNats
#guard followOK followNats
#guard armsOK rulesNats extraNats
#guard verifyAux nLaLit firstNats firstAux firstSupport
#guard verifyAux nLaLit followNats followAux followSupport

-- At width two, the single symbol 1 spreads to bit 2. Pair (0,1)
-- occupies row 0. Each corrupted witness changes just one condition.
#guard verifyAux 2 [0, 2, 2] [4, 1] [1, 1, 1, 0]
#guard !verifyAux 2 [0, 2, 2] [2, 1] [1, 1, 1, 0]
#guard !verifyAux 2 [0, 2, 2] [4, 2] [1, 1, 1, 0]
#guard !verifyAux 2 [0, 2, 2] [4, 0] [1, 1, 0]
#guard !verifyAux 2 [0, 2, 2] [4, 3] [1, 1, 2, 0, 1]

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

-- A change of left side can discard earlier rows only in sorted input.
#guard !armsOK (encodeRules [(0, []), (1, []), (0, [])]) extraNats

-- Drop only the directed overlap from "unit" to literal. The actual grammar
-- has disjoint arms, so only the comparison with the masks can reject it.
def missingPair : List Nat :=
  (flatPairs extraNats).flatMap fun p => if p == (unitAtom, lit) then [] else [p.1, p.2]

#guard !armsOK rulesNats missingPair

-- With no rules the only failing condition is the range of the mask.
#guard !checkFirst nLaLit 1 [] [0, bit nLaLit, 0] [0, 0]
#guard !checkFirst nLaLit 1 [] [0, 0, bit (nLaLit * nLaLit)] [0, 0]

-- A terminal cannot be SOURCE_END. A nonterminal index must name a set.
#guard !checkFirst 2 1 (encodeRules [(0, [.t 1])]) [0, 2, 0] [4, 0]
#guard !checkFirst 2 1 (encodeRules [(0, [.n 1])]) [0, 0, 0] [0, 0]
#guard !checkFirst 2 1 [] [0, 0] []
#guard !checkFollow 2 1 [] [0, 0, 0] [0, 0, 0, 0] [] [0, 0] [0, 0]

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

def denseK {α : Type} (w : Nat) : List Nat → (List PSet → α) → α
  | e :: o :: t :: rest, k => denseK w rest fun ps => forceP (mkPSet w e o t) fun p => k (p :: ps)
  | _, k => k []

def denseFirst (w nNt : Nat) (rulesL firstL : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => denseK w firstL fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && firstRulesK w first rules

set_option maxHeartbeats 4000000

#ms dense in
theorem timedDense : denseFirst nLaLit namesLit.length rulesNats firstNats = true := by decide +kernel

#ms auxFirst in
theorem timedFirstAux : verifyAux nLaLit firstNats firstAux firstSupport = true := by decide +kernel

#ms first in
theorem timedFirst : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by decide +kernel

#ms auxFollow in
theorem timedFollowAux : verifyAux nLaLit followNats followAux followSupport = true := by decide +kernel

#ms follow in
theorem timedFollow :
    checkFollow nLaLit namesLit.length rulesNats firstNats followNats startsLit firstAux followAux = true := by
  decide +kernel

#ms arms in
theorem timedArms :
    checkArms nLaLit rulesNats firstNats followNats overlapLit extraNats firstAux followAux = true := by
  decide +kernel

end Kernel.TablesProof
