import Lean
import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that the literal `FIRST_2` table is closed

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The literal `FIRST_2` table is closed under every lowered rule, and the
rules' symbols and the table's strings are in range. -/
theorem firstChecked : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

end Kernel.TablesProof

set_option Elab.async false
set_option maxHeartbeats 4000000

open Lean Elab Command

elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logInfo m!"{tag.getId} took {stop - start} ms"

namespace Kernel.TablesProof

def getDrop {α : Type} (xs : List PSet) (i : Nat) (k : PSet → α) : α :=
  match xs.drop i with
  | [] => k PSet.none
  | p :: _ => k p

def skipEight {α : Type} : Nat → List PSet → (List PSet → α) → α
  | 0, xs, k => k xs
  | n+1, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs, k => skipEight n xs k
  | _, _, k => k []

def getEight {α : Type} (xs : List PSet) (i : Nat) (k : PSet → α) : α :=
  skipEight (i / 8) xs fun ys => getK ys (i % 8) k

def skipK {α : Type} : Nat → List PSet → (List PSet → α) → α
  | 0, xs, k => k xs
  | _+1, [], k => k []
  | n+1, _ :: xs, k => skipK n xs k

def indexK {α : Type} : Nat → List PSet → (List (List PSet) → α) → α
  | 0, _, k => k []
  | n+1, xs, k => skipK 16 xs fun ys => indexK n ys fun ix => k (xs :: ix)

def pickK {α : Type} : List (List PSet) → Nat → (List PSet → α) → α
  | [], _, k => k []
  | xs :: _, 0, k => k xs
  | _ :: ix, i+1, k => pickK ix i k

def getIndex {α : Type} (ix : List (List PSet)) (i : Nat) (k : PSet → α) : α :=
  pickK ix (i / 16) fun ys => getK ys (i % 16) k

#ms walk in
theorem timedWalk : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

def symKDrop {α : Type} (w : Nat) (tbl : List PSet) (s : Nat) (k : PSet → α) : α :=
  if s % 2 == 0 then forceP (PSet.single w (s / 2)) k else getDrop tbl (s / 2) k

def seqKDrop {α : Type} (w : Nat) (tbl : List PSet) : List Nat → (PSet → α) → α
  | [], k => k PSet.epsilon
  | s :: rest, k => seqKDrop w tbl rest fun g => symKDrop w tbl s fun f => forceP (f.cat g) k

def firstRulesKDrop (w : Nat) (first : List PSet) : List (Nat × List Nat) → Bool
  | [] => true
  | r :: rs => (seqKDrop w first r.2 fun s => getDrop first r.1 fun t => subP s t) && firstRulesKDrop w first rs

def checkFirstDrop (w nNt : Nat) (rulesL firstL fa : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => unpackK firstL fa fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && firstRulesKDrop w first rules

#ms lookupDrop in
theorem timedDrop : checkFirstDrop nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

def symKEight {α : Type} (w : Nat) (tbl : List PSet) (s : Nat) (k : PSet → α) : α :=
  if s % 2 == 0 then forceP (PSet.single w (s / 2)) k else getEight tbl (s / 2) k

def seqKEight {α : Type} (w : Nat) (tbl : List PSet) : List Nat → (PSet → α) → α
  | [], k => k PSet.epsilon
  | s :: rest, k => seqKEight w tbl rest fun g => symKEight w tbl s fun f => forceP (f.cat g) k

def firstRulesKEight (w : Nat) (first : List PSet) : List (Nat × List Nat) → Bool
  | [] => true
  | r :: rs => (seqKEight w first r.2 fun s => getEight first r.1 fun t => subP s t) && firstRulesKEight w first rs

def checkFirstEight (w nNt : Nat) (rulesL firstL fa : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => unpackK firstL fa fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && firstRulesKEight w first rules

#ms lookupEight in
theorem timedEight : checkFirstEight nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

def symKIndex {α : Type} (w : Nat) (tbl : List (List PSet)) (s : Nat) (k : PSet → α) : α :=
  if s % 2 == 0 then forceP (PSet.single w (s / 2)) k else getIndex tbl (s / 2) k

def seqKIndex {α : Type} (w : Nat) (tbl : List (List PSet)) : List Nat → (PSet → α) → α
  | [], k => k PSet.epsilon
  | s :: rest, k => seqKIndex w tbl rest fun g => symKIndex w tbl s fun f => forceP (f.cat g) k

def firstRulesKIndex (w : Nat) (first : List (List PSet)) : List (Nat × List Nat) → Bool
  | [] => true
  | r :: rs => (seqKIndex w first r.2 fun s => getIndex first r.1 fun t => subP s t) && firstRulesKIndex w first rs

def checkFirstIndex (w nNt : Nat) (rulesL firstL fa : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => unpackK firstL fa fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && (indexK (first.length / 16 + 1) first fun ix => firstRulesKIndex w ix rules)

#ms lookupIndex in
theorem timedIndex : checkFirstIndex nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

end Kernel.TablesProof
