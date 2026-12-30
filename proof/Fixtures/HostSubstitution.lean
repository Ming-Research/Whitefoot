import Fixtures.ViewsAgree
import Whitefoot.CallProof.Observations

/-! # Comparing the rows at a direct and a renamed occurrence

These are controls for the two substituted views. They do not assert
that a bound call has passed the source reader. -/

namespace HostSubstitution

open Kernel OwnFixture ViewsFixture
open Probe.Calls (ent Clause)

private def answers : OverlapAt T :=
  { tc := cells, pr := fun _ => false, opened := []
    resolve := fun p => if p.steps.isEmpty then some (.path ⟨p.root, []⟩) else none }

private def host (update : Bool) : Body T :=
  { params := (if update then [("old", "u64", .own)] else []) ++
      [("destination", "u64", .ref), ("source", "u64", .ref)]
    row := [rowWrites "destination", rowReads "source"] }

private def boundary (update : Bool) (toName fromName : String) (extra : Bool) : Boundary T Clause :=
  bnd ((if update then [valP "old" "u64"] else []) ++ [refP toName "u64", refP fromName "u64"])
    ([ent .writes toName [], ent .reads fromName []] ++ if extra then [ent .writes fromName []] else [])

private def args : List (Arg T) :=
  [.ref ⟨.refParam "p", []⟩, .ref ⟨.refParam "q", []⟩]

private def actuals (update swap : Bool) : List CallArg :=
  (if update then [litArg] else []) ++
    if swap then [.ref [par "q"], .ref [par "p"]] else [.ref [par "p"], .ref [par "q"]]

private def compareRows (update swap extra : Bool) (off : Nat) (x y : String) : Bool :=
  answers.sameEffects {} off ((boundary update x y extra).cut.substRow (actuals update swap))
    (substRow (host update) args (if update then 1 else 0))

#guard compareRows false false false 0 "destination" "source"
#guard compareRows false false false 0 "to" "from"
#guard compareRows true false false 1 "to" "from"
#guard !compareRows true false false 0 "to" "from"
#guard !compareRows false true false 0 "to" "from"
#guard !compareRows false false true 0 "to" "from"

-- An extra formal write leaves every ownership access accounted for.
-- Only the converse detects the missing write of the second operand.
private def wider := (boundary false "to" "from" true).cut.substRow (actuals false false)
private def sub := substRow (host false) args 0

example : ¬ answers.sameEffects {} 0 wider sub = true := by
  intro same
  have rejected := ViewsProof.effect_has_operand same (e := ⟨1, ⟨true, par "q"⟩, some []⟩) (by decide)
  have noWrite : sub.any (fun a => a.1 == 1 && a.2.1 == .writes) = false := by decide
  obtain ⟨a, mem, arg, kind, _⟩ := rejected
  have hit : sub.any (fun a => a.1 == 1 && a.2.1 == .writes) = true := by
    refine List.any_eq_true.mpr ⟨a, mem, ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr arg.symm, kind.symm⟩
  rw [noWrite] at hit
  cases hit

end HostSubstitution
