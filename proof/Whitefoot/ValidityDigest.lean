module

public import Whitefoot.Interface.Relations

/-!
# What a history keeps for the validity of references (REF-2)

`ReadsTrace` asks a setting's history for two answers about each root: whether
its reference is valid, and the capture of the last range bound to it. A trace
gives both, and it grows with every event. `ValidityDigest` keeps only what
the answers read: one entry for each reference that is still valid and for
each range, whose capture is asked for after the reference has ended.
`ValidityDigest.step` gives it after one event, so a machine whose trace is
dropped can carry it. The entries stand in an order of their roots, so two
executions that bind the same references in different orders keep one digest.

`ValidityDigestProof.lean` proves that a digest answers as its trace does.
-/

@[expose] public section


namespace Kernel

/-- A root as numbers, no two roots alike: the constructor, then a binding's or
an object's identity, each list after its length, then the name. -/
def Root.numbers : Root → List Nat
  | .binding (s, n) x => 0 :: s.length :: (s ++ n :: x.toList.map Char.toNat)
  | .state (s, n) => 1 :: s.length :: (s ++ [n])
  | .constant x => 2 :: x.toList.map Char.toNat
  | .frozen (s, n) => 3 :: s.length :: (s ++ [n])
  | .word (s, n) => 4 :: s.length :: (s ++ [n])

/-- The lexicographic order of two lists of numbers. -/
def numbersBefore : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && numbersBefore as bs)

/-- What a root's last binding recorded, and whether its reference is still
valid [REF-2]. -/
structure LastBinding where
  root : Root
  targets : List Place
  support : RefSupport
  valid : Bool
  deriving DecidableEq

abbrev ValidityDigest := List LastBinding

namespace ValidityDigest

/-- An entry at its root's place among the others. -/
def insert (x : LastBinding) : ValidityDigest → ValidityDigest
  | [] => [x]
  | y :: d => if numbersBefore x.root.numbers y.root.numbers then x :: y :: d else y :: insert x d

/-- Whether an event ends the reference of an entry [REF-2]. -/
def ends (ev : InvEv Place Root) (x : LastBinding) : Bool :=
  x.targets.any (invalidates machineRel ev) || x.support.endedBy ev ||
    (match ev with
     | .scopeEnd rs => rs.contains x.root
     | _ => false)

/-- What an event leaves of an entry, `gone` saying which references it ends:
nothing of a plain reference it ends, and a range's capture. -/
def leave (gone : LastBinding → Bool) (x : LastBinding) : Option LastBinding :=
  if gone x then
    if x.support.base.isSome then some { x with valid := false } else none
  else some x

/-- The digest after an event: a binding replaces its root's entry, the
completion of an atomic statement ends its strand's references into the state
(`completesState`), and any other event ends the references REF-2 says it
does. -/
def step (d : ValidityDigest) (e : Event) : ValidityDigest :=
  match e.kind with
  | .refBind r ts b => insert ⟨r, ts, b, true⟩ (d.filter (·.root != r))
  | .atomicEnd _ => d.filterMap (leave fun x => completesState x.root x.targets x.support e)
  | _ =>
    match invEvOf (fun _ => none) e with
    | none => d
    | some ev => d.filterMap (leave (ends ev))

/-- Whether the reference a root holds is valid. -/
def valid (d : ValidityDigest) (r : Root) : Bool := d.any fun x => x.root == r && x.valid

/-- The base, the ordered elements and the selecting key sets of the last range
bound to a root. -/
def range (d : ValidityDigest) (r : Root) : Option (RunBase × List Place × List Place) := do
  let x ← d.find? (·.root == r)
  let b ← x.support.base
  return (b, x.targets, x.support.selectors)

/-- The digest of a trace. -/
def ofTrace (t : Array Event) : ValidityDigest := t.toList.foldl step []

theorem ofTrace_push (t : Array Event) (e : Event) : ofTrace (t.push e) = step (ofTrace t) e := by
  simp [ofTrace, List.foldl_append]

end ValidityDigest

end Kernel
