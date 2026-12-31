module

public import Whitefoot.Walk
public import Whitefoot.Forget

/-!
# The distinct machines of an execution, level by level

A walk of every interleaving (`Walk.lean`) takes a machine once for each
order of steps that leads to it. The check here takes each distinct machine
once, its trace reduced to its external history and its strands' counts of
steps reset (`Machine.forget`): level `n` holds the distinct machines `n`
steps of strands lead to from the start, and `levels` tests each of them.
`LevelsProof.lean` carries the test to every machine an execution reaches.

Every machine of a level is as many steps from the start, so a machine is
compared only with those of its own level. Comparing two machines costs the
kernel more than a step does, so an entry carries two numbers and two entries
are compared only where both agree: the steps the root context took on the
way, and `Machine.outline`, read off the store's roots and the strands'
frames. The numbers only save work. Two entries they keep apart are both
kept, so a machine may be kept twice but is never lost.

`fix` puts back in a kept machine the functions its code supplies, and `same`
compares two machines but for those (`MachineKey.lean`). The definitions
import little, since the kernel's process holds every import while it checks
a program.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's programs.
-/

@[expose] public section


namespace Kernel

/-- A small number for a root. -/
def Root.outline : Root → Nat
  | .binding a _ => 1 + 4 * a.1.length + a.2
  | .state o => 32 + o.2
  | .word o => 40 + o.2
  | .frozen o => 48 + o.2
  | .constant _ => 0

variable {C P : Type}

/-- A number read off the order of a machine's roots and the depths of its
strands' frames. -/
def Machine.outline (m : Machine P) : Nat :=
  m.strands.foldl (fun h st => h * 8 + st.frames.length)
    (m.store.roots.foldl (fun h e => h * 64 + e.1.outline) 1)

/-- A machine of a level with the root context's number of steps on the way
to it and its `Machine.outline`. -/
structure LevelEntry (P : Type) where
  rootSteps : Nat
  outline : Nat
  m : Machine P

/-- The entry of machine `m` that `n` steps of the root context lead to. -/
def LevelEntry.of (n : Nat) (m : Machine P) : LevelEntry P :=
  { rootSteps := n, outline := m.outline, m }

/-- Whether two entries' numbers agree, so that their machines are
compared. -/
def LevelEntry.meets (x y : LevelEntry P) : Bool :=
  Nat.beq x.rootSteps y.rootSteps && Nat.beq x.outline y.outline

section

variable [Code C P]

/-- The entries one step of a strand leads to from `l`. -/
def LevelEntry.next (c : C) (env : Env) (fix : Machine P → Machine P) (l : LevelEntry P) :
    List (LevelEntry P) :=
  (strandSteps c env (fix l.m)).map fun sx =>
    .of (if sx.1.isEmpty then l.rootSteps + 1 else l.rootSteps) sx.2.forget

/-- Add an entry to those kept, unless one whose numbers agree holds a
machine alike. -/
def addDistinct (same : Machine P → Machine P → Bool) (S : List (LevelEntry P)) (x : LevelEntry P) :
    List (LevelEntry P) :=
  if S.any (fun y => y.meets x && same y.m x.m) then S else x :: S

/-- The level after `ls`. -/
def levelAfter (c : C) (env : Env) (fix : Machine P → Machine P) (same : Machine P → Machine P → Bool)
    (ls : List (LevelEntry P)) : List (LevelEntry P) :=
  (ls.flatMap (LevelEntry.next c env fix)).foldl (addDistinct same) []

/-- Whether every machine of the level `ls` and of the levels after it passes
`node`, and one of the first `n` levels after `ls` is empty. -/
def levels (c : C) (env : Env) (node : Machine P → Bool) (fix : Machine P → Machine P)
    (same : Machine P → Machine P → Bool) : Nat → List (LevelEntry P) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, ls => (ls.all fun l => node (fix l.m)) && levels c env node fix same n (levelAfter c env fix same ls)

/-- The first level: the start of `c`. -/
def startLevel (c : C) : List (LevelEntry P) := [.of 0 (Machine.start c).forget]

end

end Kernel
