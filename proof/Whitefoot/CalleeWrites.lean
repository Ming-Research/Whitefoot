import Whitefoot.ArgumentPaths
import Whitefoot.WrittenPaths

/-!
# What a call's writes are read by [EFF-2, REF-1, WIN-2]

What a callee writes is an entry of its row put on the path of an argument. Two
facts of the machine say where such a path leads in the store the write is made
in. Where the argument's path is a loop header's summary, the summary's current
target lies in storage under the summary's known prefix
(`ArgumentTargetsStoredAt`), as `CoverTargetsStoredAt` says of the paths a call
writes back through.
-/

namespace Kernel

variable {T K C P : Type}

/-- Owed by part L4's frame invariant (#1967), as `CoverTargetsStoredAt` is: at
turn `p`, where the path of a reference argument passed to an activation in use
is a loop header's summary that still has its target (`Loc.targetHeld`), that
target lies in storage under the summary's known prefix (`Loc.targetStored`).
The path is read with the caller's values and references at the call. A
reference is formed of no measure [REF-1], so its target is no length of
selected entries, which alone lies beside the entries. -/
def ArgumentTargetsStoredAt [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (act : ActId) (gn : String) (k : Nat) (gf : Fn T K)
    (gb : BodyView T) (site : CallSite) (paths : List CodePath) (a : CodePath) (l : Loc T),
    BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < p → InUse c env ms p act → AtNode prog r g.point gn k gf gb →
    (gb.node k).callSite? = some site → .ref paths ∈ site.args → a ∈ paths → (r.states gn k).resolve a = some l →
    l.heldAt (r.states gn k).tc (r.val (ms j) g) ((ms j).store.recall (ms p).store g.act) g.act (r.targets (ms j) g) =
      true →
    l.targetHeld (r.states gn k).tc (r.val (ms j) g) ((ms j).store.recall (ms p).store g.act) g.act
      (r.targets (ms j) g) = true →
    l.targetStored (r.states gn k).tc (r.val (ms j) g) ((ms j).store.recall (ms p).store g.act) g.act
      (r.targets (ms j) g) = true

end Kernel
