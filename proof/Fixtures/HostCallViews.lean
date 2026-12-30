import Whitefoot.ReadBodies.Exprs
import Whitefoot.ViewsProof.Arguments

namespace Probe.HostCallViews
open Kernel

variable {T K : Type} {bodies : OwnProgram T} {prog : Prog T K} {vm : ViewMap}

/-- Data for one ordinary call or update in the current two views.
The two occurrences below need not have the same caller or phase. -/
def IndexedCall (inp : ReadBodies.Inputs T) (name : String) (bodies : OwnProgram T)
    (prog : Prog T K) (vm : ViewMap) (site : CallSite) : Prop :=
  ∃ (i fn j : Nat) (b : Body T) (node : Node T) (e : Ev T)
    (states : String → Nat → OverlapAt T) (f : Fn T K) (v : BodyView T) (n : Nat)
    (o : OverlapAt T) (d : Nat),
    inp.index name = some i ∧ bodies[fn]? = some b ∧ b.nodes[j]? = some node ∧
    e ∈ node.evs ∧ viewAt prog states vm fn j = some (f, v, n, o) ∧ v.node n = .call site d ∧
    ((∃ args writes ds, e = .call i args writes ds false) ∨
     (∃ p args writes, e = .update p i args writes))

private theorem indexedName {inp : ReadBodies.Inputs T} {name : String} {site : CallSite}
    (agree : nodesAgree bodies prog vm = true)
    (atSite : IndexedCall inp name bodies prog vm site) :
    (inp.index name).map vm.name = some site.callee := by
  obtain ⟨i, fn, j, b, node, e, states, f, v, n, o, d, idx, hb, hn, he, hv, call, shape⟩ := atSite
  have same := ViewsProof.same_node agree hb hn he hv
  rw [call] at same
  rw [idx, Option.map_some]
  rcases shape with ⟨args, writes, ds, rfl⟩ | ⟨p, args, writes, rfl⟩
  · simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at same
    exact congrArg some same.1.1.2.symm
  · simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at same
    exact congrArg some same.1.symm

/-- Looking up the same execution name at both sites forces a single
boundary name even when the formal would have another name. -/
theorem oneName {inp : ReadBodies.Inputs T} {name : String} {direct bound : CallSite}
    (agree : nodesAgree bodies prog vm = true)
    (a : IndexedCall inp name bodies prog vm direct)
    (b : IndexedCall inp name bodies prog vm bound) : direct.callee = bound.callee :=
  Option.some.inj ((indexedName agree a).symm.trans (indexedName agree b))

/-- A formal write with no write at its ordinal in the substituted row
already fails the reverse comparison, independently of path resolution. -/
theorem extraWrite [DecidableEq T] (o : OverlapAt T) (st : AState T) (off : Nat)
    (effects : List CallEffect) (sub : List (Nat × RowCat × RPlace T))
    (e : CallEffect) (mem : e ∈ effects) (write : e.access.write = true)
    (missing : ∀ i k p, (i, k, p) ∈ sub → e.arg = i + off → k ≠ .writes) :
    o.sameEffects st off effects sub ≠ true := by
  intro h
  obtain ⟨⟨i, k, p⟩, entry, matchAt⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e mem)
  have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp matchAt).1)
  have mode : e.access.write = (k == .writes) := beq_iff_eq.mp pair.2
  exact missing i k p entry (beq_iff_eq.mp pair.1) (beq_iff_eq.mp (mode.symm.trans write))

#print axioms oneName
#print axioms extraWrite

end Probe.HostCallViews
