module

public import Whitefoot.RowActsStatements.Common

/-!
# The conditions the walks of expressions state

The names a walk reads, the endpoints of a run and the run made of them, each at an
arrival. The proofs that establish them are in the other files here.
-/

@[expose] public section

namespace Kernel

namespace DescribeProof

section Walk

variable {R : Reader} {src : SourceProgram} {rd : ActReads (R.setting src)}

/-- The endpoints stand for `z` and `u` at a cut. -/
def EndsStand (rd : ActReads (R.setting src)) (run : RunBorrow) (lo hi : String) (z u : Int)
    (st : State (R.setting src)) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop :=
  ∀ v, out v → CoversUnder (R.setting src) st c v →
    StandsFor rd st (atomExpr run.lo) lo v (.owned (.int 64 false z)) ∧
      StandsFor rd st (atomExpr run.hi) hi v (.owned (.int 64 false u))

end Walk

end DescribeProof

end Kernel

namespace Kernel

namespace DescribeProof

section Generic

/-- The run a row forms of `base` from the endpoints `z` and `u`: of a reference to a
place, the slots its subscript cell gives by the words of the store; of a run, a part of
its elements. The key sets are the base's. -/
def RunMade (sub? : Option Subscript) (s : Store) (z u : Int) : Held → Held → Prop
  | .range b es keys, run =>
    u.toNat ≤ es.length ∧ run = .range (b.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) keys
  | .ref q keys, run => ∃ sub, ∃ h c : Int, sub? = some sub ∧
      (sub.reads = true → s.get? ⟨q.root, q.path ++ [Layout.head]⟩ = some (.owned (.int 64 false h)) ∧
        s.get? ⟨q.root, q.path ++ [Layout.cap]⟩ = some (.owned (.int 64 false c))) ∧
      (sub.reads = false → h = 0 ∧ c = 0) ∧
      run = .range (q.run.advance z.toNat) (slotPlaces sub q h.toNat c.toNat (offsets z.toNat u.toNat)) keys
  | .owned _, _ => False

end Generic

end DescribeProof

end Kernel

namespace Kernel

namespace DescribeProof

/-- Each name in scope is at the binding it stands for in the activation `act`, and each
constant at its own storage, where a run admits a valuation at the arrival. -/
def NamesPlaced {σ : StateSetting} (names : List (String × String)) (act : ActId) (st : State σ) (a : ArrivalAt σ)
    (held : SValuation → Prop) : Prop :=
  ∀ v, held v → CoversUnder σ st a v →
    (∀ x r, List.lookup x names = some r → a.place r = some (Place.binding act r)) ∧
      ∀ c, a.place (State.constRootName c) = some ⟨.constant c, []⟩

end DescribeProof

end Kernel
