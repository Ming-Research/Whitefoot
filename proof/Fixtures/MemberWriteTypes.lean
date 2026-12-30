import Whitefoot.CallProof.MemberRoots

/-! # External writes of parallel members [PAR-1, PAR-4] -/

namespace MemberWriteTypes

open Kernel Kernel.CallProof

/-- Even an attempted external write cannot use an immutable root.
The only fact about decision cells needed here concerns this access. -/
example {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {p t n : Nat} {y s : StrandId} {x : ActId} {a : Access}
    (R : RowPremises prog c r env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (program : ¬ OwnRelease (ms t) s a) (from_ : BegunFrom c env ms p (y, 0) x)
    (external : ¬ OwnRoot y a.place.root)
    (origin : ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root)
    (writes : a.writes = true) :
    (∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
      ∃ o, a.place.root = .state o := by
  rcases external_kind_of_origin R lt made program from_ external origin with ⟨_, read⟩ | mutable
  · cases writes.symm.trans read
  · exact mutable

end MemberWriteTypes
