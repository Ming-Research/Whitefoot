import Whitefoot.CallProof.RowNodes
import Whitefoot.CallProof.Launches

/-! # Comparing adjacent stores of a member before a contribution [EFF-1] -/

namespace Kernel.CallProof

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
  {prog : Prog T K} {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P} {p : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] in
private theorem steps_same_store {tc : TypeCells T} {val : Valuation} {E S S' : Store}
    {touch : Place → Prop} {start : Option Sel} {ss : List (StepR T)}
    (h : StepsAlike tc val E S touch start ss) (same : ∀ R, S.root? R = S'.root? R) :
    StepsAlike tc val E S' touch start ss := by
  refine ⟨h.plain, h.part, fun k step w at_ sel => ?_⟩
  rcases h.alike k step w at_ ((fold_same same _ _).trans sel) with touched | alike
  · exact .inl touched
  have get : S.get? w = S'.get? w := RowTail.get_congr (same _)
  have words : ∀ i, wordAt S w i = wordAt S' w i := fun i => by
    unfold wordAt
    rw [RowTail.get_congr (p := w.below [i]) (same _)]
  have desc : descriptor S w = descriptor S' w := by simp only [descriptor, words]
  exact .inr ⟨fun t ty len head cap here => alike.words t ty len head cap (desc.trans here),
    fun k t ps here => alike.parts k t ps (get.trans here),
    fun t i v seg here => alike.segments t i v seg (get.trans here)⟩

/-- Use the node's values and captured targets throughout. The restored
entry binding of the parameter agrees with the actual store because the
frame persists from its launch to the node. -/
theorem RowPremises.member_step (R : RowPremises prog c r env ms p)
    {j u q : Nat} {st : Strand P} {g : Frame P} {members cells next y k}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    {s : StrandId} {z : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (after : j < u) (before : u < q) (lt : q < p) (run : RunningFrame c env (ms q) s z fr)
    (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {a : CodePath} {l : Loc T} (named : NamedPath prog f b i a) {x : String}
    (root : a.root = .refParam x) (res : (r.states fn i).resolve a = some l) :
    LocAlike (r.states fn i).tc (r.val (ms q) fr) (ms u).store (ms (u + 1)).store
      (Touched ms u (u + 1) 0) fr.act (r.targets (ms q) fr) l := by
  have initial : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have current := running_has run
  have has := frame_between R.run after (Nat.le_of_lt before) (Nat.le_of_lt lt) initial current
  have later := frame_between R.run (show j + 1 ≤ u + 1 by omega) before (Nat.le_of_lt lt) initial current
  have same := root_store_same root (R.same_entry (Nat.le_of_lt lt) (by omega) current later x)
  have cross := R.crossed (Nat.le_succ u) (Nat.le_of_lt lt) (by omega) has
    (n := 0) (.inl ⟨rfl, rfl⟩) run at_ named root res
  have eq := root_same same fr.act l.known.root
  refine ⟨cross.root.trans eq, ?_, fun a t ss m e => steps_same_store (cross.suffix a t ss m e) same⟩
  rw [← eq]
  exact steps_same_store cross.known same

end Kernel.CallProof
