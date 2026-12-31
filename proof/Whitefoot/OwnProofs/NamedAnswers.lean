module

public import Whitefoot.OwnProofs.MemberRelation
public import Whitefoot.OwnProofs.NamedSelections

/-! # Ordered answers with the store of the source reading

The projection of a frame fixes its point, activation and valuation. Its
machine still has the raw store. Keep the source machine as a witness so
that the store is read from the very same prefix as the frame.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]
  {R : Realized C P T} {sizes : Extra} {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "S" => inOrder R sizes last

theorem Ordered.answersIn (h : Ordered R sizes last) (read : Machine P → Store)
    (holds : ∀ u, UpTo R.code R.env last u → NoneTaken u →
      AnswersIn R.code R.env R.tc R.pr R.nodeOf R.val u (read u))
    {m s st f fn j} (running : (S).Running m s st f) (at_ : (S).nodeOf f.point = some (fn, j)) :
    ∃ u, m = view u ∧ Passed R sizes last u ∧ NoneTaken u ∧
      ∀ v, KeyVals ((S).val m f) v → ∀ q, R.pr fn j q = true →
        q.answerHolds R.tc v (read u) f.act = true := by
  obtain ⟨u, strand, frame, rest, gs, rfl, p, k⟩ := h.source running
  refine ⟨u, rfl, p, h.untaken p, ?_⟩
  intro v keys q yes
  rw [k.val_eq] at keys
  rw [k.act]
  exact holds u p.upTo (h.untaken p) s strand frame fn j k.running (k.node.symm.trans at_) v keys q yes

/-- The reader of a particular turn may use its answer before building
any ordered simulation. In particular this does not require the row. -/
theorem answerAt {c : C} {env : Env} {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {nodes : NodeMap P T} {val : Machine P → Frame P → Valuation} {m : Machine P} {source : Store}
    (answers : AnswersIn c env tc pr nodes val m source)
    {s st f k j v q} (running : RunningFrame c env m s st f) (node : nodes f.point = some (k, j))
    (keys : KeyVals (val m f) v) (yes : pr k j q = true) :
    q.answerHolds tc v source f.readAct = true :=
  answers s st f k j running node v keys q yes

#print axioms Ordered.answersIn
#print axioms answerAt

end Kernel.InOrder
