import Whitefoot.DescribeProof.ReferentVersions.Carry
import Whitefoot.DescribeProof.EdgeBegins
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.StateProof.Extend.Call

/-!
# A call of an operation on values in the middle of a row (#2199)

The result can supply an index to the remaining acts. The continuation
has new nodes for the result and facts about it. When the operands are
all values, neither a region update nor a stored window is among them.
-/

namespace Kernel.ReferentVersions

open StateProof DescribeProof.InPlaceCalls

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v w : SValuation}
  {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop}

theorem no_windows (refs : info.refs = []) (op : String) :
    (tableCall st info op).windows = [] := by
  cases windows : (tableCall st info op).windows with
  | nil => rfl
  | cons x xs =>
    obtain ⟨k, t⟩ := x
    have mem : (k, t) ∈ (tableCall st info op).windows := by rw [windows]; exact List.mem_cons_self
    obtain ⟨_, _, _, listed, _⟩ := Extend.tableTarget_spec (Extend.windows_targets mem)
    rw [refs] at listed
    cases listed

theorem callValued_values (refs : info.refs = []) : callValued σ st info = st := by
  have written : callWritten σ st info = st := by
    unfold callWritten
    rw [writes_none refs]
    rfl
  unfold callValued
  rw [written]
  cases op : σ.rowOp info.callee with
  | none => rfl
  | some name =>
    dsimp only
    rw [no_windows refs name]
    rfl

/-- Start the second transfer at its own state. Only the values of
the old nodes are carried over. -/
theorem AtFormals.in_place (before : AtFormals st v P) (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (refs : info.refs = []) (keeps : KeepsInputs st v w) :
    AtFormals (callContinuation σ st info) w P := by
  have quiet := Extend.callContinuation_quiet laws (Extend.wellFormed_iff.1 well) formed
  rw [callValued_values refs] at quiet
  exact before.kept well quiet.2.wellFormed quiet.1.adds.nodes quiet.1.roots quiet.1.known keeps

/-- Where the argument evidence is available, obtain the empty reference
list from the values passed to the operation. -/
theorem AtFormals.values_call (before : AtFormals st v P) (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) {params : List (RootEntry σ.toRelSetting)} {ws : List Owned}
    (args : ReturnArgs σ st info v params) (helds : params.map (·.held) = ws.map Held.owned)
    (keeps : KeepsInputs st v w) : AtFormals (callContinuation σ st info) w P := by
  have refs := refs_none (Bool.and_eq_true_iff.mp formed).1 args (values_owned helds)
  exact before.in_place laws well formed refs keeps

open DescribeProof DescribeProof.FormalsApart

/-- To carry a property of the versions and the store to either origin
of a transfer, it suffices to carry it to the point and over the acts
evaluating the operands. The call adds a result and records, but writes
no referent. The valuation before it comes from `FromCall`. -/
theorem at_origin {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {P : Store → String → FormalReads → (R.setting src).Ty → Held → Option Owned → Prop}
    (know : RunsKnown R src) (accepts : R.Accepts src)
    (point : ∀ S inputs, R.stateAt src (SPt.of f.point) = some S →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      ∀ u, inputs u → CoversUnder (R.setting src) S (R.reading src m prior s f) u →
        AtFormals S u (P (R.reading src m prior s f).store))
    (along : ∀ S inputs, R.stateAt src (SPt.of f.point) = some S →
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      ∀ acts, (SPt.of f.point, some S, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      ∀ b out, ActsTaken (R.setting src) S acts (R.reading src m prior s f) b inputs out →
      ∀ u, out u → CoversUnder (R.setting src) (S.applyAll acts) b u →
        AtFormals (S.applyAll acts) u (P b.store))
    {T a held} (origin : EdgeFrom R src m prior s f T a held)
    (given : held w) (cover : CoversUnder (R.setting src) T a w) :
    AtFormals T w (P a.store) := by
  cases origin with
  | point S inputs state stands => exact point S inputs state stands w given cover
  | called q before after info S inputs args a1 targs own r into state stands taken =>
    obtain ⟨edge, formed, call⟩ := call_transfer know accepts into state
    obtain ⟨⟨u, hu, cov, keeps⟩, _⟩ := given
    have old := along S inputs state stands before edge a1 args taken u hu cov
    have well := (Identities.acts_ok know.laws before S (know.states _ _ state) formed).2
    exact old.in_place know.laws well call (by assumption) keeps

end Kernel.ReferentVersions
