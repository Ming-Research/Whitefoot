module

public import Whitefoot.QueryAnswers

@[expose] public section


namespace Kernel.ArrivalValues

variable {σ : StateSetting} {T P C : Type}

/-- A direct translation is the ordinary obligation or one using the
captured operands at this node. Header translations keep their own rule. -/
inductive Translation (b : Body T) (j : Nat) (st : State σ) (q : Query T)
    (capture : Query T → Option Obligation) (o : Obligation) : Prop where
  | ordinary : q.toObligation b j st = some o → Translation b j st q capture o
  | captured : capture q = some o → Translation b j st q capture o

variable [DecidableEq T]
  {tc : TypeCells T} {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool}
  {derive : State σ → Obligation → Bool} {heads : Nat → Nat → Option String}
  {states : Nat → Nat → Option (State σ)}
  {capture : Nat → Nat → State σ → Query T → Option Obligation}

/-- The two sources in Points.inputs. In particular neither source can
supply an answer at a point with no state. -/
def AnswerOrigin (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (derive : State σ → Obligation → Bool) (heads : Nat → Nat → Option String)
    (states : Nat → Nat → Option (State σ))
    (capture : Nat → Nat → State σ → Query T → Option Obligation) : Prop :=
  ∀ i j q, q.isApart = false → pr i j q = true →
    prOfStates derive heads prog states i j q = true ∨
    ∃ b st o, prog[i]? = some b ∧ states i j = some st ∧
      capture i j st q = some o ∧ derive st o = true

/-- Physical evidence for every successful translation, even comparisons
that the answer function can prove without an event asking them. -/
def QuestionReads (tc : TypeCells T) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (derive : State σ → Obligation → Bool)
    (capture : Nat → Nat → State σ → Query T → Option Obligation)
    (i j : Nat) (st : State σ) (a : ArrivalAt σ) (u : SValuation) (act : ActId) (val : Valuation) : Prop :=
  ∀ b q o, prog[i]? = some b → q.isApart = false → pr i j q = true →
    Translation b j st q (capture i j st) o → derive st o = true →
    ∀ v, KeyVals val v → Checked st a u o (q.holds tc v a.store act = true)

omit [DecidableEq T] in
theorem AnswerOrigin.present (origin : AnswerOrigin prog pr derive heads states capture)
    {i j : Nat} {q : Query T} (ordinary : q.isApart = false) (yes : pr i j q = true) :
    (states i j).isSome = true := by
  rcases origin i j q ordinary yes with hd | ⟨_,_,_,_,eq,_⟩
  · cases eq : states i j with
    | none => simp [prOfStates, eq] at hd
    | some => rfl
  · rw [eq]; rfl

theorem AnswerOrigin.answers [Code C P] [PointReading P] {c : C} {env : Env}
    {node : P → Option (Nat × Nat)} {m : Machine P} {val : Machine P → Frame P → Valuation}
    (origin : AnswerOrigin prog pr derive heads states capture)
    (sound : DerivesSound σ derive)
    (frames : ∀ s y f i j, RunningFrame c env m s y f → node f.point = some (i,j) →
      (states i j).isSome = true → ∃ st a u, states i j = some st ∧ a.store = m.store ∧
        AtPoint st a u ∧ QuestionReads tc prog pr derive capture i j st a u f.act (val m f) ∧
        HeaderInputs tc prog heads pr i j st a u f.act (val m f)) :
    StateAnswersAt c env tc pr node val m := by
  intro s y f i j run point v keys q ordinary yes
  obtain ⟨st,a,u,state,store,pt,rows,header⟩ := frames s y f i j run point (origin.present ordinary yes)
  rw [← store]
  have direct (b : Body T) (o : Obligation) (hb : prog[i]? = some b)
      (tr : Translation b j st q (capture i j st) o) (hd : derive st o = true) :
      q.holds tc v a.store f.act = true := by
    have read := rows b q o hb ordinary yes tr hd v keys
    exact read.agree (read.sound sound pt hd)
  rcases origin i j q ordinary yes with hd | ⟨b,st',o,hb,hs,tr,proof⟩
  · obtain ⟨b, hb, branch⟩ := prOfStates_yes state hd
    rcases branch with ⟨o,tr,proof⟩ | ⟨missing,clause,tr,proof⟩
    · exact direct b o hb (.ordinary tr) proof
    · obtain ⟨syms,len⟩ := header b q clause hb yes missing tr v keys
      have cover := pt.cover
      have holds := valueDerivationSound σ st [] [] [] [] clause u a.entry a.store a.history pt.laws proof
        pt.wf cover.2.2.1 cover.2.2.2.2 (StateProof.constantsInStore_stores pt.folds rfl rfl)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      exact StateProof.Identities.headAnswersAgree σ T tc (heads i) b j st u a.entry a.store a.history
        v f.act q clause pt.wf tr syms len holds
  · rw [state] at hs
    cases hs
    exact direct b o hb (.captured tr) proof

end Kernel.ArrivalValues
