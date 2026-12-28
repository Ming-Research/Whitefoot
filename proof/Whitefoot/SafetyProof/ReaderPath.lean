import Whitefoot.SafetyProof.StatePath

/-! # The path of an activation of an accepted source program

`Reader.Traced` tells which symbolic edges an activation took in an execution.
With the facts of the single edges (`MeasureSteps`) it is a `StatePath`, so the
fold gives the coverage. -/

namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {x : MeasureHistory R src} {row : List RowEntry}

theorem MeasureRules.code (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) : CodeRules (R.symbolic src) (R.derives src) where
  laws := rules.laws
  cells := rules.cells
  sources := rules.sources
  theory := rules.theory
  sound := sound
  formed := acceptedCodeFormed R src rules.accepts rules.reads
  headers := rules.accepts.headers
  wellFormed := Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws
  shape := source_transfer_shape R src rules.reads
  next := fun q => (source_call_and_next R src rules.reads q).1

/-- Every kind of step of the trace is an edge of the path. A further
iteration takes the path of the earlier visit it names. -/
theorem MeasureSteps.path (steps : MeasureSteps x row) (rules : MeasureRules R src) (k : Nat) (le : k ≤ x.n)
    {p : SPt} {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop}
    (trace : R.Traced src x.strand x.act (x.cut k le).turns p a prior) :
    StatePath (R.symbolic src) (R.derives src) row x.act p a prior := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  have stated : ∀ {ms p a prior}, R.Traced src x.strand x.act ms p a prior →
      ∃ s, stateAt (R.symbolic src) (R.derives src) p = some s := fun trace =>
    (forms.state _ _ _ (traced_run trace)).imp fun _ h => h.1
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (x.cut k le).turns = ms at trace
    induction trace with
    | entry ms p sig a into arr atMachine begins =>
      subst eq
      obtain ⟨t, here⟩ := stated (.entry _ _ _ _ into arr atMachine begins)
      exact .entry p sig a t into here arr
    | along ms p q a b prior after earlier step run ih =>
      subst eq
      have old := ih rfl
      have here := Reader.Traced.along _ _ _ _ _ _ _ earlier step run
      obtain ⟨t, atQ⟩ := stated here
      obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
      have support := steps.acts k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ goes ⟨le, here⟩
      cases goes with
      | step into => exact .acts _ _ _ _ _ _ _ _ _ _ _ old found atQ taken support (.inl ⟨into, rfl, rfl⟩)
      | join j fork inputs i into input =>
        exact .acts _ _ _ _ _ _ _ _ _ _ _ old found atQ taken support
          (.inr ⟨j, fork, inputs, i, into, input, rfl, rfl⟩)
      | invariant inv site into =>
        obtain ⟨apart, available, held⟩ := steps.invariant k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ _ into
          ⟨le, here⟩
        exact .invariant _ _ _ _ _ _ _ _ _ inv site old found atQ taken support into apart available held
      | headerEnter info into =>
        exact .enters _ _ _ _ _ _ _ _ _ info old found atQ taken support into
          (steps.enters k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken _ _ into ⟨le, here⟩)
      | headerNext e eacts info est into next entering =>
        obtain ⟨j, prev, last, lt, ⟨_, visit⟩, fact⟩ := steps.repeats k _ _ _ _ ⟨le, earlier⟩ found _ _ _ taken
          _ _ _ _ _ into next entering ⟨le, here⟩
        have before := Nat.le_trans (Nat.le_of_lt lt) le
        exact .repeats _ _ e _ _ prev _ _ last _ _ _ _ est info old
          (past j lt before visit)
          found atQ entering taken support into next fact
    | returned ms p q a b prior after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨t, atQ⟩ := stated (.returned _ _ _ _ _ _ _ _ _ _ earlier back ended)
      obtain ⟨s, atP⟩ := stated earlier
      exact .returned _ _ _ _ _ _ _ _ _ s t (ih rfl) atP atQ back
        (steps.returned k _ _ _ _ ⟨le, earlier⟩ atP _ _ _ _ _ _ back ended)
    | later m ms p a prior earlier ih =>
      cases k with
      | zero => exact absurd (List.cons.inj eq).2.symm (traced_machine earlier)
      | succ j =>
        have shorter : j ≤ x.n := Nat.le_trans (Nat.le_succ j) le
        have tail : (x.cut j shorter).turns = ms := by
          simp only [MeasureHistory.turns, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.cons.injEq] at eq
          exact eq.2
        exact past j (Nat.lt_succ_self j) shorter (tail ▸ earlier)
    | settles m prior f a inputs earlier ready act settled valid took ih =>
      exact .others _ _ _ _ (ih eq) (fun _ _ _ into => machine_no_header rules.reads f.point into)
        settled.1 settled.2.1 took settled.2.2

/-- Coverage and typed measures at the newest arrival of an activation. The
premises are facts of single edges and `DerivesSound`. -/
theorem MeasureSteps.arrival (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    {p : SPt} {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop}
    (trace : R.Traced src x.strand x.act x.turns p a prior) :
    ∃ s v, ArrivalRecord (R.symbolic src) (R.derives src) row p a prior s v :=
  (steps.path rules x.n (Nat.le_refl _) trace).record (rules.code sound)

end Kernel.StateProof
