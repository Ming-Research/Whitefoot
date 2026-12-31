module

public import Whitefoot.DescribeProof.ReferentVersions.Acts
public import Whitefoot.DescribeProof.ReferentVersions.Settles

/-!
# At the destination of a symbolic transfer (#2199)

The valuation supplied after a join identifies the actual input and
covers it. No property of an unexecuted arm is used beyond formation.
Both header edges present the same input interface, but the entering
state can differ from the input on a back edge.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {c : SrcCode σ}
  {derives : State σ → Obligation → Bool} {p q : SPt}

/-- The comparison at a state uses the store at this very arrival. -/
def ValuesUnder (row : List RowEntry) (alive : String → Prop) (st : State σ) (a : ArrivalAt σ) (inputs : SValuation → Prop) : Prop :=
  ∀ v, inputs v → CoversUnder σ st a v → AtFormals st v (ValueAt σ row alive a.store)

def ValuesAt (row : List RowEntry) (alive : String → Prop) (c : SrcCode σ) (derives : State σ → Obligation → Bool)
    (p : SPt) (a : ArrivalAt σ) (inputs : SValuation → Prop) : Prop :=
  ∀ st, stateAt c derives p = some st → ValuesUnder row alive st a inputs

theorem formals_step (P : String → FormalReads → σ.Ty → Held → Option Owned → Prop) (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    {acts : List (Act σ)} {st : State σ} {a' b : ArrivalAt σ} {out after : SValuation → Prop}
    (at_ : stateAt c derives p = some st) (goes : Arriving c derives p acts st a' out q b after)
    (acted : ∀ v, out v → CoversUnder σ (st.applyAll acts) a' v → AtFormals (st.applyAll acts) v P)
    (headers : ∀ e eacts h est, SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
      ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs c q) →
      stateAt c derives q = some (header σ derives (est.applyAll eacts) h).readMeasures →
      b = a' → after = FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out →
      ∀ v, FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out v →
        CoversUnder σ (header σ derives (est.applyAll eacts) h).readMeasures a' v →
        AtFormals (header σ derives (est.applyAll eacts) h).readMeasures v P) :
    ∀ T, stateAt c derives q = some T → ∀ w, after w → CoversUnder σ T b w → AtFormals T w P := by
  intro T state w from_ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨_, _, formedIn⟩ := formed_nexts formed state
  subst eq
  cases goes with
  | step into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have two := acts_wellFormed laws (wf _ _ at_) formedIn
    exact (acted w from_ (covers_down laws two cover)).measures laws two
  | join j fork inputs i into input =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join σ j fs sts))) = true := joined
      replace joined := ((Bool.and_eq_true _ _).mp joined).1
      rw [Bool.and_eq_true] at joined
      rw [Option.some.injEq] at made
      subst made
      have formedEach : ∀ y ∈ inputs, ∀ s, stateAt c derives y.1 = some s → s.actsFormed y.2 = true := by
        intro y hy s hs'
        have one := List.all_eq_true.1 each y hy
        change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [hs'] at one
        exact one
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact acts_wellFormed laws (wf _ _ h0) (formedEach y hy s0 h0)
      obtain ⟨t, eq, place⟩ := mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have unnamed : (st.applyAll acts).namesJoin j = false := by
        have formed_ := joined.1
        simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed_
        obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed_
        simpa using (names _ (List.mem_of_getElem? place)).1
      obtain ⟨u, hu, covers, rfl⟩ := from_
      exact (acted u hu covers).joined (join_contents laws joined.1 (List.all_eq_true.mp joined.2)
        wfs place (b := { a' with took := fun x => if x == j then some i else a'.took x })
        (by simp) (Identities.keeps_atJoin unnamed u a' i) cover)
  | headerEnter h into =>
    rw [into] at made
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    subst made
    exact headers _ _ h st into at_ (.inl rfl) state rfl rfl w from_ cover
  | headerNext e eacts h est into next entering =>
    rw [into] at made
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    subst made
    exact headers e eacts h est into entering (.inr next) state rfl rfl w from_ cover
  | invariant inv site into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, covers, kept⟩ := from_
    have two := acts_wellFormed laws (wf _ _ at_) formedIn.1.1
    exact (acted u hu covers).invariant laws two derives inv site kept

theorem values_step (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    {acts : List (Act σ)} {st : State σ} {a' b : ArrivalAt σ} {out after : SValuation → Prop}
    (at_ : stateAt c derives p = some st) (goes : Arriving c derives p acts st a' out q b after)
    (acted : ValuesUnder row alive (st.applyAll acts) a' out)
    (headers : ∀ e eacts h est, SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
      ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs c q) →
      ValuesUnder row alive (header σ derives (est.applyAll eacts) h).readMeasures a'
        (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)) :
    ValuesAt row alive c derives q b after := by
  have stores : b.store = a'.store := by cases goes <;> rfl
  intro T state w given cover
  unfold ValuesUnder at acted
  change AtFormals T w (ValueAt σ row alive b.store)
  rw [stores]
  exact formals_step (ValueAt σ row alive a'.store) laws formed wf at_ goes acted
    (fun e es h est into enter edge _ _ _ => headers e es h est into enter edge) T state w given cover

end Kernel.ReferentVersions
