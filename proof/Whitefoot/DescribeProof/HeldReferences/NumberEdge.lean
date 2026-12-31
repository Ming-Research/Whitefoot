module

public import Whitefoot.DescribeProof.HeldReferences.NumberActs
public import Whitefoot.DescribeProof.HeldReferences.Continuation

/-! # Selection for both kinds of reference along a list of acts -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

abbrev NumberCode (S : State σ) := CodedWith (fun _ _ _ => True) S
abbrev NumberList (S : State σ) := ActsKeptWith (fun _ _ _ => True) S

def NumberAct (S : State σ) (act : Act σ) : Prop :=
  ∀ made, S.WellFormed = true → act.formedIn S = true → NumberCode S act → ActKept S made act →
    ∀ u w a b A, CoversUnder σ S a u → AliveNumbers S u a A →
      (∀ x ∈ made, TracksEither S u a.store A x) → (∀ x ∈ made, Present σ S u x) →
      ActTaken σ S u a b act → ActOutput S act u w → CoversUnder σ (S.perform act) b w →
      ∃ B, AfterWith TracksEither S u a A act w b B ∧ StaysBeside TracksEither S u a A act w b B ∧
        ∀ name, act.makesReference? = some name →
          NumberFollows (S.perform act) w b.store B ((S.perform act).canon name)

abbrev NumberLasts (S : State σ) := LastsWith TracksEither S

theorem number_follows (laws : StateLaws σ) {S : State σ} {made : List String} {act : Act σ}
    (step : NumberAct S act) (wS : S.WellFormed = true)
    (formed : act.formedIn S = true) (coded : NumberCode S act) (kept : ActKept S made act) {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {w : SValuation} (from_ : FromAct S act a b prior w)
    (coverT : CoversUnder σ (S.perform act) b w) : ∃ v, prior v ∧ CoversUnder σ S a v ∧
      (∀ x, S.has x = true → contentIn (evalAll σ w (S.perform act)) x = contentIn (evalAll σ v S) x) ∧
      ∀ A, AliveNumbers S v a A → (∀ x ∈ made, NumberFollows S v a.store A x) → ∃ B, AliveNumbers (S.perform act) w b B ∧
        (∀ x, ((∀ h, contentIn (evalAll σ v S) x = some h → ∀ ev, act.ends S v a = some ev →
          h.endedBy ev = false) ∨ BesideMoved S act x) → NumberFollows S v a.store A x → NumberFollows (S.perform act) w b.store B x) ∧
        (∀ name, act.makesReference? = some name → NumberFollows (S.perform act) w b.store B ((S.perform act).canon name)) ∧
        (act.givesReference = true → ∀ x, S.has x = false → (S.perform act).has x = true →
          TracksEither (S.perform act) w b.store B x) := by
  obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := from_
  have contents := evalAll_supply v S batch fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun n _ => by rw [contents]
  have cover' := coversUnder_supply batch fresh cover
  obtain ⟨adds, wT⟩ := perform_addsWF laws (wellFormed_iff.1 wS) act formed
  refine ⟨v, holds, cover, fun x has => ?_, fun A al follows => ?_⟩
  · rw [content_kept wS wT.wellFormed adds.nodes output.1 has, contents]
  · have move : ∀ x, S.has x = true → TracksEither S v a.store A x → TracksEither S (v.supply batch) a.store A x :=
      fun _ has was => was.same (a := a) wS wS (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl has
    have al' : AliveNumbers S (v.supply batch) a A := aliveWith_same wS wS (fun _ h => h) rfl (fun _ => rfl)
      keeps rfl rfl cover al (fun _ => Inactive.either) move
    have tracked : ∀ x ∈ made, TracksEither S (v.supply batch) a.store A x := fun x mem =>
      move x (follows x mem).1.1 (follows x mem).2
    have there : ∀ x ∈ made, Present σ S (v.supply batch) x := fun x mem =>
      present_move wS wS (fun _ h => h) keeps (follows x mem).1.1 (follows x mem).1.2
    obtain ⟨B, after, stays, makes⟩ := step made wS formed coded kept _ _ _ _ _ cover' al' tracked there taken output coverT
    refine ⟨B, after.1, fun x how was => ⟨⟨adds.kept.has was.1.1,
        present_move wS wT.wellFormed adds.nodes (fun n mem => (keeps n mem).trans (output.1 n mem)) was.1.1 was.1.2⟩,
      how.elim (fun spared => after.2 x was.1.1 (fun h content ev ends => ?_) (move x was.1.1 was.2))
        fun beside => stays x was.1.1 beside (move x was.1.1 was.2)⟩, makes, fun gives x old new => ?_⟩
    · rw [contents] at content
      rw [ends_supply fresh] at ends
      exact spared h content ev ends
    · exact new_trackedWith laws wS formed gives cover' al' taken output
        (out := TracksEither (S.perform act) w b.store B) (fun _ => Inactive.either) (fun name eq => (makes name eq).2) old new

theorem number_next {S : State σ} {made : List String} {act : Act σ} {v w : SValuation} {a b : ArrivalAt σ}
    {A B : Place → σ.Ty → Prop} (follows : ∀ x ∈ made, NumberFollows S v a.store A x)
    (stay : ∀ x, ((∀ h, contentIn (evalAll σ v S) x = some h → ∀ ev, act.ends S v a = some ev →
      h.endedBy ev = false) ∨ BesideMoved S act x) → NumberFollows S v a.store A x → NumberFollows (S.perform act) w b.store B x)
    (makes : ∀ name, act.makesReference? = some name →
      NumberFollows (S.perform act) w b.store B ((S.perform act).canon name)) :
    ∀ x ∈ madeNext S made act, NumberFollows (S.perform act) w b.store B x := by
  intro x mem
  rcases mem_madeNext mem with ⟨old, beside⟩ | ⟨quiet, ⟨name, eq, rfl⟩ | old⟩
  · exact stay x (.inr beside) (follows x old)
  · exact makes name eq
  · refine stay x (.inl fun _ _ ev ends => ?_) (follows x old)
    rw [ends_none quiet] at ends
    cases ends

/-- One obligation for the act reached after a particular prefix. -/
def NumberStepAt (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    (S : State σ) (act : Act σ) : Prop :=
  ∀ made, S.WellFormed = true → act.formedIn S = true → NumberCode S act → ActKept S made act →
    ∀ a b v w, CoversUnder σ S a v → NumberLasts S v a made → P S v a made →
      FromAct S act a b (fun u => u = v) w → CoversUnder σ (S.perform act) b w →
      P (S.perform act) w b (madeNext S made act)

def NumberCarrying (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String)
    (saved : SValuation → String → Held → Prop) : Prop :=
  ∃ A, AliveNumbers S v a A ∧ (∀ x ∈ made, NumberFollows S v a.store A x) ∧
    ∀ x h, saved v x h → contentIn (evalAll σ v S) x = some h → NumberFollows S v a.store A x

/-- Carry a property of the bindings and temporaries alongside selection.
Both conclusions use the same incoming valuation, even at a join. -/
theorem numbers_carry (laws : StateLaws σ) (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wS : S.WellFormed = true) (ok : NumberList S made acts)
    (step : ∀ pre act post, acts = pre ++ act :: post → NumberAct (S.applyAll pre) act)
    (stepP : ∀ pre act post, acts = pre ++ act :: post → NumberStepAt P (S.applyAll pre) act)
    (saved : SValuation → String → Held → Prop)
    (here : ∀ v, prior v → CoversUnder σ S a v → NumberCarrying S v a made saved ∧ P S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      NumberCarrying (S.applyAll acts) w b (madeAfter S made acts) (savedAfter S saved acts) ∧
      P (S.applyAll acts) w b (madeAfter S made acts) := by
  induction acts generalizing S a prior made saved with
  | nil => cases taken; exact here
  | cons act acts ih =>
    obtain ⟨a', _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨formed, coded, kept, ok⟩ := ok
    refine ih (saved := savedNext S saved act) rest
      (perform_addsWF laws (wellFormed_iff.1 wS) act formed).2.wellFormed ok ?_ ?_ fun w from_ coverT => ?_
    · intro pre x post eq
      exact step (act :: pre) x post (congrArg (List.cons act) eq)
    · intro pre x post eq
      exact stepP (act :: pre) x post (congrArg (List.cons act) eq)
    obtain ⟨v, batch, holds, cover, more⟩ := origin w from_
    have one : FromAct S act a a' (fun u => u = v) w := ⟨v, batch, rfl, cover, more⟩
    obtain ⟨⟨A, al, follows, extra⟩, prop⟩ := here v holds cover
    refine ⟨?_, stepP [] act acts rfl made wS formed coded kept a a' v w cover ⟨A, al, follows⟩ prop one coverT⟩
    obtain ⟨u, same, _, contents, step⟩ := number_follows laws (step [] act acts rfl) wS formed coded kept one coverT
    change u = v at same
    subst u
    obtain ⟨B, alT, stay, makes, fresh⟩ := step A al follows
    refine ⟨B, alT, number_next follows stay makes, ?_⟩
    intro x h savedHere content
    rcases savedHere with ⟨gives, old, new⟩ | ⟨has, before⟩
    · exact ⟨⟨new, fun _ _ _ _ => by rw [content]; rfl⟩, fresh gives x old new⟩
    obtain ⟨was, spared⟩ := before v a a' one coverT
    have earlier := (contents x has).symm.trans content
    refine stay x (.inl fun g eq ev ends => ?_) (extra x h was earlier)
    obtain rfl := Option.some.inj (earlier.symm.trans eq)
    exact spared ev ends

variable {R : Reader} {src : SourceProgram}

theorem number_transfer (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (noEntries : R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ made, ActsKeptWith (fun _ _ _ => True) S made acts ∧ (∀ x ∈ made, S.placesKnown x = false) ∧
      ∀ v a A, AliveNumbers S v a A → NumberLasts S v a made := by
  have entries := noEntries p S acts mem
  obtain ⟨formed, start⟩ := transfers_start R src accepts know.reads p S acts mem
  rcases start with ⟨_, kept⟩ | ⟨T, before, info, at_, ok, call, rfl, kept⟩
  · exact ⟨[], actsKept_of formed kept entries, (fun _ h => nomatch h), fun _ _ A al => ⟨A, al, fun _ h => nomatch h⟩⟩
  · have wf := (Identities.acts_ok know.laws before T (know.states _ _ at_) ok).2
    refine ⟨_, actsKept_of formed kept entries, ?_, fun v a A al => ⟨A, al, ?_⟩⟩
    · intro x hx
      obtain rfl := List.mem_singleton.1 hx
      exact (result_unknown know.laws wf call).2
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    obtain ⟨has, tracked⟩ := result_follows know.laws wf call v a.store A
    exact ⟨has, (inactive_unknown (result_unknown know.laws wf call).2).either⟩

end Kernel.DescribeProof.HeldReferences
