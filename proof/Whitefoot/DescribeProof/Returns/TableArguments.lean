module

public import Whitefoot.DescribeProof.HeldReferences.Continuation
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.Returns.TableBounds

/-! # Which table arguments need a witness across later moves -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open HeldReferences SavedPlaces

variable {σ : StateSetting} {S : State σ} {made : List String} {acts : List (Act σ)}
  {v : SValuation} {a₀ a : ArrivalAt σ} {inputs out : SValuation → Prop} {ref : String}

/-- A value absent from the current temporary list still has its
actual creation step and the intervening events that spared it. -/
def SparedArgument (made : List String) (S : State σ) (a₀ : ArrivalAt σ) (inputs : SValuation → Prop)
    (acts : List (Act σ)) (a : ArrivalAt σ) (out : SValuation → Prop)
    (v : SValuation) (ref : String) (g : Held) : Prop :=
  let x := (S.applyAll acts).canon ref
  x ∉ madeAfter S made acts ∧
  ∃ before act since b c there after, acts = before ++ act :: since ∧
    ActsTaken σ S before a₀ b inputs there ∧
    ActsTaken σ (S.applyAll before) [act] b c there after ∧ act.givesReference = true ∧
    (S.applyAll before).has x = false ∧ ((S.applyAll before).perform act).has x = true ∧
    (∀ parent ∈ act.divides, ∀ u, there u → CoversUnder σ (S.applyAll before) b u →
      LiveReference S a₀ inputs before b there u parent) ∧
    contentIn (evalAll σ v (S.applyAll acts)) x = some g ∧
    TakenSparing g ((S.applyAll before).perform act) since c a after out

theorem live_argument_name (laws : StateLaws σ) (well : (S.applyAll acts).WellFormed = true)
    (lasts : Lasts σ (S.applyAll acts) v a (madeAfter S made acts))
    (named : NamedWith (S.applyAll acts) v a (madeAfter S made acts))
    (live : LiveReference S a₀ inputs acts a out v ref) {g : Held}
    (read : contentIn (evalAll σ v (S.applyAll acts)) ((S.applyAll acts).canon ref) = some g) :
    NamedValue (S.applyAll acts) v a ((S.applyAll acts).canon ref) ∨
      SparedArgument made S a₀ inputs acts a out v ref g := by
  by_cases mem : (S.applyAll acts).canon ref ∈ madeAfter S made acts
  · exact .inl (named.2 _ mem)
  cases live with
  | held acts a out v ref valid held =>
    obtain ⟨_, alive, _⟩ := lasts
    exact .inl (PlacesNamed.held laws well alive named.1 valid held)
  | made before since act b c a there after out v ref h first step gives old new parents content spared =>
    have eq := Option.some.inj (content.symm.trans read)
    subst h
    exact .inr ⟨mem, before, act, since, b, c, there, after, rfl, first, step, gives, old, new,
      parents, read, spared⟩

/-- Specialize to the exact entry read of the caller. The result is
available for a reference even when its parameter has no write. -/
theorem passed_argument_name {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {entry : SourcePt} {store : Store} {passed : List (String × Held)}
    {start finish : ArrivalAt (R.setting src)} {e : RootEntry (R.setting src).toRelSetting}
    {ty : (R.setting src).Ty}
    (laws : StateLaws (R.setting src)) (well : (st.applyAll before).WellFormed = true)
    (gives : ArgumentsPassed R src st before info start inputs store entry passed finish out)
    (hv : out v) (cover : CoversUnder (R.setting src) (st.applyAll before) finish v)
    (lasts : Lasts (R.setting src) (st.applyAll before) v finish (madeAfter st made before))
    (named : NamedWith (st.applyAll before) v finish (madeAfter st made before))
    (lookup : info.refs.lookup e.name = some ref) (refers : (R.setting src).referent e.ty = some ty)
    (typed : (st.applyAll before).tyOf ((st.applyAll before).canon ref) = some e.ty)
    (read : contentIn (evalAll (R.setting src) v (st.applyAll before))
      ((st.applyAll before).canon ref) = some e.held) :
    NamedValue (st.applyAll before) v finish ((st.applyAll before).canon ref) ∨
      SparedArgument made st start inputs before finish out v ref e.held := by
  have live := (gives.references v hv cover e.name ref e.held e.ty ty lookup read typed refers).1
  exact live_argument_name laws well lasts named live read

/-- Read the non-invalidation evidence at the final argument places.
A covered valuation for each move comes from the admitted suffix. -/
private theorem spared_moves {g : Held} (taken : TakenSparing g S acts a₀ a inputs out)
    (evals : Formed.ArgumentActs acts) (formed : S.actsFormed acts = true) (someOut : ∃ w, out w) :
    (∃ u, inputs u) ∧ a.place = a₀.place ∧ PassedLive.Spared g a acts := by
  induction taken with
  | nil => exact ⟨someOut, rfl, fun _ _ _ mem => by cases mem⟩
  | cons st act rest b c d prior mid values safe step _ ih =>
    obtain ⟨one, later⟩ := RootTypes.formed_cons formed
    obtain ⟨admitted, places, spared⟩ :=
      ih (fun x hx => evals x (List.mem_cons_of_mem _ hx)) later someOut
    obtain ⟨u, batch, hu, cov, fresh, took⟩ := PassedLive.one_covered step admitted
    have same := PassedLive.operand_act_place (evals act List.mem_cons_self) one took
      (show u.place = b.place from cov.2.1)
    refine ⟨⟨u, hu⟩, places.trans same, ?_⟩
    intro r ver p mem loc
    rcases List.mem_cons.1 mem with eq | mem
    · subst act
      obtain ⟨q, _, _, under, _⟩ := took
      have ends : (Act.write r [] .consumed ver : Act σ).ends st u b = some (.consume q) := by
        rw [← ends_supply (v := u) fresh b (.write r [] .consumed ver)]
        exact congrArg (Option.map (WriteKind.consumed.event ·)) under
      obtain ⟨z, where_, event⟩ := PassedLive.move_ends one ends
      rw [places, same, ← cov.2.1] at loc
      have equal := Option.some.inj (where_.symm.trans loc)
      rw [equal] at event
      rw [← event]
      exact safe u hu cov _ ends
    · exact spared r ver p mem loc

/-- Recover the saved reference after a move has cleared the temporary
list, using the actual moves in this argument evaluation. -/
theorem SparedArgument.saved {g : Held} (arg : SparedArgument made S a₀ inputs acts a out v ref g)
    (laws : StateLaws σ) (wf : S.WellFormed = true) (ok : ActsKept S made acts)
    (evals : Formed.ArgumentActs acts) (formed : S.actsFormed acts = true)
    (hv : out v) (cover : CoversUnder σ (S.applyAll acts) a v) :
    savedAfter S (fun _ _ _ => False) acts v ((S.applyAll acts).canon ref) g := by
  obtain ⟨_, before, act, since, _, _, _, _, rfl, _, _, gives, old, new, _, _, spared⟩ := arg
  have later : Formed.ArgumentActs since :=
    fun z hz => evals z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  have tail := (RootTypes.formed_cons (RootTypes.formed_append formed).2).2
  obtain ⟨_, _, safe⟩ := spared_moves spared later tail ⟨v, hv⟩
  refine saved_argument laws wf ok gives old new ?_ ?_
  · intro z hz
    rcases PassedLive.argument_act_cases (later z hz) with move | quiet
    · exact .inr move
    · exact .inl quiet.1
  · intro r ver p mem loc
    exact safe r ver p mem (by rw [← cover.2.1]; exact loc)

end Kernel.DescribeProof.Returns
