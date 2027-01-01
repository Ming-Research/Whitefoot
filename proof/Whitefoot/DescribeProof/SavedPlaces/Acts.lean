module

public import Whitefoot.DescribeProof.HeldReferences.NumberStanding
public import Whitefoot.DescribeProof.HeldReferences.Standing
public import Whitefoot.DescribeProof.SavedPlaces.Captures
public import Whitefoot.DescribeProof.SavedPlaces.Edges

/-!
# Names of places along a transfer [REF-1]

A temporary can be used to form a reference and then disappear before
the edge ends. Keep the selected locations for the temporaries in the
same induction that keeps their targets. At the destination only the
bindings are needed.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)}

def NamedValue (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) : Prop :=
  S.placesKnown x = true → ((S.tyOf x).bind σ.referent).isSome = true →
  ∀ t, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
  ∀ g, contentIn (evalAll σ v S) x = some g → NamedCase S v a x t g

def NamedWith (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop :=
  PlacesNamed S v a ∧ ∀ x ∈ made, NamedValue S v a x

/-- A binding and the name read from it have the same targets. Use
the actual holder supplied by validity, including when the name is an
alias for an older reference value. -/
theorem PlacesNamed.held (laws : StateLaws σ) (wf : S.WellFormed = true)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) (was : PlacesNamed S v a)
    {ref : String} (valid : heldReferenceValid S a v ref = true) (held : S.holdersOf ref ≠ []) :
    NamedValue S v a (S.canon ref) := by
  obtain ⟨⟨r, ver⟩, mem, p, at_, still, same⟩ := heldReferenceValid_source valid held
  obtain ⟨root, targets, places, types⟩ := holder_link_of_plain laws wf al.plain mem
  intro known refer t one g content
  have has : S.has (S.canon ref) = true := by
    obtain ⟨_, some_⟩ := Option.isSome_iff_exists.1 refer
    obtain ⟨ty, typed, _⟩ := Option.bind_eq_some_iff.1 some_
    exact has_of_tyOf typed
  rw [places] at known
  rw [types] at refer
  rw [targets] at one
  exact (was r ver root known refer p at_ still t one g ((sameHeld_eq same).trans content)).map types fun n => n.copied
    wf (has_of_isVer (wf_rootVer wf (r, ver) root)) has types targets

theorem NamedValue.heldWithin (laws : StateLaws σ) {ref : String} {t : RefTarget} {g : Held}
    (named : NamedValue S v a (S.canon ref)) (known : S.placesKnown (S.canon ref) = true)
    (refer : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true)
    (one : (S.targetsOf S.nodes.length (S.canon ref)).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) (writes : t.writable = true) :
    heldWithin σ S v t ref = true :=
  (named known refer t one g content |>.ordinary writes).1.heldWithin laws content (writable_ordinary writes)

theorem NamedValue.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (q : Quiet S T) (keeps : KeepsInputs S v w) (took : w.took = v.took) (place : w.place = v.place)
    {x : String} (has : S.has x = true) (was : NamedValue S v a x) : NamedValue T w a x := by
  intro known ref t one g content
  rw [known_in wf wt q.adds.nodes has] at known
  rw [tyOf_cases wf wt q.adds.nodes (.inl has)] at ref
  rw [content_kept wf wt q.adds.nodes keeps has] at content
  rw [selected_shared wf wt q.adds.nodes keeps took has] at one
  exact (was known ref t one g content).map (tyOf_cases wf wt q.adds.nodes (.inl has)) fun n => n.quiet wf wt q keeps place has

theorem NamedWith.quiet (laws : StateLaws σ) (wf : S.WellFormed = true)
    {made : List String} {act : Act σ} (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (after : CoversUnder σ (S.perform act) b w)
    (new : ∀ name, act.makesReference? = some name →
      NamedValue (S.perform act) w a ((S.perform act).canon name)) :
    NamedWith (S.perform act) w b (madeNext S made act) := by
  have same := quiet_same quiet taken
  subst b
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have took := after.1.trans cover.1.symm
  have place := after.2.1.trans cover.2.1.symm
  refine ⟨was.1.quiet wf well.wellFormed q output.1 took place, ?_⟩
  intro x mem
  unfold madeNext at mem
  split at mem
  · cases mem
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨name, eq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mem)
    exact new name eq
  obtain ⟨_, _, follows⟩ := lasts
  exact (was.2 x mem).quiet wf well.wellFormed q output.1 took place (follows x mem).1.1

/-- Supplying the inputs for an act leaves every earlier witness
unchanged. The act itself can therefore use the supplied valuation. -/
theorem NamedWith.supply (wf : S.WellFormed = true) {made : List String}
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ S.nodes, batch.lookup n.name = none)
    (lasts : NumberLasts S v a made) (was : NamedWith S v a made) : NamedWith S (v.supply batch) a made := by
  have keeps : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [evalAll_supply v S batch fresh]
  obtain ⟨_, _, follows⟩ := lasts
  exact ⟨was.1.quiet wf wf (.refl S) keeps rfl rfl, fun x mem =>
    (was.2 x mem).quiet wf wf (.refl S) keeps rfl rfl (follows x mem).1.1⟩

/-- What a transfer carries of the references it holds and makes. The
types give a value at each place a reference still holds after a write,
and the captures relate a parameter's version to the store. -/
structure SavedWith (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop where
  captured : Captured S v a
  typed : TypedWith S v a made
  named : NamedWith S v a made

/-- The same at a point, where only the bindings are left. -/
structure SavedAt (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop where
  alive : ∃ A, AliveNumbers S v a A
  captured : Captured S v a
  typed : HeldReferences.TypedAt S v a
  named : PlacesNamed S v a

/-- An edge's acts start with no reference made that has known places. -/
theorem SavedAt.start {made : List String} (was : SavedAt S v a) (unknown : ∀ x ∈ made, S.placesKnown x = false) :
    SavedWith S v a made := by
  obtain ⟨_, captured, typed, named⟩ := was
  refine ⟨captured, ⟨typed, ?_⟩, named, ?_⟩
  · intro x hx _ _ _ _ _ _ known
    rw [unknown x hx] at known
    cases known
  · intro x hx known
    rw [unknown x hx] at known
    cases known

/-- What is left to prove of one act: the names after it, given the types
the references have after it. -/
def NamesAct (S : State σ) (act : Act σ) : Prop :=
  ∀ made, S.WellFormed = true → act.formedIn S = true → NumberCode S act → ActKept S made act →
    ∀ a b v w, CoversUnder σ S a v → NumberLasts S v a made → SavedWith S v a made →
      ActTaken σ S v a b act → ActOutput S act v w → CoversUnder σ (S.perform act) b w →
      Captured (S.perform act) w b → TypedWith (S.perform act) w b (madeNext S made act) →
      NamedWith (S.perform act) w b (madeNext S made act)

theorem saved_step (laws : StateLaws σ) {act : Act σ} (entries : HasEntry S)
    (types : NumberStepAt TypedWith S act) (names : NamesAct S act) : NumberStepAt SavedWith S act := by
  intro made wf formed coded kept a b v w cover lasts was from_ coverT
  have captured : Captured (S.perform act) w b :=
    captured_step laws entries act made wf formed coded kept a b v w cover lasts was.captured from_ coverT
  have typed := types made wf formed coded kept a b v w cover lasts was.typed from_ coverT
  refine ⟨captured, typed, ?_⟩
  obtain ⟨u, batch, eq, _, fresh, taken, output⟩ := from_
  change u = v at eq
  subst u
  obtain ⟨lasts', typed'⟩ := WithNumbers.typed_supply wf cover lasts was.typed fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [evalAll_supply v S batch fresh]
  exact names made wf formed coded kept a b _ w (coversUnder_supply batch fresh cover) lasts'
    ⟨was.captured.quiet wf wf (.refl S) keeps, typed', was.named.supply wf fresh lasts⟩
    taken output coverT captured typed

/-- Both an ordinary edge and the acts after a call start without any
temporary of known location. The call result has no reference target. -/
theorem named_with_prefix (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src) (types : WithNumbers.TypesStep R src)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : st.WellFormed = true)
    (step : ∀ xs act ys, pre = xs ++ act :: ys → NamesAct (st.applyAll xs) act)
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) st a v → SavedAt st v a)
    (w : SValuation) (hw : out w) (cover : CoversUnder (R.setting src) (st.applyAll pre) b w) :
    ∃ made, HeldReferences.NumberList st made (pre ++ post) ∧
      NumberLasts (st.applyAll pre) w b (madeAfter st made pre) ∧
      SavedWith (st.applyAll pre) w b (madeAfter st made pre) := by
  obtain ⟨made, kept, unknown, init⟩ := number_transfer know accepts plain transfer
  refine ⟨made, kept, number_acts know.laws SavedWith taken wf (actsKept_append (xs := pre) kept).1 ?_ ?_ w hw cover⟩
  · intro xs act ys eq
    have mem := transfer
    rw [eq, List.append_assoc, List.cons_append] at mem
    exact saved_step know.laws (transfer_entry know accepts mem) (types p st xs act (ys ++ post) mem)
      (step xs act ys eq)
  intro v hv cv
  have was := start v hv cv
  obtain ⟨A, al⟩ := was.alive
  exact ⟨init v a A al, was.start unknown⟩

theorem named_prefix (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src) (types : WithNumbers.TypesStep R src)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : st.WellFormed = true)
    (step : ∀ xs act ys, pre = xs ++ act :: ys → NamesAct (st.applyAll xs) act)
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) st a v → SavedAt st v a)
    (w : SValuation) (hw : out w) (cover : CoversUnder (R.setting src) (st.applyAll pre) b w) :
    (∃ A, AliveNumbers (st.applyAll pre) w b A) ∧ PlacesNamed (st.applyAll pre) w b := by
  obtain ⟨_, _, ⟨A, al, _⟩, saved⟩ :=
    named_with_prefix know accepts plain types transfer wf step taken start w hw cover
  exact ⟨⟨A, al⟩, saved.named.1⟩

/-- The names at a point join the facts the activation invariant of
reference selection has there. -/
theorem saved_at (know : FormalsApart.RunsKnown R src) {p : SPt} {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) p = some st) {a : ArrivalAt (R.setting src)} {v : SValuation}
    (cover : CoversUnder (R.setting src) st a v) (point : NumberPoint True st v a) (named : PlacesNamed st v a) :
    SavedAt st v a :=
  ⟨point.1, captured_rooted cover (rooted_at know.formed state), point.2 trivial, named⟩

/-- Reuse the activation invariant of reference selection. Project its
live references at the actual input, without a separate proof that
Lasts with an empty temporary list is closed under every run step. -/
theorem actsKeep_of (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src) (types : WithNumbers.TypesStep R src)
    (alive : ∀ s act, RunKeeps R src s act ms (fun _ => WithNumbers.AtActivation act True))
    (step : ∀ p st xs act ys, (p, some st, xs ++ act :: ys) ∈ (R.symbolic src).transfers (R.derives src) →
      NamesAct (st.applyAll xs) act) : ActsKeep R src ms := by
  intro s act p st acts a b inputs out transfer state trace taken was
  have lookup : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [lookup] at transfer
  refine named_prefix (post := []) know accepts plain types (by rw [List.append_nil]; exact transfer)
    (know.states p st state) ?_ taken ?_
  · intro xs op ys eq
    exact step p st xs op ys (eq ▸ transfer)
  · intro v hv cv
    have live := traced_keeps (alive s act) trace (List.suffix_refl _) st state v hv cv
    exact saved_at know state cv live.2 (was st state v hv cv)

end Kernel.DescribeProof.SavedPlaces
