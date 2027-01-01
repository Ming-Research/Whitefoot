module

public import Whitefoot.DescribeProof.Returns.TableArguments
public import Whitefoot.DescribeProof.HeldReferences.NumberSteps
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.Returns.TableMoves
public import Whitefoot.DescribeProof.SavedPlaces.Steps

/-! # Locations of earlier operands throughout argument evaluation -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend HeldReferences SavedPlaces

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {made : List String} {act : Act σ}

/-- Preserve a single operand through the input batch and the act it supplies. -/
private theorem operand_step (laws : StateLaws σ) (wf : S.WellFormed = true)
    (params : FormalTypes S) (arg : Formed.argumentAct act = true)
    (formed : act.formedIn S = true) (coded : NumberCode S act)
    (cover : CoversUnder σ S a v) (was : SavedWith S v a made)
    (one : FromAct S act a b (fun u => u = v) w)
    (after : CoversUnder σ (S.perform act) b w) (caps : Captured (S.perform act) w b)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A)
    {x : String} {g : Held} (has : S.has x = true) (tracked : TracksEither S v a.store A x)
    (typed : TypedName S v a.store x) (named : NamedValue S v a x)
    (read : contentIn (evalAll σ v S) x = some g)
    (safe : ∀ ev, act.ends S v a = some ev → g.endedBy ev = false) :
    TypedName (S.perform act) w b.store x ∧ NamedValue (S.perform act) w b x := by
  obtain ⟨u, batch, eq, _, fresh, taken, output⟩ := one
  change u = v at eq
  subst u
  have contents := evalAll_supply v S batch fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [contents]
  have named' := named.quiet wf wf (.refl S) keeps rfl rfl has
  have typed' := typed_name_move wf wf (fun _ h => h) keeps has typed
  have supplied := coversUnder_supply batch fresh cover
  rcases PassedLive.argument_act_cases arg with ⟨r, ver, rfl⟩ | ⟨quiet, _⟩
  · have move : ∀ y, S.has y = true → TracksEither S v a.store A y →
        TracksEither S (v.supply batch) a.store A y := fun _ has was =>
      was.same (a := a) wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl has
    have live : AliveNumbers S (v.supply batch) a A :=
      aliveWith_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl cover al
        (fun _ => Inactive.either) move
    have types : HeldReferences.TypedAt S (v.supply batch) a := by
      unfold HeldReferences.TypedAt
      rw [contents]
      exact was.typed.1
    refine table_move laws wf params formed (coded.2 rfl).2 supplied live types
      (was.captured.quiet wf wf (.refl S) keeps) has
      (move x has tracked) typed' named' (g := g) ?_ ?_ taken output after caps
    · rw [contents]
      exact read
    · intro ev ends
      rw [ends_supply fresh] at ends
      exact safe ev ends
  · have same := quiet_same quiet taken
    subst b
    obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
    exact ⟨typed_name_move wf well.wellFormed q.adds.nodes output.1 has typed',
      named'.quiet wf well.wellFormed q output.1 (after.1.trans supplied.1.symm)
        (after.2.1.trans supplied.2.1.symm) has⟩

/-- Keep the type and location in the same valuation as the tracked target.
The additional names are indexed by the event-sensitive saved list. -/
def OperandNames (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String)
    (saved : SValuation → String → Held → Prop) : Prop :=
  SavedWith S v a made ∧ ∃ A, AliveNumbers S v a A ∧ (∀ x ∈ made, NumberFollows S v a.store A x) ∧
    ∀ x g, saved v x g → contentIn (evalAll σ v S) x = some g →
      NumberFollows S v a.store A x ∧ TypedName S v a.store x ∧ NamedValue S v a x

/-- Of the nodes a reference operand creates, only the reference
itself can have known locations. The extra length node is silent. -/
private theorem new_operand (arg : Formed.argumentAct act = true)
    (well : (S.perform act).WellFormed = true) (gives : act.givesReference = true)
    {x : String} (old : S.has x = false) (new : (S.perform act).has x = true)
    (known : (S.perform act).placesKnown x = true) : x ∈ madeNext S made act := by
  obtain ⟨n, mem, rfl⟩ := node_of_has new
  have absent : n ∉ S.nodes := fun h => by rw [has_of_mem h] at old; cases old
  have visible : ¬ Silent n.kind := fun h => by
    rw [unknown_of_silent well mem h] at known
    cases known
  have own : ∀ name, act.makesReference? = some name → n.name = name →
      n.name ∈ madeNext S made act := by
    intro name makes eq
    have quiet : act.mayEnd = false := by cases act <;> first | rfl | cases makes
    rw [← eq] at makes
    simp [madeNext, quiet, makes, canon_of_has well new]
  have run : ∀ {name len : String} {ts : List RefTarget} {t : σ.Ty}, act.makesReference? = some name →
      n ∈ ((S.addValue name (.ref ts) t).addValue len (.extent name) (σ.int 64 false)).nodes →
      n.name ∈ madeNext S made act := by
    intro name len ts t makes nodes
    rcases addValue_mem nodes with nodes | eq
    · rcases addValue_mem nodes with nodes | eq
      · exact absurd nodes absent
      · exact own name makes (by rw [eq])
    · exact absurd (show Silent n.kind by rw [eq]; exact trivial) visible
  cases act with
  | read name root path =>
    rcases readPlace_mem mem with h | ⟨eq, _⟩
    · exact absurd h absent
    · exact own name rfl eq
  | refPart name ref path t =>
    rcases addValue_mem mem with h | eq
    · exact absurd h absent
    · exact own name rfl (by rw [eq])
  | form name root path t extent =>
    cases extent with
    | some => cases arg
    | none =>
      rcases formRef_mem mem with h | eq | silent | ⟨_, _, _, _, _, impossible, _⟩
      · exact absurd h absent
      · exact own name rfl eq
      · exact absurd silent visible
      · cases impossible
  | slice name len ref mode lo hi t e =>
    change n ∈ (S.slice name len ref mode lo hi t (S.canonTerm e)).nodes at mem
    unfold State.slice at mem
    dsimp only at mem
    rw [addFact_nodes] at mem
    exact run rfl mem
  | entries name len map set t e =>
    change n ∈ (S.selectEntries name len map set t (S.canonTerm e)).nodes at mem
    unfold State.selectEntries at mem
    dsimp only at mem
    rw [addFact_nodes] at mem
    exact run rfl mem
  | formRange name len root path t sel e =>
    change n ∈ (S.formRange name len root path t sel (S.canonTerm e)).nodes at mem
    unfold State.formRange at mem
    split at mem
    · exact absurd mem absent
    · dsimp only at mem
      rw [addFact_nodes] at mem
      exact run rfl mem
  | atomic => cases arg
  | _ => cases gives

theorem operand_names (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ S acts a b prior out) (entry : HasEntry S)
    (ok : NumberList S made acts) (evals : Formed.ArgumentActs acts)
    (plain : ∀ act ∈ acts, act.selectsEntries = false)
    (saved : SValuation → String → Held → Prop)
    (here : ∀ u, prior u → CoversUnder σ S a u → OperandNames S u a made saved) :
    ∀ u, out u → CoversUnder σ (S.applyAll acts) b u →
      OperandNames (S.applyAll acts) u b (madeAfter S made acts) (savedAfter S saved acts) := by
  induction acts generalizing S a prior made saved with
  | nil => cases taken; exact here
  | cons z zs ih =>
    obtain ⟨c, _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨formed, coded, kept, later⟩ := ok
    have wf := entry.1
    have after : HasEntry (S.perform z) :=
      HasEntry.acts laws entry (acts := [z]) (Bool.and_eq_true_iff.mpr ⟨formed, rfl⟩)
    refine ih (saved := savedNext S saved z) rest after later
      (fun h mem => evals h (List.mem_cons_of_mem _ mem))
      (fun h mem => plain h (List.mem_cons_of_mem _ mem)) fun u hu cu => ?_
    have advance := saved_step laws entry (WithNumbers.typed_step laws (fun cov => entry.params laws cov) z)
      (SavedPlaces.act_names laws entry z (plain z List.mem_cons_self))
    obtain ⟨v, batch, hv, cv, more⟩ := origin u hu
    have one : FromAct S z a c (fun y => y = v) u := ⟨v, batch, rfl, cv, more⟩
    obtain ⟨was, A, al, follows, extra⟩ := here v hv cv
    have now := advance made wf formed coded kept a c v u cv ⟨A, al, follows⟩ was one cu
    obtain ⟨y, same, _, contents, step⟩ := number_follows laws (number_act laws z) wf formed coded kept one cu
    change y = v at same
    subst y
    obtain ⟨B, live, stay, makes, fresh⟩ := step A al follows
    refine ⟨now, B, live, number_next follows stay makes, ?_⟩
    intro x g savedHere content
    rcases savedHere with ⟨gives, old, new⟩ | ⟨has, before⟩
    · have well := (perform_addsWF laws (wellFormed_iff.1 wf) z formed).2.wellFormed
      have member := new_operand (made := made) (evals z List.mem_cons_self) well gives old new
      refine ⟨⟨⟨new, fun _ _ _ _ => by rw [content]; rfl⟩, fresh gives x old new⟩, ?_, ?_⟩
      · intro h t ty read type refer known
        exact now.typed.2 x (member known) h t ty read type refer known
      · intro known
        exact now.named.2 x (member known) known
    obtain ⟨prev, safe⟩ := before v a c one cu
    have read := (contents x has).symm.trans content
    obtain ⟨f, typed, named⟩ := extra x g prev read
    refine ⟨stay x (fun h eq ev ends => ?_) f,
      operand_step laws wf (entry.params laws cv) (evals z List.mem_cons_self) formed coded cv was
        one cu now.captured al has f.2 typed named read safe⟩
    obtain rfl := Option.some.inj (read.symm.trans eq)
    exact safe ev ends

/-- The locations of every reference the arguments pass, all read in one
evaluation. An operand no row writes through may have been made before a later
argument moved a binding. -/
theorem arguments_within {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {entry : SourcePt} {store : Store} {passed : List (String × Held)}
    {start finish : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (laws : StateLaws (R.setting src)) (entries : HasEntry st)
    (gives : ArgumentsPassed R src st before info start inputs store entry passed finish out)
    (taken : ActsTaken (R.setting src) st before start finish inputs out)
    (ok : NumberList st made before) (evals : Formed.ArgumentActs before)
    (plain : ∀ act ∈ before, act.selectsEntries = false)
    (here : ∀ u, inputs u → CoversUnder (R.setting src) st start u →
      NumberLasts st u start made ∧ SavedWith st u start made)
    (hv : out v) (cover : CoversUnder (R.setting src) (st.applyAll before) finish v)
    (formed : info.formedIn (st.applyAll before) = true)
    (args : ReturnArgs (R.setting src) (st.applyAll before) info v params) :
    PassedWithin (st.applyAll before) info v := by
  have wf := entries.1
  have well := kept_wf laws wf ok
  intro x r lookup noLength t ver only version
  obtain ⟨e, _, name, ty, refers, typed, read⟩ := reference_entry formed args lookup
  have atName : info.refs.lookup e.name = some r := by
    rw [name]
    exact lookup
  have value : NamedValue (st.applyAll before) v finish ((st.applyAll before).canon r) := by
    obtain ⟨saved, A, live, follows, extra⟩ := operand_names laws taken entries ok evals plain
      (fun _ _ _ => False) (fun u hu cu => by
        obtain ⟨⟨A, live, follows⟩, saved⟩ := here u hu cu
        exact ⟨saved, A, live, follows, fun _ _ no => no.elim⟩) v hv cover
    rcases passed_argument_name (e := e) (made := made) laws well gives hv cover ⟨A, live, follows⟩ saved.named
        atName refers typed read with named | spared
    · exact named
    have actsFormed : ∀ {T : State (R.setting src)} {ms zs}, NumberList T ms zs → T.actsFormed zs = true := by
      intro T ms zs kept
      induction zs generalizing ms T with
      | nil => rfl
      | cons z zs ih => exact Bool.and_eq_true_iff.mpr ⟨kept.1, ih kept.2.2.2⟩
    exact (extra _ _ (spared.saved laws wf ok evals (actsFormed ok) hv cover) read).2.2
  have canon := canon_of_has well (has_of_tyOf typed)
  have known : (st.applyAll before).placesKnown ((st.applyAll before).canon r) = true := by
    unfold State.placesKnown
    rw [HeldReferences.known_canon _ _ canon]
    exact EntryRows.references_known (Bool.and_eq_true_iff.mp formed).1 lookup
  have refer : (((st.applyAll before).tyOf ((st.applyAll before).canon r)).bind (R.setting src).referent).isSome =
      true := by
    rw [typed, Option.bind_some, refers]
    rfl
  obtain ⟨⟨ev, found, named⟩, _⟩ := (value known refer t only e.held read).resolve_right
    fun ⟨_, _, _, word, same, _⟩ => noLength word (read.trans (congrArg some same))
  have same := Option.some.inj (found.symm.trans version)
  subst ev
  unfold SourceWithin
  dsimp only [State.writeSource, State.rangeSource]
  rw [canon, read]
  exact named.within laws ((st.applyAll before).canon r) List.mem_cons_self

end Kernel.DescribeProof.Returns
