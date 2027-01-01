module

public import Whitefoot.DescribeProof.Expressions.RunStarts

/-!
# A subrange of a run, whole (#2272)

`RunActsOf.of_run` is what the walk of a run asks of the acts that form it, where the run is
taken of a run that a reference holds: they name that reference, and form the run the row
makes. The reference and its run at the cut after both endpoints come from
`RunActsOf.parent_named`, the start of the storage the code knows from `RunActsOf.starts`,
and the types from the source's reading of the borrow.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Form

variable {σ : StateSetting} {st : State σ} {rd : ActReads σ} {name lo hi x : String} {run : RunBorrow}
  {made : RunSource} {ty : σ.Ty} {form : List (Act σ)}

/-- The act that divides a run gives the new run the type of the reference divided. -/
theorem RunForm.parent_typed (laws : StateLaws σ) (forms : RunForm rd name run made lo hi ty form)
    (from_ : made.parent = some x) (empty : made.below = []) (formed : st.actsFormed form = true)
    (starts : st.startsInRun (.through x) = true) : st.tyOf (st.canon x) = some ty := by
  have same : (st.tyOf (st.canon x)).any (σ.sameTy ty) = true := by
    cases forms with
    | known root path place =>
      rw [from_] at formed
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      obtain ⟨⟨_, same⟩, _⟩ := one.2.2
      exact same
    | part y place same _ =>
      have eq : y = x := Option.some.inj (same.symm.trans from_)
      subst y
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      obtain ⟨t, mem, run⟩ := List.any_eq_true.1
        (show (st.targetsOf st.nodes.length x).any (·.capture.isRun) = true from starts)
      have each := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 one.2 t mem)).1
      obtain ⟨m, mode⟩ := Option.isSome_iff_exists.1 (show t.capture.mode?.isSome = true from run)
      simp only [State.sliceFormed, mode, Bool.and_eq_true] at each
      exact each.2
    | below _ _ _ _ ne _ => exact (ne empty).elim
  obtain ⟨t, is, same⟩ := (Option.any_eq_true _ _).1 same
  rw [is, laws.same_ty _ _ same]

/-- A captured run of a type that is no selection of entries is not of a map. -/
theorem captured_plain {whole : σ.Ty} {m : RangeMode} {s : Store} {rb : RunBase} {es ks : List Place}
    (captured : captureTyped σ whole (some m) s rb.toPlace (.range rb es ks) = true) (ordinary : σ.entryElement whole = none) :
    rb.keyed = false := by
  simp only [captureTyped, Bool.and_eq_true] at captured
  have keyed := captured.1.2
  rw [ordinary] at keyed
  exact (eq_of_beq keyed).symm

end Form

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts that form a run of a run a reference holds name that reference, and form the
run the row makes. -/
theorem RunActsOf.of_run (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) (live : ReferencesLive R src m prior s f fn rd q written)
    (captures : CapturesKept R src m prior s f rd) (parameters : ParametersHeld R src m prior s f rd)
    {rb : RunBase} {es ks : List Place} {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (of_ : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v (.range rb es ks))
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    {z u : Int} (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) {sub : Option Subscript} :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out (.range rb es ks) ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade sub c.store z u (.range rb es ks) r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  obtain ⟨x, from_, empty, parent, cut, named⟩ :=
    parts.parent_named given targets is borrowed mem origin edge placed base says ends row input
  refine ⟨named, fun r order step => ?_⟩
  -- The types the source gives the borrow.
  obtain ⟨mv, held_, back, types, _⟩ := reading_written prem.reads hf listed
  obtain ⟨target, el, refers, elements, ordinary⟩ := run_referent prem.reads hf held_ is borrowed
    (by rw [← back]; exact mem) ((types e).symm.trans parts.type)
  obtain ⟨_, tc, _, _, cells, _⟩ := source_cases parts.source
  obtain ⟨well, formed⟩ := (onEdge_after (onEdge_after edge base) ends).formed prem.accepts prem.reads prem.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have type := parts.forms.parent_typed prem.laws from_ empty formed.1 parent.starts
  obtain ⟨v0, holds0, covers0⟩ := input
  obtain ⟨u0, before, coversBefore⟩ := (acts_back ends ⟨v0, holds0, covers0⟩).1
  obtain ⟨_, steps, _, bare, _⟩ := (says u0 before coversBefore).resolve_right (by
    rintro ⟨_, bad, _⟩
    cases bad)
  obtain ⟨_, captured⟩ := (live.runs cut bare v0 holds0 covers0 rb es ks (parent.content v0 holds0 covers0)).captured target
    (by rw [type]; exact refers)
  obtain ⟨_, _, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  have formedRun := parent.formed prem.reads prem.laws parts.forms from_ empty well formed.1 cells refers elements ordinary
    (captured_plain captured ordinary) captured elements words ⟨v0, holds0, covers0⟩ order step
    (fun _ _ place => parts.starts given targets live captures parameters cut bare of_ steps from_ parent refers elements
      ⟨v0, holds0, covers0⟩ place)
    (fun _ v holds covers => ⟨live.valid cut v holds covers,
      by
        obtain ⟨t, one, _⟩ := cut.target given live holds covers (parent.content v holds covers) type refers
        exact ⟨t, one⟩⟩)
  exact formedRun.2

end Kernel.DescribeProof
