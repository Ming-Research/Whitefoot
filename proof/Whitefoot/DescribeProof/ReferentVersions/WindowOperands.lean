module

public import Whitefoot.DescribeProof.ReferentVersions.RunOperands
public import Whitefoot.DescribeProof.PassedGiven
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.Runs

/-! # The windows selected by the arguments of a call

The parameter check supplies a type for every reference listed at the
call. The evaluation supplies its name and the earlier run its selected
target. No result or return from this call is used. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs
  DescribeProof DescribeProof.Formed DescribeProof.RootTypes DescribeProof.HeldReferences

variable {σ : StateSetting}

private theorem reference_type (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (formed : info.formedIn st = true) {p r : String} (hm : (p, r) ∈ info.refs) :
    ∃ t ty, st.tyOf (st.canon r) = some t ∧ σ.referent t = some ty ∧ st.placesKnown r = true := by
  have hf := callFormed_of formed
  have argsOk : info.argumentsFormed st = true := (Bool.and_eq_true_iff.mp formed).1
  have lookup := CallReads.lookup_of_mem (CallReads.nodup_right hf.formed.keys) hm
  have known := EntryRows.references_known argsOk lookup
  have hk : p ∈ info.refs.map (·.1) := List.mem_map.2 ⟨(p, r), hm, rfl⟩
  have hin : ∀ x ∈ info.contract.params, x ∈ info.values.map (·.1) ++ info.refs.map (·.1) := by
    intro x hx
    rw [← hf.formed.params] at hx
    obtain ⟨⟨y, ty⟩, hy, he⟩ := List.mem_map.1 hx
    have he' : y = x := he
    subst he'
    obtain ⟨v, hl, _⟩ := hf.formed.args y ty hy
    split at hl
    · exact List.mem_append_right _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨(y, v), mem_of_lookup _ hl, rfl⟩)
  have hp := CallReads.nodup_full _ _ hf.distinct hin (Nat.le_of_eq hf.formed.count) p (List.mem_append_right _ hk)
  rw [← hf.formed.params] at hp
  obtain ⟨⟨q, ty⟩, hq, he⟩ := List.mem_map.1 hp
  have he' : q = p := he
  subst he'
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at argsOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, args⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := argsOk
  have one := List.all_eq_true.mp args _ hq
  have one : ((if (σ.referent ty).isSome then info.refs else info.values).lookup q).any (fun v =>
      st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true := one
  split at one
  · next yes =>
    obtain ⟨el, refers⟩ := Option.isSome_iff_exists.mp yes
    rw [lookup, Option.any_some] at one
    exact ⟨ty, el, sameTy_some laws (Bool.and_eq_true_iff.mp one).2, refers, known⟩
  · obtain ⟨v, hv, _⟩ := (Option.any_eq_true _ _).mp one
    exact absurd hk (CallReads.nodup_apart hf.formed.keys q
      (List.mem_map.mpr ⟨(q, v), mem_of_lookup _ hv, rfl⟩))

private theorem evaluated_operand (laws : StateLaws σ) {st : State σ} (w : WF st)
    {acts : List (Act σ)} {r : String} {v : SValuation} {ty rty : σ.Ty}
    (formed : st.actsFormed acts = true) (evals : ArgumentActs acts) (gives : GivesValue acts r)
    (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon r) = some ty)
    (isRef : σ.referent ty = some rty) (known : (st.applyAll acts).placesKnown r = true)
    (names : ∀ pre one post x, acts = pre ++ one :: post → one.makesReference? = some x →
      OperandName (st.applyAll acts) v (((st.applyAll pre).perform one).canon x)) :
    (st.applyAll acts).has ((st.applyAll acts).canon r) = true ∧
      OperandAt (st.applyAll acts) v ((st.applyAll acts).canon r) := by
  obtain ⟨before, act, since, rfl, named⟩ := gives
  obtain ⟨formed1, tail1⟩ := formed_append formed
  obtain ⟨one, later⟩ := formed_cons tail1
  have wb := applyAll_wf laws w formed1
  have ws := RootTypes.perform_wf laws wb one
  have wf := applyAll_wf laws w formed
  have evals2 : ArgumentActs since := fun x mem => evals x (by simp [mem])
  have split_ : st.applyAll (before ++ act :: since) = ((st.applyAll before).perform act).applyAll since :=
    RootTypes.applyAll_append st before (act :: since)
  have stay := (PassedLive.operands_keep laws ws later evals2).2.2
  have reference : ∀ u, valueTy ((st.applyAll before).perform act) r = some u → σ.referent u ≠ none := by
    intro u is none_
    have there_ := (keeps_acts laws ws later).value is
    rw [← split_] at there_
    have same : ty = u := Option.some.inj (type.symm.trans there_)
    rw [← same, isRef] at none_
    cases none_
  have makes : act.makesReference? = some r := by
    cases act with
    | lit name x u =>
      have eq : r = name := (Option.some.inj named).symm
      subst eq
      have found : ((st.applyAll before).perform (.lit r x u)).node? r = some ⟨r, .val (.lit x), u⟩ := by
        show ((st.applyAll before).addValue r (.lit x) u).node? r = _
        unfold State.node?
        rw [addValue_nodes]
        exact addNode_node?_self _ r _ u (fresh_parts one).1
      have mem := stay.1 _ (node?_mem found).1
      rw [← split_] at mem
      unfold State.placesKnown at known
      generalize (st.applyAll (before ++ .lit r x u :: since)).nodes.length = len at known
      cases len with
      | zero => cases known
      | succ k =>
        unfold State.targetsKnown at known
        rw [wf.canon (has_of_mem mem), node?_of_mem wf.nodup mem] at known
        cases known
    | readThrough name ref path =>
      have eq : r = name := (Option.some.inj named).symm
      subst eq
      obtain ⟨u, reached, value⟩ := value_readThrough laws wb one
      obtain ⟨t, isT, reached⟩ := Option.bind_eq_some_iff.mp reached
      obtain ⟨t0, _, isT⟩ := Option.bind_eq_some_iff.mp isT
      exact absurd (PassedLive.path_plain laws reached (.inr (laws.referent_not_reference t0 t isT))) (reference u value)
    | measureAt name root path m =>
      have eq : r = name := (Option.some.inj named).symm
      subst eq
      exact absurd (laws.int_no_referent 64 false) (reference _ (value_measureAt laws wb one))
    | measureThrough name ref path m =>
      have eq : r = name := (Option.some.inj named).symm
      subst eq
      exact absurd (laws.int_no_referent 64 false) (reference _ (value_measureThrough laws wb one))
    | lengthOf name ref =>
      have eq : r = name := (Option.some.inj named).symm
      subst eq
      exact absurd (laws.int_no_referent 64 false) (reference _ (value_lengthOf laws wb one))
    | read | form | formRange | refPart | slice | entries => exact named
    | _ => cases named
  have operand := names before act since r rfl makes
  have has : ((st.applyAll before).perform act).has (((st.applyAll before).perform act).canon r) = true := by
    have is := evals act (by simp)
    cases act with
    | read =>
      cases makes
      obtain ⟨_, _, _, _, value⟩ := value_read laws wb one
      exact has_of_tyOf value
    | form n root path t extent =>
      cases makes
      cases extent with
      | some _ => cases is
      | none => exact has_of_tyOf (value_form one)
    | formRange => cases makes; exact has_of_tyOf (value_formRange one)
    | refPart => cases makes; exact has_of_tyOf (value_refPart one)
    | entries => cases makes; exact has_of_tyOf (value_entries one)
    | slice => cases makes; exact has_of_tyOf (value_slice one)
    | _ => cases makes
  have key : FormsProof.Known ((st.applyAll before).perform act) r := by
    obtain ⟨_, typed⟩ := tyOf_of_has has
    exact known_of_ty (x := r) typed
  have same := stay.2 r key
  rw [← split_] at same
  rw [← same] at operand
  refine ⟨operand.1, operand.2 ty rty type isRef ?_⟩
  unfold State.placesKnown
  rw [known_canon _ _ (wf.canon operand.1)]
  exact known

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
  {p q : SPt} {st : State (R.setting src)} {a a1 : ArrivalAt (R.setting src)}
  {inputs args : SValuation → Prop} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)}

/-- Each reference operand retains its selected capture at this valuation,
including arguments of a call without an operation table entry. -/
theorem run_call_operands
    (h : StaticPremises w permits src env start received) (hg : g ∈ (R.source src).fns)
    (run : R.Run src p a inputs) (name : p.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (v : SValuation) (admitted : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∀ x ref, (x, ref) ∈ info.refs →
      (st.applyAll before).has ((st.applyAll before).canon ref) = true ∧
      OperandAt (st.applyAll before) v ((st.applyAll before).canon ref) := by
  obtain ⟨listed, formed, call⟩ := call_transfer h.accepts h.reads into state
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  have was := run_operands h hg run name st state
  have produced := (transfer_operands h hg name listed taken was v admitted cover.1 cover.2.1 cover.2.2.1).2
  obtain ⟨evals, given⟩ := WaysKept.call_evaluated h.reads into
  intro x r mem
  obtain ⟨_, _, typed, refers, known⟩ := reference_type h.laws call mem
  exact evaluated_operand h.laws (wellFormed_iff.mp wf) formed evals (given x r mem) typed refers known produced

/-- The historical argument required by EarlierTargets, before this call returns. -/
theorem FnRow.run_windowCuts (row : FnRow R w src g body)
    (h : StaticPremises w permits src env start received) (hg : g ∈ (R.source src).fns)
    (run : R.Run src p a inputs) (name : p.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (v : SValuation) (admitted : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    WindowCuts body.row (st.applyAll before) info v a1 := by
  exact row.cuts_of_operands h hg name into state cover
    (run_call_operands h hg run name into state taken v admitted cover)

theorem FnRow.windowCuts {s : StrandId} {id : ActId} {ms : List (Machine SourcePt)}
    (row : FnRow R w src g body) (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (trace : R.Traced src s id ms p a inputs) (name : p.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      WindowCuts body.row (st.applyAll before) info v a1 :=
  row.run_windowCuts h hg (traced_run trace) name into state taken

/-- The safety application supplies universal version facts separately
from the trace. Apply both at the same function row and valuation. -/
theorem FnRow.windows_agree {s : StrandId} {id : ActId} {ms : List (Machine SourcePt)}
    (row : FnRow R w src g body) (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (trace : R.Traced src s id ms p a inputs) (name : p.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (values : ValuesAt body.row (fun _ => False) (R.symbolic src) (R.derives src) p a inputs)
    (support : ActsSupport body.row id st before a inputs) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ z path,
        t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (z, path) →
        (contentValue (evalAll (R.setting src) v (st.applyAll before)) t.before).bind (·.at? path) =
          ownedAt a1.store z := by
  obtain ⟨_, formed, call⟩ := call_transfer h.accepts h.reads into state
  have wf := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
  have held := support.apply h.laws wf formed taken (values st state)
  intro v given cover op table
  have cuts := row.windowCuts h hg trace name into state taken v given cover
  exact windows_before h.laws (CallWrites.call_rooted call) cover (held v given cover)
    (fun _ _ _ _ _ value => value.agrees) cuts table

#print axioms FnRow.run_windowCuts
#print axioms FnRow.windowCuts

end Kernel.ReferentVersions
