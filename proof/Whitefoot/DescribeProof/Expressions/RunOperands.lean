import Whitefoot.DescribeProof.Expressions.RunOrigins
import Whitefoot.DescribeProof.Expressions.PlacePremises
import Whitefoot.DescribeProof.PassedParents
import Whitefoot.DescribeProof.ReferentVersions.RunOperands

/-! # Parent operands at the formation cut (#2272)

A divided reference either has a valid holder at this cut or needs
paths from its earlier producer. Only the latter case needs a walk
back over the intervening acts.
-/

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences ReferentVersions

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

theorem OperandPremises.run_operands_at (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {v : SValuation}
    (edge : OnEdge R src m prior s f (act :: rest) st a inputs) (holds : inputs v)
    (cover : CoversUnder (R.setting src) st a v) :
    ∃ names tail, ReadyOperands st v names ∧ st.temporariesKept names (act :: (rest ++ tail)) = true := by
  obtain ⟨_, _, h⟩ := given.premises
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have name : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨S, b, pre, tail, priorVals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  have was : OperandsAt S b priorVals := by
    cases origin with
    | point _ _ state stands => exact ReferentVersions.run_operands h hg (standing_run stands) name _ state
    | called _ before _ info initial _ _ _ _ _ _ into state stands first _ _ _ =>
      obtain ⟨call, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads into state
      have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
      have ok := transfers_formed R src h.accepts h.reads _ initial before transfer
      have grown := (Identities.acts_ok h.laws before initial well ok).2
      have point := ReferentVersions.run_operands h hg (standing_run stands) name _ state
      intro w from_ took place _
      obtain ⟨u, hu, cov, keeps⟩ := from_.1
      have old := (transfer_operands h hg name transfer first point u hu cov.1 cov.2.1 cov.2.2.1).1
      exact (old.returned h.laws (wellFormed_iff.mp grown) call keeps
        (took.trans cov.1.symm) (place.trans cov.2.1.symm)).restart
  obtain ⟨names, ready, kept⟩ :=
    (prefix_operands h hg name listed taken was v holds cover.1 cover.2.1 cover.2.2.1).1
  exact ⟨names, tail, ready, kept⟩

/-- A known parent without a holder comes from a strictly earlier act
on this edge. The initial temporary of a call continuation is excluded
because extending the nodes cannot give that result a known target. -/
theorem OperandPremises.temporary_parent (given : OperandPremises env start received m prior s f K fn rd q written)
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} {ref : String}
    (edge : OnEdge R src m prior s f (act :: rest) st a inputs)
    (parent : ref ∈ act.divides) (empty : st.holdersOf ref = [])
    (typed : ((st.tyOf (st.canon ref)).bind (R.setting src).referent).isSome = true)
    (known : st.placesKnown ref = true) :
    ∃ earlier producer since name b c priorVals after,
      OnEdge R src m prior s f (producer :: (since ++ act :: rest)) earlier b priorVals ∧
      ActsTaken (R.setting src) earlier [producer] b c priorVals after ∧
      ActsTaken (R.setting src) (earlier.perform producer) since c a after inputs ∧
      st = (earlier.perform producer).applyAll since ∧ producer.makesReference? = some name ∧
      (earlier.perform producer).canon name = st.canon ref ∧
      ∀ step ∈ since, step.mayEnd = false := by
  obtain ⟨_, _, h⟩ := given.premises
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have fnName : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨S, a0, pre, tail, vals, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  obtain ⟨formed, begins⟩ := transfers_start R src h.accepts h.reads _ _ _ listed
  have wf := wellFormed_iff.mpr (known_along_static (pre := []) (post := pre ++ act :: (rest ++ tail))
    h hg listed fnName).1
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨sub, wf'⟩ := Identities.acts_ok h.laws pre S wf formed.1
  obtain ⟨made, kept, initial⟩ : ∃ made, S.temporariesKept made (pre ++ act :: (rest ++ tail)) = true ∧
      ∀ x ∈ made, S.has x = true ∧ S.placesKnown x = false := by
    rcases begins with ⟨_, ok⟩ | ⟨T, before, info, state, ok, call, rfl, kept⟩
    · exact ⟨[], ok, by simp⟩
    have well := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    refine ⟨_, kept, ?_⟩
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact result_unknown h.laws (Identities.acts_ok h.laws before T well ok).2 call
  obtain ⟨now, keptNow, each⟩ := PassedLive.kept_split pre kept
  simp only [State.temporariesKept, Bool.and_eq_true] at keptNow
  have divided := List.all_eq_true.1 keptNow.1.1.2 ref parent
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at divided
  simp [typed, empty] at divided
  rcases each _ divided with ⟨mem, _⟩ | ⟨before, producer, since, name, rfl, makes, safe, eq⟩
  · obtain ⟨has, unknown⟩ := initial _ mem
    have cannot := (HeldReferences.known_in wf wf' sub has).trans unknown
    have ok := (RootTypes.formed_cons formed.2).1
    unfold State.placesKnown at cannot
    rw [known_canon _ _ (canon_of_has wf' (PassedLive.parent_known ok parent))] at cannot
    exact absurd (known.symm.trans cannot) (by decide)
  obtain ⟨b, priorVals, first, later⟩ := FormsProof.taken_split before taken
  obtain ⟨c, after, one, remaining⟩ := FormsProof.taken_split [producer] (ys := since) later
  refine ⟨S.applyAll before, producer, since, name, b, c, priorVals, after,
    ⟨S, a0, before, tail, vals, ?_, rfl, origin, first⟩, one, remaining,
    RootTypes.applyAll_append S before (producer :: since), makes, eq, safe⟩
  simpa only [List.append_assoc, List.cons_append] using listed

end Edge

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {ref : String} {t : RefTarget} {h : Held} {tr ty : σ.Ty}

/-- For a held source the holder itself is a spot. A different binding
with equal content cannot supply the target or the validity guard. -/
theorem RunOrigins.held (laws : StateLaws σ) (wf : st.WellFormed = true)
    (plain : PlainBindings st) (valid : PassedLive.ParentValid st a v ref)
    (holders : st.holdersOf ref ≠ []) (known : st.placesKnown ref = true)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : σ.referent tr = some ty)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    {version : String} (current : st.rootVer t.root = some version) :
    RunOrigins st v a t.root h ty := by
  have canon := canon_of_has wf (has_of_tyOf typed)
  obtain ⟨⟨r, ver⟩, mem, p, place, live, _⟩ :=
    heldReferenceValid_source (PassedLive.holder_valid_of valid canon holders) holders
  obtain ⟨root, targets, places, types⟩ := holder_link_of_plain laws wf plain mem
  have value : contentIn (evalAll σ v st) ver = some h := by
    rcases (holder_kind mem).2 with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
    · obtain ⟨among, named⟩ := node?_mem node
      rw [← named] at content
      have read := val_content wf among kind content
      unfold nodeContent at read
      rw [kind] at read
      exact read
    · obtain ⟨among, named⟩ := node?_mem node
      have read := node_content wf v among
      unfold evalNode nodeContent at read
      rw [kind] at read
      rw [← named]
      exact read.trans content
    · exact absurd kind (plain r ver n old _ root node)
  have selected := one
  rw [← targetsOf_canon _ canon, targets] at selected
  have knownVer : st.placesKnown ver = true := by
    rw [← places]
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known
  have typeVer := types.symm.trans typed
  obtain ⟨base, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer wf _ (mem_of_lookup _ current)))
  refine ⟨version, base, current, type, ?_⟩
  intro x hx
  refine ⟨x, ?_, ledFrom_self _ _ _⟩
  unfold rootSpots
  apply List.mem_append_right
  refine List.mem_flatMap.2 ⟨(r, ver), root, ?_⟩
  change a.place r = some p at place
  simp [value, typeVer, refers, selected, place, live, knownVer, hx]

/-- Every target of a parented root interval is unconditional. The
operand invariant bounds the filtered list by one, and formation
excludes an empty list. -/
theorem RunOrigins.bound_parent (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len root lo hi : String} {path : SPath} {mode : RangeMode} {e : Term}
    {names : List String} {tail : List (Act σ)}
    (ready : ReadyOperands st v names)
    (kept : st.temporariesKept names (.formRange name len root path tr (.interval mode lo hi (some ref)) e :: tail) = true)
    (formed : (Act.formRange name len root path tr (.interval mode lo hi (some ref)) e).formedIn st = true)
    (valid : PassedLive.ParentValid st a v ref) (holders : st.holdersOf ref ≠ [])
    (refers : σ.referent tr = some ty)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h) :
    RunOrigins st v a root h ty := by
  obtain ⟨ver, current, _⟩ := KnownReferents.FixedSource.interval formed
  have checks := formed
  simp only [Act.formedIn, Bool.and_eq_true] at checks
  have selector := checks.2.2
  dsimp only at selector
  simp only [Bool.and_eq_true] at selector
  obtain ⟨⟨⟨some_, known⟩, same⟩, each⟩ := selector
  have type := sameTy_some laws same
  have reads : st.readsVal ref = true :=
    List.all_eq_true.1 checks.1.1.2 ref (List.mem_append_right _ List.mem_cons_self)
  have atRef := ready.divided laws (wellFormed_iff.mp wf) kept
    (ref := ref) List.mem_cons_self reads known (by rw [type, Option.bind_some, refers]; rfl)
  have canon := canon_of_has wf (has_of_tyOf type)
  have selected := atRef h content
  dsimp only at selected
  rw [targetsOf_canon _ canon] at selected
  have all : ∀ x ∈ st.targetsOf st.nodes.length ref,
      x.root = root ∧ x.selected v (evalAll σ v st) = true := by
    intro x mem
    have ok := List.all_eq_true.1 each x mem
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨ok.1.1.1.1, ?_⟩
    unfold RefTarget.selected
    rw [List.isEmpty_iff.1 ok.1.2, Option.isNone_iff_eq_none.1 ok.2]
    rfl
  rcases selected with empty | ⟨target, one, _⟩
  · rw [List.filter_eq_self.mpr (fun x mem => (all x mem).2)] at empty
    rw [empty] at some_
    cases some_
  have mem : target ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self :
      target ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)))).1
  have eq := (all target mem).1
  rw [← eq] at current ⊢
  exact RunOrigins.held laws wf ready.plain valid holders known content type refers one current

/-- The earlier operand is asked for at its original covered valuation.
The fresh inputs supplied for the slice cannot select another parent. -/
theorem RunOrigins.slice_output (laws : StateLaws σ) (wf : st.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {tr : σ.Ty} {e : Term}
    {c : ArrivalAt σ} {inputs : SValuation → Prop} {w : SValuation} {t : RefTarget}
    (formed : (Act.slice name len ref mode lo hi tr e).formedIn st = true)
    (made : FromAct st (.slice name len ref mode lo hi tr e) a c inputs w)
    (covered : CoversUnder σ (st.perform (.slice name len ref mode lo hi tr e)) c w)
    (content : let T := st.perform (.slice name len ref mode lo hi tr e);
      contentIn (evalAll σ w T) (T.canon name) = some h)
    (refers : σ.referent tr = some ty)
    (one : let T := st.perform (.slice name len ref mode lo hi tr e);
      (T.targetsOf T.nodes.length name).filter (RefTarget.selected w (evalAll σ w T)) = [t])
    (earlier : ∀ v, inputs v → CoversUnder σ st a v → PassedLive.ParentValid st a v ref → ∀ parent,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [parent] →
      (∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
        RunOrigins st v a parent.root (.range b es ks) ty) ∧
      (∀ p ks base, contentIn (evalAll σ v st) (st.canon ref) = some (.ref p ks) →
        (st.tyOf (st.canon ref)).bind σ.referent = some base →
        RunOrigins st v a parent.root (.ref p ks) base)) :
    let T := st.perform (.slice name len ref mode lo hi tr e)
    T.rootVer t.root = some t.ver ∧ RunOrigins T w c t.root h ty := by
  obtain ⟨same, v, batch, admitted, before, fresh, taken, after, value⟩ :=
    IntervalInput.slice laws wf formed made covered content
  subst c
  obtain ⟨parent, selected, _, _⟩ := RunOrigins.slice_parent formed after one
  have supplied : Later st st v (v.supply batch) := .supply wf fresh
  have read := formed
  simp only [Act.formedIn, Bool.and_eq_true] at read
  have has_ : st.has (st.canon ref) = true := has_of_isVal read.1.1.1.1.1.2
  obtain ⟨_, type⟩ := tyOf_of_has has_
  have known : Known st ref := RootTypes.known_of_ty (st := st) (x := ref) type
  obtain ⟨range, storage⟩ := earlier v admitted before
    (PassedLive.parent_valid List.mem_cons_self fresh taken) parent
    ((filter_later supplied known has_).symm.trans selected)
  obtain ⟨target, unique, _, _, current, origin⟩ := RunOrigins.slice_taken laws formed taken after value refers selected
    (fun b es ks held => (range b es ks ((supplied.content has_).symm.trans held)).later supplied)
    (fun p ks base held typed => (storage p ks base ((supplied.content has_).symm.trans held) typed).later supplied)
  have eq : target = t := (List.cons.inj (unique.symm.trans one)).1
  subst target
  exact ⟨current, origin⟩

end Kernel.DescribeProof
