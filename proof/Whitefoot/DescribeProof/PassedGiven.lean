import Whitefoot.DescribeProof.CallEdges
import Whitefoot.DescribeProof.PassedParents
import Whitefoot.DescribeProof.Transfers

/-!
# Each reference a call is passed is live (part L8, #2162)

What evaluates a call's arguments gives each reference the call is passed by one of
its acts (`CallEdges.Given.evaluated`). That act forms the reference, or reads a
variable that holds it whole: a literal has no targets, and a measure, a part of a
value and what is read through a reference have no type of references
(`path_plain`). So the reference is live where the call is made (`passed_live`),
where the bindings moved among the arguments end nothing the reference selects or
depends on, and none of them holds it.
-/

namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes
open StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- What a path of steps reaches is no reference [REF-1]. -/
theorem path_plain (laws : StateLaws σ) : ∀ {path : SPath} {t u : σ.Ty}, pathTy σ t path = some u →
    (path ≠ [] ∨ σ.referent t = none) → σ.referent u = none
  | [], t, u, h, how => by
    have same : t = u := Option.some.inj h
    rw [← same]
    exact how.resolve_left fun no => no rfl
  | .field f :: path, t, u, h, _ => by
    obtain ⟨⟨i, t'⟩, found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.field t f).bind fun (_, t) => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inl ⟨f, i, found⟩)))
  | .payload vn f :: path, t, u, h, _ => by
    obtain ⟨⟨i, t'⟩, found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.payloadField t vn f).bind fun (_, t) => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inr (.inl ⟨vn, f, i, found⟩))))
  | .index _ :: path, t, u, h, _ => by
    obtain ⟨t', found, h⟩ := Option.bind_eq_some_iff.1
      (show ((σ.element t).bind fun t => pathTy σ t path) = some u from h)
    exact path_plain laws h (.inr (laws.part_plain t t' (.inr (.inr found))))

/-- The acts of an evaluation leave every root its place. -/
theorem operands_place : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
    OperandActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out → (∃ v, out v) →
      b.place = a.place
  | [], _, _, _, _, _, _, _, taken, _ => by
    cases taken
    rfl
  | act :: acts, st, a, b, prior, out, evals, formed, taken, some_ => by
    obtain ⟨one, rest⟩ := formed_cons formed
    cases taken with
    | cons _ _ _ _ a' _ _ _ here later =>
      obtain ⟨_, v, batch, holds, covers, _, took, _⟩ := taken_from later some_
      exact (operands_place (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later some_).trans
        (operand_act_place (evals act List.mem_cons_self) one took (show v.place = a.place from covers.2.1))

/-- An act that led to some valuation was taken from a covered one. -/
theorem one_covered {st : State σ} {act : Act σ} {b c : ArrivalAt σ} {there after : SValuation → Prop}
    (step : ActsTaken σ st [act] b c there after) (some_ : ∃ v, after v) : ∃ u, there u ∧ CoversUnder σ st b u := by
  cases step with
  | cons _ _ _ _ _ _ _ _ here nil_ =>
    cases nil_
    obtain ⟨_, u, batch, holds, covers, _⟩ := some_
    exact ⟨u, holds, covers⟩

/-- A reference one of the acts of an evaluation gives is live after them, where
the bindings they move end nothing it selects or depends on (`spare`), and none of
them is the binding it was read from (`own`). -/
theorem passed_live (laws : StateLaws σ) {st : State σ} (w : WF st) {acts : List (Act σ)} {a0 a : ArrivalAt σ}
    {inputs out : SValuation → Prop} {r : String} {v : SValuation} {h : Held} {ty rty : σ.Ty}
    (formed : st.actsFormed acts = true) (evals : OperandActs acts) (kept : st.temporariesKept [] acts = true)
    (taken : ActsTaken σ st acts a0 a inputs out) (gives : GivesValue acts r) (holds : out v)
    (covers : CoversUnder σ (st.applyAll acts) a v)
    (content : contentIn (evalAll σ v (st.applyAll acts)) ((st.applyAll acts).canon r) = some h)
    (refers : h.targets.isSome = true) (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon r) = some ty)
    (isRef : σ.referent ty = some rty) (plain : ∀ s, Act.read r s [] ∈ acts → st.formal? s = none)
    (spare : Spared h a0 acts)
    (own : ∀ root ver p s q, Act.write root [] .consumed ver ∈ acts → a0.place root = some p →
      Act.read r s [] ∈ acts → a0.place s = some q → p.root ≠ q.root) :
    LiveReference st a0 inputs acts a out v r := by
  obtain ⟨before, act, since, rfl, named⟩ := gives
  obtain ⟨b, there, first, tail⟩ := FormsProof.taken_split before taken
  obtain ⟨c, after, step, rest⟩ := FormsProof.taken_split [act] (ys := since) tail
  obtain ⟨formed1, tail1⟩ := formed_append formed
  obtain ⟨one, later⟩ := formed_cons tail1
  have wb : WF (st.applyAll before) := applyAll_wf laws w formed1
  have ws : WF ((st.applyAll before).perform act) := RootTypes.perform_wf laws wb one
  have wf : WF (st.applyAll (before ++ act :: since)) := applyAll_wf laws w formed
  have evals1 : OperandActs before := fun x mem => evals x (by simp [mem])
  have evalsAct : operandAct act = true := evals act (by simp)
  have evals2 : OperandActs since := fun x mem => evals x (by simp [mem])
  have some1 : ∃ v, after v := taken_from rest ⟨v, holds⟩
  have some0 : ∃ v, there v := taken_from step some1
  have place1 : b.place = a0.place := operands_place evals1 formed1 first some0
  have place2 : c.place = a0.place :=
    (operands_place (operand_one evalsAct) (by simp [State.actsFormed, one]) step some1).trans place1
  have split_ : st.applyAll (before ++ act :: since) = ((st.applyAll before).perform act).applyAll since :=
    RootTypes.applyAll_append st before (act :: since)
  have stay := (operands_keep laws ws later evals2).2.2.1
  -- the value's type is one of references
  have reference : ∀ u, valueTy ((st.applyAll before).perform act) r = some u → σ.referent u ≠ none := by
    intro u is none_
    have there_ : valueTy (((st.applyAll before).perform act).applyAll since) r = some u :=
      (keeps_acts laws ws later).value is
    rw [← split_] at there_
    have same : ty = u := Option.some.inj (type.symm.trans there_)
    rw [← same, isRef] at none_
    cases none_
  -- one the act formed
  have made : act.givesReference = true → (st.applyAll before).has r = false →
      ((st.applyAll before).perform act).has r = true →
        LiveReference st a0 inputs (before ++ act :: since) a out v r := by
    intro givesRef new now
    have known : (st.applyAll (before ++ act :: since)).has r = true := by
      obtain ⟨n, mem, called⟩ := has_iff.1 now
      rw [split_, ← called]
      exact has_of_mem (stay n mem)
    refine live_made laws w formed first step rest givesRef new now
      (fun ref isParent => parent_live laws w (before.length + 1) (Nat.lt_succ_self _) formed evals kept first step
        isParent) (by rw [wf.canon known] at content; exact content) evals2 fun _ _ _ => ?_
    exact fun root ver p mem at_ => spare root ver p (by simp [mem]) (by rw [← place2]; exact at_)
  cases act with
  | lit name x u =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    exfalso
    have found : ((st.applyAll before).perform (.lit r x u)).node? r = some ⟨r, .val (.lit x), u⟩ := by
      show ((st.applyAll before).addValue r (.lit x) u).node? r = _
      unfold State.node?
      rw [addValue_nodes]
      exact addNode_node?_self _ r _ u (fresh_parts one).1
    have mem := stay _ (node?_mem found).1
    rw [← split_] at mem
    have same : (st.applyAll (before ++ .lit r x u :: since)).canon r = r := wf.canon (has_of_mem mem)
    rw [same] at content
    have is : some (Held.owned x) = some h := val_content wf.wellFormed mem rfl content
    rw [← Option.some.inj is] at refers
    cases refers
  | read name s path =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    cases path with
    | cons x path =>
      obtain ⟨t, u, _, reached, value⟩ := value_read laws wb one
      exact absurd (path_plain laws reached (.inl (by simp))) (reference u value)
    | nil =>
      obtain ⟨u, _, coversU⟩ := one_covered step some1
      obtain ⟨ver, _, isVer, _⟩ := read_version one
      obtain ⟨q, at_, _⟩ := coversU.2.2.2.1 (s, ver) (StateProof.mem_of_lookup _ isVer)
      obtain ⟨names, known, _⟩ := operands_keep laws w formed1 evals1
      refine live_held laws w formed step rest holds covers ((formal?_of_eq known names s).trans (plain s (by simp)))
        evals2 content refers at_ (fun root ver p mem there_ => ?_) fun root ver p mem there_ => ?_
      · exact spare root ver p (by simp [mem]) (by rw [← place1]; exact there_)
      · exact own root ver p s q (by simp [mem]) (by rw [← place1]; exact there_) (by simp)
          (by rw [← place1]; exact at_)
  | readThrough name ref path =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    obtain ⟨u, reached, value⟩ := value_readThrough laws wb one
    obtain ⟨t, isT, reached⟩ := Option.bind_eq_some_iff.1 reached
    obtain ⟨t0, _, isT⟩ := Option.bind_eq_some_iff.1 isT
    exact absurd (path_plain laws reached (.inr (laws.referent_not_reference t0 t isT))) (reference u value)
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
  | form name root path u extent =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    cases extent with
    | some _ => simp [operandAct] at evalsAct
    | none =>
      obtain ⟨one_, two, three⟩ := form_names one (.inl ⟨root, path, u, rfl⟩)
      exact made one_ two three
  | formRange name len root path u sel e =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    obtain ⟨one_, two, three⟩ := form_names one (.inr (.inl ⟨len, root, path, u, sel, e, rfl⟩))
    exact made one_ two three
  | refPart name ref path u =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    obtain ⟨one_, two, three⟩ := form_names one (.inr (.inr (.inl ⟨ref, path, u, rfl⟩)))
    exact made one_ two three
  | slice name len ref mode lo hi u e =>
    have eq : r = name := (Option.some.inj named).symm
    subst eq
    obtain ⟨one_, two, three⟩ := form_names one (.inr (.inr (.inr ⟨len, ref, mode, lo, hi, u, e, rfl⟩)))
    exact made one_ two three
  | _ => cases named

/-- In an accepted program, the acts that evaluate a call's arguments use no
temporary reference that one of them could have ended. -/
theorem continuation_kept {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src) {p : SPt}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (h : (p, before, info) ∈ (R.symbolic src).continuations) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) : st.temporariesKept [] before = true := by
  unfold SrcCode.continuations at h
  obtain ⟨q, hq, made⟩ := List.mem_filterMap.1 h
  split at made
  · rename_i into
    cases made
    have here := (acceptedCodeFormed R src accepts reads).2 q hq
    unfold SymCode.formedAt at here
    dsimp only at here
    rw [Bool.and_eq_true, Bool.and_eq_true] at here
    have kept := here.1.2
    unfold SymCode.temporariesKept at kept
    have into' : SymCode.into (R.symbolic src) q = _ := into
    dsimp only at kept
    rw [into', Bool.and_eq_true] at kept
    have one := List.all_eq_true.1 kept.1 _ (List.mem_append_left _ (List.mem_singleton_self _))
    have state' : stateAt (R.symbolic src) (R.derives src) _ = some st := state
    simpa only [state', Option.all_some] using one
  · cases made

end Kernel.DescribeProof.PassedLive
