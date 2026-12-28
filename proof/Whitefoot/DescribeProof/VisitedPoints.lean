import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.Runs
import Whitefoot.DescribeProof.TransfersFormed
import Whitefoot.DescribeProof.VersionsKept

/-!
# The points an activation has left, and the values a loop keeps

`Reader.Traced` says that a run reads an execution. `Walked` reads the same
run and also lists each point it left, newest first (`Leg`), so that two
readers of a run speak of the same earlier visit of a loop's header. `Since`
says that every point left from a visit on keeps the nodes of a state, in
use the state on entering the loop. It names no valuation.

Two consequences relate the valuations of two visits.

- `walked_back`: every valuation the run admits now comes from one it
  admitted at the visit, with the same values in the entering state. It also
  covers that visit where coverage goes back over what other sources do
  (`SettledBack`).
- `carried_forward`: valuations chosen one after another from the visit on
  have the same values in the entering state. Each choice has to link to the
  one before it (`Leg.Links`), which `Leg.links_step` and `Leg.links_again`
  give from the `KeepsInputs` of an edge. That a next choice exists is not
  said here: it takes what the edge asks to cover its destination.
-/

namespace Kernel.DescribeProof

open StateProof FormsProof

variable {R : Reader} {src : SourceProgram}

/-- A point an activation has left. `turns` lists the machines up to the one
it left it in, and `a` is the arrival it left from, after what other sources
did there. A transfer keeps the values of the state `st` there. On an edge
back to a loop's header it keeps only those that are also in the state on
entering that loop (`entering`). -/
structure Leg (R : Reader) (src : SourceProgram) where
  turns : List (Machine SourcePt)
  p : SPt
  a : ArrivalAt (R.setting src)
  inputs : SValuation → Prop
  st : State (R.setting src)
  entering : Option (State (R.setting src)) := none

/-- What the transfer out of the point keeps has every node of `E`. -/
def Leg.Holds (k : Leg R src) (E : State (R.setting src)) : Prop :=
  (∀ n ∈ E.nodes, n ∈ k.st.nodes) ∧ ∀ t, k.entering = some t → ∀ n ∈ E.nodes, n ∈ t.nodes

/-- The transfer out of the point keeps the value of each node it holds. -/
def Leg.Links (k : Leg R src) (v w : SValuation) : Prop :=
  ∀ E : State (R.setting src), E.WellFormed = true → k.Holds E → KeepsInputs E v w

/-- A run that reads an execution, with the points it left, newest first. The
steps of other sources (`later`, `settles`) leave no point. -/
inductive Walked (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) :
    List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → List (Leg R src) → Prop
  | entry (ms : List (Machine SourcePt)) (p : SPt) (sig : EntrySig (R.setting src)) (a : ArrivalAt (R.setting src)) :
      SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a → R.AtMachine src ms act a →
      R.BeginsAt src s act ms p a → Walked R src s act ms p a (fun _ => True) []
  | along (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (st : State (R.setting src)) (legs : List (Leg R src)) :
      Walked R src s act ms p a before legs → stateAt (R.symbolic src) (R.derives src) p = some st →
      SymStep (R.symbolic src) (R.derives src) p a before q b after → R.Run src q b after →
      (∀ e eacts h, SymCode.into (R.symbolic src) q ≠ .header e eacts h) →
      Walked R src s act ms q b after (⟨ms, p, a, before, st, none⟩ :: legs)
  | enters (ms : List (Machine SourcePt)) (p q : SPt) (acts : List (Act (R.setting src))) (h : HeaderInfo)
      (st : State (R.setting src)) (a b : ArrivalAt (R.setting src)) (before out : SValuation → Prop)
      (legs : List (Leg R src)) :
      Walked R src s act ms p a before legs → SymCode.into (R.symbolic src) q = .header p acts h →
      stateAt (R.symbolic src) (R.derives src) p = some st → ActsTaken (R.setting src) st acts a b before out →
      R.Run src q b (FromHeader (st.applyAll acts) (st.applyAll acts) h b out) →
      Walked R src s act ms q b (FromHeader (st.applyAll acts) (st.applyAll acts) h b out)
        (⟨ms, p, a, before, st, none⟩ :: legs)
  | again (ms : List (Machine SourcePt)) (p q e : SPt) (acts eacts : List (Act (R.setting src))) (h : HeaderInfo)
      (st est : State (R.setting src)) (a b : ArrivalAt (R.setting src)) (before out : SValuation → Prop)
      (legs : List (Leg R src)) :
      Walked R src s act ms p a before legs → SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → stateAt (R.symbolic src) (R.derives src) e = some est →
      stateAt (R.symbolic src) (R.derives src) p = some st → ActsTaken (R.setting src) st acts a b before out →
      R.Run src q b (FromHeader (est.applyAll eacts) (st.applyAll acts) h b out) →
      Walked R src s act ms q b (FromHeader (est.applyAll eacts) (st.applyAll acts) h b out)
        (⟨ms, p, a, before, st, some (est.applyAll eacts)⟩ :: legs)
  | returned (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
      (a2 : ArrivalAt (R.setting src)) (st : State (R.setting src)) (legs : List (Leg R src)) :
      Walked R src s act ms p a before legs → stateAt (R.symbolic src) (R.derives src) p = some st →
      SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 →
      Walked R src s act ms q b after (⟨ms, p, a, before, st, none⟩ :: legs)
  | later (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
      (inputs : SValuation → Prop) (legs : List (Leg R src)) :
      Walked R src s act ms p a inputs legs → Walked R src s act (m :: ms) p a inputs legs
  | settles (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (legs : List (Leg R src)) :
      Walked R src s act (m :: prior) (SPt.of f.point) a inputs legs →
      Ready m s f ∨ Reader.WaitsAtGuard m s f → f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Walked R src s act (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs legs

/-- `visit` is among the points left, and each one left from it on, itself
included, keeps the nodes of `E`. -/
def Since (legs : List (Leg R src)) (E : State (R.setting src)) (visit : Leg R src) : Prop :=
  ∃ newer older, legs = newer ++ visit :: older ∧ ∀ k ∈ newer ++ [visit], k.Holds E

variable {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)}
  {inputs : SValuation → Prop} {legs : List (Leg R src)} {E : State (R.setting src)}

theorem walked_traced (walk : Walked R src s act ms p a inputs legs) : R.Traced src s act ms p a inputs := by
  induction walk with
  | entry ms p sig a into arrival at_ begins => exact .entry ms p sig a into arrival at_ begins
  | along ms p q a b before after st legs _ _ step run _ ih => exact .along ms p q a b before after ih step run
  | enters ms p q acts h st a b before out legs _ into at_ taken run ih =>
    exact .along ms p q a b before _ ih (.headerEnter q p acts h st a b before out into at_ taken) run
  | again ms p q e acts eacts h st est a b before out legs _ into next entering at_ taken run ih =>
    exact .along ms p q a b before _ ih
      (.headerNext q p e acts eacts h st est a b before out into next entering at_ taken) run
  | returned ms p q a b before after a1 args a2 st legs _ _ back ended ih =>
    exact .returned ms p q a b before after a1 args a2 ih back ended
  | later m ms p a inputs legs _ ih => exact .later m ms p a inputs ih
  | settles m prior f a inputs legs _ ready same settled valid took ih =>
    exact .settles m prior f a inputs ih ready same settled valid took

/-- Every run that reads an execution has the list of the points it left. -/
theorem traced_walked (trace : R.Traced src s act ms p a inputs) : ∃ legs, Walked R src s act ms p a inputs legs := by
  induction trace with
  | entry ms p sig a into arrival at_ begins => exact ⟨_, .entry ms p sig a into arrival at_ begins⟩
  | along ms p q a b before after _ step run ih =>
    obtain ⟨legs, walk⟩ := ih
    cases step with
    | step _ _ acts st _ _ _ _ into at_ taken =>
      exact ⟨_, .along _ _ _ _ _ _ _ st _ walk at_ (.step _ _ _ _ _ _ _ _ into at_ taken) run
        fun _ _ _ eq => by rw [into] at eq; cases eq⟩
    | join _ j fork ins i _ acts st _ a' _ out into input at_ taken =>
      exact ⟨_, .along _ _ _ _ _ _ _ st _ walk at_ (.join _ j fork ins i _ _ _ _ _ _ _ into input at_ taken) run
        fun _ _ _ eq => by rw [into] at eq; cases eq⟩
    | headerEnter _ _ acts h st _ _ _ out into at_ taken =>
      exact ⟨_, .enters _ _ _ _ _ _ _ _ _ _ _ walk into at_ taken run⟩
    | headerNext _ _ e acts eacts h st est _ _ _ out into next entering at_ taken =>
      exact ⟨_, .again _ _ _ _ _ _ _ _ _ _ _ _ _ _ walk into next entering at_ taken run⟩
    | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
      exact ⟨_, .along _ _ _ _ _ _ _ st _ walk at_ (.invariant _ _ _ inv site _ _ _ _ _ into at_ taken) run
        fun _ _ _ eq => by rw [into] at eq; cases eq⟩
  | returned ms p q a b before after a1 args a2 _ back ended ih =>
    obtain ⟨legs, walk⟩ := ih
    have again := back
    cases again with
    | mk _ _ _ _ _ st _ _ _ _ _ _ _ _ _ _ at_ => exact ⟨_, .returned _ _ _ _ _ _ _ _ _ _ st _ walk at_ back ended⟩
  | later m ms p a inputs _ ih =>
    obtain ⟨legs, walk⟩ := ih
    exact ⟨legs, .later m ms p a inputs legs walk⟩
  | settles m prior f a inputs _ ready same settled valid took ih =>
    obtain ⟨legs, walk⟩ := ih
    exact ⟨legs, .settles m prior f a inputs legs walk ready same settled valid took⟩

/-- The run reached each point listed, in the machines before it left it. -/
theorem leg_traced (walk : Walked R src s act ms p a inputs legs) :
    ∀ k ∈ legs, k.turns <:+ ms ∧ R.Traced src s act k.turns k.p k.a k.inputs ∧
      stateAt (R.symbolic src) (R.derives src) k.p = some k.st := by
  induction walk with
  | entry => exact fun _ mem => absurd mem List.not_mem_nil
  | along _ _ _ _ _ _ _ _ _ walk at_ _ _ _ ih =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨List.suffix_refl _, walked_traced walk, at_⟩
    · exact ih k mem
  | enters _ _ _ _ _ _ _ _ _ _ _ walk _ at_ _ _ ih =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨List.suffix_refl _, walked_traced walk, at_⟩
    · exact ih k mem
  | again _ _ _ _ _ _ _ _ _ _ _ _ _ _ walk _ _ _ at_ _ _ ih =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨List.suffix_refl _, walked_traced walk, at_⟩
    · exact ih k mem
  | returned _ _ _ _ _ _ _ _ _ _ _ _ walk at_ _ _ ih =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨List.suffix_refl _, walked_traced walk, at_⟩
    · exact ih k mem
  | later m ms _ _ _ _ _ ih => exact fun k mem => ⟨(ih k mem).1.trans (List.suffix_cons m ms), (ih k mem).2⟩
  | settles _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-! ## Back to the visit -/

/-- A valuation that covers what other sources left at a point covers the
arrival there before them. #2199's `covered_before` gives it where the
parameters of the state are roots (`ParameterRoot`). -/
def SettledBack (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) : Prop :=
  ∀ ms p (a b : ArrivalAt (R.setting src)) inputs, R.Traced src s act ms p a inputs →
    Settles (R.symbolic src) (R.derives src) p inputs a b → b.took = a.took →
    ∀ st, stateAt (R.symbolic src) (R.derives src) p = some st → ∀ v, inputs v →
      CoversUnder (R.setting src) st b v → CoversUnder (R.setting src) st a v

private theorem acts_from {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {before after : SValuation → Prop} (taken : ActsTaken σ st acts a b before after) :
    st.WellFormed = true → st.actsFormed acts = true → ∀ w, after w → ∃ v, before v ∧ KeepsInputs st v w ∧
      (CoversUnder σ (st.applyAll acts) b w → CoversUnder σ st a v) := by
  induction taken with
  | nil => exact fun _ _ w hw => ⟨w, hw, fun _ _ => rfl, fun h => h⟩
  | cons st act acts a a' b before after _ _ ih =>
    intro wf formed w hw
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    obtain ⟨u, from_, keep, _⟩ := ih next formed.2 w hw
    obtain ⟨v, hv, covers, first⟩ := fromAct_keeps from_
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf next sub keep), fun _ => covers⟩

private def Back (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) (E : State (R.setting src))
    (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (legs : List (Leg R src)) : Prop :=
  ∀ newer l older, legs = newer ++ l :: older → (∀ k ∈ newer ++ [l], k.Holds E) → ∀ w, inputs w →
    ∃ z, l.inputs z ∧ KeepsInputs E z w ∧
      (SettledBack R src s act →
        (∀ T, stateAt (R.symbolic src) (R.derives src) p = some T → CoversUnder (R.setting src) T a w) →
        CoversUnder (R.setting src) l.st l.a z)

private theorem back_cons {k : Leg R src} {q : SPt} {b : ArrivalAt (R.setting src)} {after : SValuation → Prop}
    (state : stateAt (R.symbolic src) (R.derives src) k.p = some k.st)
    (edge : ∀ w, after w → ∃ v, k.inputs v ∧ (k.Holds E → KeepsInputs E v w) ∧
      ((∀ T, stateAt (R.symbolic src) (R.derives src) q = some T → CoversUnder (R.setting src) T b w) →
        CoversUnder (R.setting src) k.st k.a v))
    (ih : Back R src s act E k.p k.a k.inputs legs) : Back R src s act E q b after (k :: legs) := by
  intro newer l older eq holds w hw
  obtain ⟨v, hv, keep, covers⟩ := edge w hw
  cases newer with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    exact ⟨v, hv, keep (holds _ (by simp)), fun _ => covers⟩
  | cons x newer =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, rest⟩ := eq
    obtain ⟨z, hz, past, cov⟩ := ih newer l older rest (fun y hy => holds y (List.mem_cons_of_mem _ hy)) v hv
    refine ⟨z, hz, Identities.keeps_trans past (keep (holds _ (by simp))), fun back full => cov back fun T at_ => ?_⟩
    obtain rfl := Option.some.inj (state.symm.trans at_)
    exact covers full

private theorem walked_from (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (wfE : E.WellFormed = true) (walk : Walked R src s act ms p a inputs legs) :
    Back R src s act E p a inputs legs := by
  have forms := acceptedTransfersFormed R src accepts reads laws
  have code := acceptedCodeFormed R src accepts reads
  have wf := Formed.accepted_wellFormed R src accepts reads laws
  -- An edge that keeps the values its acts leave, from where they cover.
  have acted : ∀ {p st acts} {a b : ArrivalAt (R.setting src)} {before out : SValuation → Prop} {y w : SValuation},
      stateAt (R.symbolic src) (R.derives src) p = some st → st.actsFormed acts = true →
      ActsTaken (R.setting src) st acts a b before out → out y →
      CoversUnder (R.setting src) (st.applyAll acts) b y → KeepsInputs (st.applyAll acts) y w →
      ∃ v, before v ∧ KeepsInputs st v w ∧ CoversUnder (R.setting src) st a v := by
    intro p st acts a b before out y w at_ ok taken hy covers keep
    obtain ⟨v, hv, first, cov⟩ := acts_from laws taken (wf _ _ at_) ok y hy
    obtain ⟨sub, grown⟩ := Identities.acts_ok laws acts st (wf _ _ at_) ok
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down (wf _ _ at_) grown sub keep), cov covers⟩
  induction walk with
  | entry =>
    intro newer l older eq
    simp at eq
  | along ms p q a b before after st legs walk at0 step run plain ih =>
    refine back_cons at0 (fun w hw => ?_) ih
    obtain ⟨t, here, _⟩ := forms.state q b after run
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 here)
    cases step with
    | step _ _ acts st' _ _ _ _ into at_ taken =>
      obtain rfl := Option.some.inj (at0.symm.trans at_)
      have ok := forms.step _ _ _ _ into at_
      rw [into] at made
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      subst made
      obtain ⟨v, hv, keep, cov⟩ := acts_from laws taken (wf _ _ at_) ok w hw
      exact ⟨v, hv, fun h => Identities.keeps_down wfE (wf _ _ at_) h.1 keep, fun full =>
        cov (covers_down laws (Identities.acts_ok laws acts _ (wf _ _ at_) ok).2 (eq ▸ full t here))⟩
    | join _ j fork ins i _ acts st' _ a' _ out into input at_ taken =>
      obtain rfl := Option.some.inj (at0.symm.trans at_)
      obtain ⟨ok, fresh⟩ := forms.join _ _ _ _ _ _ _ into (List.mem_of_getElem? input) at_
      obtain ⟨y, hy, covers, rfl⟩ := hw
      obtain ⟨v, hv, keep, cov⟩ := acted at_ ok taken hy covers (Identities.keeps_atJoin fresh y a' i)
      exact ⟨v, hv, fun h => Identities.keeps_down wfE (wf _ _ at_) h.1 keep, fun _ => cov⟩
    | headerEnter _ _ acts h st' _ _ _ out into => exact absurd into (plain _ _ _)
    | headerNext _ _ e acts eacts h st' est _ _ _ out into => exact absurd into (plain _ _ _)
    | invariant _ _ acts inv site st' _ _ _ out into at_ taken =>
      obtain rfl := Option.some.inj (at0.symm.trans at_)
      obtain ⟨y, hy, covers, same⟩ := hw
      obtain ⟨v, hv, keep, cov⟩ := acted at_ (forms.invariant _ _ _ _ _ _ into at_) taken hy covers same
      exact ⟨v, hv, fun h => Identities.keeps_down wfE (wf _ _ at_) h.1 keep, fun _ => cov⟩
  | enters ms p q acts h st a b before out legs walk into at_ taken run ih =>
    refine back_cons at_ (fun w hw => ?_) ih
    obtain ⟨y, hy, covers, same, _⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ := acted at_ (forms.header _ _ _ _ _ into at_) taken hy covers same
    exact ⟨v, hv, fun h => Identities.keeps_down wfE (wf _ _ at_) h.1 keep, fun _ => cov⟩
  | again ms p q e acts eacts h st est a b before out legs walk into next entering at_ taken run ih =>
    refine back_cons at_ (fun w hw => ?_) ih
    obtain ⟨t, here, _⟩ := forms.state _ _ _ run
    obtain ⟨y, hy, covers, same, _⟩ := hw
    obtain ⟨v, hv, keep, cov⟩ := acts_from laws taken (wf _ _ at_) ((formed_into code here).1 p acts next st at_) y hy
    have outer := (Identities.acts_ok laws eacts est (wf _ _ entering) (forms.header _ _ _ _ _ into entering)).2
    exact ⟨v, hv, fun h => Identities.keeps_trans (Identities.keeps_down wfE (wf _ _ at_) h.1 keep)
      (Identities.keeps_down wfE outer (h.2 _ rfl) same), fun _ => cov covers⟩
  | returned ms p q a b before after a1 args a2 st legs walk at0 back ended ih =>
    refine back_cons at0 (fun w hw => ?_) ih
    cases back with
    | mk _ _ pre post info st' _ _ _ _ _ _ _ params result into at_ taken _ _ _ _ rest =>
      obtain rfl := Option.some.inj (at0.symm.trans at_)
      obtain ⟨okPre, okCall, okPost⟩ := forms.call _ _ _ _ _ _ into at_
      have grown := (Identities.acts_ok laws pre _ (wf _ _ at_) okPre).2
      obtain ⟨adds, called⟩ := Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 grown) okCall
      obtain ⟨u, ⟨⟨y, hy, covers, same⟩, _⟩, keep, _⟩ := acts_from laws rest called.wellFormed okPost w hw
      obtain ⟨v, hv, kept, cov⟩ := acted at_ okPre taken hy covers
        (Identities.keeps_trans same (Identities.keeps_down grown called.wellFormed adds.nodes keep))
      exact ⟨v, hv, fun h => Identities.keeps_down wfE (wf _ _ at_) h.1 kept, fun _ => cov⟩
  | later _ _ _ _ _ _ _ ih => exact ih
  | settles m prior f a inputs legs walk _ _ settled _ took ih =>
    intro newer l older eq holds w hw
    obtain ⟨z, hz, keep, cov⟩ := ih newer l older eq holds w hw
    exact ⟨z, hz, keep, fun back full => cov back fun T at_ =>
      back _ _ _ _ _ (walked_traced walk) settled took T at_ w hw (full T at_)⟩

/-- Every valuation the run admits now has the same values, in a state whose
nodes were kept since the visit, as one it admitted at the visit. The point
the run stands at counts as left, since an edge back to the header leaves it:
where the loop's body is empty it is the visit. -/
theorem walked_back (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (wfE : E.WellFormed = true) (walk : Walked R src s act ms p a inputs legs) {st : State (R.setting src)}
    (here : stateAt (R.symbolic src) (R.derives src) p = some st) {visit : Leg R src}
    (since : Since (⟨ms, p, a, inputs, st, none⟩ :: legs) E visit) {w : SValuation} (admits : inputs w) :
    ∃ z, visit.inputs z ∧ KeepsInputs E z w ∧
      (SettledBack R src s act → CoversUnder (R.setting src) st a w →
        CoversUnder (R.setting src) visit.st visit.a z) := by
  obtain ⟨newer, older, eq, holds⟩ := since
  cases newer with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    exact ⟨w, admits, fun _ _ => rfl, fun _ cover => cover⟩
  | cons x newer =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, rest⟩ := eq
    obtain ⟨z, hz, keep, cov⟩ := walked_from accepts reads laws wfE walk newer visit older rest
      (fun k mem => holds k (List.mem_cons_of_mem _ mem)) w admits
    refine ⟨z, hz, keep, fun back cover => cov back fun T at_ => ?_⟩
    obtain rfl := Option.some.inj (here.symm.trans at_)
    exact cover

/-! ## Forward from the visit -/

/-- Valuations chosen at the points left, newest first, each linked to the
next one chosen, the last to `v`. -/
def Carried : List (Leg R src × SValuation) → SValuation → Prop
  | [], _ => True
  | (k, u) :: rest, v => k.Links u v ∧ Carried rest u

/-- The valuation chosen at the visit has the same values, in a state whose
nodes were kept since, as the one carried to now. -/
theorem carried_forward (wfE : E.WellFormed = true) {visit : Leg R src} {z : SValuation}
    {older : List (Leg R src × SValuation)} :
    ∀ {newer : List (Leg R src × SValuation)} {v : SValuation}, Carried (newer ++ (visit, z) :: older) v →
      (∀ k ∈ newer.map Prod.fst ++ [visit], k.Holds E) → KeepsInputs E z v
  | [], _, carried, holds => carried.1 E wfE (holds visit (by simp))
  | (k, _) :: _, _, carried, holds =>
    Identities.keeps_trans
      (carried_forward wfE carried.2 fun x mem => holds x (List.mem_cons_of_mem _ mem))
      (carried.1 E wfE (holds k (by simp)))

/-- An edge that keeps the values of the state it leaves links them. -/
theorem Leg.links_step {k : Leg R src} (wf : k.st.WellFormed = true) {v w : SValuation}
    (keep : KeepsInputs k.st v w) : k.Links v w :=
  fun _ wfE holds => Identities.keeps_down wfE wf holds.1 keep

/-- An edge back to a header links the values its acts keep and the header
takes from the entering state. -/
theorem Leg.links_again {k : Leg R src} {t : State (R.setting src)} (entering : k.entering = some t)
    (wf : k.st.WellFormed = true) (wfT : t.WellFormed = true) {v u w : SValuation}
    (acts : KeepsInputs k.st v u) (header : KeepsInputs t u w) : k.Links v w :=
  fun _ wfE holds => Identities.keeps_trans (Identities.keeps_down wfE wf holds.1 acts)
    (Identities.keeps_down wfE wfT (holds.2 t entering) header)

end Kernel.DescribeProof
