module

public import Whitefoot.DescribeProof.Headers.Back
public import Whitefoot.DescribeProof.Headers.Took

/-!
# What a stretch of a run keeps (part L8, #2183)

From a visit of a loop's header to a later arrival the activation's entry store
and the named constants stay (`since_stays`), and so does the place of a root
that no atomic statement of the stretch opens (`since_place`): a declaration
leaves a binding where it is. Each edge is read by its acts
(`step_acts`, `return_stays`): what they do is known where the run admits a
valuation, as it does at every arrival of the stretch (`StepStaysCovered`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed

/-! ## Acts -/

section Acts

variable {σ : StateSetting}

theorem act_constants {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation}
    (taken : ActTaken σ st v a b act) : ConstantsKept σ.toRelSetting a.store b.store := by
  have same : b = a → ConstantsKept σ.toRelSetting a.store b.store := by
    rintro rfl
    exact fun _ _ _ _ => rfl
  cases act with
  | write root place w ver =>
    obtain ⟨_, _, _, _, _, _, ⟨_, _, _, kept⟩, _⟩ := taken
    exact kept
  | through ref place w ver =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, kept⟩, _⟩ := taken
    exact kept
  | declare x root y ver =>
    obtain ⟨_, _, _, _, _, _, kept, _⟩ := taken
    exact kept
  | atomic root ver ty site =>
    obtain ⟨_, _, _, _, _, _, _, kept, _⟩ := taken
    exact kept
  | branch c truth site => exact same taken.2.2
  | leave root =>
    have left : b.store = a.store := congrArg (·.store) taken.1
    rw [left]
    exact fun _ _ _ _ => rfl
  | _ => exact same taken.1

/-- Acts leave the named constants, where the run admits a valuation after them. -/
theorem acts_constants {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) :
    ConstantsKept σ.toRelSetting a.store b.store := by
  induction taken with
  | nil => exact fun _ _ _ _ => rfl
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨_, _, one⟩ := here v holds covers
    exact constantsKept_trans (act_constants one) (ih some_)
  | known st act acts a a' a'' prior y h out _ here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨_, _, one, _⟩ := here v holds covers
    exact constantsKept_trans (act_constants one) (ih some_)

/-- No act opens the root as an atomic statement's state. -/
def Shuts (acts : List (Act σ)) (x : String) : Prop :=
  ∀ act ∈ acts, ∀ r ver ty site, act = .atomic r ver ty site → r ≠ x

/-- An act leaves a root where it is, unless it opens it as a statement's state. -/
theorem act_place {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation} (taken : ActTaken σ st v a b act)
    {x : String} (off : ∀ r ver ty site, act = .atomic r ver ty site → r ≠ x) {p : Place} (at_ : a.place x = some p) :
    b.place x = some p := by
  by_cases put : placed act = some x
  · cases act with
    | declare y root z ver =>
      obtain rfl : root = x := Option.some.inj put
      obtain ⟨q, place, _, _, _, _, _, _, _, _, _, stays⟩ := taken
      rw [place, stays p at_]
    | atomic root ver ty site => exact absurd (Option.some.inj put) (off _ _ _ _ rfl)
    | _ => cases put
  · rw [(act_keeps taken).2.2 x put]
    exact at_

theorem acts_place {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v)
    {x : String} (off : Shuts acts x) {p : Place} (at_ : a.place x = some p) : b.place x = some p := by
  induction taken with
  | nil => exact at_
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨_, _, one⟩ := here v holds covers
    exact ih some_ (fun z mem => off z (List.mem_cons_of_mem _ mem)) (act_place one (off _ List.mem_cons_self) at_)
  | known st act acts a a' a'' prior y h out _ here rest ih =>
    obtain ⟨⟨w, from_, _⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨_, _, one, _⟩ := here v holds covers
    exact ih some_ (fun z mem => off z (List.mem_cons_of_mem _ mem)) (act_place one (off _ List.mem_cons_self) at_)

end Acts

/-! ## Edges -/

variable {R : Reader} {src : SourceProgram}

/-- An edge of the code from `p` to `r` with its acts, but for a call's. -/
def EdgeActs (R : Reader) (src : SourceProgram) (p : SPt) (acts : List (Act (R.setting src))) (r : SPt) : Prop :=
  SymCode.into (R.symbolic src) r = .step p acts ∨
    (∃ j fork ins, SymCode.into (R.symbolic src) r = .join j fork ins ∧ (p, acts) ∈ ins) ∨
    (∃ h, SymCode.into (R.symbolic src) r = .header p acts h) ∨
    (∃ inv site, SymCode.into (R.symbolic src) r = .invariant p acts inv site) ∨
    (p, acts) ∈ SymCode.nextInputs (R.symbolic src) r

/-- The acts a call's edge takes before the call and after it. -/
def CallActs (R : Reader) (src : SourceProgram) (p : SPt) (acts : List (Act (R.setting src))) (r : SPt) : Prop :=
  ∃ pre info post, SymCode.into (R.symbolic src) r = .continuation p pre info post ∧ acts = pre ++ post

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

/-- An edge takes its acts, which the run admits a valuation after, and leaves the
store, the entry and the places they leave. -/
theorem step_acts (h : StaticPremises w permits src env start received) {p r : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before r b after) (valued : Valued R src r b after) :
    ∃ st acts d out, R.stateAt src p = some st ∧ EdgeActs R src p acts r ∧
      ActsTaken (R.setting src) st acts a d before out ∧
      (∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) d v) ∧
      b.entry = d.entry ∧ b.place = d.place ∧ b.store = d.store := by
  obtain ⟨T, v, stateT, holds, covers⟩ := valued
  have code := acceptedCodeFormed R src h.accepts h.reads
  have forms := acceptedTransfersFormed R src h.accepts h.reads h.laws
  cases step with
  | step _ _ acts st _ _ _ _ into state taken =>
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 stateT)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    have wf := accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    have grown := (Identities.acts_ok h.laws acts st wf (forms.step _ _ _ _ into state)).2
    exact ⟨st, acts, b, after, state, .inl into, taken, ⟨v, holds, covers_down h.laws grown (eq ▸ covers)⟩, rfl, rfl, rfl⟩
  | join _ j fork ins i _ acts st _ a' _ out into input state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    exact ⟨st, acts, a', out, state, .inr (.inl ⟨j, fork, ins, into, List.mem_of_getElem? input⟩), taken,
      ⟨u, holds, covers⟩, rfl, rfl, rfl⟩
  | headerEnter _ _ acts i st _ _ _ out into state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    exact ⟨st, acts, b, out, state, .inr (.inr (.inl ⟨i, into⟩)), taken, ⟨u, holds, covers⟩, rfl, rfl, rfl⟩
  | headerNext _ _ e acts eacts i st est _ _ _ out into next entering state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    exact ⟨st, acts, b, out, state, .inr (.inr (.inr (.inr next))), taken, ⟨u, holds, covers⟩, rfl, rfl, rfl⟩
  | invariant _ _ acts inv site st _ _ _ out into state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    exact ⟨st, acts, b, out, state, .inr (.inr (.inr (.inl ⟨inv, site, into⟩))), taken, ⟨u, holds, covers⟩, rfl, rfl,
      rfl⟩

/-- An edge keeps the entry store, the named constants and the places of the
roots its acts do not open. -/
theorem step_stays (h : StaticPremises w permits src env start received) {p r : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before r b after) (valued : Valued R src r b after) :
    b.entry = a.entry ∧ ConstantsKept (R.setting src).toRelSetting a.store b.store ∧
      ∃ acts, EdgeActs R src p acts r ∧ ∀ x, Shuts acts x → ∀ q, a.place x = some q → b.place x = some q := by
  obtain ⟨st, acts, d, out, _, edge, taken, some_, entry, place, store⟩ := step_acts h step valued
  obtain ⟨_, entry', _, _⟩ := acts_back taken some_
  refine ⟨entry.trans entry', ?_, acts, edge, fun x off q at_ => by rw [place]; exact acts_place taken some_ off at_⟩
  rw [store]
  exact acts_constants taken some_

/-- And so does a call that returned, with the acts before it and after it. -/
theorem return_stays (h : StaticPremises w permits src env start received) {p r : SPt}
    {a a1 a2 b : ArrivalAt (R.setting src)} {before args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 r b after)
    (valued : Valued R src r b after) :
    b.entry = a.entry ∧ ConstantsKept (R.setting src).toRelSetting a.store b.store ∧
      ∃ acts, CallActs R src p acts r ∧ ∀ x, Shuts acts x → ∀ q, a.place x = some q → b.place x = some q := by
  obtain ⟨T, v, stateT, holds, covers⟩ := valued
  have code := acceptedCodeFormed R src h.accepts h.reads
  have forms := acceptedTransfersFormed R src h.accepts h.reads h.laws
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result _ into state taken returned _ _ _ rest =>
    obtain ⟨okPre, okCall, okPost⟩ := forms.call _ _ _ _ _ _ into state
    have wf := accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    have grown := (Identities.acts_ok h.laws pre _ wf okPre).2
    have called := (Extend.callContinuation_wf h.laws (Extend.wellFormed_iff.1 grown) okCall).2
    have whole := (Identities.acts_ok h.laws post _ called.wellFormed okPost).2
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 stateT)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    have last : ∃ v, after v ∧ CoversUnder (R.setting src)
        ((callContinuation (R.setting src) (st.applyAll pre) info).applyAll post) b v :=
      ⟨v, holds, covers_down h.laws whole (eq ▸ covers)⟩
    obtain ⟨⟨u, ⟨⟨y, hy, coversY, _⟩, _⟩, _⟩, entry2, _, _⟩ := acts_back rest last
    have same : a1.sameBut a2 := (returned y hy coversY).1.1
    obtain ⟨_, entry1, _, _⟩ := acts_back taken ⟨y, hy, coversY⟩
    refine ⟨entry2.trans (same.1.trans entry1),
      constantsKept_trans (acts_constants taken ⟨y, hy, coversY⟩)
        (constantsKept_trans same.2.2.2 (acts_constants rest last)),
      pre ++ post, ⟨pre, info, post, into, rfl⟩, fun x off q at_ => ?_⟩
    refine acts_place rest last (fun act mem => off act (List.mem_append_right _ mem)) ?_
    rw [same.2.1]
    exact acts_place taken ⟨y, hy, coversY⟩ (fun act mem => off act (List.mem_append_left _ mem)) at_

/-! ## Stretches -/

variable {s : StrandId} {act : ActId} {passes : SPt → Prop} {q p : SPt} {visited ms : List (Machine SourcePt)}
  {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}

/-- A run admits a valuation wherever it stands. -/
theorem run_valued (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (run : R.Run src p a inputs) : Valued R src p a inputs := by
  obtain ⟨T, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ a inputs
    h.laws h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) run
  exact ⟨T, v, state, holds, covers⟩

/-- A stretch keeps the entry store and the named constants. -/
theorem since_stays (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (since : R.Since src s act passes q visited previous earlier ms p a inputs) :
    a.entry = previous.entry ∧ ConstantsKept (R.setting src).toRelSetting previous.store a.store := by
  induction since with
  | visit _ => exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | along ms p r a b before after past step run _ ih =>
    obtain ⟨entry, constants, _⟩ := step_stays h step (run_valued covered h run)
    exact ⟨entry.trans ih.1, constantsKept_trans ih.2 constants⟩
  | returned ms p r a b before after a1 args a2 past back ended holds ih =>
    obtain ⟨entry, constants, _⟩ :=
      return_stays h back (run_valued covered h (since_run (.returned ms p r a b before after a1 args a2 past back ended holds)))
    exact ⟨entry.trans ih.1, constantsKept_trans ih.2 constants⟩
  | later _ _ _ _ _ _ ih => exact ih
  | settles m prior f a inputs past _ _ settled _ _ ih =>
    obtain ⟨T, v, state, holds, covers⟩ := run_valued covered h (since_run past)
    exact ⟨settled.1.trans ih.1, constantsKept_trans ih.2 (settled.2.2 T state v holds covers).2⟩

/-- A stretch keeps the place of a root that no edge to a point of it opens. -/
theorem since_place (covered : StepStaysCovered) (h : StaticPremises w permits src env start received) {x : String}
    (off : ∀ p r acts, passes r → EdgeActs R src p acts r ∨ CallActs R src p acts r → Shuts acts x)
    (since : R.Since src s act passes q visited previous earlier ms p a inputs) {z : Place}
    (at_ : previous.place x = some z) : a.place x = some z := by
  induction since with
  | visit _ => exact at_
  | along ms p r a b before after past step run holds ih =>
    obtain ⟨_, _, acts, edge, place⟩ := step_stays h step (run_valued covered h run)
    exact place x (off p r acts holds (.inl edge)) z ih
  | returned ms p r a b before after a1 args a2 past back ended holds ih =>
    obtain ⟨_, _, acts, edge, place⟩ :=
      return_stays h back (run_valued covered h
        (since_run (.returned ms p r a b before after a1 args a2 past back ended holds)))
    exact place x (off p r acts holds (.inr edge)) z ih
  | later _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ settled _ _ ih => exact (congrFun settled.2.1 x).trans ih

end Kernel.DescribeProof.Headers
