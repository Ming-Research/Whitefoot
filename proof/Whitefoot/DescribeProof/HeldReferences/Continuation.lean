import Whitefoot.DescribeProof.HeldReferences.Edges
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.DescribeProof.EdgeBegins
import Whitefoot.DescribeProof.Forms.Simple
import Whitefoot.OwnProofs.ExitSeparate

/-!
# The two sides of a call in the middle of an assignment

The acts that compute the target subscript start from the continuation.
An operation on values leaves the store alone. Its result has a new name
but is not a reference. The bindings have their old versions, and the
history for the second transfer has the validity recorded by `ValidAs`.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- The assertion of `TypesReferents` at one arrival, also used at the
origin of the transfer after an operation. -/
def TypedAt (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ r ver p h t ty, (r, ver) ∈ S.roots → a.place r = some p → σ.refValid a.history p.root = true →
    contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true → ReferentThere σ a.store ty h

/-- Only validity can change when the same store is read with another
history. The parameter whose capture is used is itself a binding. -/
theorem alive_history {S : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (al : Alive σ S v a A) (history : σ.History)
    (valid : ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
      σ.refValid history p.root = true → σ.refValid a.history p.root = true) :
    Alive σ S v { a with history } A := by
  refine ⟨al.aligned, al.inside, al.root, ?_, ?_, al.refers, al.clean, al.plain, al.own, al.apart⟩
  · intro r ver d p h ty mem formal entered at_ still
    have was := valid d.parameter _ p (mem_of_lookup _ entered) (al.own r d formal).2 at_ still
    exact al.passed r ver d p h ty mem formal entered at_ was
  · intro r ver p mem at_ still
    cases own : referentBinding r with
    | none => exact al.held r ver p mem at_ (valid r ver p mem own at_ still)
    | some x =>
      intro h t ty _ typed ref known
      rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
      cases known

/-- The result is a new value node. Neither an operation's result nor an
uninterpreted call result gives a path to a reference. -/
theorem result_unknown (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) :
    let T := callContinuation σ S info
    T.has (T.canon info.result) = true ∧ T.placesKnown (T.canon info.result) = false := by
  have ok := callFormed_of formed
  have fresh := CallReads.result_fresh ok.formed (CallReads.callValued_versions wf info ok.formed.nodes)
  have more := callReadMap_result laws (wellFormed_iff.1 wf) ok
  have facts := callFacts_quiet laws (wellFormed_iff.1 wf) formed
  let T := callContinuation σ S info
  have mem : (⟨info.result, .val (callResult σ S info), info.resultTy⟩ : SNode σ) ∈ T.nodes := by
    refine facts.1.adds.nodes _ (more.2.quiet.adds.nodes _ ?_)
    rw [addValue_new_nodes _ _ _ _ fresh]
    exact List.mem_cons_self
  have has : T.has info.result = true := has_of_mem mem
  have self : T.canon info.result = info.result := canon_of_has facts.2.wellFormed has
  change T.has (T.canon info.result) = true ∧ T.placesKnown (T.canon info.result) = false
  rw [self]
  refine ⟨has, Bool.eq_false_iff.2 fun known => ?_⟩
  have node : T.node? info.result = some ⟨info.result, .val (callResult σ S info), info.resultTy⟩ :=
    node?_of_mem facts.2.nodup mem
  change T.targetsKnown T.nodes.length info.result = true at known
  cases n : T.nodes.length with
  | zero => rw [n] at known; cases known
  | succ k =>
    rw [n, State.targetsKnown, self, node] at known
    unfold callResult at known
    cases op : σ.rowOp info.callee <;> rw [op] at known <;> cases known

theorem result_follows (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true)
    (w : SValuation) (s : Store) (A : Place → σ.Ty → Prop) :
    Follows σ (callContinuation σ S info) w s A ((callContinuation σ S info).canon info.result) := by
  obtain ⟨has, unknown⟩ := result_unknown laws wf formed
  refine ⟨has, ?_⟩
  intro _ _ _ _ _ _ known
  rw [unknown] at known
  cases known

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- The temporary list used to follow any prefix of a transfer can be
initialized from the roots alone. Even at a continuation the result node
cannot denote a reference with a known target. -/
theorem transfer_kept (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ made, ActsKept S made acts ∧ (∀ x ∈ made, S.placesKnown x = false) ∧
      ∀ v a A, Alive (R.setting src) S v a A → Lasts (R.setting src) S v a made := by
  obtain ⟨formed, start⟩ := transfers_start R src accepts know.reads p S acts mem
  rcases start with kept | ⟨T, before, info, at_, ok, call, rfl, kept⟩
  · exact ⟨[], actsKept_of formed kept, (fun _ h => nomatch h), fun _ _ A al => ⟨A, al, fun _ h => nomatch h⟩⟩
  · have wf := (Identities.acts_ok know.laws before T (know.states _ _ at_) ok).2
    refine ⟨_, actsKept_of formed kept, ?_, fun v a A al => ⟨A, al, ?_⟩⟩
    · intro x hx
      obtain rfl := List.mem_singleton.1 hx
      exact (result_unknown know.laws wf call).2
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    exact result_follows know.laws wf call v a.store A

/-- Stop at the actual read. The remaining acts need only be listed. -/
theorem transfer_alive (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) (taken : ActsTaken (R.setting src) S pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → ∃ A, Alive (R.setting src) S v a A)
    {w : SValuation} (holds : out w) (cover : CoversUnder (R.setting src) (S.applyAll pre) b w) :
    ∃ A, Alive (R.setting src) (S.applyAll pre) w b A := by
  obtain ⟨made, kept, _, init⟩ := transfer_kept know accepts mem
  have lasts : ∀ v, inputs v → CoversUnder (R.setting src) S a v → Lasts (R.setting src) S v a made := by
    intro v hv cov
    obtain ⟨A, al⟩ := start v hv cov
    exact init v a A al
  obtain ⟨A, al, _⟩ := acts_alive know.laws taken wf (actsKept_append (xs := pre) kept).1 lasts w holds cover
  exact ⟨A, al⟩

/-- The same root is a binding of this activation both at the point
and after evaluating all the operands. -/
theorem before_place (reads : R.Reads src) {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {S : State (R.setting src)} {inputs args : SValuation → Prop}
    {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after)
    (taken : ActsTaken (R.setting src) S before (R.reading src m prior s f) a inputs args)
    (possible : ∃ v, args v ∧ CoversUnder (R.setting src) (S.applyAll before) a v)
    {r : String} (own : referentBinding r = none) : a.place r = some (Place.binding f.readAct r) := by
  rw [FormsProof.places_stay taken (InPlaceCalls.before_rootless reads into) possible]
  exact FormsProof.reading_place own

/-- Carry both assertions to the actual continuation. No act of the
second transfer, even the read of the target's index, is assumed taken. -/
theorem in_place (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) (unchanged : callValued σ S info = S)
    {a : ArrivalAt σ} {hist : Array Event → σ.History} (trace : ReadsTrace σ hist)
    {events : List RowEvent} {act : ActId} (same : ValidAs m s act events S a)
    (place : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r))
    {args : SValuation → Prop} {result : Owned} {w : SValuation}
    (fromCall : FromCall S info a { a with history := hist (m.afterRow s a.store events).trace }
      (.owned result) args w)
    (after : CoversUnder σ (callContinuation σ S info)
      { a with history := hist (m.afterRow s a.store events).trace } w)
    (before : ∀ v, args v → CoversUnder σ S a v → (∃ A, Alive σ S v a A) ∧ TypedAt S v a) :
    let T := callContinuation σ S info
    let b := { a with history := hist (m.afterRow s a.store events).trace }
    Lasts σ T w b [T.canon info.result] ∧ TypedAt T w b := by
  intro T b
  obtain ⟨⟨v, hv, cov, keeps⟩, _⟩ := fromCall
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cov
  have quiet := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  rw [unchanged] at quiet
  have wt := quiet.2.wellFormed
  have roots : T.roots = S.roots := quiet.1.roots
  have valid : ∀ r ver p, (r, ver) ∈ T.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true := by
    intro r ver p mem own at_ still
    obtain rfl := Option.some.inj (at_.symm.trans (place r own))
    have eq := same (r, ver) (roots ▸ mem)
    have log : (m.afterRow s a.store events).trace = (m.emit s (events.map RowEvent.toEvKind)).trace := by
      unfold Machine.afterRow
      rw [ExitSeparate.noteClaims_trace]
      simp only [Machine.emit]
      split <;> rfl
    change σ.refValid (hist (m.afterRow s a.store events).trace) (.binding act r) = true at still
    rw [log, (trace _ _).1] at still
    exact eq.trans still
  have old : Alive σ T w a A := alive_same wf wt quiet.1.adds.nodes quiet.1.roots quiet.1.formal? keeps
    (after.1.trans cov.1.symm) (after.2.1.trans cov.2.1.symm) cov al
  refine ⟨⟨A, alive_history old b.history valid, ?_⟩, ?_⟩
  · intro x mem
    obtain rfl := List.mem_singleton.1 mem
    exact result_follows laws wf formed w a.store A
  · intro r ver p h t ty mem at_ still content type ref known
    have own : referentBinding r = none := by
      cases eq : referentBinding r with
      | none => rfl
      | some x =>
        rw [old.clean r ver t mem (.inr (by rw [eq]; rfl)) type (by rw [ref]; rfl)] at known
        cases known
    have root : (r, ver) ∈ S.roots := roots ▸ mem
    have has := has_of_isVer (wf_rootVer wf (r, ver) root)
    rw [content_kept wf wt quiet.1.adds.nodes keeps has] at content
    rw [tyOf_cases wf wt quiet.1.adds.nodes (.inl has)] at type
    rw [known_in wf wt quiet.1.adds.nodes has] at known
    exact typed r ver p h t ty root at_ (valid r ver p mem own at_ still) content type ref known

section
open InPlaceCalls
variable {st : State σ} {info : CallInfo σ}

private theorem no_windows (refs : info.refs = []) (op : String) :
    (tableCall st info op).windows = [] := by
  cases windows : (tableCall st info op).windows with
  | nil => rfl
  | cons x xs =>
    obtain ⟨k, t⟩ := x
    have mem : (k, t) ∈ (tableCall st info op).windows := by rw [windows]; exact List.mem_cons_self
    obtain ⟨_, _, _, listed, _⟩ := Extend.tableTarget_spec (Extend.windows_targets mem)
    rw [refs] at listed
    cases listed

private theorem callValued_values (refs : info.refs = []) : callValued σ st info = st := by
  have written : callWritten σ st info = st := by
    unfold callWritten
    rw [writes_none refs]
    rfl
  unfold callValued
  rw [written]
  cases op : σ.rowOp info.callee with
  | none => rfl
  | some name =>
    dsimp only
    rw [no_windows refs name]
    rfl

end

/-- An origin supplies both the state invariant and the types of held
references. Only the taken prefix must preserve them. -/
def TypedPrefixes (R : Reader) (src : SourceProgram) : Prop :=
  ∀ (p : SPt) (S : State (R.setting src)) (pre post : List (Act (R.setting src))),
    (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    S.WellFormed = true → ∀ a b inputs out, ActsTaken (R.setting src) S pre a b inputs out →
    (∀ v, inputs v → CoversUnder (R.setting src) S a v → (∃ A, Alive (R.setting src) S v a A) ∧ TypedAt S v a) →
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w → TypedAt (S.applyAll pre) w b

/-- At the second transfer the frame still names the source point, but
the valuation and history come from the operation's continuation. -/
theorem types_on_edge {env : Env} {start : EntryStart}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    (types : TypesReferents R src env start m prior) (along : TypedPrefixes R src) :
    TypesReferentsOnEdge R src env start m prior := by
  rintro s f acts _ b out ⟨T, a, pre, post, held, listed, rfl, origin, taken⟩ w given cover
  rw [List.append_assoc] at listed
  cases origin with
  | point _ _ state stands =>
    exact types _ _ _ _ _ stands _ _ pre (acts ++ post) listed state rfl b out taken w given cover
  | called q before after info S inputs args a1 targs own r into state stands first _ same refs =>
    obtain ⟨edge, formed, call⟩ := call_transfer know accepts into state
    have wf := know.states _ _ state
    have well := (Identities.acts_ok know.laws before S wf formed).2
    have next := (callContinuation_quiet know.laws (wellFormed_iff.1 well) call).2.wellFormed
    refine along _ _ pre _ listed next _ _ _ _ taken ?_ w given cover
    intro u hu cov
    have possible : ∃ v, args v ∧ CoversUnder (R.setting src) (S.applyAll before) a1 v := by
      obtain ⟨⟨v, hv, cv, _⟩, _⟩ := hu
      exact ⟨v, hv, cv⟩

    have init := in_place know.laws well call (callValued_values refs) trace same
      (fun _ h => before_place know.reads into first possible h) hu cov (by
        intro v hv cv
        have listed' := edge
        rw [← List.append_nil before] at listed'
        exact ⟨transfer_alive know accepts (pre := before) (post := []) listed' wf first
          (point s f inputs stands S state) hv cv,
          types _ _ _ _ _ stands S before before [] edge state (List.append_nil _).symm a1 args first v hv cv⟩)
    obtain ⟨⟨A, al, _⟩, typed⟩ := init
    exact ⟨⟨A, al⟩, typed⟩

end Kernel.DescribeProof.HeldReferences
