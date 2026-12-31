module

public import Whitefoot.DescribeProof.ReferencesSelect.InputsKept
public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.EdgeBegins
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.OwnProofs.ExitSeparate

/-!
# The two sides of a call in the middle of an assignment

The acts that compute the target subscript start from the continuation.
An operation on values leaves the store alone. Its result has a new name
but is not a reference. The bindings have their old versions, and the
history for the second transfer has the validity recorded by `ValidAs`.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- Only validity can change when the same store is read with another
history. The parameter whose capture is used is itself a binding. -/
theorem alive_history {S : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (al : Alive σ S v a A) (history : σ.History)
    (valid : ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
      σ.refValid history p.root = true → σ.refValid a.history p.root = true) :
    Alive σ S v { a with history } A := by
  refine ⟨al.aligned, al.inside, al.root, ?_, ?_, al.refers, al.clean, al.plain, al.own, al.apart, al.filled⟩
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
  refine ⟨⟨has, fun _ _ _ known => ?_⟩, ?_⟩
  · rw [unknown] at known
    cases known
  intro _ _ _ _ _ _ known
  rw [unknown] at known
  cases known

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- The temporary list used to follow any prefix of a transfer can be
initialized from the roots alone. Even at a continuation the result node
cannot denote a reference with a known target. -/
theorem transfer_structure (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (noEntries : R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ made, ActsKeptWith (fun _ _ _ => True) S made acts ∧ (∀ x ∈ made, S.placesKnown x = false) ∧
      ∀ v a A, Alive (R.setting src) S v a A → Lasts (R.setting src) S v a made := by
  have entries := noEntries p S acts mem
  obtain ⟨formed, start⟩ := transfers_start R src accepts know.reads p S acts mem
  rcases start with ⟨_, kept⟩ | ⟨T, before, info, at_, ok, call, rfl, kept⟩
  · exact ⟨[], actsKept_of formed kept entries, (fun _ h => nomatch h), fun _ _ A al => ⟨A, al, fun _ h => nomatch h⟩⟩
  · have wf := (Identities.acts_ok know.laws before T (know.states _ _ at_) ok).2
    refine ⟨_, actsKept_of formed kept entries, ?_, fun v a A al => ⟨A, al, ?_⟩⟩
    · intro x hx
      obtain rfl := List.mem_singleton.1 hx
      exact (result_unknown know.laws wf call).2
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    exact result_follows know.laws wf call v a.store A

theorem Ordinary.transfer_kept (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ made, ActsKept S made acts ∧ (∀ x ∈ made, S.placesKnown x = false) ∧
      ∀ v a A, Alive (R.setting src) S v a A → Lasts (R.setting src) S v a made := by
  obtain ⟨made, ok, unknown, init⟩ := transfer_structure know accepts plain.2 mem
  exact ⟨made, ordinary_acts ok (plain.1 p S acts mem), unknown, init⟩

/-- Later operands either leave the arrival alone or consume a whole
binding. The latter can drop a name from madeNext even when the value survives. -/
theorem saved_operands (laws : StateLaws σ) {S : State σ} {made : List String}
    {saved : SValuation → String → Held → Prop} {x : String} {h : Held} {w : SValuation}
    {acts : List (Act σ)} (wf : S.WellFormed = true) {part : State σ → String → SPath → Prop} (ok : ActsKeptWith part S made acts)
    (has : S.has x = true) (start : ∀ v : SValuation, v.place = w.place → saved v x h)
    (operands : ∀ act ∈ acts, act.quiet = true ∨ ∃ r ver, act = .write r [] .consumed ver)
    (spare : ∀ r ver p, Act.write r [] .consumed ver ∈ acts → w.place r = some p →
      h.endedBy (.consume p) = false) : savedAfter S saved acts w x h := by
  induction acts generalizing S made saved with
  | nil => exact start w rfl
  | cons act acts ih =>
    obtain ⟨formed, _, _, rest⟩ := ok
    obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) act formed
    refine ih (saved := savedNext S saved act) well.wellFormed rest (adds.kept.has has) ?_
      (fun z hz => operands z (List.mem_cons_of_mem _ hz))
      (fun r ver p mem => spare r ver p (List.mem_cons_of_mem _ mem))
    intro u same
    refine Or.inr ⟨has, ?_⟩
    intro v a b from_ cover
    obtain ⟨z, batch, eq, prior, _, taken, _⟩ := from_
    change z = v at eq
    subst z
    rcases operands act List.mem_cons_self with quiet | ⟨r, ver, rfl⟩
    · have places := quiet_same quiet taken
      have none_ : act.mayEnd = false := by cases act <;> first | rfl | cases quiet
      refine ⟨start v (by rw [prior.2.1, ← same, cover.2.1, places]), ?_⟩
      intro ev ends
      rw [ends_none none_] at ends
      cases ends
    obtain ⟨_, _, _, _, _, _, keeps, _⟩ := taken
    have places : v.place = w.place := by rw [prior.2.1, ← same, cover.2.1, keeps.2.1]
    refine ⟨start v places, ?_⟩
    intro ev ends
    obtain ⟨p, under, rfl⟩ := Option.map_eq_some_iff.1
      (show (placeUnder σ S v r []).map (WriteKind.consumed.event ·) = some ev from ends)
    apply spare r ver p List.mem_cons_self
    have plain : S.projectionOf r = none := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have both : S.projectionOf r = none ∧ S.passedKept r = true := by simpa using formed.1.2
      exact both.1
    rw [← places]
    change placeAtPath σ S v r [] = some p at under
    unfold placeAtPath at under
    split at under
    · next q _ here _ =>
      rw [plain] at under
      have eq : q = p := by simpa using under
      rw [here, eq]
    · cases under

theorem savedAfter_append (S : State σ) (saved : SValuation → String → Held → Prop)
    (xs ys : List (Act σ)) :
    savedAfter S saved (xs ++ ys) = savedAfter (S.applyAll xs) (savedAfter S saved xs) ys := by
  induction xs generalizing S saved with
  | nil => rfl
  | cons act xs ih => exact ih (S.perform act) (savedNext S saved act)

/-- A fresh reference argument can survive the moves of unrelated
bindings while the rest of the arguments are evaluated. -/
theorem saved_argument (laws : StateLaws σ) {S : State σ} {made : List String}
    {x : String} {h : Held} {w : SValuation} {before since : List (Act σ)} {act : Act σ}
    (wf : S.WellFormed = true) {part : State σ → String → SPath → Prop} (ok : ActsKeptWith part S made (before ++ act :: since))
    (gives : act.givesReference = true) (old : (S.applyAll before).has x = false)
    (new : ((S.applyAll before).perform act).has x = true)
    (operands : ∀ z ∈ since, z.quiet = true ∨ ∃ r ver, z = .write r [] .consumed ver)
    (spare : ∀ r ver p, Act.write r [] .consumed ver ∈ since → w.place r = some p →
      h.endedBy (.consume p) = false) :
    savedAfter S (fun _ _ _ => False) (before ++ act :: since) w x h := by
  obtain ⟨first, formed, _, _, rest⟩ := actsKept_append ok
  have well := kept_wf laws wf first
  rw [savedAfter_append, savedAfter]
  exact saved_operands laws (perform_addsWF laws (wellFormed_iff.1 well) act formed).2.wellFormed
    rest new (fun _ _ => Or.inl ⟨gives, old, new⟩) operands spare

/-- Starting with more temporaries keeps all those formed on the prefix itself. -/
theorem madeAfter_mono (acts : List (Act σ)) (S : State σ) {xs ys : List String} (sub : xs ⊆ ys) :
    madeAfter S xs acts ⊆ madeAfter S ys acts := by
  induction acts generalizing S xs ys with
  | nil => exact sub
  | cons act acts ih =>
    apply ih (S.perform act) (xs := madeNext S xs act) (ys := madeNext S ys act)
    unfold madeNext
    split
    · intro x hx
      obtain ⟨old, keep⟩ := List.mem_filter.1 hx
      exact List.mem_filter.2 ⟨sub old, keep⟩
    unfold State.nextMade
    split
    · intro x hx; exact hx
    intro x hx
    exact List.mem_append.2 ((List.mem_append.1 hx).imp_right fun h => sub h)

/-- A single prefix induction gives the same set of aligned places
for held arguments, listed temporaries and those spared by later events. -/
theorem Ordinary.transfer_tracked (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) (taken : ActsTaken (R.setting src) S pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → ∃ A, Alive (R.setting src) S v a A)
    {w : SValuation} (holds : out w) (cover : CoversUnder (R.setting src) (S.applyAll pre) b w) :
    let T := S.applyAll pre
    ∃ A, Alive (R.setting src) T w b A ∧
      ∀ ref, (heldReferenceValid T b w ref = true ∧ T.holdersOf ref ≠ [] ∨
        T.canon ref ∈ madeAfter S [] pre ∨
        (∃ h, savedAfter S (fun _ _ _ => False) pre w (T.canon ref) h ∧
          contentIn (evalAll (R.setting src) w T) (T.canon ref) = some h)) →
        Tracked (R.setting src) T w b.store A (T.canon ref) := by
  obtain ⟨made, kept, _, init⟩ := Ordinary.transfer_kept know accepts plain mem
  have lasts : ∀ v, inputs v → CoversUnder (R.setting src) S a v → Lasts (R.setting src) S v a made := by
    intro v hv cov
    obtain ⟨A, al⟩ := start v hv cov
    exact init v a A al
  have ok := (actsKept_append (xs := pre) kept).1
  obtain ⟨⟨A, al, follows, extra⟩, _⟩ := acts_carry know.laws (fun _ _ _ _ => True) taken wf ok
    (by intro _ _ _ _; unfold StepAt; intros; trivial) (fun _ _ _ => False) (fun v hv cv => by
      obtain ⟨A, al, follows⟩ := lasts v hv cv
      exact ⟨⟨A, al, follows, fun _ _ no => no.elim⟩, trivial⟩) w holds cover
  refine ⟨A, al, ?_⟩
  intro ref source
  rcases source with ⟨valid, held⟩ | madeHere | ⟨h, saved, content⟩
  · exact tracked_ref know.laws (kept_wf know.laws wf ok) cover al valid held
  · exact (follows _ (madeAfter_mono pre S (List.nil_subset made) madeHere)).2
  exact (extra _ h saved content).2

/-- Stop at the actual read. The remaining acts need only be listed. -/
theorem Ordinary.transfer_alive (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) (taken : ActsTaken (R.setting src) S pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → ∃ A, Alive (R.setting src) S v a A)
    {w : SValuation} (holds : out w) (cover : CoversUnder (R.setting src) (S.applyAll pre) b w) :
    ∃ A, Alive (R.setting src) (S.applyAll pre) w b A := by
  obtain ⟨A, al, _⟩ := Ordinary.transfer_tracked know accepts plain mem wf taken start holds cover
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

theorem valid_before_in_place {S : State σ} {a : ArrivalAt σ} {hist : Array Event → σ.History}
    (trace : ReadsTrace σ hist) {events : List RowEvent} {act : ActId}
    (same : ValidAs m s act events S a)
    (place : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r)) :
    ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
      σ.refValid (hist (m.afterRow s a.store events).trace) p.root = true → σ.refValid a.history p.root = true := by
  intro r ver p mem own at_ still
  obtain rfl := Option.some.inj (at_.symm.trans (place r own))
  have eq := same (r, ver) mem
  have log : (m.afterRow s a.store events).trace = (m.emit s (events.map RowEvent.toEvKind)).trace := by
    unfold Machine.afterRow
    rw [ExitSeparate.noteClaims_trace]
    simp only [Machine.emit]
    split <;> rfl
  change σ.refValid (hist (m.afterRow s a.store events).trace) (.binding act r) = true at still
  rw [log, (trace _ _).1] at still
  exact eq.trans still

/-- Carry both assertions to the actual continuation. No act of the
second transfer, even the read of the target's index, is assumed taken. -/
theorem in_place_with (P : Prop) (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) (unchanged : callValued σ S info = S)
    {a : ArrivalAt σ} {hist : Array Event → σ.History} (trace : ReadsTrace σ hist)
    {events : List RowEvent} {act : ActId} (same : ValidAs m s act events S a)
    (place : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r))
    {args : SValuation → Prop} {result : Owned} {w : SValuation}
    (fromCall : FromCall S info a { a with history := hist (m.afterRow s a.store events).trace }
      (.owned result) args w)
    (after : CoversUnder σ (callContinuation σ S info)
      { a with history := hist (m.afterRow s a.store events).trace } w)
    (before : ∀ v, args v → CoversUnder σ S a v → (∃ A, Alive σ S v a A) ∧ (P → TypedAt S v a)) :
    let T := callContinuation σ S info
    let b := { a with history := hist (m.afterRow s a.store events).trace }
    Lasts σ T w b [T.canon info.result] ∧ (P → TypedAt T w b) := by
  intro T b
  obtain ⟨⟨v, hv, cov, keeps⟩, _⟩ := fromCall
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cov
  have quiet := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  rw [unchanged] at quiet
  have wt := quiet.2.wellFormed
  have roots : T.roots = S.roots := quiet.1.roots
  have valid : ∀ r ver p, (r, ver) ∈ T.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true := by
    intro r ver p mem
    exact valid_before_in_place trace same place r ver p (roots ▸ mem)
  have old : Alive σ T w a A := alive_same wf wt quiet.1.adds.nodes quiet.1.roots quiet.1.formal? keeps
    (after.1.trans cov.1.symm) (after.2.1.trans cov.2.1.symm) cov al
  refine ⟨⟨A, alive_history old b.history valid, ?_⟩, ?_⟩
  · intro x mem
    obtain rfl := List.mem_singleton.1 mem
    exact result_follows laws wf formed w a.store A
  · intro hp r ver p h t ty mem at_ still content type ref known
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
    exact typed hp r ver p h t ty root at_ (valid r ver p mem own at_ still) content type ref known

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
  obtain ⟨lasts, typed⟩ := in_place_with True laws wf formed unchanged trace same place fromCall after
    (fun v hv cv => ⟨(before v hv cv).1, fun _ => (before v hv cv).2⟩)
  exact ⟨lasts, typed trivial⟩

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

theorem callValued_values (refs : info.refs = []) : callValued σ st info = st := by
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

/-- A transfer starts with the join records of the standing point.
After a call the valuation is recovered from the argument evaluation.
Typing is passed on when available and is not needed for selection. -/
theorem Ordinary.edge_origin (env : Env) (start : EntryStart)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    {T : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acts : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some T, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f T a held) :
    T.WellFormed = true ∧ ∃ S inputs, R.stateAt src (SPt.of f.point) = some S ∧
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧ T.joins = S.joins ∧
      ∀ u, held u → CoversUnder (R.setting src) T a u →
        a.took = (R.reading src m prior s f).took ∧ (∃ A, Alive (R.setting src) T u a A) ∧
          (TypesReferents R src env start m prior → TypedAt T u a) := by
  cases origin with
  | point _ _ state stands =>
    refine ⟨know.states _ _ state, T, held, state, stands, rfl, fun u hu cov =>
      ⟨rfl, point s f held stands T state u hu cov, fun types => ?_⟩⟩
    exact types _ _ _ _ _ stands T acts [] acts listed state rfl _ _ (.nil _ _ _) u hu cov
  | called q before after info S inputs args a1 targs own r into state stands first _ same refs =>
    obtain ⟨edge, formed, call⟩ := call_transfer accepts know.reads into state
    have wf := know.states _ _ state
    obtain ⟨joins, well⟩ := ReferencesSelect.acts_joins know.laws before S wf formed
    have quiet := callContinuation_quiet know.laws (wellFormed_iff.1 well) call
    rw [callValued_values refs] at quiet
    refine ⟨quiet.2.wellFormed, S, inputs, state, stands, quiet.1.adds.joins.trans joins, ?_⟩
    intro u hu cov
    have possible : ∃ v, args v ∧ CoversUnder (R.setting src) (S.applyAll before) a1 v := by
      obtain ⟨⟨v, hv, cv, _⟩, _⟩ := hu
      exact ⟨v, hv, cv⟩
    have init := in_place_with (TypesReferents R src env start m prior) know.laws well call
      (callValued_values refs) trace same (fun _ h => before_place know.reads into first possible h) hu cov (by
        intro v hv cv
        have listed' := edge
        rw [← List.append_nil before] at listed'
        exact ⟨Ordinary.transfer_alive know accepts plain (pre := before) (post := []) listed' wf first
          (point s f inputs stands S state) hv cv, fun types =>
          types _ _ _ _ _ stands S before before [] edge state (List.append_nil _).symm a1 args first v hv cv⟩)
    obtain ⟨⟨A, al, _⟩, typed⟩ := init
    exact ⟨(FormsProof.acts_back first possible).2.2.1, ⟨A, al⟩, typed⟩

/-- At the second transfer the frame still names the source point, but
the valuation and history come from the operation's continuation. -/
theorem Ordinary.types_on_edge {env : Env} {start : EntryStart}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    (types : TypesReferents R src env start m prior) (along : TypedPrefixes R src) :
    TypesReferentsOnEdge R src env start m prior := by
  rintro s f acts _ b out ⟨T, a, pre, post, held, listed, rfl, origin, taken⟩ w given cover
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := Ordinary.edge_origin env start know accepts plain trace point listed origin
  refine along _ _ pre _ listed wf _ _ _ _ taken ?_ w given cover
  intro u hu cov
  obtain ⟨_, al, typed⟩ := initial u hu cov
  exact ⟨al, typed types⟩

/-- The held case needed when a later operand reads through a binding.
No suffix of the transfer has to have run. -/
theorem Ordinary.selects_on_edge {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    : SelectsReferencesOnEdge R src env start m prior := by
  rintro s f acts _ b out ⟨T, a, pre, post, held, listed, rfl, origin, taken⟩ w given cover
    ref h t ty content typed refers known valid holders
  rw [List.append_assoc] at listed
  obtain ⟨wf, S, inputs, state, stands, joins, initial⟩ := Ordinary.edge_origin env start know accepts plain trace point listed origin
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨same, well⟩ := ReferencesSelect.acts_joins know.laws pre T wf formed.1
  constructor
  · obtain ⟨A, al⟩ := Ordinary.transfer_alive know accepts plain (pre := pre) (post := acts ++ post) listed wf taken
      (fun u hu cv => (initial u hu cv).2.1) given cover
    have tracked := tracked_ref know.laws well cover al valid holders
    obtain ⟨tg, only, settled⟩ := tracked_name (canon_of_has well (has_of_tyOf typed)) tracked content typed refers known
    exact ⟨tg, only, settled.at_⟩
  · obtain ⟨⟨u, hu, cv⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨w, given, cover⟩
    have records : ReferencesSelect.RunsKnown R src :=
      ⟨know.reads, know.laws, know.formed, know.states, know.covered⟩
    exact ReferencesSelect.targets_at records ex stands state (same.trans joins)
      (cover.1.trans (took.trans (initial u hu cv).1)) ref

end Kernel.DescribeProof.HeldReferences
