module

public import Whitefoot.DescribeProof.HeldReferences.NumberStanding
public import Whitefoot.DescribeProof.ClauseReads.PassedReferences
public import Whitefoot.DescribeProof.HeldReferences.ArgumentsHeld
public import Whitefoot.DescribeProof.WaysKept.Enters
public import Whitefoot.DescribeProof.WaysKept.ReturnKept
public import Whitefoot.StateProof.Header.Binder

/-!
# The ways to what references select are kept (#2136)

Each call that ended keeps what a caller's reference holds, given one set of places
that leads the caller's references before the call (`returns_keep`). That set comes
from the run up to the call, whose own calls ended before it (`return_points`,
`run_points`), so no part of the proof takes `KeepsWays` itself. With the references an
activation begins with (`enters`), both parts of `KeepsWays` follow (`keeps_ways`).
The references a call writes through are live at the call (`arguments_held`), so
`waysKept_of` takes the table comparisons at calls and waits, and the
restriction on forming entry selections. The unrestricted statement stays open.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend
open DescribeProof.HeldReferences (Alive ArgumentsHeld ReturnsKeep EntersLed)

/-! ## A binding of the caller that holds a reference -/

section Bindings

variable {σ : StateSetting}

/-- A root placed at the activation's binding of its own name stands for no
parameter's referent: the references an activation is passed refer outside it. -/
theorem binding_ordinary {st : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop} {act : ActId}
    (cover : CoversUnder σ st a v) (rooted : st.formalsRooted = true) {tr : String → Prop} (al : DescribeProof.HeldReferences.AliveWith σ st v a A tr)
    (outside : EntryRecords.OutsideRefs a.entry act)
    (binding : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r)) {r ver : String}
    (mem : (r, ver) ∈ st.roots) (at_ : a.place r = some (Place.binding act r)) : st.formal? r = none := by
  cases formal : st.formal? r with
  | none => rfl
  | some d =>
    obtain ⟨p, h, ty, there, _, passed, typed⟩ := DescribeProof.HeldReferences.formal_captured cover mem formal
    obtain rfl := Option.some.inj (at_.symm.trans there)
    have held := (StateProof.Writes.parameters_held cover rooted mem formal d.parameter List.mem_cons_self).2
    rw [binding d.parameter (al.own r d formal).2, Option.bind_some, passed] at held
    have out := FormalsApart.captured_outside outside (y := d.parameter) held typed
    simp [outsideAct, Place.binding] at out

/-- A version that holds a reference is of a reference type. -/
theorem binding_refers {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) (wf : WF st)
    {r ver : String} {p : Place} {h : Held} (mem : (r, ver) ∈ st.roots) (formal : st.formal? r = none)
    (at_ : a.place r = some p) (holds : a.store.get? p = some h) (refers : ∀ w, h ≠ .owned w) :
    ∃ t ty, st.tyOf ver = some t ∧ σ.referent t = some ty := by
  obtain ⟨n, _, node, _⟩ := isVer_iff.1 (wf.rootsVer (r, ver) mem)
  have type : st.tyOf ver = some n.ty := tyOf_of_node? node
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at place agree
  obtain rfl := Option.some.inj (at_.symm.trans place)
  unfold RootAgreement at agree
  rw [formal] at agree
  have typed := (Bool.and_eq_true_iff.1 (agree.2.1 h n.ty holds type)).2
  cases h with
  | owned w => exact absurd rfl (refers w)
  | ref | range =>
    obtain ⟨ty, eq⟩ := Option.isSome_iff_exists.1 typed
    exact ⟨n.ty, ty, type, eq⟩

end Bindings

/-! ## Every call, and the statement -/

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

open DescribeProof.HeldReferences (NumberReturns SelectsLength returned_length)

/-- The fixed table used by a surviving selection is still a number
table at this call's return. Only the caller's marked targets matter. -/
def CallTables (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
    ∀ params result, CallReturned (R.setting src) (S.applyAll pre) info v a1 a2 params result →
    ∀ r ver addr keys, (r, ver) ∈ (S.applyAll pre).roots → a1.place r = some (.binding act r) →
      a1.store.get? (.binding act r) = some (.ref addr keys) →
      (R.setting src).refValid a1.history (.binding act r) = true →
      (R.setting src).refValid a2.history (.binding act r) = true →
      contentIn (evalAll (R.setting src) v (S.applyAll pre)) ver = some (.ref addr keys) →
      ∀ t ty, (S.applyAll pre).placesKnown ver = true → (S.applyAll pre).tyOf ver = some t →
      (R.setting src).referent t = some ty → SelectsLength (S.applyAll pre) v a1.store ver addr keys ty →
      TablesKept a1.store a2.store (.ref addr keys)

/-- The walks of a length start where those of the saved reference do. -/
theorem local_walks {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop}
    {tg : RefTarget} {h : Held} {ty : σ.Ty} (was : DescribeProof.HeldReferences.LocalLength σ st v s A tg h ty) :
    ∃ l : HeaderLoc, l.mode = none ∧ WalkPlaced st v s A { tg with capture := .saved l } h := by
  obtain ⟨l, none_, settled⟩ := was.saved
  refine ⟨l, none_, ?_⟩
  intro base el path r origin ne anchor
  obtain ⟨baseTy, parent, full, source, start⟩ := origin
  cases source with
  | root p ver _ _ hp hr hv ht hb =>
    exact walkPlaced_of_settled settled ⟨_, _, _, .root p ver _ _ hp hr hv ht hb, start⟩ ne anchor
  | element _ _ _ _ hc => cases hc

/-- Both the selection and the referent survive an actual return. -/
theorem returns_keep_numbers (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k)
    (tables : CallTables R src (m :: ms)) :
    NumberReturns R src (m :: ms) := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs trace taken params result back v A hv cover al
    written r ver held mem place holds before still content
  have returned := (back v hv cover).1
  have heads := return_heads h covered formed free ex ended into state taken hv cover returned mem place holds
    before still
  refine ⟨fun t ty known typed refers => ?_, fun x hx d over ne => heads.tags x hx d over ne⟩
  rcases al.held r ver _ mem place before with ordinary | ⟨addr, keys, value, number⟩ | here
  · obtain ⟨tg, one, settled⟩ := ordinary.1 held t ty content typed refers known
    obtain ⟨target, there⟩ := return_keeps h covered formed free ex direct ended into state taken hv cover returned
      mem place holds before still al.aligned written settled
    refine ⟨fun tg' listed chosen _ => ?_, there⟩
    have among : tg' ∈ [tg] := one ▸ List.mem_filter.2 ⟨listed, chosen⟩
    rw [List.mem_singleton.1 among]
    exact target
  rotate_left
  · obtain ⟨tg, one, here⟩ := here held t ty content typed refers known
    obtain ⟨addr, keys, rfl⟩ := here.ref
    have table := tables s act p q a a1 args a2 ended pre info post S into state inputs trace taken v hv cover
      params result returned r ver addr keys mem place holds before still content t ty known typed refers
      ⟨tg, one, here.mark, here.other, here.hit⟩
    obtain ⟨l, none_, placed⟩ := local_walks here
    have alike := fun u => length_saved none_ here.mark here.other here.hit u
    have now := return_target h covered formed free ex direct ended into state taken hv cover returned mem place
      holds before still al.aligned written placed (fun _ => table) ((alike _).trans here.hit)
    rw [alike] at now
    refine ⟨fun tg' listed chosen _ => ?_, fun _ =>
      DescribeProof.HeldReferences.length_typed h.laws here.mark here.other now⟩
    have among : tg' ∈ [tg] := one ▸ List.mem_filter.2 ⟨listed, chosen⟩
    rw [List.mem_singleton.1 among]
    exact now
  obtain rfl := Option.some.inj (content.symm.trans value)
  obtain ⟨sel, empty⟩ := number t ty typed refers known
  have table := tables s act p q a a1 args a2 ended pre info post S into state inputs trace taken v hv cover
    params result returned r ver addr keys mem place holds before still value t ty known typed refers sel
  obtain ⟨⟨tg, one, _, _, hit⟩, there⟩ := returned_length h covered formed free ex ended into state taken hv cover
    returned mem place holds before still table sel (fun tg eq => (empty tg (by rw [eq]; exact List.mem_cons_self)).1.1)
  refine ⟨fun tg' listed chosen _ => ?_, fun _ => there⟩
  have among : tg' ∈ [tg] := by
    rw [← one]
    exact List.mem_filter.2 ⟨listed, chosen⟩
  rw [List.mem_singleton.1 among]
  exact hit

/-- What `return_keeps` says of one return, of every call that ended. -/
theorem returns_keep (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k) :
    ReturnsKeep R src (m :: ms) := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs _ taken params result back v A hv cover al
    written r ver held mem place holds before still content
  have returned := (back v hv cover).1
  have heads := return_heads h covered formed free ex ended into state taken hv cover returned mem place holds
    before still
  refine ⟨fun t ty known typed refers => ?_, fun x hx d over ne => heads.tags x hx d over ne⟩
  obtain ⟨tg, one, settled⟩ := al.held r ver _ mem place before held t ty content typed refers known
  obtain ⟨target, there⟩ := return_keeps h covered formed free ex direct ended into state taken hv cover returned
    mem place holds before still al.aligned written settled
  refine ⟨fun tg' listed chosen _ => ?_, there⟩
  have among : tg' ∈ [tg] := by
    rw [← one]
    exact List.mem_filter.2 ⟨listed, chosen⟩
  rw [List.mem_singleton.1 among]
  exact target

/-- **An activation begins with references that steps of types lead to, and each call
keeps the ways to what the caller's references select.** The references a call writes
through are among those its arguments' evaluation leaves (`ArgumentsHeld`). -/
theorem keeps_ways (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (tables : CallTables R src (m :: prior))
    (waits : HeldReferences.ActiveCallTables R src (m :: prior))
    (plain : R.NoEntrySelections src) (so : DescribedSoFar (R := R) src env start received m prior) (sources : ArgumentsHeld R src (m :: prior)) :
    KeepsWays R src env start m prior := by
  have know := FormalsApart.runsKnown covered formed h.static
  have noTail := EntryRows.noTransfer_before (h.lands free so.execution) covered so
  have direct := ClauseReads.direct_before (h.lands free so.execution) covered so
  have entries : EntersLed R src (m :: prior) := fun _ _ _ _ _ into arrived begins =>
    DescribeProof.WaysKept.enters h free so.execution noTail into arrived begins
  have keep := returns_keep_numbers h covered formed free so.execution direct tables
  have points := DescribeProof.HeldReferences.WithNumbers.return_points (P := False) h covered formed free so.execution keep
    sources plain (fun no => no.elim) (DescribeProof.HeldReferences.returning_validity h covered formed free so.execution)
  refine ⟨entries, ?_⟩
  intro s act p q a a1 a2 inputs args trace ended pre info post S into state taken params result back v hv cover
    r ver held mem place holds before still content
  have run := DescribeProof.HeldReferences.WithNumbers.run_points h free noTail so.execution know waits plain (fun no => no.elim)
    points s act
  have here := DescribeProof.HeldReferences.traced_keeps run trace (List.suffix_refl _)
  have returned := (back v hv cover).1
  obtain ⟨A, al, written⟩ := DescribeProof.HeldReferences.number_call_written know h.accepts plain into state taken
    (fun _ act _ _ => HeldReferences.number_act know.laws act)
    (fun u hu cu => (here S state u hu cu).2.1) hv cover returned
    (sources s act p q a a1 args a2 ended pre info post S into state inputs trace taken v hv cover)
  obtain ⟨kept, _⟩ := keep s act p q a a1 args a2 ended pre info post S into state inputs trace taken params result
    back v A hv cover al written r ver held mem place holds before still content
  have heads := return_heads h covered formed free so.execution ended into state taken hv cover returned mem place
    holds before still
  refine ⟨fun known tg listed chosen ty at_ => ?_, fun known t ty typed refers => (kept t ty known typed refers).2,
    fun x hx d over ne => head_eq (heads x d over (.inl ⟨hx, ne⟩))⟩
  have wf := (call_continues know h.accepts into state).2.2.1
  have call := (call_transfer h.accepts h.reads into state).2.2
  obtain ⟨T, u, state', hu, cu⟩ := know.covered p a inputs (traced_run trace)
  have outside : EntryRecords.OutsideRefs a1.entry act := by
    rw [(StateProof.acts_keepConstants taken hv).2.1]
    exact (here T state' u hu cu).1
  have formal := binding_ordinary cover (DescribeProof.HeldReferences.passed_known call).1 al outside
    (fun _ own => DescribeProof.HeldReferences.call_binding h.reads ended into taken ⟨v, hv, cover⟩ own) mem place
  obtain ⟨t, ty0, typed, refers⟩ := binding_refers cover (wellFormed_iff.1 wf) mem formal place holds (by
    rintro o rfl
    rw [StateProof.HeaderBinder.targetAt_owned] at at_
    cases at_)
  obtain ⟨tg0, one, hit⟩ := ((al.held r ver _ mem place before).selected know.laws content typed refers known).1
  have among : tg ∈ [tg0] := by
    rw [← one]
    exact List.mem_filter.2 ⟨listed, chosen⟩
  have same := List.mem_singleton.1 among
  exact target_retyped at_
    ((kept t ty0 known typed refers).1 tg listed chosen (by rw [same]; exact hit))

/-- **Each write of an execution keeps the ways to what the valid references select.** -/
theorem _root_.Kernel.waysKept_of : StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped →
    EveryDescribed fun R src env start m prior => CallTables R src (m :: prior) →
      HeldReferences.ActiveCallTables R src (m :: prior) → R.NoEntrySelections src → KeepsWays R src env start m prior := by
  intro covered formed _ R w permits src env start received h free m prior so tables waits plain
  exact keeps_ways h covered formed free tables waits plain so
    (DescribeProof.HeldReferences.arguments_held h covered formed free so.execution)

end Kernel.WaysKept
