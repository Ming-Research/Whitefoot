module

public import Whitefoot.BindingJudgment
public import Whitefoot.DescribeProof.CalleeEnds.Derived
public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.StateProof.Components

/-!
# What an accepted binding gives at a return (FN-4, REL-6, #2267)

REL-6 judges a binding in the state after one call of the actual on the
formal's parameters. That state is the one of an exit of the formal: it has
what the formal's entry records (`left_record`), and where it covers an arrival
it keeps the activation's entry (`left_kept`). So an arrival that a return of
the actual gives, whose guarantees hold there, has the postconditions and the
type invariants of the formal too (`BoundActual.gives`). This is one link: the
actual can be a formal itself, whose guarantees the next binding gives.
-/

@[expose] public section


namespace Kernel.BoundActual

open StateProof StateProof.Extend StateProof.Growing
open DescribeProof DescribeProof.KnownReferents DescribeProof.CalleeEnds ClauseReads

variable {σ : StateSetting}

/-! ## The state after the call is the formal's -/

/-- What a binding fixes: each parameter of the formal stays. -/
def fixed (sig : EntrySig σ) : DescribeProof.KnownReferents.Fixes :=
  { refers := fun _ _ => False, version := fun _ _ => False, passed := fun _ => False
    stays := fun r => r ∈ sig.params.map (·.1), known := (entryRoots σ sig).known }

theorem fixed_sound (sig : EntrySig σ) : (fixed sig).Sound :=
  ⟨fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ _ => fun ⟨_, h⟩ => h, fun _ _ _ h => False.elim h⟩

theorem fixed_enters (sig : EntrySig σ) : DescribeProof.KnownReferents.Enters (fixed sig) sig :=
  ⟨rfl, fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ _ _ => fun ⟨_, h⟩ => h⟩

theorem acts_walk (b : BoundActual σ) : KnownReferents.Walks (fixed b.formal) b.acts :=
  walks_all fun act mem => by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
    exact trivial

theorem called_recorded (laws : StateLaws σ) {b : BoundActual σ} (formed : b.formal.formed = true)
    (acts : (stateAtEntry σ b.formal).actsFormed b.acts = true) :
    KnownReferents.Recorded (fixed b.formal) (entryRoots σ b.formal) b.called ∧
      KnownReferents.Good (fixed b.formal) b.called := by
  have first := good_entry laws formed (fixed_enters b.formal)
  exact ⟨(recorded_entry laws formed (fixed_enters b.formal) fun _ h => h).acts laws (acts_walk b).spares acts,
    ((acts_walk b).good laws (fixed_sound b.formal) first.1 first.2 acts b.acts [] (List.append_nil _).symm).2⟩

theorem left_recorded (laws : StateLaws σ) {b : BoundActual σ} (read : b.unread = none) :
    KnownReferents.Recorded (fixed b.formal) (entryRoots σ b.formal) b.left ∧
      KnownReferents.Good (fixed b.formal) b.left := by
  obtain ⟨_, formed, acts, call, _⟩ := read_formed read
  obtain ⟨record, good⟩ := called_recorded laws formed acts
  exact ⟨record.call laws call, (good_call laws (fixed_sound b.formal) record.wf good call).2⟩

/-- The state after the call records the formal's entry as an exit's does. -/
theorem left_record (laws : StateLaws σ) {b : BoundActual σ} (read : b.unread = none) :
    ExitRecord b.formal b.left := by
  obtain ⟨record, good⟩ := left_recorded laws read
  have formed := (read_formed read).2.1
  refine ⟨record.wf.wellFormed, fun n hn => ?_, good.known, fun x ty hp => ?_⟩
  · exact (node?_mem (record.nodes n.name n
      (node?_of_mem (wf_parts (entryRoots_wellFormed laws formed)).1 hn))).1
  · exact record.roots _ (.inr ⟨_, (entry_formal formed hp).1, rfl⟩)

/-- Where the state after the call covers an arrival, it keeps what the
formal's activation began with. -/
theorem left_kept (laws : StateLaws σ) {b : BoundActual σ} (read : b.unread = none) {a : ArrivalAt σ}
    {v : SValuation} (cover : CoversUnder σ b.left a v) : EntryKept σ b.formal b.left a v := by
  obtain ⟨record, good⟩ := left_recorded laws read
  have formed := (read_formed read).2.1
  intro x ty isRef hp
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (record.roots x (.inl (List.mem_map.2 ⟨_, hp, rfl⟩)))
  have mem := StateProof.mem_of_lookup _ found
  obtain ⟨n, vk, node, kind, typed⟩ :
      ∃ n vk, b.left.node? (entryVerName x) = some n ∧ n.kind = .ver vk ∧ n.ty = ty := by
    cases isRef with
    | false =>
      exact ⟨_, _, record.nodes _ _ (entry_node? formed hp
        (n := ⟨entryVerName x, .ver .base, ty⟩) (by simp [paramNodes])), rfl, rfl⟩
    | true =>
      obtain ⟨rty, hrty⟩ := Option.isSome_iff_exists.1 ((params_apart formed).2.2 _ hp).2
      exact ⟨_, _, record.nodes _ _ (entry_node? formed hp
        (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), ty⟩) (by simp [paramNodes, hrty])), rfl, rfl⟩
  have ordinary : b.left.formal? x = none := by
    rw [formal_known record.wf, good.known]
    cases known : (fixed b.formal).known.lookup x with
    | none => rfl
    | some d =>
      have listed := lookup_some_mem known
      rw [show (fixed b.formal).known = (entryRoots σ b.formal).known from rfl,
        (entryRoots_shape formed).known] at listed
      obtain ⟨q, hq, eq⟩ := List.mem_map.1 listed
      obtain ⟨hq, isRef'⟩ := List.mem_filter.1 hq
      exact absurd (congrArg Prod.fst eq).symm
        ((params_apart formed).2.1 _ hp q (List.mem_reverse.1 hq) isRef')
  obtain ⟨place, placed, agree⟩ := cover.2.2.2.1 _ mem
  have agree : RootAgreement b.left (evalAll σ v b.left) a.entry a.store x ver place := agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  exact ⟨ver, place, mem, found, isVer_iff.2 ⟨n, vk, node, kind⟩,
    (Extend.tyOf_of_node? node).trans (congrArg some typed), placed, (agree.2.2 (Growing.has_of_node? node)).1⟩

/-- The result of a formed call is a value of the state after it. -/
theorem result_isVal (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ}
    (hf : info.formedIn st = true) : (callContinuation σ st info).isVal info.result = true := by
  have formed := callFormed_of hf
  have valued := callValued_inv laws w formed
  have absent : (callValued σ st info).has info.result = false := by
    cases there : (callValued σ st info).has info.result with
    | false => rfl
    | true =>
      obtain ⟨n, mem, named⟩ := node_of_has there
      obtain ⟨more, nodes, own⟩ := (CallReads.callValued_versions w.wellFormed info formed.formed.nodes).nodes
      rw [nodes] at mem
      rcases List.mem_append.1 mem with mem | mem
      · exact absurd (named ▸ own n mem) formed.formed.own
      · have old := has_of_mem mem
        rw [named, (fresh_name formed.formed.fresh).new] at old
        cases old
  have added := addValue_isVal (st := callValued σ st info) (name := info.result)
    (sv := callResult σ st info) (ty := info.resultTy) fun there => by rw [absent] at there; cases there
  exact (callFacts_quiet laws w hf).1.adds.kept.isVal
    ((callReadMap_result laws w formed).2.quiet.adds.kept.isVal added)

/-! ## One link -/

/-- **An accepted binding gives the formal's guarantees at a return of its
actual.** The arrival before the call is one of the formal's entry, which the
state at the call covers; the actual returned to the arrival after it
(`BindingReturned`) with what its own declaration gives. Then the postconditions
of the formal hold in the frame of the formal's return, and so do its type
invariants. `formals` is that frame's parameters, each reference at the root
`own` names, and `there` and `counts` say of them what `CalleeEnds.derived` asks
at any exit. -/
theorem gives (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesCountedSound σ derives)
    {b : BoundActual σ} (read : b.unread = none)
    (after : ExitDerived b.formal derives (exitState b.formal b.left (b.left.canon b.call.result)) b.owedAfter)
    (shape : ReturnShape b.returned) (ctx : b.given.ctx.params = b.formal.params.map fun p => (p.1, p.2.1))
    (sameResult : b.declared.resultTy = b.given.resultTy) (apart : RouteNamesApart σ b.formal.contract)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    {a a' : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ b.called a v)
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (returned : BindingReturned σ b.called b.call v a a' params result)
    (args : ReturnArgs σ b.called b.call v params) (entry : ResultEntry σ b.call result)
    (posts : PostconditionsAtReturn σ b.call (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ b.call (returnFrame σ params result a.store a'.store a'.history))
    (fold : StoresFold a')
    (stand : ∀ x, (σ.constant x).isSome = true →
      (a'.entry.get? ⟨.constant x, []⟩).isSome = true ∧ (a'.store.get? ⟨.constant x, []⟩).isSome = true)
    {formals : List (RootEntry σ.toRelSetting)} {own : String → Root}
    (named : formals.map (fun e => (e.name, e.ty)) = b.formal.params.map fun p => (p.1, p.2.1))
    (held : ∀ e ∈ formals, ∃ p, a'.place e.name = some p ∧ a'.entry.get? p = some e.held)
    (typed : ∀ e ∈ formals, typedHeld σ e.held e.ty = true)
    (rooted : ∀ e ∈ formals, (∀ w, e.held ≠ .owned w) → e.root = own e.name)
    (values : ∀ e ∈ formals, σ.referent e.ty = none → ∃ w, e.held = .owned w)
    (there : ∀ e ∈ formals, b.returned.readsThrough e.name → (σ.referent e.ty).isSome = true →
      ∀ early, PassedThere σ a'.entry a'.store a'.history early e)
    (counts : ReturnCounts σ b.returned (returnFrame σ formals
      { result with name := b.formal.contract.result, ty := b.given.resultTy } a'.entry a'.store a'.history)) :
    let final : RootEntry σ.toRelSetting :=
      { result with name := b.formal.contract.result, ty := b.given.resultTy }
    PostconditionsAtReturn σ b.returned (returnFrame σ formals final a'.entry a'.store a'.history) ∧
      InvariantsAtReturn σ b.returned (returnFrame σ formals final a'.entry a'.store a'.history) := by
  intro final
  obtain ⟨_, formed, acts, call, _⟩ := read_formed read
  have before := (called_recorded laws formed acts).1.wf
  have record := left_record laws read
  obtain ⟨u, raw, kept, _, _, _, _, names⟩ :=
    callWritesReached σ b.called b.call a a' v params result laws before.wellFormed call cover returned
  obtain ⟨w, _, _, _, _, _, readCover, _, content, _, lookup, agree⟩ :=
    CallReads.returned_reads transfersExtend tableReads σ b.called b.call a a' v u params result laws
      before.wellFormed call cover returned args entry raw kept names
  obtain ⟨nodes, covers⟩ := continuation_at (a := a) readMapMeans laws call entry
    returned.2.2.2.2.2.2.1 posts invs readCover lookup agree
  have content : contentIn (evalAll σ w b.left) b.call.result = some result.held := by
    unfold left
    rw [evalAll_of_nodes w nodes]
    exact content
  have value := result_isVal laws before call
  have same : b.left.canon b.call.result = b.call.result := Growing.canon_of_has record.wf (has_of_isVal value)
  have type : b.left.tyOf b.call.result = some b.given.resultTy := by
    have h := RootTypes.callContinuation_value laws before call
    unfold RootTypes.valueTy at h
    rw [show (callContinuation σ b.called b.call).canon b.call.result = b.call.result from same] at h
    exact h.trans (congrArg some sameResult)
  rw [same] at after
  obtain ⟨_, _, owned, heldEq, fits⟩ := entry
  refine derived (ex := { mayHold := none }) (number := b.number) laws sound formed shape rfl ctx apart plain record ?_
    covers (left_kept laws read covers) fold stand ?_ rooted rfl ⟨owned, heldEq⟩ values there counts (fun _ => rfl)
    (fun _ h => nomatch h) after ?_
  · unfold State.readsVal
    rw [same]
    exact value
  · refine ⟨named, held, typed, rfl, ?_, ?_, ?_⟩
    · rw [same]
      exact content
    · rw [same]
      exact type
    · show typedHeld σ result.held b.given.resultTy = true
      rw [heldEq, ← sameResult]
      exact Bool.and_eq_true_iff.2 ⟨inTypeRange_of_typed laws fits, fits⟩
  · intro _ _ _ _ x early _ param _ through p h place at_ reference
    have names : formals.map (·.name) = b.formal.params.map (·.1) := by
      have one := congrArg (List.map Prod.fst) named
      rw [List.map_map, List.map_map] at one
      exact one
    rw [← names] at param
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 param
    obtain ⟨p', place', at'⟩ := held e he
    obtain rfl := Option.some.inj (place.symm.trans place')
    obtain rfl : h = e.held := Option.some.inj (at_.symm.trans at')
    have refers : (σ.referent e.ty).isSome = true := by
      cases referent : σ.referent e.ty with
      | some _ => rfl
      | none =>
        obtain ⟨w, is⟩ := values e he referent
        exact absurd is (reference w)
    obtain ⟨valid, _, _, here⟩ := there e he through refers early
    refine ⟨rooted e he reference ▸ valid, fun q ks is => ?_⟩
    rcases here with ⟨_, _, _, is', there_, _⟩ | ⟨_, _, _, is', _⟩
    · rw [is] at is'
      cases is'
      rw [ownedAt_get there_]
      rfl
    · rw [is] at is'
      cases is'

end Kernel.BoundActual
