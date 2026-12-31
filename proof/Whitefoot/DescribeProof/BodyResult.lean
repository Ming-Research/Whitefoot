module

public import Whitefoot.DescribeProof.Forms.Closed
public import Whitefoot.DescribeProof.HeldCalls
public import Whitefoot.DescribeProof.Others.Proved
public import Whitefoot.DescribeProof.ResumedSlots
public import Whitefoot.DescribeProof.ReturnsOnward
public import Whitefoot.DescribeProof.TupleArity
public import Whitefoot.DescribeProof.TupleReturn
public import Whitefoot.DescribeProof.UpdateResult

/-!
# Which form takes a body's result (part L8, #2187)

The edge of a call and the row that made it agree on where the results go
(`Delivered`). The scope ends after them are the names that held moved
operands, and the row consumed each (`held_unselected`). A result that waits in
the statement's own slot changes nothing at the arrival, since no root and no
reference of the state has such a name (`CallerBack.holds`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StrandLocal _root_.Kernel.DescribeProof.Formed
open CallLanding (pointOf)

/-! ## The names a statement keeps its results under -/

/-- A slot a statement keeps a result in until its next row takes it. -/
def ResultName (x : String) : Prop := ∃ w pos, x = hiddenName w pos ∧ "#result".toList <+: ("#" ++ w).toList

theorem ResultName.reserved {x : String} (h : ResultName x) : ¬ OpenName x := by
  obtain ⟨w, pos, rfl, first⟩ := h
  exact hidden_reserved (w := "#result") (by decide +kernel) first pos

open RootTypes in
/-- No root of a state has such a name. -/
theorem ResultName.unnamed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {r x : String} (h : ResultName x) (known : Slot r ∨ Kinds f r) : r ≠ x := by
  obtain ⟨w, pos, rfl, more, first⟩ := h
  have chars : ("#" ++ w).toList = '#' :: 'r' :: (['e', 's', 'u', 'l', 't'] ++ more) := by
    rw [← first, show "#result".toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] by decide +kernel]
    rfl
  have word : ∀ {y : String} {q : SPos}, y ≠ "#" ++ w → binderName y q ≠ hiddenName w pos :=
    fun ne e => ne (binder_name e)
  have off : ∀ y : String, y.toList[1]? ≠ some 'r' → y ≠ "#" ++ w := fun y ne e => ne (by
    rw [e, chars]
    rfl)
  rcases known with ⟨n, q, rfl⟩ | bind | ⟨y, rfl⟩ | ⟨v, hv, q, rfl⟩
  · refine word (off _ ?_)
    rw [held_chars]
    simp
  · rcases binding_root reads hf bind with param | ⟨y, q, rfl, kind⟩
    · exact param_binder reads hf param _ _
    · refine word ?_
      rcases kind with free | capture
      · intro e
        refine free.1 ?_
        rw [e, chars]
        rfl
      · refine off _ ?_
        simp only [captureWords, List.mem_cons, List.not_mem_nil, or_false] at capture
        rcases capture with rfl | rfl <;> decide +kernel
  · exact fun e => binder_no_referent _ _ _ e.symm
  · refine word fun e => ?_
    have head : v.toList[0]? = some '#' := by
      rw [e, chars]
      rfl
    simp only [machineWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact absurd head (by decide +kernel)

/-- Each slot in which a call leaves its results for a later row has one. -/
theorem held_names {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {s : Tree} {l : CallLanding.Landing}
    (landed : CallLanding.Landed prm src f pos s l) {slots : List String} {next : Option Arrival}
    (is : l = .held slots next) : ∀ x ∈ slots, ResultName x := by
  intro x mem
  have one : ∀ y ∈ [hiddenName "result" pos], ResultName y := fun y hy => by
    rw [List.mem_singleton.1 hy]
    exact ⟨"result", pos, rfl, by decide +kernel⟩
  cases landed with
  | tuple | bound | updated | given => cases is
  | packed | value | passed | tested | returned | assigned | discarded =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    exact one x mem
  | released =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    refine ⟨s!"result{i}", pos, rfl, ?_⟩
    rw [String.toList_append]
    show _ <+: "#".toList ++ ("result" ++ toString i).toList
    rw [String.toList_append, ← List.append_assoc,
      show "#".toList ++ "result".toList = "#result".toList by decide +kernel]
    exact List.prefix_append _ _
  | alone =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    cases mem

/-! ## Results that wait -/

section Holds

variable {R : Reader} {src : SourceProgram} {m atEnd : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g k : Frame SourcePt} {holding : List ObjId} {start : History} {S : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {empty : List Place} {rs : List Owned}

/-- Results that wait in the statement's slots, or go nowhere: the arrival is
the one after the call, and the next row reads the slots apart from the state. -/
theorem CallerBack.holds {names : List String}
    (back : CallerBack R src m atEnd s f g k holding start S a empty (names.map (Place.binding g.act)) rs)
    (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    (wf : S.WellFormed = true) (named : FormalsNamed S)
    (apart : ∀ r ∈ S.roots, ∀ n ∈ names, r.1 ≠ n)
    (valid : ∀ r ∈ S.roots, refValid m.trace (.binding g.act r.1) = refValid atEnd.trace (.binding g.act r.1))
    (unread : ∀ x h, m.store.get? (Place.binding g.act x) = some h → ∀ q ∈ h.places, ∀ n ∈ names,
      q.root ≠ .binding g.act n)
    {inputs : SValuation → Prop} {taken late : List (Act (R.setting src))}
    (each : ∀ act ∈ taken ++ late, ∃ y pos, act = .leave (binderName y pos) ∧
      Unselected start (.binding g.act (binderName y pos)))
    (follow : ∀ v, inputs v → CoversUnder (R.setting src) S a v → versionsFollow (R.setting src) S v a = true)
    (slots : ∀ out, ActsTaken (R.setting src) S taken a a inputs out → ∀ v, out v →
      slotsAgree (R.setting src) (S.applyAll taken).readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act)
          f.point f.readAct) = true) :
    ∃ out, ActsTaken (R.setting src) S taken a a inputs out ∧
      Arrivals.TakenResult R src m prior s f (S.applyAll taken).readMeasures late a out := by
  have written := bindings_written (ds := names.map (Place.binding g.act)) (rs := rs)
    (fun d mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      rfl) back.sub back.kept back.size back.puts
  let Z : Root → Prop := fun r => KeptRoot s holding k.act r ∧ ∀ d ∈ names.map (Place.binding g.act), r ≠ d.root
  have same : SameOn Z a.store m.store :=
    ⟨fun r hr => (written.root r hr.1).trans (putBindings_other _ _ _ hr.2), fun x y hr => by
      rw [← putBindings_acts (names.map (Place.binding g.act)) rs a.store]
      exact written.act x y hr.1⟩
  exact back.closes (prior := prior) (first := []) (taken := taken) (late := late) (Z := Z) reads laws (.nil _ _ _)
    wf named rfl (fun r mem => .inl ⟨r, mem, rfl⟩) same
    (fun c => ⟨kept_constant c, fun d mem eq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      cases eq⟩)
    (fun r mem p loc => ⟨back.placed r mem p loc, fun d hd eq => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hd
      have own := back.whole r mem p loc (.inl ⟨n, eq⟩)
      rw [own] at eq
      exact apart r mem n hn (Root.binding.inj eq).2⟩)
    (fun x h get ok q hq => ⟨back.within x h get ok q hq, fun d hd eq => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hd
      exact unread x h get q hq n hn eq⟩)
    (fun r mem => by
      rw [back.history, (reads _ _).1]
      exact (valid r mem).symm)
    each follow slots

end Holds

/-! ## The forms -/

section Forms

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt} {strand : Strand SourcePt}
  {fn : SourceFn} {t : Tree} {st : State (R.setting src)} {inputs args : SValuation → Prop}

private theorem reach_straight (here : Here R src made earlier s g strand fn t st inputs) : strand.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact here.plain

/-- The roots the acts after a statement's call end are bindings that held a
moved operand, and the row that made the call consumed each. -/
theorem part_unselected (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (here : Here R src made earlier s g strand fn t st inputs) {stmt : Tree}
    (rowed : CallEdges.Rowed fn g.point t stmt) {store : Store} {events : List RowEvent} {entry resume : SourcePt}
    {given : List (String × Held)} {dests : List Place}
    (ran : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
      .ok store events (.call entry given dests resume))
    {root : String} (part : CallLanding.HeldPart fn g.point.pos root) :
    ∃ y pos, root = binderName y pos ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.act (binderName y pos)) := by
  obtain ⟨t', move, stands, moved, name, mem⟩ := part
  obtain rfl := Option.some.inj (here.stands.symm.trans stands)
  rcases rowed with ⟨_, none_, _⟩ | ⟨second, _⟩
  · rw [none_] at moved
    cases moved
  have stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = none := by
    cases stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase with
    | none => rfl
    | some x =>
      have := (RootTypes.stage_return stage).2.1
      have : afterPartMove = 11 := rfl
      omega
  have own := here.source_of_non_goto ran fun _ eq => by cases eq
  rw [own] at ran
  have off := held_unselected h.reads here.mem here.fn_ here.named here.caller here.stands stage second moved
    (M := made) (s := s) (ExitHistory.recording (h.runsAt free reach).source) (reach_straight here) ran _ mem
  obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
  cases eq
  exact ⟨_, _, rfl, off⟩

-- One statement covers the four forms a statement can give a result.
set_option maxHeartbeats 1000000 in
/-- A result a statement declares, takes apart into its names, writes back at the
place it updates, or leaves in its own slots. -/
theorem statement_result (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (accepted : AcceptedCodeFormed) (apart : CallWriteApart R src env start m prior)
    (writes : CallWritesBack R src env start m prior) (returnReads : ReadsThere R src m prior)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    (frame : f = { g with point := resume }) {e : SymEdge (R.setting src)} (dst : e.dst = resume)
    {c : SymCall (R.setting src)} (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (called : e.call = some c)
    (here : Here R src made earlier s g strand fn t st inputs) {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (argued : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.call entry given dests resume) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned}
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume)
      (st.applyAll e.acts) c.info a1 args a2 params result atEnd k rs)
    (post : ResultGiven R src c.info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd } params result)
    (follow : ∀ v, FromCall (st.applyAll e.acts) c.info a1 a2 result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info) a2 v →
        versionsFollow (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info) v a2 = true)
    {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {l : CallLanding.Landing}
    (rowed : CallEdges.Rowed fn g.point t stmt)
    (landed : CallLanding.Landed (R.params src) (R.source src) fn g.point.pos stmt l)
    (places : l.Dests g.act g.point.pos stmt dests) (next : l.next.map (pointOf fn.name) = some resume)
    (lands : CallLanding.EdgeLands rd fuel fn { g.point with phase := 0 } stmt l e c) :
    let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    ∃ b out, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b
        (FromCall (st.applyAll e.acts) c.info a1 a2 result.held args) out ∧
      a2.sameBut b ∧ Arrivals.TakenResult R src m prior s f (S.applyAll (walkLeaves e c.after).2).readMeasures
        (walkLeaves e c.after).1 b out := by
  have ex := so.execution
  have reach := newest_reached ex
  have beforeCall := soFar_before so row.before
  have others := Others.keeps_arrivals (h.lands free beforeCall.execution) covered beforeCall
  have delivery : CallLanding.StatementDelivery (R.params src) (R.source src) fn g.point t g.act dests resume e c :=
    ⟨stmt, rd, fuel, l, rowed, landed, places, next, lands⟩
  have inside := delivery.inside here.stands
  obtain ⟨_, pre, formed, acted⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have startWF := Extend.wellFormed_iff.1 here.wellFormed
  have before := RootTypes.applyAll_wf h.laws startWF pre
  have quiet := Extend.callContinuation_quiet h.laws before formed
  have initial := states_referents h.laws known.formed known.states _ _ here.state
  have named := (FormalsNamed.acts h.laws startWF pre initial).same (quiet.1.known.trans
    (CallReads.callValued_versions before.wellFormed c.info (Extend.callFormed_of formed).formed.nodes).known)
  have rootless := lands.arguments.rootless
  obtain ⟨holding, back⟩ := caller_back h covered free so ready arrives row at_ kept others here rootless
    before.wellFormed formed
  obtain ⟨first, gone, split, leaves, takes⟩ := lands.takes
  have each : ∀ x ∈ gone, ∃ y pos, x = .leave (binderName y pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.act (binderName y pos)) := by
    intro x mem
    obtain ⟨root, rfl, out | part⟩ := leaves x mem
    · have out : root ∈ leavingRootsBy posInfo fn g.point.pos 0 e.dst.pos e.dst.phase [] := out
      rw [dst, inside] at out
      cases out
    · obtain ⟨y, pos, rfl, away⟩ := part_unselected h free (newest_reached beforeCall.execution) here rowed row.row part
      exact ⟨y, pos, rfl, away⟩
  have all : AllLeave gone := fun x mem => by
    obtain ⟨_, _, eq, _⟩ := each x mem
    exact ⟨_, eq⟩
  have act : f.act = g.act := by rw [frame]
  have point : f.point = resume := by rw [frame]
  have side := EntryCalls.rowed_side (RootTypes.stmt_derived h.reads here.mem here.stands) rowed
  have resumed := CallLanding.resumed_slots (act := g.act) h.reads (by rw [← here.named]; exact here.fn_)
    here.stands rowed side landed next
  intro S
  by_cases list : ∃ g' q, l = .listed g' q
  · obtain ⟨g', q, is⟩ := list
    obtain ⟨cl, as, kind, form, call, calls⟩ := landed.list is
    subst is
    obtain ⟨whole, val, new, takes⟩ := takes
    obtain ⟨places, length⟩ := places
    subst places
    have only : ActsOnly (binderName "%results" g.point.pos) := ⟨g.point.pos, .inr (.inr rfl)⟩
    obtain ⟨many, fields⟩ := CallLanding.tuple_call h.reads here.mem here.stands rowed kind form call calls
      (source ▸ (Formed.edge_from (.inl live)).1) called length
    have seconds : (g'.results.zip (bindsAfter stmt)).map Prod.snd = bindsAfter stmt :=
      List.map_snd_zip (Nat.le_of_eq length)
    have targets : (bindsAfter stmt).map (fun x => Place.binding g.act (binderName x g.point.pos)) =
        (g'.results.zip (bindsAfter stmt)).map fun z => Place.binding g.act (binderName z.2 g.point.pos) := by
      refine (congrArg (List.map fun x => Place.binding g.act (binderName x g.point.pos)) seconds).symm.trans ?_
      rw [List.map_map] <;> rfl
    rw [targets] at back
    have parts : c.after = (Act.declare (binderName "%results" g.point.pos) (binderName "%results" g.point.pos)
          c.info.result whole :: (g'.results.zip (bindsAfter stmt)).flatMap
            (TupleResult.fieldActs (binderName "%results" g.point.pos) val new fun x => binderName x g.point.pos)) ++
        (.leave (binderName "%results" g.point.pos) :: gone) := by
      rw [split, takes, List.append_assoc] <;> rfl
    obtain ⟨taken, late, eq, whole_⟩ := walkLeaves_split (e := e) (first := Act.declare
          (binderName "%results" g.point.pos) (binderName "%results" g.point.pos) c.info.result whole ::
            (g'.results.zip (bindsAfter stmt)).flatMap
              (TupleResult.fieldActs (binderName "%results" g.point.pos) val new fun x => binderName x g.point.pos))
      (gone := .leave (binderName "%results" g.point.pos) :: gone)
      (fun x mem root => by
        rcases List.mem_cons.1 mem with rfl | mem
        · exact fun is => by cases is
        · obtain ⟨⟨r, y⟩, _, mem⟩ := List.mem_flatMap.1 mem
          simp only [TupleResult.fieldActs, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> exact fun is => by cases is)
      (fun x mem => (List.mem_cons.1 mem).elim (fun is => ⟨_, is⟩) (all x))
    rw [← parts] at eq
    rw [eq] at acted ⊢
    exact back.lists (prior := prior) (root := fun x => binderName x g.point.pos) h.validity h.laws before.wellFormed
      formed (RootTypes.formed_append acted).1 named only.bound (fun x => binder_own x g.point.pos)
      (by rw [List.length_zip, length, Nat.min_self]; exact many)
      (fun j r x at_ => fields j r (List.getElem?_zip_eq_some.1 at_).1) post.typed kept.returned ⟨_, _, rfl⟩
      (by rw [← act]; exact arrival_empty h free reach ready only)
      (reserved_unreferred (BoundRoots.reached_plain h free reach) only.reserved).unselected.own
      (fun _ _ _ _ last _ _ sel =>
        BoundRoots.returned_unreferred h free ex ready arrives row kept.ends only.reserved last sel)
      whole_ each follow (by
        rw [back.own, act, point]
        rcases resumed with again | none_
        · cases again
        · exact none_)
  have simple : (∃ x root q, l = .bound x root q) ∨ (∃ names q, l = .held names q) ∨
      ∃ param place q, l = .updated param place q := by
    cases l with
    | bound => exact .inl ⟨_, _, _, rfl⟩
    | held => exact .inr (.inl ⟨_, _, rfl⟩)
    | updated => exact .inr (.inr ⟨_, _, _, rfl⟩)
    | listed => exact absurd ⟨_, _, rfl⟩ list
  have none_ : ∀ x ∈ first, ∀ root, x ≠ .leave root := by
    intro x mem root
    rcases simple with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨_, rfl⟩ := takes
      rw [List.mem_singleton.1 mem]
      exact fun eq => by cases eq
    · have takes : first = [] := takes
      rw [takes] at mem
      cases mem
    · obtain ⟨_, _, _, _, _, _, put, made, rfl⟩ := takes
      rw [List.mem_singleton.1 mem]
      rcases update_put made with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun eq => by cases eq
  obtain ⟨taken, late, eq, whole⟩ := walkLeaves_split (e := e) none_ all
  rw [← split] at eq
  have each : ∀ x ∈ taken ++ late, ∃ y pos, x = .leave (binderName y pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.act (binderName y pos)) := by
    rw [whole]
    exact each
  rw [eq] at acted ⊢
  rcases simple with ⟨x, root, q, is⟩ | ⟨names, q, is⟩ | ⟨param, place, q, is⟩
  · subst is
    obtain ⟨ver, rfl⟩ := takes
    have places : dests = [Place.binding g.act root] := places
    subst places
    have own : referentBinding root = none := by
      generalize lands_ : CallLanding.Landing.bound x root q = l at landed
      cases landed with
      | bound | given =>
        rw [(CallLanding.Landing.bound.inj lands_).2.1]
        exact binder_own _ _
      | _ => exact nomatch lands_
    have decl := acted
    simp only [List.cons_append, State.actsFormed, Bool.and_eq_true] at decl
    exact back.binds (prior := prior) h.validity h.laws before.wellFormed formed decl.1 named own post.typed
      kept.returned each follow (by
        rw [back.own, act, point]
        rcases resumed with again | none_
        · cases again
        · exact none_)
  · have hidden := held_names landed is
    subst is
    have takes : first = [] := takes
    subst takes
    rw [List.nil_append] at acted ⊢
    have places : dests = names.map (Place.binding g.act) := places
    subst places
    have original := caller_roots h.laws rootless before.wellFormed formed
    have apart : ∀ r ∈ (callContinuation (R.setting src) (st.applyAll e.acts) c.info).roots, ∀ n ∈ names, r.1 ≠ n := by
      intro r mem n hn
      obtain ⟨r', old, name⟩ := original r mem
      obtain ⟨wf, typed⟩ := (RootTypes.coded R src h.accepts h.reads h.laws here.mem).rows g.point here.named st
        here.state here.caller
      obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r'.2) old)
      obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
      have want := typed r'.1 ty (RootTypes.rootTyOf_some found there)
      rw [← name]
      refine (hidden n hn).unnamed h.reads here.mem ?_
      by_cases slot : RootTypes.Slot r'.1
      · exact .inl slot
      · exact .inr (want.kind slot)
    obtain ⟨out, took, taken_⟩ := back.holds (prior := prior) (taken := taken) (late := late) h.validity h.laws
      quiet.2.wellFormed named apart (fun r mem => BoundRoots.returned_valid h free ex ready arrives row kept.ends
        (fun p hp eq => by
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
          exact apart r mem n hn (Root.binding.inj eq).2)
        (fun _ _ _ last q sel p hp => by
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
          exact BoundRoots.returned_unreferred h free ex ready arrives row kept.ends (hidden n hn).reserved last sel))
      (fun x v get q mem n hn eq =>
        (hidden n hn).reserved (((BoundRoots.reached_plain h free reach).store (.binding g.act x) v get q mem).named g.act _ eq))
      each follow (fun out took v hv => by
        rw [back.own, act, point]
        rcases resumed with again | none_
        · obtain ⟨rfl, rfl⟩ := CallLanding.Landing.held.inj again
          have at_ : resume = pointOf fn.name ((g.point.pos, 1), []) := (Option.some.inj next).symm
          subst at_
          exact return_slots (pt := pointOf fn.name ((g.point.pos, 1), [])) (act := g.act)
            (a := R.reading src m prior s f) h.laws before.wellFormed formed rfl lands.result
            post.typed kept.returned (back.size (List.cons_ne_nil _ _)) back.puts acted
            (fun x mem => all x (by rw [← whole]; exact List.mem_append_left _ mem)) took hv
        · rw [none_]
          rfl)
    exact ⟨a2, out, took, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, taken_⟩
  · subst is
    obtain ⟨_, _, _, _, ver, _, put, made_, rfl⟩ := takes
    obtain ⟨p, rfl⟩ : ∃ p, dests = [p] := places
    rw [eq] at at_
    have back_ := writes s f ready arrives made earlier g strand store events entry given p resume row
      _ _ _ put taken st inputs a1 args at_ argued a2 params result atEnd k rs kept post
    have decl := acted
    simp only [List.cons_append, State.actsFormed, Bool.and_eq_true] at decl
    exact back.updates (prior := prior) (original := store) (ver := ver) h.validity h.laws before.wellFormed formed
      (by rw [CallLanding.update_result made_]; exact update_put made_) decl.1 back_.1 named post.typed kept.returned
      (fun v hv cov => by
        obtain ⟨u, hu, _⟩ := hv.1
        have separate := ReturnVersions.arguments_separate h covered accepted free so row at_ hu
        exact ⟨back_.2 v hv cov,
          write_back_apart apart returnReads ready arrives row at_ argued kept.toStoreKept kept.contract post rfl hv cov,
          (separate.along (RootsMade.call_from h.laws before.wellFormed formed) kept.same.2.1).beside h.laws
            quiet.2.wellFormed cov (ResultDeclaration.call_rooted h.laws before.wellFormed formed)⟩)
      each follow (by
        rw [back.own, act, point]
        rcases resumed with again | none_
        · cases again
        · exact none_)

/-- A result of a list of return expressions. -/
theorem listed_result (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (so : DescribedSoFar (R := R) src env start received m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {i : Nat}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given [listSlot g.act i] resume))
    (frame : f = { g with point := resume }) {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : e.src = g.point)
    (here : Here R src made earlier s g strand fn t st inputs) {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (argued : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.call entry given [listSlot g.act i] resume) a1 args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {rs : List Owned}
    (kept : BodyKept R src (m :: prior) s made earlier g store events (.call entry given [listSlot g.act i] resume)
      (st.applyAll e.acts) c.info a1 args a2 params result atEnd k rs)
    (post : ResultGiven R src c.info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g k atEnd } params result)
    (follow : ∀ v, FromCall (st.applyAll e.acts) c.info a1 a2 result.held args v →
      CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info) a2 v →
        versionsFollow (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info) v a2 = true)
    {xs : List Tree} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    (resumes : resume = { g.point with phase := afterListed xs.length i })
    (land : CallLanding.ListLanding fn g.point xs i e c)
    (listed : CallLanding.ListName (R.params src) (R.stateParams src) (R.source src) fn g.point xs i e c) :
    let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    ∃ b out, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b
        (FromCall (st.applyAll e.acts) c.info a1 a2 result.held args) out ∧
      a2.sameBut b ∧ Arrivals.TakenResult R src m prior s f (S.applyAll (walkLeaves e c.after).2).readMeasures
        (walkLeaves e c.after).1 b out := by
  have beforeCall := soFar_before so row.before
  have reach := newest_reached beforeCall.execution
  obtain ⟨none_, out, took, taken⟩ := take_list_result h known free covered so ready arrives stage
    (by rw [frame, resumes]) row live source listed at_ kept post argued
    (Others.keeps_arrivals (h.lands free beforeCall.execution) covered beforeCall) here land reads
    (fun x move name found moves held _ => by
      have ran := row.row
      have own := here.source_of_non_goto ran fun _ eq => by cases eq
      rw [own] at ran
      exact listed_unselected h.reads here.mem here.fn_ here.named here.caller here.stands stage found moves
        (M := made) (s := s) (ExitHistory.recording (h.runsAt free reach).source) (reach_straight here) ran
        name held)
    follow
  intro S
  rw [none_]
  exact ⟨a2, out, took, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, taken⟩

/-- Every form of a statement, and every place in a list of return expressions,
takes a body's result as the machine has it. -/
theorem body_takes_result (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (accepted : AcceptedCodeFormed) (apart : CallWriteApart R src env start m prior)
    (writes : CallWritesBack R src env start m prior) (reads : ReadsThere R src m prior)
    (so : DescribedSoFar (R := R) src env start received m prior) : BodyTakesResult R src m prior := by
  intro s f ready arrives made earlier g strand store events entry given dests resume row frame fn t e live source c
    called delivered st inputs a1 args at_ here argued a2 params result atEnd k rs kept post S vs follow
  have dst : e.dst = resume := by
    rcases delivered.destination here.named here.stands with eq | ⟨_, _, _, init, next, empty, leaves⟩
    · exact eq
    · exact absurd empty (BlockBindings.atomic_leaves h.reads h.rows.formed here.mem here.stands init next leaves)
  rcases delivered.2 with ⟨_, _, _, _, rowed, landed, places, next, lands⟩ |
    ⟨_, _, _, stage, rfl, resumes, land, listed⟩
  · exact statement_result h covered free known accepted apart writes reads so ready arrives row frame dst live source
      called here at_ argued kept post follow rowed landed places next lands
  · exact listed_result h covered free known so reads ready arrives row frame live source here at_ argued kept post
      follow stage resumes land listed

end Forms

/-- After a call that ran a body the caller goes on to its next arrival, and so
does one that joined a started call. -/
theorem returnsGoOn : ReturnsGoOn :=
  returnsGoOn_of fun back writes covered formed typed others rows ways references reads R w permits src env start
      received h free m prior so =>
    body_takes_result h covered free (codeKnown covered formed startedCallsPrecede h.static) formed
      (writes covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
      (back writes covered formed typed others rows ways references reads R w permits src env start received h free m
        prior so)
      (reads covered formed R w permits src env start received h free m prior so) so

end Kernel.DescribeProof
