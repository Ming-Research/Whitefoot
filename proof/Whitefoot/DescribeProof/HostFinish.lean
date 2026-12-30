import Whitefoot.DescribeProof.HeldStatement
import Whitefoot.DescribeProof.ArgumentVersions
import Whitefoot.DescribeProof.HostList
import Whitefoot.DescribeProof.ReturnFinish

/-! # Scope ends after a host result reaches a binding or an update target -/

namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof

/-- A statement that takes the result directly has no pending result slot.
Its roots come from the caller or from the new binding. Use the stack
resumed by this very call to compare references at the end of the wait. -/
theorem host_finish {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (resumption : Resumed m s strand g f)
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd)
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    {st S : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    (state : R.stateAt src (SPt.of g.point) = some st)
    (wf : S.WellFormed = true) (named : FormalsNamed S)
    (place : b.place = (R.reading src made earlier s g).place)
    (history : b.history = R.history src m.trace)
    (same : SameOn (Readable id s strand.holding) b.store m.store)
    (roots : ∀ r ∈ S.roots, (∃ old ∈ st.roots, old.1 = r.1) ∨
      b.place r.1 = some (Place.binding f.readAct r.1))
    {taken late : List (Act (R.setting src))}
    (each : ∀ a ∈ taken ++ late, ∃ x pos, a = .leave (binderName x pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct (binderName x pos)))
    {inputs : SValuation → Prop}
    (follow : ∀ u, inputs u → CoversUnder (R.setting src) S b u → versionsFollow (R.setting src) S u b = true)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    ∃ out, ActsTaken (R.setting src) S taken b b inputs out ∧
      Arrivals.TakenResult R src m prior s f (S.applyAll taken).readMeasures late b out := by
  obtain ⟨now, callers, found, stack, resumed, holding⟩ := resumption
  have current := newest_reached so.execution
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free current).toLandsAt ready]
    exact ready_own (h.runsAt free current).toLandsAt ready
  have before := soFar_before so row.before
  have others := Others.keeps_arrivals (h.lands free before.execution) covered before
  have references := caller_reference h covered free before row.running stack current ready found resumed state
  have placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Readable id s strand.holding p.root := by
    intro r mem p loc
    rcases roots r mem with ⟨old, prev, name⟩ | own
    · rw [place, ← name] at loc
      exact Arrivals.placed_readable (R := R) (src := src) (f := g) (state := st)
        (Arrivals.stores_within (h.lands free before.execution) before.execution) (by rw [row.own]; exact mine)
        (fun o no => others.apart s g strand callers o row.running stack no st state) old prev p loc
    · rw [Option.some.inj (loc.symm.trans own)]
      exact mine
  have valid : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1) := by
    intro r _
    rw [history, (h.validity _ _).1]
  have logged := ExitHistory.recordedAt (h.runsAt free current).source
  have whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ u, m.store.get? p = some u →
      u.targets.isNone = false → p = Place.binding f.readAct r.1 := by
    intro r mem p loc u get ref
    rcases roots r mem with ⟨old, prev, name⟩ | own
    · rw [place, ← name] at loc
      rw [← row.own, ← name]
      exact references old prev p loc u get ref
    · exact Option.some.inj (loc.symm.trans own)
  obtain ⟨refs, holds⟩ := Arrivals.same_holds (R := R) (src := src) (f := f) (m := m)
    logged same valid placed whole (by
      intro x u get ok q mem
      have near := Arrivals.stores_within (h.lands free so.execution) so.execution m List.mem_cons_self
        f.readAct x u get q mem
      have obj := ready_held h free current ready found x u get ok q mem
      rw [holding] at obj
      exact readable_of_accessible mine q.root near obj)
  have leave : ∀ {xs : List (Act (R.setting src))}, (∀ a ∈ xs, a ∈ taken ++ late) → Formed.AllLeave xs := by
    intro xs sub a mem
    obtain ⟨_, _, eq, _⟩ := each a (sub a mem)
    exact ⟨_, eq⟩
  refine Arrivals.finish h.validity h.laws wf named valid refs holds same (fun _ => trivial)
    (fun r mem => placed r (Formed.leaves_roots (leave fun _ h => List.mem_append_left _ h) r
      (Formed.leaves_roots (leave fun _ h => List.mem_append_right _ h) r mem))) ?_ follow ?_
  · intro a mem
    obtain ⟨x, pos, eq, away⟩ := each a mem
    refine ⟨x, pos, eq, ?_, host_unselected h free so.execution row host wrote delivery mine away⟩
    rw [place, ← row.own]
    exact reading_place (binder_own _ _)
  · intro _ _ _ _
    rw [slots]
    rfl

/-- Direct deliveries have one symbolic write, followed by scope ends.
A declaration adds its own root. An update preserves the caller's roots
and uses separation from the arguments at the original call. -/
theorem host_direct {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre rest : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {put : Act (R.setting src)} {ver : String}
    (accepted : AcceptedCodeFormed)
    (wf : (st.applyAll pre).WellFormed = true)
    (formed : info.formedIn (st.applyAll pre) = true)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g q pre info (put :: rest) st inputs a1 out)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (kept : StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      (st.applyAll pre) info a1 out a2 params result atEnd)
    (post : ResultGiven R src info a1 a2 params result)
    (acts : Formed.ArgumentActs pre)
    (host : HostGives R src made g strand store fn args writes params result.held
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls))
    (production : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
      result.held (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd)
    (replay : a2.store = hostWritten a1.store
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)))
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    {before after : Store}
    (first : SameOn (Readable id s strand.holding) store before)
    (puts : SerialMemberCalls.Puts before
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)) atEnd.store)
    (last : SameOn (Readable id s strand.holding) atEnd.store after)
    (write : after.put dest (some result.held) = some m.store)
    (writable : ∀ c, dest.root ≠ .constant c)
    (resumption : Resumed m s strand g f)
    (shape : (∃ x root, put = .declare x root info.result ver ∧
        dest = .binding f.readAct root ∧ referentBinding root = none) ∨
      (∃ root path, put = .write root path (.value info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value info.result) ver)
    {late : List (Act (R.setting src))}
    (each : ∀ a ∈ rest ++ late, ∃ x pos, a = .leave (binderName x pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct (binderName x pos)))
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) (st.applyAll pre) info
    let vs := FromCall (st.applyAll pre) info a1 a2 result.held out
    put.formedIn S = true → FormalsNamed S →
    (∀ u, vs u → CoversUnder (R.setting src) S a2 u → versionsFollow (R.setting src) S u a2 = true) →
    ∃ b final, ActsTaken (R.setting src) S (put :: rest) a2 b vs final ∧ a2.sameBut b ∧
      Arrivals.TakenResult R src m prior s f (S.applyAll (put :: rest)).readMeasures late b final := by
  intro S vs ok named follow
  obtain ⟨b, same, now, agree, saved, history⟩ :=
    result_arrival h covered free so ready row at_ kept post acts host production replay delivery
      first puts last write given.2.2.2.2.1 writable
  have w := Extend.wellFormed_iff.1
    (Extend.callContinuation_wf h.laws (Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have one : S.actsFormed [put] = true := by
    show (_ && _) = true
    rw [ok]
    rfl
  have locs := kept.same.2.1.trans at_.place
  have old := caller_roots h.laws acts.rootless wf formed
  have acted : ActsTaken (R.setting src) S [put] a2 b vs (FromAct S put a2 b vs) := by
    rcases shape with ⟨x, root, rfl, rfl, own⟩ | update
    · have place : a2.place root = some (.binding f.readAct root) := by
        rw [locs, ← row.own]
        exact reading_place own
      refine ResultDeclaration.take_result h.laws wf formed ok post.typed place ?_ saved same history
      have beforeCall := soFar_before so row.before
      have others := Others.keeps_arrivals (h.lands free beforeCall.execution) covered beforeCall
      have new := OwnWriteTaken.declared_new ok
      intro r mem p loc
      refine ov_overlaps_of_root fun eq => ?_
      obtain ⟨r', prev, name⟩ := old r mem
      rw [locs, ← name] at loc
      have binding := others.placed s g row.ready st at_.state r' prev p loc
        (.inl ⟨root, by rw [row.own]; exact eq⟩)
      rw [name, row.own] at binding
      rw [binding] at eq
      exact new r mem (Root.binding.inj eq).2
    · obtain ⟨typed, resolves⟩ := writesBack s f ready arrives made earlier g strand store events
        fn args waits dest writes next row q pre info put rest st inputs a1 out at_ given a2 params result atEnd kept post
      refine update_taken h.laws wf formed update ok typed named post.typed saved same history ?_
      exact fun v hv cov => ⟨resolves v hv cov,
        write_back_apart apart reads ready arrives row at_ given kept post rfl hv cov⟩
  have roots : ∀ r ∈ (S.perform put).roots, (∃ prev ∈ st.roots, prev.1 = r.1) ∨
      b.place r.1 = some (Place.binding f.readAct r.1) := by
    intro r mem
    rcases shape with ⟨x, root, rfl, _, own⟩ | update
    · obtain ⟨_, _, _, roots, _⟩ := declare_state ok
      rw [roots] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · right
        rw [same.2.1, locs, ← row.own]
        exact reading_place own
      · exact .inl (old r (List.mem_filter.mp mem).1)
    · have noRoot : Formed.rooting put = false := by
        rcases update with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      exact .inl ((old.trans (act_roots noRoot S)) r mem)
  obtain ⟨final, leaves, done⟩ := host_finish (S := S.perform put) (inputs := FromAct S put a2 b vs)
    h covered free so ready resumption row host production delivery at_.state
    (RootTypes.perform_wf h.laws w ok).wellFormed (FormalsNamed.acts h.laws w one named)
    (same.2.1.trans locs) now agree roots each (fun u from_ cover => by
      obtain ⟨v, batch, hv, cov, fresh, done, keeps, _⟩ := from_
      have follows := FollowsProof.versionsFollow_val (evalAll_supply v _ batch fresh) (follow v hv cov)
      have supplied := coversUnder_supply batch fresh cov
      rcases shape with ⟨_, _, rfl, _, _⟩ | update
      · exact FollowsProof.follows_declare h.laws w.wellFormed supplied ok done keeps cover follows
      · obtain ⟨_, hu, _⟩ := hv.1
        have separate := ReturnVersions.arguments_separate h covered accepted free so row at_ hu
        have beside := (separate.along (RootsMade.call_from h.laws wf formed) kept.same.2.1).beside h.laws
          w.wellFormed cov (ResultDeclaration.call_rooted h.laws wf formed)
        rcases update with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact FollowsProof.follows_write h.laws w.wellFormed supplied ok (fun e => nomatch e)
            done keeps cover beside follows
        · exact FollowsProof.follows_through h.laws w.wellFormed supplied ok (fun e => nomatch e)
            done keeps cover beside follows) slots
  exact ⟨b, final, acted.append leaves, same, done⟩

set_option maxHeartbeats 1000000 in
/-- A binding or update receives its answer directly. Recover the one
write and the two groups of scope ends from the actual statement edge. -/
theorem direct_delivery {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (known : CodeKnown R src)
    (accepted : AcceptedCodeFormed)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 out)
    (given : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (kept : StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      (st.applyAll e.acts) c.info a1 out a2 params result atEnd)
    (post : ResultGiven R src c.info a1 a2 params result)
    (host : HostGives R src made g strand store fn args writes params result.held
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls))
    (production : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
      result.held (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd)
    (replay : a2.store = hostWritten a1.store
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)))
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    {before after : Store}
    (first : SameOn (Readable id s strand.holding) store before)
    (puts : SerialMemberCalls.Puts before
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)) atEnd.store)
    (last : SameOn (Readable id s strand.holding) atEnd.store after)
    (write : after.put dest (some result.held) = some m.store)
    (writable : ∀ c, dest.root ≠ .constant c)
    (resumption : Resumed m s strand g f)
    (frame : f = { g with point := next }) (dst : e.dst = next)
    {caller : SourceFn} {t stmt : Tree} (here : Here R src made earlier s g strand caller t st inputs)
    {rd : ActReads (R.setting src)} {fuel : Nat} {l : CallLanding.Landing}
    (rowed : CallEdges.Rowed caller g.point t stmt)
    (landed : CallLanding.Landed (R.params src) (R.source src) caller g.point.pos stmt l)
    (places : l.Dests g.act g.point.pos stmt [dest])
    (resume : l.next.map (CallLanding.pointOf caller.name) = some next)
    (lands : CallLanding.EdgeLands rd fuel caller { g.point with phase := 0 } stmt l e c)
    (direct : (∃ x root q, l = .bound x root q) ∨ ∃ param place q, l = .updated param place q) :
    ReceivesDelivery R src m prior s f e c st a1 out a2 result := by
  intro S vs follow
  have delivered : CallLanding.StatementDelivery (R.params src) (R.source src) caller g.point t g.act [dest] next e c :=
    ⟨stmt, rd, fuel, l, rowed, landed, places, resume, lands⟩
  have inside := delivered.inside here.stands
  have own : f.readAct = g.act := row.own.symm.trans here.own
  have side := EntryCalls.rowed_side (RootTypes.stmt_derived h.reads here.mem here.stands) rowed
  have resumed := CallLanding.resumed_slots (act := g.act) h.reads (by rw [← here.named]; exact here.fn_)
    here.stands rowed side landed resume
  have slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] := by
    rw [own, frame]
    rcases resumed with again | empty
    · rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases again
    · exact empty
  obtain ⟨initial, gone, split, leaves, takes⟩ := lands.takes
  have each : ∀ a ∈ gone, ∃ x pos, a = .leave (binderName x pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct (binderName x pos)) := by
    intro a mem
    obtain ⟨root, rfl, out | part⟩ := leaves a mem
    · have out : root ∈ leavingRootsBy posInfo caller g.point.pos 0 e.dst.pos e.dst.phase [] := out
      rw [dst, inside] at out
      cases out
    · rw [own]
      obtain ⟨x, pos, rfl, away⟩ := part_unselected h free (newest_reached (soFar_before so row.before).execution)
        here rowed row.row trivial part
      exact ⟨x, pos, rfl, away⟩
  have all : Formed.AllLeave gone := fun a mem => by
    obtain ⟨_, _, eq, _⟩ := each a mem
    exact ⟨_, eq⟩
  obtain ⟨put, ver, rfl, shape⟩ : ∃ put ver, initial = [put] ∧
      ((∃ x root, put = .declare x root c.info.result ver ∧ dest = .binding f.readAct root ∧
        referentBinding root = none) ∨
      (∃ root path, put = .write root path (.value c.info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value c.info.result) ver) := by
    rcases direct with ⟨x, root, q, rfl⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨ver, rfl⟩ := takes
      have eq : [dest] = [Place.binding g.act root] := places
      refine ⟨_, ver, rfl, .inl ⟨x, root, rfl, by rw [own]; exact (List.cons.inj eq).1, ?_⟩⟩
      generalize lands_ : CallLanding.Landing.bound x root q = l at landed
      cases landed with
      | bound | given =>
        rw [(CallLanding.Landing.bound.inj lands_).2.1]
        exact binder_own _ _
      | _ => exact nomatch lands_
    · obtain ⟨_, _, _, _, ver, _, put, made_, rfl⟩ := takes
      exact ⟨put, ver, rfl, .inr (by rw [CallLanding.update_result made_]; exact update_put made_)⟩
  have notLeave : ∀ a ∈ [put], ∀ root, a ≠ .leave root := by
    intro a mem root
    rw [List.mem_singleton.mp mem]
    rcases shape with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun eq => nomatch eq
  obtain ⟨rest, late, eq, whole⟩ := walkLeaves_split (e := e) notLeave all
  rw [← split] at eq
  simp only [eq, List.cons_append, List.nil_append] at at_ ⊢
  obtain ⟨_, pre, formed, acted⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have startWF := Extend.wellFormed_iff.1 here.wellFormed
  have wf := RootTypes.applyAll_wf h.laws startWF pre
  have quiet := Extend.callContinuation_quiet h.laws wf formed
  have named := (FormalsNamed.acts h.laws startWF pre
    (states_referents h.laws known.formed known.states _ _ here.state)).same (quiet.1.known.trans
      (CallReads.callValued_versions wf.wellFormed c.info (Extend.callFormed_of formed).formed.nodes).known)
  simp only [State.actsFormed, Bool.and_eq_true] at acted
  exact host_direct (put := put) (rest := rest) (late := late) h covered free so accepted wf.wellFormed
    formed writesBack apart reads ready arrives row at_ given kept post lands.arguments host production replay
    delivery first puts last write writable resumption shape (by rw [whole]; exact each) slots acted.1 named follow

end Kernel.DescribeProof.HostCalls
