module

public import Whitefoot.DescribeProof.HeldStatement
public import Whitefoot.DescribeProof.ArgumentVersions
public import Whitefoot.DescribeProof.HostList
public import Whitefoot.DescribeProof.HostStore
public import Whitefoot.DescribeProof.HostComparison
public import Whitefoot.DescribeProof.ReturnFinish

/-! # Delivery of a host result to the caller -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof
open CallLanding (pointOf)
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

/-- The comparison can omit a reserved result slot. The remaining roots come from the caller or from the new binding. Use the stack
resumed by this very call to compare references at the end of the wait. -/
theorem host_finish {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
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
    (valid : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1))
    {Z : Root → Prop} (same : SameOn Z b.store m.store) (constants : ∀ k, Z (.constant k))
    (includeRoot : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Readable id s strand.holding p.root → Z p.root)
    (includeRef : ∀ x u, m.store.get? (Place.binding f.readAct x) = some u →
      ∀ q ∈ u.places, Readable id s strand.holding q.root → Z q.root)
    (roots : ∀ r ∈ S.roots, (∃ old ∈ st.roots, old.1 = r.1) ∨
      b.place r.1 = some (Place.binding f.readAct r.1))
    {taken late : List (Act (R.setting src))}
    (each : ∀ a ∈ taken ++ late, ∃ x pos, a = .leave (binderName x pos) ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct (binderName x pos)))
    {inputs : SValuation → Prop}
    (follow : ∀ u, inputs u → CoversUnder (R.setting src) S b u → versionsFollow (R.setting src) S u b = true)
    (slots : ∀ out, ActsTaken (R.setting src) S taken b b inputs out → ∀ v, out v →
      slotsAgree (R.setting src) (S.applyAll taken).readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
          (Code.rowAt (R.code src) f.point f.act) f.point f.readAct) = true) :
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
  have placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Z p.root := by
    intro r mem p loc
    apply includeRoot r mem p loc
    rcases roots r mem with ⟨old, prev, name⟩ | own
    · rw [place, ← name] at loc
      exact Arrivals.placed_readable (R := R) (src := src) (f := g) (state := st)
        (Arrivals.stores_within (h.lands free before.execution) before.execution) (by rw [row.own]; exact mine)
        (fun o no => others.apart s g strand callers o row.running stack no st state) old prev p loc
    · rw [Option.some.inj (loc.symm.trans own)]
      exact mine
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
      exact includeRef x u get q mem (readable_of_accessible mine q.root near obj))
  have leave : ∀ {xs : List (Act (R.setting src))}, (∀ a ∈ xs, a ∈ taken ++ late) → Formed.AllLeave xs := by
    intro xs sub a mem
    obtain ⟨_, _, eq, _⟩ := each a (sub a mem)
    exact ⟨_, eq⟩
  refine Arrivals.finish h.validity h.laws wf named valid refs holds same constants
    (fun r mem => placed r (Formed.leaves_roots (leave fun _ h => List.mem_append_left _ h) r
      (Formed.leaves_roots (leave fun _ h => List.mem_append_right _ h) r mem))) ?_ follow slots
  · intro a mem
    obtain ⟨x, pos, eq, away⟩ := each a mem
    refine ⟨x, pos, eq, ?_, host_unselected h free so.execution row host wrote delivery mine away⟩
    rw [place, ← row.own]
    exact reading_place (binder_own _ _)

/-- Direct deliveries have one symbolic write, followed by scope ends.
A declaration adds its own root. An update preserves the caller's roots
and uses separation from the arguments at the original call. -/
theorem host_direct {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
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
      (st.applyAll pre) info a1 out a2 params result atEnd a2.history)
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
        write_back_apart apart reads ready arrives row at_ given kept (fun _ _ _ _ bad => by cases bad) post rfl hv cov⟩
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
    (same.2.1.trans locs) (by intro r _; rw [now, (h.validity _ _).1]) agree (fun _ => trivial)
    (fun _ _ _ _ read => read) (fun _ _ _ _ _ read => read) roots each (fun u from_ cover => by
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
            done keeps cover beside follows) (by
        intro _ _ _ _
        rw [slots]
        rfl)
  exact ⟨b, final, acted.append leaves, same, done⟩

set_option maxHeartbeats 1000000 in
/-- A result goes to a list item, a reserved slot or a direct destination.
The edge determines which scope ends remain for the walk. -/
theorem host_receives {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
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
      (st.applyAll e.acts) c.info a1 out a2 params result atEnd a2.history)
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
    (answer : env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls = result.held)
    (callerAt : next.caller = g.point.caller) (dst : e.dst = next)
    {caller : SourceFn} {t : Tree} (here : Here R src made earlier s g strand caller t st inputs)
    (landing : CallLanding.Delivered (R.params src) (R.stateParams src) (R.source src) caller g.point t
      g.act [dest] (.host fn args waits dest writes next) next e c)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) caller)
    (source : e.src = g.point) (called : e.call = some c) :
    ReceivesDelivery R src m prior s f e c st a1 out a2 result := by
  have own : f.readAct = g.act := row.own.symm.trans here.own
  rcases landing.2 with statement | item
  case inr =>
    obtain ⟨xs, i, second, stage, saved, resumes, land, listed⟩ := item
    rw [← own] at saved
    have eq := (List.cons.inj saved).1
    subst dest
    exact host_list_delivery h known covered free so ready arrives stage row resumes live source
      listed land at_ here given post.typed answer replay kept.same.2.1 called host production kept.history delivery
  have inside := statement.inside here.stands
  obtain ⟨stmt, rd, fuel, l, rowed, landed, places, resume, lands⟩ := statement
  obtain ⟨frame, _, resumption, _⟩ := host_arrived h free so.execution ready arrives row callerAt
  unfold ReceivesDelivery
  intro S vs follow
  have side := EntryCalls.rowed_side (RootTypes.stmt_derived h.reads here.mem here.stands) rowed
  have resumed := CallLanding.resumed_slots (act := g.act) h.reads (by rw [← here.named]; exact here.fn_)
    here.stands rowed side landed resume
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
  obtain ⟨_, pre, formed, acted⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have startWF := Extend.wellFormed_iff.1 here.wellFormed
  have wf := RootTypes.applyAll_wf h.laws startWF pre
  have quiet := Extend.callContinuation_quiet h.laws wf formed
  have named := (FormalsNamed.acts h.laws startWF pre
    (states_referents h.laws known.formed known.states _ _ here.state)).same (quiet.1.known.trans
      (CallReads.callValued_versions wf.wellFormed c.info (Extend.callFormed_of formed).formed.nodes).known)
  rcases single_landing h.reads here rowed landed places live source called with ⟨names, q, is⟩ | direct
  · have hidden := held_names landed is
    subst is
    have ds : [dest] = names.map (Place.binding g.act) := places
    obtain ⟨name, rfl, savedName⟩ := List.map_eq_singleton_iff.mp ds.symm
    have reserved := (hidden name List.mem_cons_self).reserved
    have destEq : dest = Place.binding f.readAct name := by rw [own]; exact savedName.symm
    clear savedName
    subst dest
    have empty : initial = [] := takes
    subst initial
    obtain ⟨taken, late, eq, whole⟩ := walkLeaves_split (e := e) (first := [])
      (fun _ mem => absurd mem List.not_mem_nil) all
    rw [← split] at eq
    simp only [List.nil_append] at eq
    simp only [eq] at acted ⊢
    have earlierRoots := caller_roots h.laws lands.arguments.rootless wf.wellFormed formed
    have beforeCall := soFar_before so row.before
    have others := Others.keeps_arrivals (h.lands free beforeCall.execution) covered beforeCall
    have current := newest_reached so.execution
    have plain := BoundRoots.reached_plain h free current
    have mine : f.readAct.1 = s := by
      rw [Others.read_ready (h.runsAt free current).toLandsAt ready]
      exact ready_own (h.runsAt free current).toLandsAt ready
    have locs := kept.same.2.1.trans at_.place
    have off : ∀ r ∈ S.roots, ∀ p, a2.place r.1 = some p → p.root ≠ .binding f.readAct name := by
      intro r mem p loc hit
      obtain ⟨r', prev, root⟩ := earlierRoots r mem
      rw [locs, ← root] at loc
      have placed := others.placed s g row.ready st here.state r' prev p loc
        (.inl ⟨name, by rw [row.own]; exact hit⟩)
      rw [placed, row.own] at hit
      obtain ⟨well, typed⟩ := (RootTypes.coded R src h.accepts h.reads h.laws here.mem).rows
        g.point here.named st here.state here.caller
      obtain ⟨ver, found⟩ := Option.isSome_iff_exists.mp (ExitProof.lookup_isSome_of_mem (b := r'.2) prev)
      obtain ⟨ty, there⟩ := Writes.version_typed well found
      have want := typed r'.1 ty (RootTypes.rootTyOf_some found there)
      refine (hidden name List.mem_cons_self).unnamed h.reads here.mem ?_ (Root.binding.inj hit).2
      by_cases slot : RootTypes.Slot r'.1
      · exact .inl slot
      · exact .inr (want.kind slot)
    obtain ⟨b, _, _, agree, saved, _⟩ :=
      result_arrival h covered free so ready row at_ kept post lands.arguments host production replay
        delivery first puts last write given.2.2.2.2.1 writable
    have stored : a2.store.setRoot (.binding f.readAct name) (some result.held) = b.store :=
      Option.some.inj saved
    rw [← stored] at agree
    have unchanged := result_beside agree
    have valid : ∀ r ∈ S.roots, (R.setting src).refValid a2.history (.binding f.readAct r.1) =
        refValid m.trace (.binding f.readAct r.1) := by
      intro r _
      have history : a2.history = R.history src atEnd.trace := kept.history
      rw [history, (h.validity _ _).1]
      exact slot_valid delivery (reserved_unreferred plain reserved) mine
        (host_bound_readable h free so.execution row host production r.1)
    obtain ⟨final, took, landed_⟩ := host_finish (S := S) (taken := taken) (late := late) (inputs := vs)
      h covered free so ready resumption row host production delivery here.state quiet.2.wellFormed named
      locs valid unchanged (fun _ => ⟨trivial, fun e => nomatch e⟩)
      (fun r mem p loc read => ⟨read, off r mem p loc⟩)
      (fun x u get p mem read => ⟨read, fun hit =>
        reserved ((plain.store (.binding f.readAct x) u get p mem).named f.readAct _ hit)⟩)
      (fun r mem => .inl (earlierRoots r mem)) (by rw [whole]; exact each) follow (by
        intro final took v hv
        have act : f.act = g.act := by rw [frame]
        have point : f.point = next := by rw [frame]
        rw [own, act, point]
        rcases resumed with again | none_
        · obtain ⟨namesEq, qEq⟩ := CallLanding.Landing.held.inj again
          have nameEq := (List.cons.inj namesEq).1
          subst name
          subst q
          have nextEq : next = pointOf caller.name ((g.point.pos, 1), []) := (Option.some.inj resume).symm
          rw [nextEq]
          obtain ⟨value, held, _⟩ := post.typed.2.2
          rw [own, held] at write
          exact return_slots (pt := pointOf caller.name ((g.point.pos, 1), [])) (act := g.act)
            (a := R.reading src m prior s f) (rs := [value]) (store := after)
            h.laws wf.wellFormed formed rfl lands.result post.typed held rfl
            ⟨m.store, (fun _ eq => nomatch eq), write, rfl⟩ acted
            (fun x mem => all x (by rw [← whole]; exact List.mem_append_left _ mem)) took hv
        · rw [none_]
          rfl)
    exact ⟨a2, final, took, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, landed_⟩
  have slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] := by
    rw [own, frame]
    rcases resumed with again | empty
    · rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases again
    · exact empty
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
  simp only [eq, List.cons_append, List.nil_append] at at_ acted ⊢
  simp only [State.actsFormed, Bool.and_eq_true] at acted
  exact host_direct (put := put) (rest := rest) (late := late) h covered free so accepted wf.wellFormed
    formed writesBack apart reads ready arrives row at_ given kept post lands.arguments host production replay
    delivery first puts last write writable resumption shape (by rw [whole]; exact each) slots acted.1 named follow

open CallProof PrefixInduction _root_.Kernel.DescribeProof.EntryArguments ReadyArrivalsProof

open ReferentVersions

/-- One of the paths a join left an argument selects the operand `u` in this
store and starts at the caller's parameter `x`. -/
def PathReaches {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (store : Store) (act : ActId)
    (resolve : CodePath → Option (Loc T)) (paths : List CodePath) (u : Held) (x : String) : Prop :=
  ∃ path l ts, path ∈ paths ∧ resolve path = some l ∧ u.targets = some ts ∧
    argLocHolds tc val store act l ts u.base = true ∧ l.root = .refParam x

/-- Where the target chosen for a written argument starts at a parameter `d` of
the caller, some path of the site's argument at the same index selects the
operand and starts at `d`. Another path of that argument may select it from
another root. Empty ranges need only the caller's declared write. A
complete field prefix already determines the physical cut from the operand. -/
def HostTargetReached {R : Reader} (w : Witness R) (src : SourceProgram)
    (made : Machine SourcePt) (g : Frame SourcePt) (store : Store)
    (state : State (R.setting src)) (info : CallInfo (R.setting src))
    (a : ArrivalAt (R.setting src)) (out : SValuation → Prop)
    (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  ∀ v, out v → CoversUnder (R.setting src) state a v →
    ∀ (k : Nat) e, params[k]? = some e → heldPlaces e.held ≠ [] →
    ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
    ∀ x, info.actualWrite state.canon (e.name, region) = some x →
    ∀ t, StateProof.CallWrites.chosenTargets state v x = [t] →
    ∀ d, state.formal? t.root = some d → ¬ RootWrite state t x.2 → ¬ FieldWrite state t x.2 →
    ∀ fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → site.callee = info.callee →
      ∃ paths, site.args[k]? = some (.ref paths) ∧
        PathReaches (R.cells src) (w.callVal made g) store g.act (R.nodeStates src fn i).resolve paths e.held
          d.parameter

/-- Argument comparison and root attribution use the executed host
row alone. No result delivery or after-call separation is needed. -/
theorem host_write_arguments {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (five : (SPt.of g.point).phase ≠ 5)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {target : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : target.kind = .host fn names false)
    (agree : DeclarationAgrees R src target sig ty written d)
    (callee : info.callee = target.name) (contract : info.contract = d.contract)
    (ctx : info.ctx = d.ctx)
    (clauses : ParameterClausesAgree sig d)
    (indexed : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes, HostReferenceParameters w src hc.f hc.cb sig ∧
        ∀ ps, HostArgumentsAt (st.applyAll pre) info a1 out args writes ps → HostReferencesAt ps hc.hs)
    (read : ∀ params, HostArgumentsAt (st.applyAll pre) info a1 out args writes params →
      letI := R.bodyTypes src
      ∀ callerRow calleeRow fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → HostSelections callerRow calleeRow w src made g store fn i site sig params →
      site.callee = target.name → ∀ actual, boundaryOf (R.functions src) target.name = some actual →
      actual.waits = waits → Captures sig made.store params →
      ∃ (tyOf : R.BodyTy → (R.setting src).Ty) (o : OverlapAt R.BodyTy), LawfulCells o.tc ∧ SuppliedRegions sig tyOf actual o ∧
        Interpreted (w.realization src) made g fn i site actual sig tyOf o params)
    (sources : (R.setting src).rowWrites info.callee ≠ [] →
      ∀ params, HostArgumentsAt (st.applyAll pre) info a1 out args writes params →
        ∀ targets, HostPassed (R.setting src) sig args writes params targets →
        HostWriteInputs w src made earlier s g st pre inputs info a1 out params ∧
        HostTargetReached w src made g store (st.applyAll pre) info a1 out params) :
    ∃ params targets, HostPassed (R.setting src) sig args writes params targets ∧
      Captures sig a1.store params ∧
      writes = ((R.setting src).rowWrites info.callee).flatMap (fun p => selectedBy params p.1) ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
        ReturnArgs (R.setting src) (st.applyAll pre) info v params) ∧
      (∀ u, callCompared (R.setting src) (st.applyAll pre) info u a1.store params = true) ∧
      ((R.setting src).rowWrites info.callee ≠ [] →
        HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs info a1 out params) := by
  obtain ⟨call, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads at_.into five
  have transfer := EntryRows.owed_transfer h.reads owed at_.state
  obtain ⟨_, _, v, hv, cov⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  obtain ⟨params, ret, _, owned, selected, _⟩ := given.2.2.2.2.2 v hv cov
  have initial : HostArgumentsAt (st.applyAll pre) info a1 out args writes params :=
    ⟨⟨v, hv, cov, ret⟩, owned, selected⟩
  obtain ⟨targets, passed, sites, captures, compared, returned⟩ := host_row_compared h free so row at_ five
    agree kind callee contract ctx clauses hv ret initial given indexed (read params initial)
  have checked : ∀ u, callCompared (R.setting src) (st.applyAll pre) info u a1.store params = true := by
    intro u
    unfold callCompared
    rw [InPlaceCalls.accesses_none (R := R) (src := src) call, List.mapM_nil]
    exact compared
  have resolve : (R.setting src).rowWrites info.callee ≠ [] →
      HostWriteSources (R := R) (src := src) st pre (R.reading src made earlier s g) inputs info a1 out params := by
    intro nonempty
    obtain ⟨writeInputs, roots⟩ := sources nonempty params initial targets passed
    refine host_sources_of h covered free so row at_ frames reach writeInputs returned ?_
    intro state u hu cover arg mem region listed x actual t only formal isFormal noRoot noField
    by_cases empty : heldPlaces arg.held = []
    · right
      intro p hp
      rw [empty] at hp
      cases hp
    have ref : arg.held.targets.isSome = true := by
      cases eq : arg.held with
      | owned => exact (empty (by simp [eq, heldPlaces])).elim
      | ref | range => rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fnName, i, f', b, site,
      node, callAt, atName, _, writtenAt⟩ := sites
    have sigWrite : (arg.name, region) ∈ (R.setting src).rowWrites sig.fn := by
      rw [agree.name, ← callee]
      exact listed
    obtain ⟨k, paths, ts, pos, atSite, held, under⟩ := writtenAt arg mem ref region sigWrite
    have calledName := atName.trans (agree.name.trans callee.symm)
    obtain ⟨paths', atSite', path, l, ts', inside, resolved, held', holds, start⟩ :=
      roots u hu cover k arg pos empty region listed x actual t only
        formal isFormal noRoot noField fnName i f' b site node callAt calledName
    obtain rfl := CallArg.ref.inj (Option.some.inj (atSite.symm.trans atSite'))
    obtain rfl := Option.some.inj (held.symm.trans held')
    exact .inl (under path inside l resolved holds formal start)
  exact ⟨params, targets, passed, captures, selected, returned, checked, resolve⟩

set_option maxHeartbeats 1000000 in
/-- Use one production for the parameter writes, the postcondition and
the result write. The replay ends immediately before result delivery. -/
theorem written_delivery {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (known : CodeKnown R src)
    (accepted : AcceptedCodeFormed)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 out)
    (given : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (dst : e.dst = next)
    {caller : SourceFn} {t : Tree} (here : Here R src made earlier s g strand caller t st inputs)
    (landing : CallLanding.Delivered (R.params src) (R.stateParams src) (R.source src) caller g.point t
      g.act [dest] (.host fn args waits dest writes next) next e c)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) caller)
    (source : e.src = g.point) (called : e.call = some c)
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {target : CallTarget} {d : DeclaredFn (R.setting src)} {names : List String}
    (kind : target.kind = .host fn names false)
    (declared : R.declaration src target.name = some (sig, ty, written))
    (agree : DeclarationAgrees R src target sig ty written d)
    (callee : c.info.callee = target.name) (contract : c.info.contract = d.contract)
    (ctx : c.info.ctx = d.ctx) (type : c.info.resultTy = ty)
    (clauses : ParameterClausesAgree sig d)
    (indexed : ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy,
      r.R = (w.realized src env start received).run → r.m = made → r.strand = s → r.f = g →
      r.st = strand → r.store = store → r.events = events → r.ctl = .host fn args waits dest writes next →
      ∀ hc : HostPlaces.HostCall r dest writes, HostReferenceParameters w src hc.f hc.cb sig ∧
        ∀ ps, HostArgumentsAt (st.applyAll e.acts) c.info a1 out args writes ps → HostReferencesAt ps hc.hs)
    (read : ∀ params, HostArgumentsAt (st.applyAll e.acts) c.info a1 out args writes params →
      letI := R.bodyTypes src
      ∀ callerRow calleeRow fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → HostSelections callerRow calleeRow w src made g store fn i site sig params →
      site.callee = target.name → ∀ actual, boundaryOf (R.functions src) target.name = some actual →
      actual.waits = waits → Captures sig made.store params →
      ∃ (tyOf : R.BodyTy → (R.setting src).Ty) (o : OverlapAt R.BodyTy), LawfulCells o.tc ∧ SuppliedRegions sig tyOf actual o ∧
        Interpreted (w.realization src) made g fn i site actual sig tyOf o params)
    (sources : (R.setting src).rowWrites c.info.callee ≠ [] →
      ∀ params, HostArgumentsAt (st.applyAll e.acts) c.info a1 out args writes params →
        ∀ targets, HostPassed (R.setting src) sig args writes params targets →
        HostWriteInputs w src made earlier s g st e.acts inputs c.info a1 out params ∧
        HostTargetReached w src made g store (st.applyAll e.acts) c.info a1 out params) :
    ∃ a2 params result atEnd,
      StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
        (st.applyAll e.acts) c.info a1 out a2 params result atEnd a2.history ∧
      GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 out a2 params result
        a2.history := by
  have callerAt : next.caller = g.point.caller := by
    rcases landing.2 with ⟨_, _, _, l, _, _, _, resume, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp resume
      exact here.caller.symm
    · rfl
  obtain ⟨name, ordinary, _⟩ := agree.host fn names false kind
  rw [← name] at declared
  have five := (host_declaration h row landing here at_).1
  obtain ⟨params, targets, passed, captures, selected, returned, checked, resolve⟩ :=
    host_write_arguments h covered free so row at_ given five frames reach kind agree callee contract ctx
      clauses indexed read sources
  obtain ⟨frame, moment, fit, meets, fixed, atEnd, before, after, production, ended,
      first, puts, _, _, last, delivery, write⟩ :=
    host_ended h free so.execution ready arrives row callerAt declared passed
  let result : RootEntry (R.setting src).toRelSetting :=
    { name := sig.contract.result, root := .binding g.act sig.contract.result,
      held := env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls, ty }
  have kept := written_kept h covered free frames reach led selects so apart ready arrives row at_ five
    given ended first puts kind agree callee contract ctx passed fit captures selected returned checked result
      resolve
  have point : e.dst = f.point := dst.trans (congrArg Frame.point frame).symm
  refine ⟨_, params, result, atEnd, kept, ?_⟩
  refine host_goes_on h covered accepted free known parts so reads ready arrives row closed moment
    here.mem live source point called at_ landing.properties.1 here.follows given kind agree ordinary
    agree.supplied contract ctx type callee fixed production meets kept ?_
  intro post
  exact host_receives h covered free so known accepted writesBack apart reads ready arrives row at_
    given kept post ⟨sig, ty, written, targets, declared, passed, fit, meets⟩ production rfl delivery
    first puts last write fixed rfl callerAt dst here landing live source called

end Kernel.DescribeProof.HostCalls
