import Whitefoot.DescribeProof.HostDelivery
import Whitefoot.DescribeProof.WriteBackStore
import Whitefoot.DescribeProof.UpdateResult

/-!
# Writing a host result at the saved destination

Between the argument arrival and delivery the machine may leave a hole
at the destination. The host writes the same prefix on both sides of
this comparison. The final result overwrites the possible hole.
-/

namespace Kernel.DescribeProof.HostCalls

open StrandLocal
open SerialMemberCalls (Puts)

private theorem prefix_frames : ∀ (xs : List (Place × Held)) {a b : Store}, Puts a xs b →
    b.acts = a.acts ∧ ∀ q : Place, (∀ x ∈ xs, x.1.covers q ≠ true) →
      (b.get? q).map Held.shape = (a.get? q).map Held.shape
  | [], _, _, puts => by
    obtain rfl := puts
    exact ⟨rfl, fun _ _ => rfl⟩
  | x :: xs, _, _, ⟨_, _, put, rest⟩ => by
    obtain ⟨acts, shapes⟩ := prefix_frames xs rest
    refine ⟨acts.trans (PlaceFrame.put_acts put), fun q off => ?_⟩
    exact (shapes q fun y hy => off y (List.mem_cons_of_mem _ hy)).trans
      (PlaceFrame.put_held put (off x List.mem_cons_self))

/-- Agreement through the host's prefix, before the destination write.
The initial agreement is needed even when the response is empty. -/
theorem replay_readable {Z : Root → Prop} {initial store before finish replay : Store}
    {dest : Place} {writes : List Place} {values : List Held}
    (initially : BodyStoresAgree initial store [dest])
    (kept : SameOn Z store before) (read : Z dest.root)
    (away : ∀ p ∈ writes, store.get? dest = none → dest.overlaps p = false)
    (actual : Puts before (writes.zip values) finish)
    (copied : Puts initial (writes.zip values) replay)
    (same : ∀ p ∈ writes, replay.get? p = finish.get? p) :
    SameOn Z finish (replay.emptied ([dest].filter fun d => (store.get? d).isNone)) := by
  obtain ⟨acts, shapes⟩ := prefix_frames _ actual
  obtain ⟨acts', shapes'⟩ := prefix_frames _ copied
  refine Returns.emptied_same ?_ ?_ ?_
  · intro d hd
    obtain ⟨mem, empty⟩ := List.mem_filter.mp hd
    obtain rfl := List.mem_singleton.mp mem
    have hole := Option.isNone_iff_eq_none.mp empty
    rw [puts_apart writes values actual (q := dest) (fun p hp =>
      (StateProof.overlaps_comm p dest).trans (away p hp hole)), get?_same kept (q := dest) read, hole]
  · intro q live off
    by_cases hit : ∃ p ∈ writes, p.covers q = true
    · obtain ⟨p, hp, cover⟩ := hit
      obtain ⟨root, path, eq⟩ := ov_covers_iff.mp cover
      have loc : q = ⟨p.root, p.path ++ path⟩ := by rw [eq, ← root]
      rw [loc, StorePut.below_of (same p hp) path]
    have outside : ∀ x ∈ writes.zip values, x.1.covers q ≠ true := by
      intro x hx above
      exact hit ⟨x.1, (List.of_mem_zip hx).1, above⟩
    rw [shapes q outside, shapes' q outside, get?_same kept (q := q) live]
    exact initially.2.2 q fun d hd gone =>
      Bool.eq_false_iff.mp (off d (List.mem_filter.mpr ⟨hd, by rw [gone]; rfl⟩))
  · intro a x hx
    rw [acts, acts', initially.2.1]
    exact (kept.act a x hx).symm

/-- A waiting host may have intervening steps before both writes. Use
the readable roots from each interval, without dropping any activation. -/
theorem delivery_store {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {initial store before finish after final : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {values : List Held} {value : Owned}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (initially : ArgumentStoresAgree initial store events (.host fn args waits dest writes next))
    (kept : SameOn (Readable id s strand.holding) store before)
    (actual : Puts before (writes.zip values) finish)
    (later : SameOn (Readable id s strand.holding) finish after)
    (put : after.put dest (some (.owned value)) = some final) :
    let a := hostWritten initial (writes.zip values)
    ∃ b, a.put dest (some (.owned value)) = some b ∧ SameOn (Readable id s strand.holding) b final := by
  obtain ⟨copied, same, _⟩ := replay_writes h free reach row initially kept actual
  have read := delivery_readable h free reach row dest List.mem_cons_self
  have agree := replay_readable (dest := dest) initially kept read
    (fun _ mem => WaysKept.host_off_hole h free reach row mem) actual copied same
  refine WriteBack.store_on (empty := [dest].filter fun d => (store.get? d).isNone)
    ?_ ?_ read put
  · cases empty : store.get? dest <;> simp [empty]
  · exact SameOn.trans ⟨fun r hr => (agree.root r hr).symm,
      fun a x hx => (agree.act a x hx).symm⟩ later

/-- Apply the host write-back judgment only at the post-parameter
arrival. The separation proof uses that same store and result. -/
theorem host_update {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre rest : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {put : Act (R.setting src)} {ver : String}
    (laws : StateLaws (R.setting src)) (wf : (st.applyAll pre).WellFormed = true)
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
    (shape : (∃ root path, put = .write root path (.value info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value info.result) ver)
    (wrote : a2.store.put dest (some result.held) = some b.store) (same : a2.sameBut b) :
    let S := callContinuation (R.setting src) (st.applyAll pre) info
    let vs := FromCall (st.applyAll pre) info a1 a2 result.held out
    put.formedIn S = true → FormsProof.FormalsNamed S →
    historyAfter S a2 b dest (some result.held) (.write dest) = true →
    ActsTaken (R.setting src) S [put] a2 b vs (FromAct S put a2 b vs) := by
  intro S vs ok named history
  obtain ⟨typed, resolves⟩ := writesBack s f ready arrives made earlier g strand store events
    fn args waits dest writes next row q pre info put rest st inputs a1 out at_ given a2 params result atEnd kept post
  refine update_taken laws wf formed shape ok typed named post.typed wrote same history ?_
  exact fun v hv cov => ⟨resolves v hv cov,
    write_back_apart apart reads ready arrives row at_ given kept post rfl hv cov⟩

end Kernel.DescribeProof.HostCalls
