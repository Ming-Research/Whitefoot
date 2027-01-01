module

public import Whitefoot.DescribeProof.Returns.CopiedKept
public import Whitefoot.DescribeProof.Returns.Typed
public import Whitefoot.DescribeProof.WaysKept.BodyTarget

/-!
# The way to an update's destination, after the call

At an in-place update the calling row takes the value of its destination or leaves it
there [OP-12]. A body call keeps the way a parameter leads to the destination in both
cases (`body_kept`): by `moved_kept` where the value was taken, and by `copied_kept` where
it was left. The host writes beside the destination in both, so there `moved_kept` is
enough (`host_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites CallWriteApart OwnWriteApart _root_.Kernel.WaysKept

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- What `formal_at_return` asks of the store a body call leaves. Of a destination that
kept its value it asks that the caller's row names no slots by a window's current length. -/
theorem body_kept (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args) {v : SValuation} (admits : c.args v)
    (cover : CoversUnder (R.setting src) c.state c.a1 v) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {act : ActId} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)} {dest : Place}
    (row : CallRow R src prior c.s act c.made c.earlier c.g strand store events (.call entry passed [dest] resume))
    (actual : R.BodyArguments src (SPt.of c.g.point) c.q c.a1 c.args store passed [dest])
    {atEnd : Machine SourcePt} {a2 : ArrivalAt (R.setting src)}
    (stored : R.BodyStore src prior c.s c.earlier c.g (.call entry passed [dest] resume) store atEnd a2)
    {finish : Store}
    (replay : ReplayedWrites (callPlaces (R.setting src) c.state c.info v c.a1.store) c.a1 a2 finish)
    (other : ∀ y, dest ≠ Place.binding c.g.act y) (around : AroundHeld c.a1.store dest) {root : String}
    {d : FormalReads} (formal : c.state.formal? root = some d)
    (path : WritePath R w src c.made c.g view n o c.a1.store d.parameter dest)
    (whole : store.holds dest = true → ∀ row ∈ d.writes, row.measured = false → ∀ x,
      ObservationStep.group (.window x) ∉ row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) :
    ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf ∧
    ∀ old ty h' t, (d.parameter, t, BindMode.ref) ∈ body.params →
      c.state.rootVer root = some old → c.state.tyOf old = some ty → c.a1.capture d = some h' →
      ∀ row ∈ d.writes, row.measured = false → ∀ r, placeOf h' r = some dest →
        r = [] ∨ ∃ x y, captureContents c.a1.store h' = some x ∧ captureContents a2.store h' = some y ∧
          WayKept (R.setting src) (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
              fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) ty h' x y r := by
  have reach := newest_reached (execution_suffix _ c.made c.earlier ex (row.before.trans (List.suffix_cons m prior)))
  have pending : dest ∈ (Control.call entry passed [dest] resume : Control SourcePt).pendingDest :=
    List.mem_singleton_self _
  have agree : ∀ z : Place, dest.covers z = false →
      (c.a1.store.get? z).map Held.shape = (store.get? z).map Held.shape := fun z off =>
    actual.1.2.2 z fun x hx _ over => by
      rw [List.mem_singleton.1 hx, off] at over
      cases over
  obtain ⟨k, rs, ends, _⟩ := id stored
  cases present : store.holds dest with
  | false =>
    have gone : store.get? dest = none := Option.isSome_eq_false_iff.1 present |> Option.isNone_iff_eq_none.1
    exact moved_kept c h free K on reach rfl row pending agree
      (KeptBeside.of_changed (changed_at_return replay.outside replay.around))
      (body_beside h free ex row ends actual c.at_.into c.at_.state admits cover (List.mem_singleton_self _) gone)
      around formal path
  | true =>
    have there : ∀ x ∈ [dest], store.get? x = none → False := fun x hx gone => by
      unfold Store.holds at present
      rw [← List.mem_singleton.1 hx, gone] at present
      cases present
    have left : ∀ q : Place, c.a1.store.get? q = store.get? q := fun q =>
      actual.1.1 q fun x hx gone => (there x hx gone).elim
    have copied : CopiedStore (R.cells src) ((w.realized src env start received).run.rootTy strand.frames store)
        c.a1.store a2.store dest := by
      by_cases hit : ∃ y ∈ callPlaces (R.setting src) c.state c.info v c.a1.store, y.2.root = dest.root
      · obtain ⟨⟨name, p⟩, mem, same⟩ := hit
        have code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src) :=
          acceptedCodeFormed R src h.accepts h.reads
        obtain ⟨_, _, well, _⟩ := call_continues_of_reads h.accepts h.reads h.laws c.at_.into c.at_.state
        obtain ⟨sent, sentArgs, passedAt⟩ := actual.2 _ _ _ _ c.at_.into c.at_.state v admits cover
        obtain ⟨e, he, _, _, q, hq, over⟩ := written_argument (Extend.wellFormed_iff.mp well)
          (ClauseReads.continuation_formed code c.at_.into c.at_.state) sentArgs mem
        have targets : e.held.targets = some (heldPlaces e.held) := held_targets (List.mem_append_left _ hq)
        have inRoot : dest.root = q.root := same.symm.trans (ov_covers_iff.1 over).1
        exact (body_copied h free ex row ends (List.mem_singleton_self _) present other (passedAt e he) targets hq
          inRoot).of_same (fun z _ => left z) fun z eq =>
            (body_end_store h free ex row stored (passedAt e he) targets hq (eq.trans inRoot)
              fun x hx gone => (there x hx gone).elim).1
      · exact (CopiedStore.refl _ _ c.a1.store dest).of_same (fun _ _ => rfl) fun z eq =>
          replay.outside z fun y hy meet => hit ⟨y, hy, by
            rcases Bool.or_eq_true_iff.1 meet with over | over
            · exact (ov_covers_iff.1 over).1.symm.trans eq
            · exact (ov_covers_iff.1 over).1.trans eq⟩
    have held : a2.store.holds dest = true := by
      unfold Store.holds
      rw [copied.value dest (ov_covers_refl dest), left dest]
      exact present
    exact copied_kept c h free K on cover reach rfl row pending agree copied held around formal path (whole present)

/-- What `formal_at_return` asks of the store a host call leaves. -/
theorem host_kept (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args) {v : SValuation}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) c.made)
    {prior : List (Machine SourcePt)} {act : ActId} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {name : HostFn} {inputs : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior c.s act c.made c.earlier c.g strand store events
      (.host name inputs waits dest writes next))
    {sent : List (RootEntry (R.setting src).toRelSetting)} {value : Held} {values : List Held}
    (given : HostGives R src c.made c.g strand store name inputs writes sent value values)
    (arguments : ReturnArgs (R.setting src) c.state c.info v sent) (called : name = c.info.callee)
    (agree : BodyStoresAgree c.a1.store store [dest]) {a2 : ArrivalAt (R.setting src)} {finish : Store}
    (replay : ReplayedWrites (callPlaces (R.setting src) c.state c.info v c.a1.store) c.a1 a2 finish)
    (other : ∀ y, dest ≠ Place.binding c.g.act y) (around : AroundHeld c.a1.store dest) {root : String}
    {d : FormalReads} (formal : c.state.formal? root = some d)
    (path : WritePath R w src c.made c.g view n o c.a1.store d.parameter dest) :
    ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf ∧
    ∀ old ty h' t, (d.parameter, t, BindMode.ref) ∈ body.params →
      c.state.rootVer root = some old → c.state.tyOf old = some ty → c.a1.capture d = some h' →
      ∀ row ∈ d.writes, row.measured = false → ∀ r, placeOf h' r = some dest →
        r = [] ∨ ∃ x y, captureContents c.a1.store h' = some x ∧ captureContents a2.store h' = some y ∧
          WayKept (R.setting src) (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
              fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) ty h' x y r := by
  exact moved_kept c h free K on reach rfl row (List.mem_singleton_self _)
    (fun z off => agree.2.2 z fun x hx _ over => by
      rw [List.mem_singleton.1 hx, off] at over
      cases over)
    (KeptBeside.of_changed (changed_at_return replay.outside replay.around))
    (host_beside h free reach row c.at_.into c.at_.state given arguments called agree other) around formal path

end Kernel.DescribeProof.Returns
