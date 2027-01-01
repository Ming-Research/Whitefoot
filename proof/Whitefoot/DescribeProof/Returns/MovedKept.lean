module

public import Whitefoot.DescribeProof.Returns.ReferentWrites
public import Whitefoot.DescribeProof.Returns.TargetTypes

/-!
# The way to a target whose value the call took

The calling row leaves the destination of an in-place update empty where it took the
value. What the call writes is then beside the destination (`body_beside`, `host_beside`),
and the types down to it are those of the calling row (`destination_typed`). So each parameter
that selects the destination still leads to it when the call has returned (`moved_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites CallWriteApart OwnWriteApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- What `formal_at_return` asks of the returned store, where the row took the value at
the destination. A parameter that refers to the destination itself has no way to keep. -/
theorem moved_kept (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args) {v : SValuation}
    (cover : CoversUnder (R.setting src) c.state c.a1 v)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) c.made)
    {prior : List (Machine SourcePt)} {act : ActId} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (outside : ctl.suppliedRow = false)
    (row : CallRow R src prior c.s act c.made c.earlier c.g strand store events ctl)
    {dest : Place} (pending : dest ∈ ctl.pendingDest)
    (agree : ∀ z : Place, dest.covers z = false →
      (c.a1.store.get? z).map Held.shape = (store.get? z).map Held.shape)
    {D : Place → Prop} {after : Store} (kept : KeptBeside (fun _ => True) D c.a1.store after)
    (beside : WrittenBeside (R.cells src) c.a1.store
      ((w.realized src env start received).run.rootTy strand.frames store) D dest)
    (around : AroundHeld c.a1.store dest) {root : String} {d : FormalReads}
    (formal : c.state.formal? root = some d) (path : WritePath R w src c.made c.g view n o c.a1.store d.parameter dest) :
    ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf ∧
    ∀ old ty h' t, (d.parameter, t, BindMode.ref) ∈ body.params →
      c.state.rootVer root = some old → c.state.tyOf old = some ty → c.a1.capture d = some h' →
      ∀ row ∈ d.writes, row.measured = false → ∀ r, placeOf h' r = some dest →
        r = [] ∨ ∃ x y, captureContents c.a1.store h' = some x ∧ captureContents after h' = some y ∧
          WayKept (R.setting src) (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
              fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) ty h' x y r := by
  letI := R.bodyTypes src
  obtain ⟨placeTy, places⟩ := h.places
  refine ⟨placeTy, places, fun old ty h' t param version type cap region _ _ r at_ => ?_⟩
  have called := call_formed h.accepts h.reads c.at_.into c.at_.state
  have entry := K.reach.entered _ _ _ _ on root d h' formal cap
  obtain ⟨y, contributes, write, is, _⟩ := path
  have typed := destination_typed h free K.node outside reach row pending agree places (pre := c.before) (post := [])
    c.at_.state (by rw [List.append_nil]; exact called.2) formal version
    type param contributes write is entry
  have content : r = [] ∨ ∃ x, captureContents c.a1.store h' = some x := by
    cases h' with
    | owned => cases at_
    | range base es ks => exact .inr ⟨_, rfl⟩
    | ref q ks =>
      by_cases nil : r = []
      · exact .inl nil
      · have eq : q.below r = dest := Option.some.inj at_
        exact .inr (Option.isSome_iff_exists.1 (around.above q r nil (by rw [eq]; exact ov_covers_refl dest)))
  rcases content with nil | ⟨x, before⟩
  · exact .inl nil
  · rcases way_beside h.laws (fun _ _ (grouped : Grouped _ _ _ _ _ _) => grouped.1) places.within places.windows kept beside at_ before
      (fun x mem over => (typed x mem over).1) with nil | ⟨y, later, way⟩
    · exact .inl nil
    · exact .inr ⟨x, y, before, later, way⟩

end Kernel.DescribeProof.Returns
