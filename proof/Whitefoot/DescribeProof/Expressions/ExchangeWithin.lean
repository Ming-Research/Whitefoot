module

public import Whitefoot.DescribeProof.Expressions.ExchangePoints
public import Whitefoot.DescribeProof.SavedPlaces.Argument

/-!
# The second operand's reference across the first write [OP-11, STATE-3]

The second write goes through a reference that the walk of its operand gave, and it may
name only the locations that reference holds. They are named before the first write: by the
binding that holds the reference, or by the acts that made it, since the indexes the walk
consumes end none of what it selects (`ExchangePrefix.spare`). The first write keeps each
of these places and leaves a value there, so their names stand at the second write
(`ExchangePrefix.within_points`).

What an exchange still needs of its prefix is then where the key sets of the references it
uses come from (`ExchangePrefix.sources`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- An argument of the call that began the activation depends on the key set. -/
def ExchangeSite.KeyOfEntry (w : Witness R) (u : ExchangeSite R src m prior) (key : Place) : Prop :=
  ∀ fn j body, w.nodeOf u.f.point = some (fn, j) → (R.bodies src)[fn]? = some body → EntryKey m.store body u.f.act key

/-- Such a key set is in no binding of the activation. -/
theorem ExchangeSite.entry_outside (u : ExchangeSite R src m prior)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {key : Place} (entry : u.KeyOfEntry w key)
    (x : String) : key.root ≠ .binding u.f.readAct x := by
  intro same
  have ran := h.runsAt free (newest_reached so.execution)
  have act : u.f.readAct = u.f.act := Others.read_ready ran.toLandsAt u.ready
  obtain ⟨_, prefix_, _, _⟩ := u.located.stands.stands
  obtain ⟨good, run⟩ := row_runs ran u.ready u.found
  obtain ⟨fn, j, body, _, _, point, bodyAt, nodeAt, state⟩ := RowPart.node_of good run
  let part := RowPart.ofPrefix good (h.tries free).attempts run point bodyAt nodeAt state prefix_
  obtain ⟨_, _, _, _, ⟨I⟩, _⟩ := EventCut.exchange_boundary part
    (h.tries free).headers h.ownership.named h.ownership.states
    (fun a b more path => h.ownership.exchanges free _ _ _ _ _ _ _ _ _
      (Realized.run_running.mp run) point part.nodeAtRow a b more _ _ path) u.plain rfl
  have away : outsideAct u.f.act key = true := EventCut.entry_key_outside I (entry fn j body point bodyAt)
  rw [act] at same
  unfold outsideAct at away
  rw [same] at away
  simp at away

variable {u : ExchangeSite R src m prior} {A : Place → (R.setting src).Ty → Prop}

/-- The indexes the second walk consumes end none of what its reference selects. The storage
of the place still has a value after the walk, so it is in no consumed binding. -/
theorem ExchangePrefix.spare (c : ExchangePrefix u) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {g : Held}
    (content : contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g)
    (keys : ∀ key ∈ g.selectors, ∀ x k, Act.write x [] .consumed k ∈ u.bs → key.root ≠ .binding u.f.readAct x) :
    PassedLive.Spared g u.endWalk u.bs := by
  obtain ⟨⟨_, _, place⟩, _⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨g', _, _, content', _, _, sel⟩ := HeldReferences.through_parts place
  cases Option.some.inj (content.symm.trans content')
  have edge := u.located.edge.on
  have placed : NamesPlaced u.rd.names u.f.readAct (u.st.applyAll u.as) u.b u.mid := by
    intro v hv cv x r scope
    exact OwnWriteApart.value_place (u.located.edge.placed v hv cv)
      (edge.named h.accepts h.reads h.laws u.lookup u.listed scope).2
  have bs := (RootTypes.formed_append (edge.formed h.accepts h.reads h.laws).2).1
  have reads := c.reads
  have cover := c.cv
  rw [c.read] at cover
  have last := (acts_back (acts := [u.i, u.j]) reads ⟨c.v, c.before, cover⟩).1
  rw [c.state] at last
  obtain ⟨z, hz, cz⟩ := last
  obtain ⟨v, hv, cv⟩ := (acts_back u.located.second ⟨z, hz, cz⟩).1
  have places := PassedLive.operands_place ((Formed.argument_walks u.rd u.fuel).place _ _ _ u.secondActs) bs
    u.located.second ⟨z, hz⟩
  intro x k y used at_
  obtain ⟨binding, away⟩ := exchange_move_root u.secondActs placed hv cv bs u.located.second ⟨z, hz⟩ u.qy used
  rw [places] at at_
  cases Option.some.inj (at_.symm.trans binding)
  obtain ⟨e, shape, above⟩ := FormsProof.selected_below sel
  refine exchange_consume_protected (e := e) ?_ ?_ (fun eq => away ((covers_iff.1 above).1.trans eq))
    fun key mem => keys key mem x k used
  · rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, inside⟩
    · exact List.mem_singleton_self _
    exact inside
  rintro b es ks rfl z hz
  obtain ⟨_, each⟩ := c.slots h free so content
  obtain ⟨_, rfl⟩ := each z hz
  rfl

/-- Before the first write, the locations of the second operand's reference name each place
it holds, whether or not a binding holds it. -/
theorem ExchangePrefix.named_points (c : ExchangePrefix u) (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ways : EveryDescribed KeepsWays)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    (live : AliveNumbers c.T c.v u.endWalk A)
    (spare : c.T.holdersOf c.ref = [] → ∀ g,
      contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g → PassedLive.Spared g u.endWalk u.bs) :
    (∃ made, SavedPlaces.SavedWith c.T c.v u.endWalk made) ∧
      SavedPlaces.NamedValue c.T c.v u.endWalk (c.T.canon c.ref) := by
  obtain ⟨_, _, saved⟩ := SavedPlaces.edge_saved covered formed h free so ways waits plain c.edge c.before c.cv
  refine ⟨⟨_, saved⟩, ?_⟩
  obtain ⟨⟨_, _, place⟩, valid, _⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  by_cases empty : c.T.holdersOf c.ref = []
  · obtain ⟨g, _, _, content, _⟩ := HeldReferences.through_parts place
    obtain ⟨before, act, since, makes, rest, state, taken, edge, moves⟩ := c.formation
    have result := SavedPlaces.edge_named covered formed h free so ways waits plain edge makes rest taken c.before
      (by rw [← state]; exact c.cv) (g := g) (by rw [← state]; exact content) (moves g (spare empty g content))
    rw [← state] at result
    exact result
  · obtain ⟨wf, _⟩ := c.edge.formed h.accepts h.reads h.laws
    exact SavedPlaces.PlacesNamed.held h.laws wf live saved.named.1
      (HeldReferences.referenceValid_held valid empty) empty

/-- The second write names a location that its reference holds: the first write keeps each
of them, and leaves a value there. -/
theorem ExchangePrefix.within_points (c : ExchangePrefix u) (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ways : EveryDescribed KeepsWays)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    (live : AliveNumbers c.T c.v u.endWalk A)
    (tracked : TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref))
    (spare : c.T.holdersOf c.ref = [] → ∀ g,
      contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g → PassedLive.Spared g u.endWalk u.bs)
    {t : RefTarget}
    (one : ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
      (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) = [t]) :
    heldWithin (R.setting src) (c.T.perform u.c) c.z t (t.capture.source ((c.T.perform u.c).canon c.ref)) = true := by
  obtain ⟨wf, _⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨⟨t', only, place⟩, valid, resolves⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨writable, known, g, tr, ty, content, typed, refer, sel, settled⟩ := c.settled h tracked only place
  have has_ := has_of_tyOf typed
  have canon := canon_of_has wf has_
  have keeps : KeepsInputs c.T c.v c.z := fun _ _ => by rw [c.memo]
  have carry : Carried c.T (c.T.perform u.c) c.v c.z :=
    ⟨wf, c.write.wf.wellFormed, c.write.rooted.adds, c.write.rooted.known, fun _ _ => by rw [c.write.rooted.canon],
      keeps, c.took, c.places⟩
  have agree := (filter_carried carry (known_of_content content) has_).trans only
  cases (List.cons.inj (one.symm.trans agree)).1
  obtain ⟨⟨_, saved⟩, names⟩ := c.named_points covered formed h free so ways waits plain live spare
  have knows : c.T.placesKnown (c.T.canon c.ref) = true := by
    unfold State.placesKnown
    rw [known_canon c.T _ canon]
    exact known
  have named := (names knows (by rw [typed, Option.bind_some, refer]; rfl) t
    (by rw [targetsOf_canon _ canon]; exact only) g content).ordinary writable
  have next : OnEdge R src m prior u.s u.f [u.d, .lit u.name .unit u.ty] (c.T.perform u.c) c.b c.after :=
    onEdge_after (xs := [u.c]) (ys := [u.d, .lit u.name .unit u.ty]) c.edge c.taken
  obtain ⟨_, _, later⟩ := SavedPlaces.edge_saved covered formed h free so ways waits plain next c.hz c.cz
  have spared : Spares u.p (some (.owned u.y)) (some g) :=
    exchange_spares settled sel u.safe (fun b es ks eq _ _ => by
      subst eq
      exact (c.slots h free so content).selected sel u.safe) (.owned u.y)
  have there := used_there h.laws wf c.cv live saved.typed.1 valid resolves known content typed refer
  have present : ∀ x ∈ heldPlaces g, (ownedAt c.b.store x).isSome = true := by
    intro x mem
    obtain ⟨_, got⟩ := Option.isSome_iff_exists.1 (SavedInput.present_of_there there x mem)
    obtain ⟨_, now⟩ := exchange_occupied (a := u.endWalk) (b := c.b) c.put (ownedAt_get got) (spared.held g rfl x mem)
    rw [now]
    rfl
  have wrote := (named.quiet wf wf (.refl _) keeps c.places has_).wrote_present wf c.write
    (FollowsProof.coversUnder_same c.memo c.took c.places c.cv) c.cz
    (saved.captured.quiet wf wf (.refl _) keeps) later.captured c.put has_ spared present
  have same : (c.T.perform u.c).canon c.ref = c.T.canon c.ref := by rw [c.write.rooted.canon]
  refine SavedPlaces.Sourced.heldWithin (a := c.b) (g := g) h.laws c.write.wf.wellFormed wrote.2 ?_ ?_ ?_ (writable_ordinary writable)
  · rw [same]
    exact has_of_tyOf ((carry.type has_).trans typed)
  · rw [same]
    exact wrote.1
  · rw [same]
    exact (carry.content has_).trans content

/-- A held operand needs the origin of selectors covered by the first write.
For a temporary, check the bindings actually consumed by the second walk
and the selectors of the starts used for its paths. -/
theorem ExchangePrefix.sources (c : ExchangePrefix u) (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    (keys : ∀ g key, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
      key ∈ g.selectors →
      ((c.T.holdersOf c.ref ≠ [] ∧ u.p.covers key = true) ∨
        (c.T.holdersOf c.ref = [] ∧ ∃ x k, Act.write x [] .consumed k ∈ u.bs ∧ key.root = .binding u.f.readAct x)) →
      u.KeyOfEntry w key)
    (starts : ∀ root r held x, HeldStart c.T c.v u.endWalk root r held x →
      ∀ key ∈ held.selectors, u.p.covers key = true → u.KeyOfEntry w key) :
    ∃ A, ExchangeSources w c A := by
  have spare : c.T.holdersOf c.ref = [] → ∀ g,
      contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g →
      PassedLive.Spared g u.endWalk u.bs := by
    intro empty g value
    apply c.spare h free so value
    intro key mem x k used same
    exact u.entry_outside h free so (keys g key value mem (.inr ⟨empty, x, k, used, same⟩)) x same
  have points : ∃ A, AliveNumbers c.T c.v u.endWalk A ∧ TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref) := by
    by_cases empty : c.T.holdersOf c.ref = []
    · exact c.tracked_points covered formed ways h free so waits (spare empty)
    obtain ⟨⟨A, live⟩, _⟩ := c.live_points covered formed ways h free so waits
    exact ⟨A, live, c.tracks h live fun missing => (empty missing).elim⟩
  obtain ⟨A, live, tracked⟩ := points
  refine ⟨A, live, fun held g key value mem hit => keys g key value mem (.inl ⟨held, hit⟩), fun _ => tracked, ?_,
    fun t one _ _ _ _ => c.within_points covered formed h free so ways waits plain live tracked spare one⟩
  intro empty t one formal g tr ty content typed refer slot mem
  obtain ⟨t', only, _, _, led⟩ :=
    ((c.named c.v c.before c.cv).2.2 c.ref c.via).2.2 empty g tr ty content typed refer
  cases (List.cons.inj (one.symm.trans only)).1
  obtain ⟨_, x, spot, way⟩ := led slot mem
  obtain ⟨r, held, from_⟩ := HeldStart.of_spot formal spot
  exact ⟨r, held, x, from_, way, fun key inside hit => starts t r held x from_ key inside hit⟩

#print axioms ExchangePrefix.within_points
#print axioms ExchangePrefix.sources

end Kernel.DescribeProof
