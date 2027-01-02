module

public import Whitefoot.DescribeProof.Expressions.ExchangeFinish
public import Whitefoot.DescribeProof.Expressions.ExchangeSecond
public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.HeldReferences.WriteCut
public import Whitefoot.DescribeProof.ReferentVersions.SpotsCuts
public import Whitefoot.DescribeProof.Returns.Contribution

/-! # The storage of the second place at the cut between the writes [OP-11, TYPE-12]

The references and the types before the first write give the type of the place it writes
and the paths to the second place. The value a parameter was passed is typed by the
acts up to the second write, so nothing is asked of where the parameter's binding
refers by then. -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

section First

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {p : Place} {y : Owned}
  {A : Place → σ.Ty → Prop} {l : PlaceAt} {right ver : String} {op : Act σ} {prior out : SValuation → Prop}

/-- The place of the first write has the type of the value it takes. -/
theorem exchange_first_typed (laws : StateLaws σ) (wf : S.WellFormed = true) (params : HeldReferences.FormalTypes S)
    (alive : AliveNumbers S v a A) (was : HeldReferences.TypedAt S v a)
    (made : l.writing right ver = some op) (formed : op.formedIn S = true)
    (taken : ActsTaken σ S [op] a b prior out) (given : prior v) (cv : CoversUnder σ S a v) (dest : l.Is S a v p)
    (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y)) :
    ∃ tp, HeldReferences.Reached σ a.store A p tp ∧ typedHeld σ (.owned y) tp = true := by
  obtain ⟨batch, fresh, step⟩ := prepare_one taken v given cv
  unfold PlaceAt.writing at made
  split at made
  · rename_i name via
    cases made
    obtain ⟨t, z, g, _, _, one, _, found, gives, _, _, attr, _, _, _, _, leaves, _⟩ := step
    obtain ⟨⟨target, only, place⟩, valid, resolves⟩ := dest.2 name via
    rw [evalAll_supply v S batch fresh] at one gives
    have eq : [target] = [t] := only.symm.trans one
    cases eq
    rw [throughPlace_supply fresh, place] at found
    cases found
    obtain ⟨c, tr, ty, content, typed, refer, sel⟩ := HeldReferences.through_parts place
    have known := placesKnown_act (path := l.path) (ref := name) rfl formed
    have value := HeldReferences.used_there laws wf cv alive was valid resolves.write known content typed refer
    obtain ⟨x, hx, q, tq, eqp, way, pathed, _⟩ := OwnWriteTyped.selected_led laws sel value
    obtain ⟨el, type, ok⟩ := leaves _ (gives.1.trans saved)
    rw [typed, Option.bind_some, refer, Option.bind_some] at type
    have same : el = tq := Option.some.inj
      (type.symm.trans ((ValueActs.pathTy_canonical S.canon l.path ty).symm.trans pathed))
    subst same
    refine ⟨el, ?_, ok⟩
    rcases number_reference_spots laws wf cv alive (has_of_tyOf typed) valid resolves.write known only content typed
      refer (through_writable formed only) x hx with ⟨u, tu, spot, up⟩ | ⟨_, readonly⟩
    · exact ⟨u, tu, spot, ledFrom_trans up ⟨q, eqp, way⟩⟩
    · rw [readOnly_attributes readonly] at attr
      cases attr
  · obtain ⟨root, at_, rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨z, g, valid, found, gives, _, _, attr, _, _, _, alike, leaves, _⟩ := step
    rw [placeUnder_supply fresh, (dest.1 root at_).1] at found
    cases found
    rw [leadsAlike_supply fresh] at alike
    rw [evalAll_supply v S batch fresh] at gives
    obtain ⟨tq, led, version, _⟩ :=
      HeldReferences.write_place laws wf params formed cv alive was valid (dest.1 root at_).1 attr alike
    obtain ⟨el, type, ok⟩ := leaves _ (gives.1.trans saved)
    have same : el = tq := Option.some.inj (type.symm.trans version)
    subst same
    exact ⟨el, led, ok⟩

end First

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The state before each act of an edge keeps what the function was entered with. -/
theorem edge_entry {s : StrandId} {f : Frame SourcePt} {acts : List (Act (R.setting src))} {S : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src) (edge : OnEdge R src m prior s f acts S a held) : HeldReferences.HasEntry S := by
  obtain ⟨_, _, _, _, _, listed, rfl, _, _⟩ := edge
  rw [List.append_assoc] at listed
  exact HeldReferences.transfer_entry know accepts listed

variable {w : Witness R} {env : Env} {start : EntryStart} {received : start.Formed} {permits : HostPermits}
  {u : ExchangeSite R src m prior} {A : Place → (R.setting src).Ty → Prop}

/-- The second write, next on the edge after the first one. -/
theorem ExchangePrefix.last_edge (c : ExchangePrefix u) :
    ∃ ver, OnEdge R src m prior u.s u.f [.through c.ref u.r.path (.value (u.name ++ " operand 0")) ver]
      (c.T.perform u.c) c.b c.after := by
  have wd := u.wd
  simp only [PlaceAt.writing, c.via, Option.some.injEq] at wd
  have edge : OnEdge R src m prior u.s u.f [u.d] (c.T.perform u.c) c.b c.after :=
    onEdge_first (xs := [u.d]) (ys := [.lit u.name .unit u.ty]) c.next.1
  rw [← wd] at edge
  exact ⟨_, edge⟩

/-- The parameters' bindings are recorded where the first write is taken. -/
theorem ExchangePrefix.rooted (c : ExchangePrefix u) (h : DescribePremises w permits src env start received) :
    c.T.formalsRooted = true := by
  obtain ⟨_, acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form, _⟩ := RootTypes.formed_cons acts
  have wc := u.wc
  unfold PlaceAt.writing at wc
  split at wc
  · rw [← Option.some.inj wc] at form
    simp only [Act.formedIn, Bool.and_eq_true] at form
    exact form.1.2
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 wc
    rw [← eq] at form
    simp only [Act.formedIn, Bool.and_eq_true] at form
    exact form.2

/-- The row of the function writes the parameter the second write goes below. -/
theorem ExchangePrefix.authority (c : ExchangePrefix u) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) {t : RefTarget}
    (one : ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
      (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) = [t]) {base : (R.setting src).Ty}
    (typed : ((c.T.perform u.c).rootVer t.root).bind (c.T.perform u.c).tyOf = some base) {d : FormalReads}
    (formal : (c.T.perform u.c).formal? t.root = some d) : d.writes ≠ [] := by
  obtain ⟨_, edge⟩ := c.last_edge
  obtain ⟨_, _, _, _, _, _, _, node⟩ :=
    OwnWriteApart.nodeRow_of (h.runsAt free (newest_reached so.execution)) (h.rowsApart free so.inOrder) u.ready
  obtain ⟨_, root, type⟩ := Option.bind_eq_some_iff.1 typed
  exact Returns.edge_authority_at h node edge one formal (StateProof.mem_of_lookup _ root) type

/-- What the parameter was passed still refers to typed values after the first write. -/
theorem ExchangePrefix.captured (c : ExchangePrefix u) (covered : RunsCovered)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : ReferentVersions.FilledAtSource R src env start received)
    (ways : KeepsWays R src env start m prior) {t : RefTarget}
    (one : ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
      (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) = [t]) :
    ∀ d cap base, (c.T.perform u.c).formal? t.root = some d → c.b.capture d = some cap →
      ((c.T.perform u.c).rootVer t.root).bind (c.T.perform u.c).tyOf = some base →
      ReferentThere (R.setting src) c.b.store base cap := by
  intro d cap base formal capture typed
  obtain ⟨_, edge⟩ := c.last_edge
  exact ReferentVersions.written_on_edge h covered free so filled ways edge c.hz c.cz formal
    (c.authority h free so one typed formal) capture typed

/-- The storage the second write needs, from facts before the first write alone. Whether
the first write ended the reference does not matter. -/
theorem ExchangePrefix.storage (c : ExchangePrefix u) (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : ReferentVersions.FilledAtSource R src env start received)
    (ways : KeepsWays R src env start m prior) (live : AliveNumbers c.T c.v u.endWalk A)
    (was : HeldReferences.TypedAt c.T c.v u.endWalk)
    (tracked : TracksEither c.T c.v u.endWalk.store A (c.T.canon c.ref)) {t : RefTarget}
    (one : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (place : throughPlace (R.setting src) c.T c.v u.endWalk.store c.ref t u.r.path = some u.q) :
    TargetStorage (c.T.perform u.c) c.b c.z c.ref t.root := by
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨wf, acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form, _⟩ := RootTypes.formed_cons acts
  obtain ⟨dest, second⟩ := c.named c.v c.before c.cv
  obtain ⟨_, valid, resolves⟩ := second.2 c.ref c.via
  obtain ⟨writable, known, g, tr, ty, content, typed, refer, sel, settled⟩ := c.settled h tracked one place
  have there := HeldReferences.used_there h.laws wf c.cv live was valid resolves.write known content typed refer
  obtain ⟨tp, led, ok⟩ := exchange_first_typed h.laws wf ((edge_entry know h.accepts c.edge).params h.laws c.cv)
    live was u.wc form c.taken c.before c.cv dest (c.sy c.v c.before c.cv).1
  have slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es := by
    rintro run es ks rfl
    exact c.slots h free so content
  have spare := exchange_slots_spare settled sel u.safe slots (.owned u.y)
  obtain ⟨now, value, type, _, _⟩ := exchange_moved_target h.laws wf c.write c.memo c.places c.took live.aligned led
    c.put u.safe one content typed settled sel spare
  obtain ⟨_, _, step⟩ := prepare_one c.taken c.v c.before c.cv
  have same : u.endWalk.sameBut c.b := exchange_same u.wc step
  obtain ⟨_, k, bt, _, _, root, _, rootTy, _⟩ := targetAt_open settled.at_ settled.fixed.noLength
  obtain ⟨n, version, versionTy⟩ := exchange_version_type wf c.write t.root k bt root rootTy
  have paths : ∀ x ∈ g.typedPlaces ty, ∃ z ∈ rootPlaces c.T u.endWalk t.root,
      LedFrom (R.setting src) u.endWalk.store z.1 z.2 x.1 x.2 := by
    cases own : c.T.formal? t.root with
    | none => exact settled.ordinary_paths h.laws c.cv live own writable
    | some d =>
      refine projected_copy_paths h.laws c.cv live settled own (c.rooted h) ?_ writable
      exact c.authority h free so now (base := bt) (by rw [version, Option.bind_some, versionTy])
        (by rw [formal?_of_eq c.write.rooted.known c.write.rooted.names]; exact own)
  intro held rty val ht
  rw [type, Option.bind_some, refer] at ht
  cases Option.some.inj (value.symm.trans val)
  cases Option.some.inj ht
  exact ⟨referent_put h.laws live.aligned settled.places there led c.put spare
      fun _ _ _ => ⟨by rw [ownedAt_some u.px]; rfl, u.y, rfl, ok⟩,
    exchange_storage_paths wf c.write same c.put paths fun x mem => spare.held _ rfl x.1 (places_held mem),
    c.captured covered h free so filled ways now⟩

#print axioms ExchangePrefix.storage

end Kernel.DescribeProof
