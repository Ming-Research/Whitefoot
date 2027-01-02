module

public import Whitefoot.DescribeProof.Expressions.ExchangeStarts
public import Whitefoot.DescribeProof.Expressions.ExchangeStorage

/-!
# The second place at the arrival that saves what the first write spared [OP-11]

The first write of an exchange may end the reference the second one goes through, or the
binding a temporary was taken from. Both writes use the places and the validity that the
reads established, so neither matters: the arrival after the first write saves the version
of each binding whose reference the write spared, and the second place resolves from it
(`ExchangePrefix.resolved`). Nothing is asked of what ended them.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.ValueActs StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {w : Witness R} {env : Env} {start : EntryStart} {received : start.Formed} {permits : HostPermits}
  {u : ExchangeSite R src m prior} {A : Place → (R.setting src).Ty → Prop}

/-- A binding that holds the reference before the first write holds it after the write, which
is at none of its versions. -/
theorem ExchangePrefix.unheld_before (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (live : AliveNumbers c.T c.v u.endWalk A)
    (emptyAfter : (c.T.perform u.c).holdersOf c.ref = []) : c.T.holdersOf c.ref = [] := by
  obtain ⟨wf, _⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨dest, second⟩ := c.named c.v c.before c.cv
  obtain ⟨⟨_, _, place⟩, valid, _⟩ := second.2 c.ref c.via
  obtain ⟨g, tr, ty, content, typed, refer, sel⟩ := HeldReferences.through_parts place
  refine Classical.byContradiction fun held => ?_
  obtain ⟨⟨holder, k⟩, mem, _, loc, _, same⟩ :=
    heldReferenceValid_source (referenceValid_held valid held) held
  have stored := (sameHeld_eq same).trans content
  have refers : g.targets.isNone = false := by
    obtain ⟨_, shape, _⟩ := selected_below sel
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have stable := exchange_other_version (S := c.T) (r := holder) u.wc (fun _ at_ =>
    exchange_direct_misses c.cv (c.holder_ordinary h live mem) (dest.1 holder at_).1
      u.px loc stored refers) (fun _ _ t among eq =>
        c.unaliased know h free so live (k := k) among (by rw [← eq]; exact mem))
  have later := (exchange_holder_version wf (exchange_roots_once know h.accepts c.edge)
    c.write c.memo mem typed content stable).1
  rw [emptyAfter] at later
  cases later

/-- The second place resolves where the first write left off, from facts of the prefix
alone. The reference is a temporary, which is valid still, or the arrival saved the version
of a binding that held it. -/
theorem ExchangePrefix.resolved (c : ExchangePrefix u) (know : FormalsApart.RunsKnown R src)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (srcs : ExchangeSources c A) :
    ExchangeOrigin.Resolved (c.T.perform u.c) (markedAt c.T u.endWalk u.p c.b) c.z c.ref u.r.path u.q := by
  obtain ⟨wf, acts⟩ := c.edge.formed h.accepts h.reads h.laws
  obtain ⟨form, _⟩ := RootTypes.formed_cons acts
  obtain ⟨dest, second⟩ := c.named c.v c.before c.cv
  obtain ⟨⟨t, one, place⟩, valid, resolves⟩ := second.2 c.ref c.via
  obtain ⟨_, _, g, tr, ty, content, typed, refer, sel, settled⟩ := c.settled h srcs.tracked one place
  have stored := srcs.storage t one place
  have slots : ∀ run es ks, g = .range run es ks → ExchangeSlots run.toPlace es := by
    rintro run es ks rfl
    exact c.slots h free so content
  have spare := exchange_slots_spare settled sel u.safe slots (.owned u.y)
  obtain ⟨tp, led, ok⟩ := exchange_first_typed h.laws wf ((edge_entry know h.accepts c.edge).params h.laws c.cv)
    srcs.live srcs.typed u.wc form c.taken c.before c.cv dest (c.sy c.v c.before c.cv).1
  obtain ⟨chosen, value, type, target, selected⟩ := exchange_moved_target h.laws wf c.write c.memo c.places
    c.took srcs.live.aligned led c.put u.safe one content typed settled sel spare
  obtain ⟨_, picked⟩ := List.mem_filter.1 (show t ∈
      ((c.T.perform u.c).targetsOf (c.T.perform u.c).nodes.length c.ref).filter
        (RefTarget.selected c.z (evalAll (R.setting src) c.z (c.T.perform u.c))) by rw [chosen]; simp)
  have refers : ((c.T.perform u.c).tyOf ((c.T.perform u.c).canon c.ref)).bind (R.setting src).referent = some ty := by
    rw [type]
    exact refer
  have address := (exchange_selected (path := u.r.path) picked value refers selected).2 (c.version h srcs one place)
  have origins : ExchangeOrigins c.T (c.T.perform u.c) c.v c.z u.endWalk (markedAt c.T u.endWalk u.p c.b) c.ref := by
    intro emptyAfter
    have empty := c.unheld_before know h free so srcs.live emptyAfter
    refine ⟨empty, fun t' g' tr' ty' one' val ht he own x mem => ?_⟩
    cases (List.cons.inj (one.symm.trans one')).1
    cases Option.some.inj (content.symm.trans val)
    cases Option.some.inj (typed.symm.trans ht)
    cases Option.some.inj (refer.symm.trans he)
    obtain ⟨t', only, _, _, led'⟩ := resolves empty g tr ty content typed refer
    cases (List.cons.inj (one.symm.trans only)).1
    obtain ⟨_, first, spot, way⟩ := led' x mem
    obtain ⟨_, _, from_⟩ := HeldStart.of_spot own spot
    exact ⟨first, List.mem_append_right _ (exchange_start_saved h.laws wf srcs.live srcs.typed c.cv u.px c.put led ok
      c.write c.memo c.places c.took from_ way ((u.stored_slots h free so).emptied (u.words h).emptied)
      (spare.held _ rfl x.1 (places_held mem))), way⟩
  refine ⟨⟨⟨t, chosen, address⟩, exchange_temporary_resolves (b := markedAt c.T u.endWalk u.p c.b) c.write c.put spare
    resolves origins one content typed refer chosen value type target.at_ stored⟩, fun t' only => ?_, ?_⟩
  · cases (List.cons.inj (chosen.symm.trans only)).1
    exact stored
  by_cases empty : c.T.holdersOf c.ref = []
  · have temp : c.T.temporaryReference (c.T.canon c.ref) = true := by
      have reads := c.reads
      rw [c.state] at reads
      have none_ := empty
      rw [c.read, c.state] at none_ ⊢
      exact u.second_temporary h reads ⟨c.v, c.before⟩ c.via none_
    refine .inl (exchange_temporary_write (b := markedAt c.T u.endWalk u.p c.b) wf u.wc (c.sy c.v c.before c.cv).1
      content ?_ temp c.write c.memo).2
    obtain ⟨_, shape, _⟩ := selected_below sel
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  · obtain ⟨⟨r, ver⟩, mem, pos, at_, still, same⟩ :=
      heldReferenceValid_source (referenceValid_held valid empty) empty
    obtain ⟨root, _⟩ := holder_link_of_plain h.laws wf srcs.live.plain mem
    have carry : FormsProof.Carried c.T (c.T.perform u.c) c.v c.z :=
      ⟨wf, c.write.wf.wellFormed, c.write.rooted.adds, c.write.rooted.known, fun _ _ => by rw [c.write.rooted.canon],
        fun _ _ => by rw [c.memo], c.took, c.places⟩
    exact .inr (saved_target_of_holder (xs := sparedVersions c.T u.endWalk u.p) h.laws carry c.write.rooted.canon
      srcs.live.plain mem content typed refer c.write.keeps rfl
      (mem_sparedVersions root (c.holder_ordinary h srcs.live mem) at_ still ((sameHeld_eq same).trans content)
        (spared_of_spares spare)) (stored g ty value refers).1)

/-- Use only the source witnesses of the actual intermediate prefix. -/
theorem exchange_second_at (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sources : ∀ {site : ExchangeSite R src m prior} (c : ExchangePrefix site), ∃ A, ExchangeSources c A) :
    SecondTargetAt R src env start m prior := by
  intro u S T mid out put reads sx sy named b after taken store same next z hz cz v hv cv memo places took
    root old ty base path write ref via
  let c : ExchangePrefix u :=
    ⟨S, rfl, T, rfl, out, reads, sx, sy, named, b, after, taken, by rw [store]; exact put, same, next, z, hz, cz, v, hv, cv,
      memo, places, took, root, old, ty, base, path, write, ref, via⟩
  obtain ⟨A, srcs⟩ := sources c
  exact c.resolved (FormalsApart.runsKnown covered formed h.static) h free so srcs

end Kernel.DescribeProof
