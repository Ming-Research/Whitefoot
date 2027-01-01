module

public import Whitefoot.SafetyProof.EdgeSettling

/-! # From the rows on one history to support at its suffixes

The remaining selection question is local to a mapped use of a single
unwritten formal. Keep the settling and continuation obligations at
the actual walk, with the requested result in the continuation. -/

@[expose] public section

namespace Kernel.SafetyAssembly.Input

open DescribeProof StateProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {w : Witness R}
  {track : ActId → FormalTracking} {m n : Event} {xs ys : Path}

def UnwrittenSelections {σ : StateSetting} (t : FormalTracking) (a : ArrivalAt σ)
    (st : State σ) (names : List String) (uses : List ReadUse) : Prop :=
  ClauseSelections st names uses fun x =>
    ∀ r d, PointValues.SelectsRoot st x r → st.formal? r = some d →
      d.mode.isSome = false → ¬ WrittenByRow t.row d → t.live a r

private theorem selections {σ : StateSetting} {t : FormalTracking} {a : ArrivalAt σ}
    {st : State σ} {names : List String} {uses : List ReadUse}
    (unwritten : UnwrittenSelections t a st names uses) :
    ClauseSelections st names uses (TracksSelection t.row (t.live a) st) := by
  intro use mem base y selected mapped single r d root found mode
  by_cases write : WrittenByRow t.row d
  · exact .inr write
  exact .inl (unwritten use mem base y selected mapped single r d root found mode write)

def HeaderUnwritten {σ : StateSetting} (t : FormalTracking) (a : ArrivalAt σ)
    (derive : State σ → Obligation → Bool) (enter : State σ) (h : HeaderInfo) : Prop :=
  UnwrittenSelections t a (headerValues σ derive enter h)
    (HeaderInvariants.clauseNames h) (h.stated.flatMap Stated.readUses)

/-- The trace and all four cuts come from the same installation.
For an alternative return the post-call writes may have a different
input predicate. No uniqueness of returned values is required. -/
theorem HistoryRows.support {env : Env} {start : EntryStart} {received : start.Formed}
    (rows : HistoryRows w src (m :: xs) track)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) (sub : n :: ys <:+ m :: xs)
    (filled : ThroughWritesFilled R src env start n ys)
    (invUse : ∀ s f, Ready n s f → Reader.Arrives (n :: ys) s f →
      ∀ p a before st, R.stateAt src p = some st →
      ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
      ∀ q inv site, SymCode.into (R.symbolic src) q = .invariant p acts inv site →
      R.OnTheWay src n ys s f p a before q mid (FromInput (st.applyAll acts) mid out) →
      UnwrittenSelections (track f.readAct) mid (st.applyAll acts)
        (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses)
    (headerUse : ∀ s f, Ready n s f → Reader.Arrives (n :: ys) s f →
      ∀ p a before st, R.stateAt src p = some st →
      ∀ acts mid out, ActsTaken (R.setting src) st acts a mid before out →
      ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
      R.stateAt src e = some est →
      ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
      R.OnTheWay src n ys s f p a before q mid
        (FromHeader (est.applyAll eacts) (st.applyAll acts) h mid out) →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
      HeaderUnwritten (track f.readAct) mid (R.derives src) (est.applyAll eacts) h)
    (writes : ∀ s act p a before st, R.Walked src s act (n :: ys) p a before →
      R.stateAt src p = some st →
      ∀ a1 args a2 q b out, SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b out →
      R.CallEnded src s act (n :: ys) p q a a1 args a2 →
      ∀ pre info post, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      ∀ u params result view, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
      CallReturned (R.setting src) (st.applyAll pre) info u a1 { a2 with history := view } params result →
      FillsAt (callContinuation (R.setting src) (st.applyAll pre) info) post a2
        (FromCall (st.applyAll pre) info a1 a2 result.held args))
    (ex : Execution (R.started src start received) env (m :: xs))
    (validity : ReadsTrace (R.setting src) (R.history src))
    (none_ : NoneTaken m) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (calls : ∀ u ∈ m :: xs, u.CallsOrLaunch (R.code src))
    (free : ¬ Race m.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (returns : ∀ s f, Ready n s f ∨ Reader.WaitsAtGuard n s f →
      (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true →
      MemberReturns R src n ys s f)
    (bindings : ∀ s f, Ready n s f ∨ Reader.WaitsAtGuard n s f →
      ∀ r d, (track f.readAct).used r → (track f.readAct).known.lookup r = some d →
        FixedSteps R src n ys s f.readAct d.parameter) :
    EdgeSupport R src track n ys := by
  have casesAt : ∀ s act p a inputs, R.Traced src s act (n :: ys) p a inputs →
      ∀ st, R.stateAt src p = some st →
      TraceCases R src s act p.fn (track act).row (track act).known (track act).used (m :: xs) := by
    intro s act p a inputs trace st state
    obtain ⟨fn, body, _, name, _, eq, _, steps, _⟩ := rows _ _ _ _ _ _ sub trace st state
    rw [eq, name]
    exact steps
  constructor
  · intro s f _ _ act same p a before st state acts mid out taken q b after goes way
    subst act
    exact onWay_acts (f := f) (t := track f.readAct) know accepts sub rfl
      (casesAt _ _ _ _ _ way.1 st state) state taken goes way
  · intro s f ready arrived act same p a before st state acts mid out taken q inv site into way
    subst act
    exact selections (invUse s f ready arrived p a before st state acts mid out taken q inv site into way)
  · intro s f ready arrived act same p a before st state acts mid out taken q h into way u given cover
    subst act
    exact ⟨onWay_header (f := f) (t := track f.readAct) know sub rfl (casesAt _ _ _ _ _ way.1 st state)
      state taken into state (.inl rfl) way given cover,
      selections (headerUse s f ready arrived p a before st state acts mid out taken q p acts h st
        into state (.inl rfl) way u given cover)⟩
  · intro s f ready arrived act same p a before st state acts mid out taken q e eacts h est into next enter way u given cover
    subst act
    exact ⟨onWay_header (f := f) (t := track f.readAct) know sub rfl (casesAt _ _ _ _ _ way.1 st state)
      state taken into enter (.inr next) way given cover,
      selections (headerUse s f ready arrived p a before st state acts mid out taken q e eacts h est
        into enter (.inr next) way u given cover)⟩
  · intro s act p a before st walk state a1 args a2 q b out ret ended
    obtain ⟨fn, body, member, name, row, eq, startRow, steps, cuts⟩ :=
      rows _ _ _ _ _ _ sub walk.traced st state
    obtain ⟨left, across, right, support⟩ := walked_return know accepts ends entries filled row member
      name startRow steps cuts sub walk state ret ended
    rw [eq]
    refine ⟨left, across, right, ?_⟩
    intro pre info post into
    obtain ⟨prefixActs, compare, _, rest⟩ := support pre info post into
    refine ⟨prefixActs, ?_⟩
    intro u params result view given cover returned
    let t : FormalTracking := ⟨body.row, knownOf R src fn, UsedIn R src fn.name⟩
    have lasts : Lasting t.known t.used (t.live a2) a2 := fun _ d live => live.2 d
    exact ⟨compare _ lasts u given cover, rest result.held (.inr
      (writes s act p a before st walk state a1 args a2 q b out ret ended pre info post into
        u params result view given cover returned))⟩
  · intro s f ready act same a inputs walk settles
    subst act
    apply rows.settlement know accepts ex validity sub walk settles.2.1
    intro r d used found
    exact BindingHistory.of_steps know accepts formed texts once (execution_suffix _ n ys ex sub)
      (noneTaken_suffix xs m n ys ex none_ sub) (fun u mem => calls u (sub.subset mem))
      validity (fun race => free (race_of_prefix race (ObjectPlaces.tracePrefix
        (newest_reached (execution_suffix _ n ys ex sub)) (ObjectsMade.reaches_between _ _ ex sub))))
      places ready (returns s f ready) (bindings s f ready r d used found)

#print axioms HistoryRows.support

end Kernel.SafetyAssembly.Input
