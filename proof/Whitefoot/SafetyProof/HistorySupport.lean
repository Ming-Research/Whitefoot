module

public import Whitefoot.DescribeProof.ReferentVersions.UnwrittenRuns
public import Whitefoot.SafetyProof.EdgeSettling

/-! # From the rows on one history to support at its suffixes

The versions the clauses select have their types from the entry contents
carried along this history. Keep the settling and continuation obligations at
the actual walk, with the requested result in the continuation. -/

@[expose] public section

namespace Kernel.SafetyAssembly.Input

open DescribeProof StateProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {w : Witness R}
  {track : ActId → FormalTracking} {m n : Event} {xs ys : Path}

/-- The trace and all four cuts come from the same installation.
For an alternative return the post-call writes may have a different
input predicate. No uniqueness of returned values is required. -/
theorem HistoryRows.support {env : Env} {start : EntryStart} {received : start.Formed}
    (rows : HistoryRows w src (m :: xs) track)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src) (sub : n :: ys <:+ m :: xs)
    (filled : ThroughWritesFilled R src env start n ys)
    (listed : ∀ s act, ∀ fn ∈ (R.source src).fns, ∀ body, FnRow R w src fn body →
      CallRowsListed R src s act fn.name body.row (m :: xs))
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
  have beginsAt : ∀ s act fn body, fn ∈ (R.source src).fns → FnRow R w src fn body →
      ∀ ms p a inputs, ms <:+ m :: xs → R.Traced src s act ms p a inputs → p.fn = fn.name →
      ∀ st, R.stateAt src p = some st → RowStart (knownOf R src fn) body act st a := by
    intro s act fn body member row ms p a inputs within trace name st state
    obtain ⟨other, body', mem, named, row', _, begins, _⟩ := rows _ _ _ _ _ _ within trace st state
    obtain rfl := Formed.function_same know.reads member mem (name.symm.trans named)
    obtain rfl := row.unique row'
    exact begins
  have headersAt : ∀ s act p a before, R.Traced src s act (n :: ys) p a before →
      ∀ {st acts mid out q e eacts h est u}, R.stateAt src p = some st →
      ActsTaken (R.setting src) st acts a mid before out →
      SymCode.into (R.symbolic src) q = .header e eacts h → R.stateAt src e = some est →
      ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
      out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
      HeaderSelections (track act).row ((track act).live mid) (R.derives src) (est.applyAll eacts) h u := by
    intro s act p a before trace st acts mid out q e eacts h est u state taken into enter edge given cover
    intro use _ _ _ _ _ _
    obtain ⟨fn, body, member, name, row, eq, _, steps, cuts⟩ := rows _ _ _ _ _ _ sub trace st state
    rw [eq]
    exact header_selections know accepts ends entries row member steps (beginsAt _ _ _ _ member row) cuts
      (listed _ _ fn member body row) trace sub name state taken into enter edge _ _ given cover use.root
  constructor
  · intro s f _ _ act same p a before st state acts mid out taken q b after goes way
    subst act
    exact onWay_acts (f := f) (t := track f.readAct) know accepts sub rfl
      (casesAt _ _ _ _ _ way.1 st state) state taken goes way
  · intro s f ready arrived act same p a before st state acts mid out taken q inv site into way
    subst act
    intro u given cover use _ _ _ _ _ _
    obtain ⟨fn, body, member, name, row, eq, _, steps, cuts⟩ := rows _ _ _ _ _ _ sub way.1 st state
    rw [eq]
    exact invariant_selections know accepts ends entries row member steps (beginsAt _ _ _ _ member row) cuts
      (listed _ _ fn member body row) way.1 sub name state taken into _ given cover use.root
  · intro s f ready arrived act same p a before st state acts mid out taken q h into way u given cover
    subst act
    exact ⟨onWay_header (f := f) (t := track f.readAct) know sub rfl (casesAt _ _ _ _ _ way.1 st state)
      state taken into state (.inl rfl) way given cover,
      headersAt _ _ _ _ _ way.1 state taken into state (.inl rfl) given cover⟩
  · intro s f ready arrived act same p a before st state acts mid out taken q e eacts h est into next enter way u given cover
    subst act
    exact ⟨onWay_header (f := f) (t := track f.readAct) know sub rfl (casesAt _ _ _ _ _ way.1 st state)
      state taken into enter (.inr next) way given cover,
      headersAt _ _ _ _ _ way.1 state taken into enter (.inr next) given cover⟩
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
