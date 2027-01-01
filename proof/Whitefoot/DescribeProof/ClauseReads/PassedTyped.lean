module

public import Whitefoot.ClauseReadStatements
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd

/-!
# What a return's clauses read is there (part L8)

Where a callee's body ran, `read_passed` gives of each reference parameter a
clause reads through that it is valid at the end, and that what it selects fits
its referent's type in chapter 7, where the calling row ended and where the
callee did. The setting's judgment is that fit (`DescribePremises.typed`), so
each place it names holds a value of the type (`named_there`), of a range the
element type's.

A read at the function's entry is in the store the acts before the call leave.
That store holds at the reference's places what the calling row's store does:
they differ at most at a destination the row left empty (`ArgumentsGiven`),
which chapter 7 compared with the reference (`FitsAcross.taken`).

`passed_at_return` puts these together, and `returnsReadThere` is
`ReturnsReadThere`.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
  {received : start.Formed}

theorem fits_value {Ty : Type} {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (fit : holdsFitExcept tc s t q [] = true) : ∃ u, s.get? q = some (.owned u) ∧ fitsTy tc t u = true := by
  unfold holdsFitExcept at fit
  cases there : s.get? q with
  | none => simp [there, exemptUnder] at fit
  | some x =>
    cases x with
    | owned u => exact ⟨u, rfl, by simpa [there, exemptUnder, fitsTyExcept, fitsTy] using fit⟩
    | ref => simp [there, exemptUnder] at fit
    | range => simp [there, exemptUnder] at fit

/-- What a reference names is of its referent's type in the store `s'`, where
it fits the type in a store `s` that holds the same at its places. -/
theorem named_there (h : StaticPremises w permits src env start received) {s s' : Store}
    {rty : (R.setting src).Ty} {t : R.BodyTy} {v : Held} (own : R.ownType src rty = some t)
    (same : ∀ p ∈ heldPlaces v, s'.get? p = s.get? p) (fit : selFitsExcept (R.cells src) s [] t v.sel? = true)
    (whole : ∃ r : Root, rangeHeldOk (r, v) = true) (counted : v.counted) :
    (∃ p ks u, v = .ref p ks ∧ ownedAt s' p = some u ∧ (R.setting src).typed u rty = true) ∨
      ∃ b es ks, v = .range b es ks ∧ es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
        ElementsHeld (R.setting src) s' rty es ∧
        inTypeRange (R.setting src) (.owned (.int 64 false (Int.ofNat es.length))) ((R.setting src).int 64 false) =
          true := by
  cases v with
  | owned => simp [Held.sel?, selFitsExcept] at fit
  | ref p ks =>
    simp only [Held.sel?, selFitsExcept] at fit
    obtain ⟨u, there, shape⟩ := fits_value fit
    refine .inl ⟨p, ks, u, rfl, ?_, ?_⟩
    · unfold ownedAt
      rw [same p (List.mem_singleton_self p), there]
    · rw [h.typed rty t own u, shape]
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at fit
    split at fit
    · rename_i e found
      obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 (h.types.ranges rty t e own found)
      obtain ⟨e', ownEl, elem⟩ := h.types.elements rty el t own element
      obtain rfl : e = e' := Option.some.inj ((rangeElem_eq found).symm.trans elem)
      obtain ⟨r, whole⟩ := whole
      obtain ⟨slots, nodup⟩ := ov_range_ok whole
      refine .inr ⟨b, es, ks, rfl, nodup, fun p hp => ?_, ⟨el, element, fun p hp => ?_⟩,
        count_held h.reads.counts h.laws counted⟩
      · obtain ⟨k, rfl⟩ := slots p hp
        exact ov_covers_below _ _
      · obtain ⟨u, there, shape⟩ := fits_value (List.all_eq_true.1 fit p hp)
        have typed : (R.setting src).typed u el = true := by
          rw [h.typed el e ownEl u, shape]
        refine ⟨u, ?_, ?_⟩
        · unfold ownedAt
          rw [same p hp, there]
        · simp only [typedHeld, StateProof.inTypeRange_of_typed h.laws typed, typed, Bool.and_self]
    · cases fit

/-- Both stores used by an exit may differ from the machines' stores.
It suffices that they agree where this parameter leads and that its
validity agrees at the two roots. The clause need only read through the
parameter at one of the two moments. -/
theorem passed_in_stores {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k) :
  ∀ s act made earlier g strand store events entry passed dests resume,
    CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume) →
    ∀ q before after (info : CallInfo (R.setting src)) st (a1 : ArrivalAt (R.setting src))
    inputs args params v,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    (R.InSource src entry ∨ R.declaration src info.callee = none) →
    R.stateAt src (SPt.of g.point) = some st →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args → args v →
    CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ReturnArgs (R.setting src) (st.applyAll before) info v params →
    ∀ h rs atEnd, CalleeEnds R src prior s g.act earlier h rs atEnd →
    ∀ e ∈ params, info.readsThrough e.name → ((R.setting src).referent e.ty).isSome = true →
    ∀ (initial final : Store) (hist : (R.setting src).History),
      (R.setting src).refValid hist e.root =
        (R.setting src).refValid (R.history src atEnd.trace) (.binding h.act (entryName e.name)) →
      (∀ p ∈ heldPlaces e.held, initial.get? p = a1.store.get? p) →
      (∀ p ∈ heldPlaces e.held, final.get? p = atEnd.store.get? p) →
      ∀ early, PassedThere (R.setting src) initial final hist early e := by
  intro s act made earlier g strand store events entry passed dests resume row q before after info st a1 inputs args
    params v into undeclared state given hv covers ret k rs atEnd ends e he through refers initial final hist history old same early
  obtain ⟨c, tag, hs, u, hu, root, sel, physical⟩ := through
  have name := root.symm
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
  have formed := continuation_formed code into state
  have param : (u.root, e.ty) ∈ info.ctx.params := by
    rw [← ret.1, ← name]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  -- The parameter holds what the call passed for it.
  obtain ⟨params', args', passed'⟩ := given.2.2.2.2.2 v hv covers
  have reference : ∀ u, e.held ≠ .owned u := (parameter_held formed ret he).2 refers
  obtain ⟨e', he', name', held⟩ := parameter_same ret args' he reference fun e₂ he₂ eq =>
    (parameter_held formed args' he₂).2 (by rw [(Prod.mk.inj eq).2]; exact refers)
  have mem : (u.root, e.held) ∈ passed := by
    rw [← name, ← name', ← held]
    exact passed' e' he'
  have source : ∀ fa, w.nodeOf.node entry = some (fa, 0) →
      DescribeProof.EntryOf (R.params src) (R.source src) g.point.fn entry info.callee →
        ∃ f ∈ (R.source src).fns, entry = entryOf f ∧ f.name = info.callee := by
    intro _ _ enters
    rcases undeclared with inside | none_
    · rcases enters with source | ⟨_, _, target, kind, _⟩
      · exact source
      obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ target
      unfold Reader.InSource Source.has at inside
      rw [(agrees.entered _ kind).2.2] at inside
      cases inside
    · exact DescribeProof.CalleeNames.source_of_undeclared h.declarations none_ enters
  obtain ⟨valid, counted, t, ts, own, targets, fits, _⟩ :=
    read_passed h code ex direct row into
      source state ends hs hu sel
      param referent mem physical
  have places : heldPlaces e.held = ts := by
    cases eq : e.held with
    | owned u => exact absurd eq (reference u)
    | ref => rw [eq] at targets; cases targets; rfl
    | range => rw [eq] at targets; cases targets; rfl
  refine ⟨?_, rty, referent, ?_⟩
  · rw [history, name]
    exact (h.validity _ _).1.trans valid
  · cases early with
    | true =>
      refine named_there h.static own (fun p hp => (old p hp).trans
        (given.2.2.2.2.1.1 p fun dest mem gone => ?_)) fits.atCall fits.whole counted
      exact fits.taken dest mem gone p (places ▸ hp)
    | false =>
      exact named_there h.static own same fits.atEnd fits.whole counted

/-- Each reference parameter a return's clause reads through is there where the
callee's body ended. -/
theorem passed_at_return {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k) :
    PassedAtReturn R src (fun pt fn => R.InSource src pt ∨ R.declaration src fn = none) prior := by
  intro s act made earlier g strand store events entry passed dests resume row q before after info st a1 a2 inputs args
    params v into undeclared state _ given hv covers ret k rs atEnd ends atEntry history same c tag hs u hu early sel physical e he name refers
  have through : info.readsThrough e.name := ⟨c, tag, hs, u, hu, name.symm, (by rw [sel]; rfl), physical⟩
  refine passed_in_stores h code ex direct s act made earlier g strand store events entry passed dests resume row
    q before after info st a1 inputs args params v into undeclared state given hv covers ret k rs atEnd ends
    e he through refers a1.store a2.store a2.history ?_ (fun _ _ => rfl) (same e he through) early
  rw [history, atEntry e he ((parameter_held (continuation_formed code into state) ret he).2 refers)]

end ClauseReads

/-- **What a return's clauses read is there** in the machine in which the call
ended. -/
theorem returnsReadThere : ReturnsReadThere := by
  intro covered formed _ _ _ R w permits src env start received h free m prior so
  have code := formed R src h.accepts h.reads
  refine ClauseReads.returnReads_of_passed h.reads h.laws code so.execution so.calls ?_
    (ClauseReads.passed_at_return (h.lands free so.execution) code so.execution
      (ClauseReads.direct_before (h.lands free so.execution) covered so)) (fun _ _ none_ => .inr none_)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ undeclared same declared
  rw [same, undeclared] at declared
  cases declared

end Kernel
