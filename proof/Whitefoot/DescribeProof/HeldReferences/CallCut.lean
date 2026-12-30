import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.HeldReferences.WriteCut
import Whitefoot.DescribeProof.Returns.Written

/-!
# Paths of references passed to a writing parameter
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing

/-- A written parameter contributes a writable target even when its
substituted region contains no physical places. -/
theorem call_target_ordinary {σ : StateSetting} {S : State σ} {info : CallInfo σ}
    {y ref : String} {region : RowRegion} {v : SValuation} {t : RefTarget}
    (formed : info.formedIn S = true) (mem : (y, region) ∈ σ.rowWrites info.callee)
    (passed : info.refs.lookup y = some ref) (canon : S.canon (S.canon ref) = S.canon ref)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.entriesLength = false := by
  have args := (Bool.and_eq_true_iff.mp formed).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at args
  obtain ⟨⟨⟨⟨⟨⟨⟨_, writes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := args
  obtain ⟨x, actual, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp writes _ mem)
  obtain ⟨r, lookup, eq⟩ := Returns.actual_ref (st := S) actual
  obtain rfl := Option.some.inj (lookup.symm.trans passed)
  have listed : x ∈ callWrites σ info S.canon := List.mem_filterMap.mpr ⟨_, mem, actual⟩
  apply Returns.written_ordinary (v := v) formed listed
  unfold StateProof.CallWrites.chosenTargets
  rw [eq, targetsOf_canon _ canon]
  exact one

/-- The argument evidence is obtained before the return. In particular
the live reference need not still have a holder at this cut. -/
theorem call_write_cut {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {w : Witness R} {permits : HostPermits}
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (at_ : ArgumentsAt R src m prior s f q pre info post S inputs a args)
    {v : SValuation} (given : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) a v)
    {y ref : String} {region : RowRegion} (mem : (y, region) ∈ (R.setting src).rowWrites info.callee)
    (passed : info.refs.lookup y = some ref)
    (live : LiveReference S (R.reading src m prior s f) inputs pre a args v ref)
    {t : RefTarget} (one : ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) = [t])
    {g : Held} {ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v (S.applyAll pre)) ((S.applyAll pre).canon ref) = some g)
    (typed : ((S.applyAll pre).tyOf ((S.applyAll pre).canon ref)).bind (R.setting src).referent = some ty) :
    let T := S.applyAll pre
    HasEntry T ∧ TypedAt T v a ∧ t.entriesLength = false ∧ ProjectedPaths T v a t g ty ∧
      ((∀ d, T.formal? t.root = some d → ¬ EmptyCapture a d →
        (d.writes ≠ [] ∧ formalValid T a t.root = true ∧ T.passedKept t.root = true) ∨
        (WholeCopy T a d t g ty ∧ ((heldReferenceValid T a v ref = true ∧ T.holdersOf ref ≠ []) ∨
          T.canon ref ∈ madeAfter S [] pre ∨
          ∃ before since, pre = before ++ since ∧ T.canon ref ∈ madeAfter S [] before ∧
            (∀ z ∈ since, z.quiet = true ∨ ∃ r ver, z = .write r [] .consumed ver) ∧
            ∀ r ver p, Act.write r [] .consumed ver ∈ since → a.place r = some p →
              g.endedBy (.consume p) = false)) ∨
        (d.writes ≠ [] ∧ CaptureHolder T v a d)) →
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces T a t.root,
        LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
      ∀ d c base, T.formal? t.root = some d → a.capture d = some c →
        (T.rootVer t.root).bind T.tyOf = some base → ReferentThere (R.setting src) a.store base c) := by
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → TypesStep R src := fun _ => typed_steps know h.accepts
  have returns := return_points h covered formed free so keeps plain types
    (returning_validity h covered formed free so.execution)
  have stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs :=
    ⟨_, at_.traced, .inl rfl⟩
  have points := standing_points h covered free so know keeps plain types returns stands
  obtain ⟨called, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  have wf := know.states _ _ at_.state
  have listed : (SPt.of f.point, some S, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact transfer
  obtain ⟨made, ok, init, here⟩ := prefix_with_names know h.accepts plain types (pre := pre) (post := [])
    listed wf at_.taken (points S at_.state)
  obtain ⟨A, al, tracked⟩ := live_tracked h.laws wf ok init at_.taken given cover live
  have entry := transfer_entry know h.accepts (pre := pre) (post := []) listed
  have known := EntryRows.references_known (Bool.and_eq_true_iff.mp called).1 passed
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have canon := canon_of_has entry.1 (has_of_tyOf type)
  obtain ⟨tg, only, settled⟩ := tracked_name canon tracked content type refers known
  obtain rfl := (List.cons.inj (only.symm.trans one)).1
  have ordinary := call_target_ordinary called mem passed canon one
  have names := (here v given cover).2 trivial
  have was := names.1
  have rooted := StateProof.CallWrites.call_rooted called
  have projected := projected_at_cut h.laws cover al settled rooted entry was
  refine ⟨entry, was, ordinary, projected, ?_⟩
  intro casesAt
  refine paths_from_target h.laws entry cover al was settled.at_ ?_ ordinary rooted ?_
  · intro x hx
    rcases settled.places x hx with place | word
    · exact .inl (reached_mem place)
    · exact .inr ⟨word, settled.word x hx word⟩
  · intro d formal nonempty
    rcases casesAt d formal nonempty with retained | ⟨whole, source⟩ | ⟨writes, holder⟩
    · exact .inl retained
    · have typedName : TypedName (S.applyAll pre) v a.store ((S.applyAll pre).canon ref) := by
        rcases source with ⟨valid, held⟩ | new | ⟨before, since, eq, early, operands, spare⟩
        · exact typed_holder h.laws entry.1 cover al was valid held
        · exact names.2 _ (madeAfter_mono pre S (List.nil_subset made) new)
        · have taken := at_.taken
          have listedEarly := transfer
          have cut := cover
          have value := content
          generalize (S.applyAll pre).canon ref = x at early value ⊢
          rw [eq] at taken listedEarly ok
          rw [eq, State.applyAll_append] at cut value ⊢
          obtain ⟨_, _, first, rest⟩ := FormsProof.taken_split before taken
          obtain ⟨left, right⟩ := actsKept_append (xs := before) ok
          obtain ⟨initial, _, _, typedEarly⟩ := prefix_with_names know h.accepts plain types
            (pre := before) (post := since) listedEarly wf first (points S at_.state)
          refine typed_operands h.laws rest (kept_wf h.laws wf left) right
            (acts_alive h.laws first wf left init) ?_ operands spare v given cut value
          intro u hu cu
          obtain ⟨⟨_, _, follows⟩, named⟩ := typedEarly u hu cu
          have mem := madeAfter_mono before S (List.nil_subset initial) early
          exact ⟨(follows x mem).1.1, fun _ _ => (named trivial).2 x mem⟩
      refine .inr (.inl ⟨whole, typedName g tr ty content type refers ?_⟩)
      unfold State.placesKnown
      rw [known_canon _ _ canon]
      exact known
    · exact .inr (.inr ⟨writes, holder⟩)

end Kernel.DescribeProof.HeldReferences
