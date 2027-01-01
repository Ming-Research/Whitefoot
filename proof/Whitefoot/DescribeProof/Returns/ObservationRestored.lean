module

public import Whitefoot.DescribeProof.Returns.ObservationHistory

/-!
# From entry to the current call's restored store

The current call supplies its list of places and the frame around
them. No fact about the symbolic result of this call is needed.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites ReferentVersions RootsMade CallWriteApart

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)
  (h : DescribePremises w permits src env start received)
  (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
  (so : DescribedSoFar (R := R) src env start received m prior)
  {g : SourceFn} {body : Body R.BodyTy} {v : SValuation}

include h covered free so in
theorem auxiliary_at_arguments (hg : g ∈ (R.source src).fns) (name : (SPt.of b.g.point).fn = g.name)
    (row : FnRow R w src g body) (targets : EarlierTargets R src g body)
    (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v) :
    EntryTypes (R.cells src) b.a1.entry body b.g.readAct ∧ Physical R src g body b.g.readAct b.a1 ∧
      AtFormals b.state v (Auxiliary R src body b.g.readAct b.a1.entry b.a1) := by
  have earlier := soFar_before so b.row.before
  obtain ⟨other, otherRow, begins⟩ := traced_start h covered free earlier b.at_.traced (List.suffix_refl _) hg name
  have eq := row.unique otherRow
  subst other
  have S := begins _ b.at_.state
  have full : (SPt.of b.g.point, some b.st, b.before ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    simpa using (call_formed h.accepts h.reads b.at_.into b.at_.state).2
  have types := traced_entry_types h covered free earlier b.at_.traced (List.suffix_refl _) hg name row
  have past := traced_auxiliary h covered free earlier row hg targets b.at_.traced (List.suffix_refl _) name _ b.at_.state
  have old := fun x hx raw => (past x hx raw).1
  have entry := (unplaced_kept b.at_.taken ⟨v, given⟩).2.1
  rw [entry]
  exact ⟨types, physical_prefix h row S types hg name full b.at_.taken old v given cover,
    auxiliary_prefix h row S types rfl hg name full b.at_.taken old (fun x hx raw => (past x hx raw).2) v given cover⟩

include h covered free so in
theorem restored_parents (frames : FramesAgree) (reach : ParametersReachStorage)
    {a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {atEnd : Machine SourcePt}
    (taken : TakenAfter R src (m :: prior) b.s b.made b.earlier b.g b.store b.events b.control
      (callPlaces (R.setting src) b.state b.info v b.a1.store) b.a1 a2 params atEnd)
    (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    (S : ReferentVersions.RowStart (knownOf R src g) body b.g.readAct b.state b.a1)
    (selected : RowsSelected (R.setting src) b.state body.row)
    {r : String} {d : FormalReads} {base c z : Place}
    (formal : b.state.formal? r = some d)
    (listed : (r, z) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store)
    (root : z.root = base.root) (below : base.covers c = true)
    (safe : ParentSafe b.a1.entry b.g.readAct body c)
    (parents : ParentsAt (knownOf R src g) b.a1.entry b.a1.store b.g.readAct c) :
    ParentsAt (knownOf R src g) b.a1.entry a2.store b.g.readAct c := by
  have change : Changed (fun q => ∃ x, (x, q) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store)
      b.a1.store a2.store := by
    refine ⟨fun y off => taken.outside y fun x hx => Bool.eq_false_iff.mp (off x.2 ⟨x.1, hx⟩), ?_⟩
    rintro q ⟨x, mem⟩ y above ne none_
    exact ancestors_agg (taken.around (x, q) mem) above ne fun u hu => none_ u ⟨x, hu⟩
  apply parents.change change
  rintro y ⟨x, mem⟩
  cases dest : b.state.formal? x with
  | some target =>
    obtain ⟨e, he, cat, _, under⟩ := b.observation_writer h covered free so frames reach given cover S selected mem dest
    exact safe e he cat y under
  | none =>
    obtain ⟨ver, p, member, _, placed, eq⟩ := place_root h.laws cover mem
    obtain ⟨old, q, original, _, saved, same⟩ := place_root h.laws cover listed
    have wf := S.wf.wellFormed
    have off := S.separate.roots x ⟨ver, member⟩ ((Iterations.formal?_known wf x).symm.trans dest)
      p placed r ⟨old, original⟩ (Option.isSome_iff_exists.mpr ⟨d, (Iterations.formal?_known wf r).symm.trans formal⟩)
      q saved
    refine Bool.eq_false_iff.mpr fun hit => off ?_
    exact eq.symm.trans ((ov_covers_iff.mp hit).1.symm.trans
      ((ov_covers_iff.mp below).1.trans (root.symm.trans same)))

end Kernel.DescribeProof.Returns.ObservationCall
