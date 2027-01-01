module

public import Whitefoot.DescribeProof.ReferentVersions.SpotsRuns
public import Whitefoot.DescribeProof.HeldReferences.CallCut

/-! # Written parameter contents before the next act -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {id : ActId} {p : SPt} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {g : SourceFn} {body : Body R.BodyTy}

theorem SpotsTyped.written (spots : SpotsTyped R src g body id b)
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (S : RowStart (knownOf R src g) body id (st.applyAll pre) b)
    {v : SValuation} (cover : CoversUnder (R.setting src) (st.applyAll pre) b v)
    (rooted : (st.applyAll pre).formalsRooted = true)
    {r : String} {d : FormalReads} (formal : (st.applyAll pre).formal? r = some d)
    (writes : d.writes ≠ []) {c : Held} (cap : b.capture d = some c)
    {ty : (R.setting src).Ty} (type : ((st.applyAll pre).rootVer r).bind (st.applyAll pre).tyOf = some ty) :
    ReferentThere (R.setting src) b.store ty c := by
  obtain ⟨ver, root, typed⟩ := Option.bind_eq_some_iff.mp type
  have mem := mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of h.laws agree
  cases Option.some.inj (parts.verTy.symm.trans typed)
  obtain ⟨region, member⟩ := List.exists_mem_of_ne_nil _ writes
  obtain ⟨e, he, cat, param, _⟩ := row.written_route h.static hg listed name formal root parts.verTy member parts.held
  have content := (HeldReferences.capture_held cover rooted mem formal).trans cap
  exact spots.there rfl h.laws S cover (transfer_params h.accepts h.reads h.laws listed)
    (fun _ _ f => transfer_versions h.accepts h.reads h.laws listed f)
    (referent_of h hg listed name S) formal parts.entryTy content ⟨e, he, cat, param⟩

section
variable (h : DescribePremises w permits src env start received) (covered : RunsCovered)
  (free : RaceFreeRuns (R.started src start received) env)
  (so : DescribedSoFar (R := R) src env start received m prior)
  (filled : FilledAtSource R src env start received) (ways : KeepsWays R src env start m prior)

include h covered free so filled ways

theorem standing_spots (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (name : p.fn = g.name) (stands : R.Standing src m prior s id p a inputs) :
    SpotsTyped R src g body id a := by
  obtain ⟨old, trace, moved⟩ := stands
  have spots := traced_spots h covered free so filled ways row hg trace (List.suffix_refl _) name
  rcases moved with rfl | ⟨_, _, _, _, _, settle, _⟩
  · exact spots
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨T, u, state, hu, first⟩ := know.covered _ _ _ (traced_run trace)
  obtain ⟨other, also, begins⟩ := traced_start h covered free so trace (List.suffix_refl _) hg name
  have same := row.unique also
  subst other
  exact spots.untouched h state (begins T state) first settle.1 (settle.2.2 T state u hu first)

/-- A call evaluated in place leaves the argument store and the entry store intact. -/
theorem origin_spots (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (name : p.fn = g.name) (origin : Origin R src m prior s id p st a inputs)
    (some_ : ∃ v, inputs v) : SpotsTyped R src g body id a := by
  rcases origin with ⟨_, stands⟩ | ⟨f, rfl, rfl, edge⟩
  · exact standing_spots h covered free so filled ways row hg name stands
  cases edge with
  | point _ _ _ stands => exact standing_spots h covered free so filled ways row hg name stands
  | called q before after info S held args a1 targs own r into state stands taken =>
    obtain ⟨other, also, begins⟩ := standing_start h covered free so stands hg name
    have same := row.unique also
    subst other
    obtain ⟨_, ⟨v, given, cover, _⟩, _⟩ := some_
    have listed := (call_transfer h.accepts h.reads into state).1
    exact spots_prefix (b := a1) (rest := []) h row (begins S state) hg name (by rw [List.append_nil]; exact listed)
      taken (fills_at (filled m prior so) h.accepts h.reads h.laws hg name
        (.standing s f.readAct state stands) listed)
      (standing_spots h covered free so filled ways row hg name stands) v given cover

/-- The enclosing row writes the parameter. Its entry capture still has
typed contents even when the only remaining holder names a child. -/
theorem written_at_prefix (origin : Origin R src m prior s id p st a inputs)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out)
    {v : SValuation} (given : out v) (cover : CoversUnder (R.setting src) (st.applyAll pre) b v)
    (rooted : (st.applyAll pre).formalsRooted = true)
    {r : String} {d : FormalReads} (formal : (st.applyAll pre).formal? r = some d)
    (writes : d.writes ≠ []) {c : Held} (cap : b.capture d = some c)
    {ty : (R.setting src).Ty} (type : ((st.applyAll pre).rootVer r).bind (st.applyAll pre).tyOf = some ty) :
    ReferentThere (R.setting src) b.store ty c := by
  obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free so origin
  have some_ := (unplaced_kept taken ⟨v, given⟩).1
  obtain ⟨other, also, initial⟩ := origin_start h covered free so origin some_ hg name
  have same := row.unique also
  subst other
  have from_ : Kernel.TransferStart R src m prior p st a inputs := by
    rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
    · exact .standing s id state stands
    · exact .inPlace s f edge
  have fills := fills_at (filled m prior so) h.accepts h.reads h.laws hg name from_ listed
  have earlierFills : FillsAt st pre a inputs := by
    intro xs act ys eq
    exact fills xs act (ys ++ post) (by rw [eq, List.append_assoc, List.cons_append])
  have spots := spots_prefix h row initial hg name listed taken earlierFills
    (origin_spots h covered free so filled ways row hg name origin some_) v given cover
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have S := initial.acts h.laws formed.1 (known_along h hg listed name).2 taken ⟨v, given⟩
  exact spots.written h row hg name listed S cover rooted formal writes cap type

theorem written_on_edge {f : Frame SourcePt} {ref ver : String} {path : SPath} {kind : WriteKind}
    (edge : OnEdge R src m prior s f [.through ref path kind ver] st b out)
    {v : SValuation} (given : out v) (cover : CoversUnder (R.setting src) st b v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d)
    (writes : d.writes ≠ []) {c : Held} (cap : b.capture d = some c)
    {ty : (R.setting src).Ty} (type : (st.rootVer r).bind st.tyOf = some ty) :
    ReferentThere (R.setting src) b.store ty c := by
  obtain ⟨T, a, pre, post, inputs, listed, rfl, from_, taken⟩ := edge
  rw [List.append_assoc, List.cons_append, List.nil_append] at listed
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) T a inputs :=
    .inr ⟨f, rfl, rfl, from_⟩
  have ok := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [actsFormed_append, Bool.and_eq_true] at ok
  have write := ok.2
  rw [State.actsFormed, Bool.and_eq_true] at write
  have through := write.1
  simp only [Act.formedIn, Bool.and_eq_true] at through
  exact written_at_prefix h covered free so filled ways origin listed taken given cover
    through.1.2 formal writes cap type

theorem written_at_arguments {f : Frame SourcePt} {q : SPt} {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (at_ : ArgumentsAt R src m prior s f q pre info post st inputs b out)
    {v : SValuation} (given : out v) (cover : CoversUnder (R.setting src) (st.applyAll pre) b v)
    {r : String} {d : FormalReads} (formal : (st.applyAll pre).formal? r = some d)
    (writes : d.writes ≠ []) {c : Held} (cap : b.capture d = some c)
    {ty : (R.setting src).Ty} (type : ((st.applyAll pre).rootVer r).bind (st.applyAll pre).tyOf = some ty) :
    ReferentThere (R.setting src) b.store ty c := by
  obtain ⟨listed, _, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) st (R.reading src m prior s f) inputs :=
    .inl ⟨at_.state, _, at_.traced, .inl rfl⟩
  exact written_at_prefix (post := []) h covered free so filled ways origin
    (by rw [List.append_nil]; exact listed) at_.taken given cover
    (StateProof.CallWrites.call_rooted call) formal writes cap type

end

open DescribeProof.HeldReferences

theorem writes_led_at (covered : RunsCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      ActiveCallTables R src (n :: earlier)) (plain : R.NoEntrySelections src) :
    WritesLed R src env start m prior := by
  intro s f ready ref path what ver st a held edge v given cover valid resolves t one g ty content typed
  obtain ⟨there, paths, authority, _⟩ := edge_write_paths covered formed ways h free so ready
    (waits m prior so) plain edge given cover valid resolves one content typed
  refine ⟨there, paths, ?_⟩
  intro d c base formal cap type
  exact written_on_edge h covered free so (filled_at_source covered formed ways h free waits plain)
    (ways R w permits src env start received h free m prior so) edge given cover formal (authority d formal) cap type

theorem call_led_at (covered : RunsCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      ActiveCallTables R src (n :: earlier)) (plain : R.NoEntrySelections src) :
    CallLed R src env start m prior := by
  intro s f ready q pre info post st inputs b args at_ v given cover y region ref mem passed live t one g ty content typed
  obtain ⟨paths, authority, _⟩ := call_write_cut covered formed ways h free so ready
    (waits m prior so) plain at_ given cover mem passed live one content typed
  refine ⟨paths, ?_⟩
  intro d c base formal cap type
  exact written_at_arguments h covered free so (filled_at_source covered formed ways h free waits plain)
    (ways R w permits src env start received h free m prior so) at_ given cover formal (authority d formal) cap type

end Kernel.ReferentVersions
