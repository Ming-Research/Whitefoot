import Whitefoot.DescribeProof.HeldReferences.Proved
import Whitefoot.DescribeProof.HeldReferences.WritePaths

/-!
# The typed reference just before a write through it
-/

namespace Kernel.DescribeProof.HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {w : Witness R} {permits : HostPermits}
  {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
  {v : SValuation} {ref ver : String} {path : SPath} {what : WriteKind}

/-- A point and an in-place continuation both supply a typed
origin. Propagate it only through the prefix preceding the write. -/
theorem edge_write_cut (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v) :
    HasEntry S ∧ (Act.through ref path what ver).formedIn S = true ∧
      (∃ A, Alive (R.setting src) S v a A) ∧ TypedAt S v a := by
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → TypesStep R src := fun _ => typed_steps know h.accepts
  have returns := return_points h covered formed free so keeps plain types
    (returning_validity h covered formed free so.execution)
  have typed := typesReferents_of covered formed ways R w permits src env start received h free m prior so
    plain.1 plain.2
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := edge_origin env start know h.accepts plain h.validity
    (fun _ _ _ stands U state u hu cv =>
      (standing_points h covered free so know keeps plain types returns stands U state u hu cv).1)
    listed origin
  have entry := transfer_entry know h.accepts (pre := pre) listed
  have ok := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at ok
  have write := ok.2
  rw [List.cons_append, State.actsFormed, Bool.and_eq_true] at write
  obtain ⟨_, _, _, here⟩ := prefix_points know h.accepts plain types (pre := pre) listed wf taken
    (fun u hu cv => ⟨(initial u hu cv).2.1, fun _ => (initial u hu cv).2.2 typed⟩)
  obtain ⟨alive, was⟩ := here v given cover
  exact ⟨entry, write.1, alive, was trivial⟩

/-- A surviving binding of the original capture, possibly distinct
from the parameter that supplied it. -/
def CaptureHolder {σ : StateSetting} (T : State σ) (u : SValuation) (b : ArrivalAt σ) (d : FormalReads) : Prop :=
  ∃ r ver p, (r, ver) ∈ T.roots ∧ b.place r = some p ∧ σ.refValid b.history p.root = true ∧
    T.placesKnown ver = true ∧ T.tyOf ver = T.tyOf (entryVerName d.parameter) ∧
    contentIn (evalAll σ u T) ver = contentIn (evalAll σ u T) d.capture

theorem capture_from_holder {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    (laws : StateLaws σ) (entry : HasEntry T) (cover : CoversUnder σ T b u)
    (was : TypedAt T u b) (rooted : T.formalsRooted = true)
    {root : String} {d : FormalReads} (formal : T.formal? root = some d)
    (holder : CaptureHolder T u b d) {c : Held} {base : σ.Ty} (cap : b.capture d = some c)
    (type : (T.rootVer root).bind T.tyOf = some base) : ReferentThere σ b.store base c := by
  obtain ⟨ver, hr, ht⟩ := Option.bind_eq_some_iff.mp type
  obtain ⟨wf, sig, hf, nodes, known⟩ := entry
  have ref := (capture_types_of_entry laws hf wf cover nodes known root ver d base hr formal ht).2
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.mp ref
  obtain ⟨r, k, p, mem, place, valid, places, same, content⟩ := holder
  have actual := capture_held cover rooted (StateProof.mem_of_lookup _ hr) formal
  exact was r k p c tr base mem place valid (content.trans (actual.trans cap)) (same.trans typed) refers places

/-- For a projection through a copy, the path to the selected part
can be recovered before proving occupancy of the complete parent. -/
def ProjectedPaths {σ : StateSetting} (T : State σ) (u : SValuation) (b : ArrivalAt σ) (t : RefTarget)
    (g : Held) (ty : σ.Ty) : Prop :=
  ∀ d, T.formal? t.root = some d → d.writes ≠ [] → t.path ≠ [] →
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    (CaptureHolder T u b d → ∀ c base, b.capture d = some c →
      (T.rootVer t.root).bind T.tyOf = some base → ReferentThere σ b.store base c)

theorem projected_at_cut {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (cover : CoversUnder σ T b u) (al : Alive σ T u b A)
    (settled : Settled σ T u b.store A t g ty) (rooted : T.formalsRooted = true) :
    HasEntry T → TypedAt T u b → ProjectedPaths T u b t g ty := by
  intro entry was d formal writes ne
  exact ⟨projected_copy_paths laws cover al settled formal rooted writes ne,
    fun holder _ _ cap type => capture_from_holder laws entry cover was rooted formal holder cap type⟩

/-- The target uses the whole original cell. Its holder may now have
another version and its current binding need not be valid. -/
def WholeCopy {σ : StateSetting} (T : State σ) (b : ArrivalAt σ) (d : FormalReads)
    (t : RefTarget) (g : Held) (ty : σ.Ty) : Prop :=
  t.path = [] ∧ ((d.mode = none ∧ t.capture = .plain) ∨ CopiedRun T b d t.root g ty)

/-- Both kinds of write supply a selected target and the physical
places it reaches. The proof below uses neither result values nor
any evidence of a successful store update. -/
theorem paths_from_target {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (entry : HasEntry T) (cover : CoversUnder σ T b u)
    (al : Alive σ T u b A) (was : TypedAt T u b) (target : targetAt σ T u b.store t g ty = true)
    (spots : ∀ x ∈ g.typedPlaces ty, Reached σ b.store A x.1 x.2 ∨
      (Wordlike σ b.store A x.1 ∧ ReadOnly T t.root))
    (ordinary : t.entriesLength = false) (rooted : T.formalsRooted = true)
    (casesAt : ∀ d, T.formal? t.root = some d → ¬ EmptyCapture b d →
      (d.writes ≠ [] ∧ formalValid T b t.root = true ∧ T.passedKept t.root = true) ∨
      (WholeCopy T b d t g ty ∧ ReferentThere σ b.store ty g) ∨
      (d.writes ≠ [] ∧ t.path ≠ [] ∧ ProjectedPaths T u b t g ty ∧ CaptureHolder T u b d)) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    ∀ d c base, T.formal? t.root = some d → b.capture d = some c →
      (T.rootVer t.root).bind T.tyOf = some base → ReferentThere σ b.store base c := by
  by_cases formal : T.formal? t.root = none
  · refine ⟨ordinary_from_target laws cover al target spots formal ordinary, ?_⟩
    intro d c base found
    rw [formal] at found
    cases found
  · obtain ⟨d, formal⟩ := Option.ne_none_iff_exists'.mp formal
    suffices localPaths :
        (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
        ∀ c base, b.capture d = some c → (T.rootVer t.root).bind T.tyOf = some base →
          ReferentThere σ b.store base c by
      refine ⟨localPaths.1, ?_⟩
      intro other c base found
      obtain rfl := Option.some.inj (formal.symm.trans found)
      exact localPaths.2 c base
    by_cases vacant : EmptyCapture b d
    · exact empty_capture_paths laws cover rooted target ordinary formal vacant
    rcases casesAt d formal vacant with ⟨writes, live, kept⟩ | ⟨⟨empty, copy⟩, there⟩ |
        ⟨writes, ne, projected, holder⟩
    · exact formal_from_target laws entry.1 cover al (entry.params laws cover) was
        target spots formal writes live kept ordinary
    · rcases copy with ⟨mode, plain⟩ | run
      · exact whole_copy_paths laws cover rooted target formal mode ordinary empty plain there
      · exact copied_run_paths laws cover rooted formal run there
    · obtain ⟨paths, typed⟩ := projected d formal writes ne
      exact ⟨paths, typed holder⟩

/-- The referent is typed independently of the current parameter binding.
A whole copy uses that referent directly. A projection can use a
surviving binding of its parent before the write executes. -/
theorem edge_write_paths (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v)
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves (R.setting src) S v a ref)
    {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    {g : Held} {ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v S) (S.canon ref) = some g)
    (typed : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty) :
    ReferentThere (R.setting src) a.store ty g ∧
    (S.holdersOf ref ≠ [] → ProjectedPaths S v a t g ty) ∧
    ((∀ d, S.formal? t.root = some d → ¬ EmptyCapture a d →
        (d.writes ≠ [] ∧ formalValid S a t.root = true ∧ S.passedKept t.root = true) ∨ WholeCopy S a d t g ty ∨
        (d.writes ≠ [] ∧ t.path ≠ [] ∧ S.holdersOf ref ≠ [] ∧ CaptureHolder S v a d)) →
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root,
        LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
      ∀ d c base, S.formal? t.root = some d → a.capture d = some c →
        (S.rootVer t.root).bind S.tyOf = some base → ReferentThere (R.setting src) a.store base c) := by
  obtain ⟨entry, write, ⟨A, al⟩, was⟩ := edge_write_cut covered formed ways h free so plain edge given cover
  have ordinary := through_ordinary write one
  simp only [Act.formedIn, Bool.and_eq_true] at write
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have there := used_there h.laws entry.1 cover al was valid resolves write.2 content type refers
  have projected : S.holdersOf ref ≠ [] → ProjectedPaths S v a t g ty := by
    intro heldRef
    have tracked := tracked_ref h.laws entry.1 cover al (referenceValid_held valid heldRef) heldRef
    have canon := StateProof.Growing.canon_of_has entry.1 (StateProof.has_of_tyOf type)
    obtain ⟨tg, only, settled⟩ := tracked_name canon tracked content type refers write.2
    obtain rfl := (List.cons.inj (only.symm.trans one)).1
    exact projected_at_cut h.laws cover al settled write.1.2 entry was
  refine ⟨there, projected, ?_⟩
  obtain ⟨target, spots⟩ := write_target h.laws entry.1 cover al valid resolves write.2 one content typed
  intro casesAt
  apply paths_from_target h.laws entry cover al was target spots ordinary write.1.2
  intro d formal nonempty
  rcases casesAt d formal nonempty with retained | whole | ⟨writes, ne, heldRef, holder⟩
  · exact .inl retained
  · exact .inr (.inl ⟨whole, there⟩)
  · exact .inr (.inr ⟨writes, ne, projected heldRef, holder⟩)

end Kernel.DescribeProof.HeldReferences
