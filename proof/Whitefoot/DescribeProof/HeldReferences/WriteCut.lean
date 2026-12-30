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

/-- A saved single-place parameter needs no validity test on its
present holder. For a whole copy the referent also types the capture.
For a proper path the alignment gives the path to each selected slot. -/
theorem settled_copy_paths {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (settled : Settled σ S v a.store A t h ty)
    {d : FormalReads} (formal : S.formal? t.root = some d) (mode : d.mode = none)
    (rooted : S.formalsRooted = true)
    (writes : d.writes ≠ []) (kind : t.path ≠ [] ∨ t.capture = .plain)
    (there : ReferentThere σ a.store ty h) :
    (∀ x ∈ h.typedPlaces ty, ∃ y ∈ rootPlaces S a t.root, LedFrom σ a.store y.1 y.2 x.1 x.2) ∧
    (t.path = [] → ∀ c base, a.capture d = some c → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base c) := by
  by_cases empty : t.path = []
  · obtain ⟨paths, typed⟩ := whole_copy_paths laws cover rooted settled.at_ formal mode
      settled.fixed.noLength empty (kind.resolve_left (fun ne => ne empty)) there
    exact ⟨paths, fun _ => typed⟩
  · exact ⟨projected_copy_paths laws cover al settled formal mode rooted writes empty,
      fun e => False.elim (empty e)⟩

/-- The target uses the whole original cell. Its holder may now have
another version and its current binding need not be valid. -/
def WholeCopy (d : FormalReads) (t : RefTarget) : Prop :=
  d.mode = none ∧ t.path = [] ∧ t.capture = .plain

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
    (casesAt : ∀ d, T.formal? t.root = some d →
      (d.writes ≠ [] ∧ formalValid T b t.root = true ∧ T.passedKept t.root = true) ∨
      (WholeCopy d t ∧ ReferentThere σ b.store ty g)) :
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
    rcases casesAt d formal with ⟨writes, live, kept⟩ | ⟨⟨mode, empty, plain⟩, there⟩
    · exact formal_from_target laws entry.1 cover al (entry.params laws cover) was
        target spots formal writes live kept ordinary
    · exact whole_copy_paths laws cover rooted target formal mode ordinary empty plain there

/-- The referent is typed independently of the current parameter binding.
A whole copy uses that referent directly. Other formal paths still
use the retained entry binding. Neither case takes the write's execution. -/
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
    (S.holdersOf ref ≠ [] → ProjectedPaths S a t g ty) ∧
    ((∀ d, S.formal? t.root = some d →
        (d.writes ≠ [] ∧ formalValid S a t.root = true ∧ S.passedKept t.root = true) ∨ WholeCopy d t) →
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root,
        LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
      ∀ d c base, S.formal? t.root = some d → a.capture d = some c →
        (S.rootVer t.root).bind S.tyOf = some base → ReferentThere (R.setting src) a.store base c) := by
  obtain ⟨entry, write, ⟨A, al⟩, was⟩ := edge_write_cut covered formed ways h free so plain edge given cover
  have ordinary := through_ordinary write one
  simp only [Act.formedIn, Bool.and_eq_true] at write
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have there := used_there h.laws entry.1 cover al was valid resolves write.2 content type refers
  refine ⟨there, ?_, ?_⟩
  · intro heldRef
    have tracked := tracked_ref h.laws entry.1 cover al (referenceValid_held valid heldRef) heldRef
    have canon := StateProof.Growing.canon_of_has entry.1 (StateProof.has_of_tyOf type)
    obtain ⟨tg, only, settled⟩ := tracked_name canon tracked content type refers write.2
    obtain rfl := (List.cons.inj (only.symm.trans one)).1
    exact projected_at_cut h.laws cover al settled write.1.2
  obtain ⟨target, spots⟩ := write_target h.laws entry.1 cover al valid resolves write.2 one content typed
  intro casesAt
  exact paths_from_target h.laws entry cover al was target spots ordinary write.1.2 fun d formal =>
    (casesAt d formal).imp_right fun whole => ⟨whole, there⟩

end Kernel.DescribeProof.HeldReferences
