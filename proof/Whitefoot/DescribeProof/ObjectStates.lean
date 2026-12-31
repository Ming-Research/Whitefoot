module

public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.OwnWriteTyped
public import Whitefoot.DescribeProof.CreatedStates
public import Whitefoot.DescribeProof.EdgeLeaves
public import Whitefoot.DescribeProof.SuppliedEntry

/-!
# The unheld states in the description of a run (#2011)

The induction in `piecesDescribe` supplies the description at earlier machines,
which says what the newest step did to the shared objects (`objectStep`);
`ObjectPrefix.objects_prefix` carries their states over it. At completion the
statement that waited fixes which type was checked. A created object's type
agrees by the recorded creation, and a brought object's by the agreement at
waits [SHARE-1, SHARE-2].
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.ObjectStates

open Others ObjectsMade GuardedStates EndedStates ObjectPrefix

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt} {prior : List (Machine SourcePt)}
  {o : ObjId} {ty : (R.setting src).Ty} {own : R.BodyTy}

/-- The type of a creation agrees with the one type at a beginning in
the same execution. The beginning cannot predate creation. -/
theorem creation_type (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    {n n' : Machine SourcePt} {later : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (sub : (n' :: n :: later) <:+ (m :: prior)) (birth : Birth R src env n n' s f o)
    {acts : List (Act (R.setting src))} {x : String} {st : State (R.setting src)}
    (listed : (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects) (at_ : R.stateAt src (SPt.of f.point) = some st)
    (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty)
    {a : Machine SourcePt} {earlier : List (Machine SourcePt)} (within : (a :: earlier) <:+ (m :: prior))
    (one : OneType w src env start received a o own) : R.ownType src ty = some own := by
  have before := (List.suffix_cons _ _).trans sub
  have ex0 := execution_suffix _ n later ex before
  have ex1 := execution_suffix _ a earlier ex within
  have le : later.length < earlier.length := by
    apply Classical.byContradiction
    intro no
    have path := reaches_between later n ex0
      (List.suffix_of_suffix_length_le within before (by simp only [List.length_cons]; omega))
    exact stays path (OtherStep.Inv.path (newest_reached ex1) (OtherStep.Inv.start _)) one.there birth.absent
  have path := reaches_between earlier a ex1
    (List.suffix_of_suffix_length_le sub within (by simp only [List.length_cons]; omega))
  have ran := h.earlier ex (List.suffix_of_suffix_length_le before (List.suffix_cons _ _) (by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega))
  obtain ⟨z, store, evs, k, walk, v, d, next, run, row, id⟩ := birth.row ran
  obtain ⟨g, j, b, node, y, from_, t, point, body, atNode, last, _⟩ :=
    source_creation_at ran.source s z f store evs k walk v d next run row
      (h.creationSites.source n s z f store evs k walk v d next run row acts x listed)
  have step := (stepBy_started (R.started src start received) env n s).trans birth.step
  obtain rfl := one.one t (.inr ⟨n, n', s, z, f, store, evs, k, walk, v, d, next, run, row,
    NodeMap.creationType_of_share point body atNode last k, id, step, path⟩)
  exact h.created f.point acts x st g j b node listed at_ point body atNode ty y from_ _ type last

/-- At a non-exchange declaration the substituted context contributes
every invariant of an owned argument to the entry requirements. -/
theorem supplied_requirements {σ : StateSetting} {sig : EntrySig σ} {x : String} {t : σ.Ty}
    (ordinary : sig.ctx.exchange = false) (param : (x, t) ∈ sig.ctx.params) :
    ∀ c ∈ σ.carries t, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx := by
  intro c carried
  unfold invariantPositions
  simp only [ordinary, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, t), param,
    List.mem_map.mpr ⟨c, List.mem_append_left _ carried, rfl⟩⟩)

/-- Local theorem to be supplied by #2356. The proof uses descriptions
only up to the machine that executed the creation. -/
def SuppliedBirthsMeet (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m' m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ {w : Witness R} {permits : HostPermits} {s f o}, Birth R src env m m' s f o →
    LandsAt w permits src env start received m' → StepStaysCovered →
    DescribedSoFar (R := R) src env start received m prior →
    LibraryEntered R src env start m prior →
    R.Described src env start (m :: prior) → ExpressionsTake R src env start m prior →
    ∀ {ty own}, R.SuppliedShare src m s f o ty own → R.StateMeets src m' o ty

/-- What the last step did to the shared objects, from the description of the
machine before it. -/
theorem objectStep (h : LandsAt w permits src env start received m') (covered : StepStaysCovered)
    (entered : LibraryEntered R src env start m prior)
    (expressions : ExpressionsTake R src env start m prior)
    (supplied : SuppliedBirthsMeet R src env start received m' m prior)
    (so : DescribedSoFar (R := R) src env start received m' (m :: prior)) : ObjectStep R src env m' m prior := by
  obtain ⟨⟨_, step⟩, ex⟩ := execution_tail so.execution
  have before := soFar_before so (List.suffix_refl _)
  have described := so.before _ (List.suffix_refl _)
  have ran := h.from_ (newest_reached ex) step
  refine ⟨(edge_leaves h so.execution).objects, fun o y mem held unheld => ?_,
    fun s f o birth acts x st ty listed at_ type => ?_, fun o p acts x st ty own created listed at_ type as_ => ?_,
    fun _ _ _ birth _ _ created => supplied birth h covered before entered described expressions created⟩
  · exact handed_back h covered before described step mem held unheld
  · exact birth.meets h covered before described expressions listed at_ type
  · obtain ⟨n, n', later, s, f, shorter, birth, rfl⟩ := birth_of created
    rintro a earlier t g _ _ _ _ _ _ within ⟨_, _, _, _, _, _, look, _, mode, frames, _⟩ bound edge atomic
    obtain ⟨i, _, _, _, _, named, sub', one, mapped, _⟩ := GuardedStates.begun_type
      ((ran.toLandsAt).suffix ex within) covered (soFar_before so within)
      look mode frames edge atomic
    obtain rfl := bound_unique named bound
    have eq := creation_type ran.toLandsAt ex shorter birth listed at_ type (sub'.trans ((List.suffix_cons _ _).trans within)) one
    exact mapped.trans (eq.symm.trans as_)

end DescribeProof.ObjectStates

open DescribeProof.ObjectStates DescribeProof.ObjectPrefix in
/-- The object part of the description follows from the expression and write
parts of the row proof. The description of every earlier machine is available
even when the strand has pending work after the creating row. -/
theorem objectStatesKept_of_parts (ways : WaysKept) (references : ReferencesSelect)
    (referents : ReferentsTyped) (alike : ReferentsLedAlike) (keys : RootKeysKept)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : WrittenPlacesLed)
    (expressions : ExpressionsTakeActs) (passes : RowsPassArguments) (apart : EntryArgumentsApart)
    (supplied : ∀ R src env start received m' m prior,
      DescribeProof.ObjectStates.SuppliedBirthsMeet R src env start received m' m prior) : ObjectStatesKept := by
  intro covered formed typed others rows R w permits src env start received h free m prior so
  have ways := ways covered formed typed
  have writes := writesTakeActs covered formed ways references others frames reach led
  have keys := keys covered formed typed ways references referentsKnown
  have values := expressions covered formed typed ways references referents referentsKnown alike keys writes others
  refine objects_prefix h.types so.execution (fun n rest eq => ?_) (fun n rest eq => ?_)
  · subst eq
    exact (so.before _ (List.suffix_refl _)).2
  · subst eq
    have before := DescribeProof.soFar_before so (List.suffix_refl _)
    have entered := libraryEntered passes apart covered formed typed others rows ways
      references R w permits src env start received h free _ _ before
    exact objectStep (h.runsAt free (DescribeProof.newest_reached so.execution)).toLandsAt covered entered
      (values R w permits src env start received h free _ _ before) (supplied _ _ _ _ _ _ _ _) so

end Kernel
