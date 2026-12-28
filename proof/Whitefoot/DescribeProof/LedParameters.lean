import Whitefoot.DescribeProof.KnownReferents.Proved
import Whitefoot.DescribeProof.LedCaptures

/-!
# The reference behind a direct use of a parameter (part L8, #2191)

The source may have reached the referent by a local copy. Find the
parameter at the root of the chain and use its entry binding at the
actual cut. No other parameter needs to have kept its binding.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Extend DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting}

/-- The two nodes of a fixed reference suffice for the fuel of
`placesKnown`. -/
theorem fixed_places {F : KnownReferents.Fixes} {st : State σ} {ver root : String}
    (wf : WF st) (held : KnownReferents.Holds F st ver root) : st.placesKnown ver = true := by
  obtain ⟨x, t, ty, one, two, _⟩ := held
  have length := two_le_length (node?_mem one).1 (node?_mem two).1 (by
    intro eq
    cases eq)
  obtain ⟨k, size⟩ : ∃ k, st.nodes.length = k + 2 := ⟨st.nodes.length - 2, by omega⟩
  unfold State.placesKnown
  rw [size, State.targetsKnown, node_alias wf one, one]
  change st.targetsKnown (k + 1) x = true
  rw [State.targetsKnown, node_alias wf two, two]
  rfl

/-- A parameter that the source fixes anywhere is fixed at the
position from which this transfer starts. -/
theorem fixed_at {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound}
    (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {x : String} (param : x ∈ f.params) (points : Points f x (referentName x)) (pos : SPos) :
    referentAt f pos x = some (referentName x) := by
  have member := (Points.param reads hf points param).1
  have mem : (x, referentName x) ∈ staticRefs f pos :=
    List.mem_append_left _ (List.mem_map.2 ⟨x, member, rfl⟩)
  obtain ⟨r, hit⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem mem)
  have stable := points.stable
  unfold Stable at stable
  rw [RootTypes.static_name hit] at hit
  simp [referentAt, referentPlaceAt, referentWithin, stable, hit, guard]

/-- The source equations and the transfer prefix give the type at
either start. The store supplies the contents at that same prefix. -/
theorem capture_on_transfer {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (fn : p.fn = f.name) {v : SValuation} {a : ArrivalAt (R.setting src)}
    (covers : CoversUnder (R.setting src) (st.applyAll pre) a v) (types : TypesAt (st.applyAll pre) v a)
    {root ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? root = some d) (at_ : (st.applyAll pre).rootVer root = some ver)
    (typed : (st.applyAll pre).tyOf ver = some ty) (valid : formalValid (st.applyAll pre) a root = true)
    (direct : ∃ r, Points f r root) :
    a.capture d = contentIn (evalAll (R.setting src) v (st.applyAll pre)) d.capture ∧
      ∀ h, a.capture d = some h → ReferentThere (R.setting src) a.store ty h := by
  have sound := source_sound accepts reads laws
  obtain ⟨wf, good⟩ := good_along (G := sourceFixes (R.stateParams src)) accepts reads laws sound
    (source_walks R src accepts reads laws) hf p st _ pre post transfer fn rfl
  have member := formal
  rw [formal_known wf, good.known] at member
  have descriptor := mem_of_lookup _ member
  obtain ⟨r, refers⟩ := direct
  have passed := (sound f hf).passes r root d refers descriptor
  obtain ⟨param, point⟩ : d.parameter ∈ f.params ∧ Points f d.parameter (referentName d.parameter) := passed
  have fixed := fixed_at reads hf param point p.pos
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  have name : root = referentName d.parameter :=
    (known_param reads hf entry (RootTypes.entry_formed placed entry) (root, d) descriptor).2
  have exactRoot : referentAt f p.pos d.parameter = some root := by rw [name, fixed]
  have knows := known R src accepts reads laws f hf p st _ pre post transfer fn rfl
  have kept := parameter_kept knows (good.passed _ passed) formal exactRoot
  have places := fixed_places wf (good.held d.parameter (referentName d.parameter) _ point kept).2
  have ordinary : (st.applyAll pre).formal? d.parameter = none := by
    rw [formal_known wf, good.known]
    cases hit : (sourceFixes (R.stateParams src) f).known.lookup d.parameter with
    | none => rfl
    | some other => exact absurd ((sound f hf).whole _ passed) ((sound f hf).apart _ (mem_of_lookup _ hit))
  obtain ⟨rootTy, pageTy, pages, given⟩ := reads.types.expressions f hf
  have equations := roots R src accepts reads laws f hf rootTy pageTy pages given p st _ pre post transfer fn rfl
  exact capture_at laws covers ordinary equations types formal at_ typed valid
    (List.mem_append_left _ param) (.inl name) kept places


/-- Different versions of a parameter's referent still have the same
type and descriptor at any two cuts of a transfer. -/
theorem same_parameter {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (roots : SourceRootsTyped) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {pre post done rest : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (fn : p.fn = f.name) (split : pre ++ post = done ++ rest)
    {root ver old : String} {d : FormalReads}
    (formal : (st.applyAll pre).formal? root = some d) (at_ : (st.applyAll pre).rootVer root = some ver)
    (before : (st.applyAll done).rootVer root = some old) :
    (st.applyAll done).formal? root = some d ∧
    (st.applyAll done).tyOf old = (st.applyAll pre).tyOf ver := by
  have along := good_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p st (pre ++ post)
  obtain ⟨wf, good⟩ := along pre post transfer fn rfl
  obtain ⟨wf', good'⟩ := along done rest transfer fn split
  rw [formal_known wf, good.known] at formal
  refine ⟨by rw [formal_known wf', good'.known, formal], ?_⟩
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨param, name⟩ := known_param reads hf entry (RootTypes.entry_formed placed entry)
    (root, d) (mem_of_lookup _ formal)
  have binding : d.parameter ∈ bindingRoots f := List.mem_append_left _ param
  obtain ⟨rootTy, pageTy, pages, given⟩ := reads.types.expressions f hf
  have equations := roots R src accepts reads laws f hf rootTy pageTy pages given p st (pre ++ post)
  exact ((equations done rest transfer fn split).referents _ binding root (.inl name) old before).trans
    ((equations pre post transfer fn rfl).referents _ binding root (.inl name) ver at_).symm

end Kernel.LedAlike
