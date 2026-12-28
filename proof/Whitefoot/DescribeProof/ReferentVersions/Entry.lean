import Whitefoot.ReferentVersions
import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.DescribeProof.EntryWay
import Whitefoot.DescribeProof.Expressions.LedPlaces
import Whitefoot.StateProof.Header.Iterations

/-!
# Reading parameter versions at entry (#2199)

The snapshot clause of formal agreement is independent of the observations
of the contract. It types the current version as long as the root keeps its
entry version. For a projected range we use the type of each captured element.
-/

namespace Kernel

open StateProof

variable {σ : StateSetting} {fixed : String → Prop} {st : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- The version of the root an act to come names has its type. For a measure below
a parameter's referent, `uses` says that the parameter is valid and never assigned. -/
theorem ReferentVersionsAt.rootTyped {later : List (Act σ)}
    (atCut : ReferentVersionsAt fixed st v a later) (uses : ParametersValidAt fixed st a later)
    (covers : CoversUnder σ st a v) {act : Act σ} (mem : act ∈ later) {r : String} {path : SPath}
    (place : act.place? = some ⟨.root r, path⟩) : VersionTyped st v r :=
  FormsProof.read_version_typed covers fun d formal ver ty =>
    atCut.bases r (uses.uses act mem r path place (by rw [formal]; rfl)) (uses.valid act mem r path place) d ver ty formal

/-- The version of the root below which an act through a reference goes has its type. -/
theorem TargetVersionsAt.rootTyped {later : List (Act σ)}
    (atCut : TargetVersionsAt (fun _ => True) st v later) (covers : CoversUnder σ st a v)
    {act : Act σ} (mem : act ∈ later) {ref : String} {path : SPath} (place : act.place? = some ⟨.through ref, path⟩)
    {t : RefTarget} (target : t ∈ st.targetsOf st.nodes.length ref)
    (selected : t.selected v (evalAll σ v st) = true) : VersionTyped st v t.root :=
  FormsProof.read_version_typed covers fun _ formal _ _ root type =>
    atCut.typed mem place target selected trivial formal root type

/-- An indirect formation or write continues below the selected element
of a formal range. Its current version supplies the child and its type,
even if no remaining act mentions the root directly. -/
theorem TargetVersionsAt.through_element {claimed : String → Prop} {later : List (Act σ)}
    (cut : TargetVersionsAt claimed st v later) {act : Act σ} (mem : act ∈ later)
    {ref i : String} {rest : SPath} (place : act.place? = some ⟨.through ref, .index i :: rest⟩)
    (more : rest ≠ []) {t : RefTarget} (target : t ∈ st.targetsOf st.nodes.length ref)
    (selected : t.selected v (evalAll σ v st) = true)
    {d : FormalReads} {m : RangeMode} (formal : st.formal? t.root = some d)
    (below : claimed t.root) (mode : d.mode = some m) (run : t.capture = .formal m)
    {b : RunBase} {es ks : List Place} (cap : contentIn (evalAll σ v st) d.capture = some (.range b es ks))
    {j : Nat} {p : Place} (picked : es[j]? = some p)
    {ver : String} {ty : σ.Ty} (root : st.rootVer t.root = some ver) (type : st.tyOf ver = some ty) :
    ∃ w x el, contentValue (evalAll σ v st) ver = some w ∧ w.at? [j] = some x ∧
      σ.element ty = some el ∧ σ.typed x el = true := by
  have base := cut.typed mem place target selected below formal root type
  rw [Iterations.projection_mode formal, mode] at base
  obtain ⟨el, w, element, value, typed⟩ := base
  have full := cut.elements act mem ref _ place t target selected below i rest (by rw [run]; rfl) more
    d formal (by rw [mode]; rfl) b es ks cap j p picked ver w root value
  obtain ⟨x, child⟩ := Option.isSome_iff_exists.mp full
  exact ⟨w, x, el, value, child, element, typed _ _ child⟩

/-- The holder read and the formation at its destination both need the
parameter. Use the same pending formation at both cuts. A guard supplies
empty event prefixes, a row supplies its records up to each cut. -/
theorem FrameParametersValid.formBoth {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (valid : FrameParametersValid R src m prior s f)
    {rd : ActReads (R.setting src)} {name p fuel steps q r path ty extent later st a held b out v acc acc'}
    (place : placeActs rd name fuel p = some (steps, q))
    (row : InRow R src m prior s f acc (steps ++ .form name r path ty extent :: later) st a held)
    (taken : ActsTaken (R.setting src) st steps a b held out)
    (after : ValidWith m s f.readAct acc' (st.applyAll steps) b)
    (given : out v) (covers : CoversUnder (R.setting src) (st.applyAll steps) b v) :
    formalValid st a r = true ∧ formalValid (st.applyAll steps) b r = true := by
  obtain ⟨⟨u, holds, covered⟩, _⟩ := FormsProof.acts_back taken ⟨v, given, covers⟩
  have start := valid.atCut row holds covered
  have last : InRow R src m prior s f acc' (.form name r path ty extent :: later) (st.applyAll steps) b out := by
    refine ⟨DescribeProof.onEdge_after row.1 taken, after, fun _ _ _ x => ?_⟩
    rw [FormsProof.places_stay taken (DescribeProof.Formed.place_rootless place) ⟨v, given, covers⟩]
    exact row.2.2 u holds covered x
  exact ⟨start.form (List.mem_append_right _ List.mem_cons_self),
    (valid.atCut last given covers).form List.mem_cons_self⟩

namespace ReferentVersions

/-- A captured element has a value, even if its type and the length
of the run are the only information available to the caller. -/
def FilledSlots (h : Held) (x : Option Owned) : Prop :=
  ∀ b es ks, h = .range b es ks → ∀ (i : Nat) p, es[i]? = some p →
    ∀ w, x = some w → (w.at? [i]).isSome = true

theorem filled_capture {s : Store} {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (hc : captureTyped σ ty mode s p h = true) : FilledSlots h (captureContents s h) := by
  intro b es ks eq i q slot w val
  subst h
  change some (projectRange s es) = some w at val
  cases val
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at hc
  obtain ⟨_, _, _, each⟩ := hc
  obtain ⟨_, _, hw, _⟩ := each q (List.mem_of_getElem? slot)
  rw [projectRange_get, slot]
  change (ownedAt s q).isSome = true
  rw [hw]
  rfl

/-- The binding itself is an ordinary root with an entry version. Its
current value need not still be the one captured on entry. -/
def ParameterRoot (st : State σ) (d : FormalReads) : Prop :=
  (∃ ver, (d.parameter, ver) ∈ st.roots) ∧ st.formal? d.parameter = none

theorem captured {r ver : String} {d : FormalReads} {h : Held} (laws : StateLaws σ)
    (cover : CoversUnder σ st a v) (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (param : ParameterRoot st d) (cap : contentIn (evalAll σ v st) d.capture = some h) :
    a.capture d = some h := by
  obtain ⟨_, _, agreement⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agreement
  obtain ⟨⟨_, mem⟩, plain⟩ := param
  have same := Iterations.entry_held cover mem plain (Iterations.has_of_content parts.parameter)
  exact same.symm.trans (parts.parameter.trans (parts.capture.symm.trans cap))

theorem capture_content {s : Store} {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (hc : captureTyped σ ty mode s p h = true) :
    ∃ V, captureContents s h = some V ∧ ReadBase σ ty (some V) mode.isSome := by
  cases h with
  | owned => cases hc
  | ref q ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨plain, rfl⟩, w, held, typed⟩ := hc
    cases mode with
    | some => cases plain
    | none =>
      refine ⟨w, held, ?_⟩
      change ∀ x, some w = some x → σ.typed x ty = true
      intro x same
      cases same
      exact typed_of_typedHeld typed
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨proj, _⟩, _⟩, _⟩, el, element, each⟩ := hc
    refine ⟨projectRange s es, rfl, ?_⟩
    rw [proj]
    refine ⟨el, _, element, rfl, fun i x hx => ?_⟩
    rw [projectRange_get] at hx
    obtain ⟨q, hq, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_, w, hw, ht⟩ := each q (List.mem_of_getElem? hq)
    rw [hw] at hx
    cases hx
    exact typed_of_typedHeld ht

/-- Even after a transfer, the entry value of a known referent has the
current version's type. No observation of the referent is needed. -/
theorem snapshot (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r ver : String} {d : FormalReads} (formal : st.formal? r = some d) (root : st.rootVer r = some ver) :
    ∃ ty V, st.tyOf ver = some ty ∧ contentValue (evalAll σ v st) (entryVerName r) = some V ∧
      ReadBase σ ty (some V) (st.projectionOf r).isSome := by
  obtain ⟨p, _, agreement⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agreement
  obtain ⟨V, value, fits⟩ := capture_content parts.held
  exact ⟨ty, V, parts.verTy, parts.snapshot.trans value, by rw [Iterations.projection_mode formal]; exact fits⟩

theorem unchanged (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d)
    (root : st.rootVer r = some (entryVerName r)) : ReferentContent st v r := by
  obtain ⟨ty, V, type, value, fits⟩ := snapshot laws cover formal root
  exact ⟨_, ty, V, root, type, value, fits⟩

/-- The first point and each leading invariant statement keep the roots
and the known parameters of the signature. -/
theorem at_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d) :
    ReferentContent st v r ∧ formalValid st a r = true ∧ ParameterRoot st d := by
  have lookup := formal
  rw [Iterations.formal?_known (Extend.wellFormed_iff.2 like.2) r, like.1.known] at lookup
  have mem := mem_of_lookup _ lookup
  rw [(entryRoots_shape entry.1).known] at mem
  obtain ⟨⟨x, ty, b⟩, listed, eq⟩ := List.mem_map.1 mem
  obtain ⟨inx, isref⟩ := List.mem_filter.1 listed
  change b = true at isref
  subst b
  change (referentName x, formalReads σ sig x) = (r, d) at eq
  cases eq
  have param := List.mem_reverse.1 inx
  refine ⟨unchanged laws cover formal ?_, ?_, ?_⟩
  · rw [like.1.rootVer]
    exact entryRoots_rootVer_ref entry.1 param
  · obtain ⟨p, _, placed, _, _, _, valid⟩ := entry.2.2.2.1 x ty true param
    unfold formalValid
    rw [formal]
    change (a.place x).any (fun q => σ.refValid a.history q.root) = true
    rw [placed]
    exact (valid rfl).1
  · have name : st.names.lookup x = some x := by
      rw [like.1.names]
      exact entryRoots_names_param entry.1 param
    exact ⟨⟨entryVerName x, by rw [like.1.roots]; exact entryRoots_root_param entry.1 param⟩, formal?_of_name name⟩

theorem entry_filled (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v)
    {r ver : String} {d : FormalReads} {h : Held} (formal : st.formal? r = some d)
    (root : st.rootVer r = some ver) (cap : a.capture d = some h) :
    FilledSlots h (contentValue (evalAll σ v st) ver) := by
  have mem := mem_of_lookup _ root
  have name : ver = entryVerName r := (entryRoots_root_mem entry.1 (like.1.roots ▸ mem)).1
  obtain ⟨_, _, agreement⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agreement
  have actual := captured laws cover formal root (at_entry laws entry like cover formal).2.2 parts.capture
  have eq := Option.some.inj (actual.symm.trans cap)
  rw [← eq, name, parts.snapshot]
  exact filled_capture parts.held

theorem entry_versions (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) (later : List (Act σ)) :
    ReferentVersionsAt (fun _ => True) (stateAtEntry σ sig).readMeasures v a later ∧
      ParametersValidAt (fun _ => True) (stateAtEntry σ sig).readMeasures a later := by
  have like := DescribeProof.entry_state laws entry.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun _ _ _ _ _ _ => trivial⟩
  · intro r _ _ d ver ty formal root type
    exact (at_entry laws entry like cover formal).1.typed root type
  · intro use mem r path place steps known _ valid
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    exact (at_entry laws entry like cover formal).1
  · intro _ _ _ _ _ r i rest _ _ d formal _ _ b es ks cap z q _ _ slot ver w root value
    exact entry_filled laws entry like cover formal root cap b es ks rfl z.toNat q slot w value
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ d formal _ b es ks cap j p slot ver w root value
    have saved := captured laws cover formal root (at_entry laws entry like cover formal).2.2 cap
    exact entry_filled laws entry like cover formal root saved b es ks rfl j p slot w value
  · intro use mem r path place
    cases formal : (stateAtEntry σ sig).readMeasures.formal? r with
    | none => unfold formalValid; rw [formal]; rfl
    | some d => exact (at_entry laws entry like cover formal).2.1

/-- At a cut the trace gives validity through the row's `ValidWith` field,
even when the remaining formation has no event of its own. -/
theorem of_trace {P : Type} {m : Machine P} {s : StrandId} {act : ActId} {acc : List RowEvent}
    (valid : ValidWith m s act acc st a) {r ver : String} {d : FormalReads}
    (formal : st.formal? r = some d) (root : st.rootVer d.parameter = some ver)
    (placed : a.place d.parameter = some (Place.binding act d.parameter))
    (trace : refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act d.parameter) = true) :
    formalValid st a r = true := by
  have kept := List.all_eq_true.mp valid (d.parameter, ver) (mem_of_lookup _ root)
  rw [Bool.or_eq_true, Bool.not_eq_true'] at kept
  rcases kept with ended | kept
  · rw [trace] at ended
    cases ended
  · unfold formalValid
    rw [formal]
    change (a.place d.parameter).any (fun q => σ.refValid a.history q.root) = true
    rw [placed]
    exact kept

end ReferentVersions

end Kernel
