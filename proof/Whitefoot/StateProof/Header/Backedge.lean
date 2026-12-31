module

public import Whitefoot.StateProof.Header.Stored

/-!
# The version at a loop's back edge differs only at listed places (STATE-5)

The formation check follows the root's versions, independently of which
places are observed in a function's effect row. The induction compares
their contents under the valuation covering this input to the header.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing Iterations

variable {σ : StateSetting} {v : SValuation} {memo : List (String × Option Held)}
  {types : String → Option σ.Ty} {ty : σ.Ty} {o : Owned} {r name : String}
  {cs : List ChangedPlace} {projection : Option String}
  {known : String → Option Differing} {d : Differing}

/-- An effect can name an entire window temporarily, until the table
row supplies its value. Only a later node can discharge this obligation. -/
theorem region_tracks (laws : StateLaws σ) {old before : String} {src : RangeSource} {row : RowRegion}
    (ok : cs.any ChangedPlace.everyValue = false) (apart : ApartIn (projection.bind (contentIn memo)))
    (prev : ∀ x e, known x = some e → types x = some ty ∧
      Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o e (contentIn memo x))
    (checked : (Ver.region old before src row).differing σ r projection cs known = some d) :
    Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o d
      (nodeContent σ v memo types ⟨name, .ver (.region old before src row), ty⟩) := by
  simp only [Ver.differing] at checked
  split at checked
  case isFalse => cases checked
  next conditions =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at conditions
    obtain ⟨⟨⟨_, proj⟩, locs⟩, first⟩ := conditions
    subst projection
    obtain ⟨typed, start⟩ := prev _ _ first
    split at checked
    · next both =>
      cases checked
      obtain ⟨was, includes⟩ := Bool.and_eq_true_iff.1 both
      exact listed_region laws ok locs includes apart typed start (prev _ _ (beq_iff_eq.1 was)).2
    · split at checked
      · next was =>
        cases checked
        exact window_region locs (named_closed _ _ _) apart typed start (tracks_listed (prev _ _ was).2 _)
      · next was =>
        split at checked
        · next eq =>
          obtain ⟨key, rfl⟩ := eq
          have other := tracks_window_key key (prev _ _ was).2
          cases checked
          exact window_region locs (named_closed _ _ _) apart typed start
            ⟨other.1, fun _ e => nomatch e⟩
        · cases checked
      · cases checked

/-- Each version accepted by the check preserves the comparison. -/
theorem version_tracks (laws : StateLaws σ) (ok : cs.any ChangedPlace.everyValue = false)
    (apart : ApartIn (projection.bind (contentIn memo)))
    (refers : ∀ x, projection = some x → (types x).bind σ.referent = some ty)
    (k : Ver) (prev : ∀ x e, known x = some e → types x = some ty ∧
      Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o e (contentIn memo x))
    (checked : k.differing σ r projection cs known = some d) :
    Tracks v memo (namedAt σ cs projection.isSome ty) (roomsAt σ cs projection.isSome ty) o d
      (nodeContent σ v memo types ⟨name, .ver k, ty⟩) := by
  cases k with
  | base | value => cases checked
  | write old path wk =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      cases checked
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨⟨plain, was⟩, listed⟩ := test
      obtain ⟨typed, prior⟩ := prev _ _ was
      have eq := Option.isNone_iff_eq_none.1 plain
      subst projection
      exact direct_differs ok listed typed prior
    · cases checked
  | slots old src path wk =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      cases checked
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨⟨⟨_, proj⟩, was⟩, listed⟩ := test
      subst projection
      obtain ⟨typed, prior⟩ := prev _ _ was
      exact slots_differs laws ok listed apart refers typed prior
    · cases checked
  | region => exact region_tracks laws ok apart prev checked
  | stored => exact stored_tracks laws ok prev checked
  | cond => exact cond_tracks (fun x e h => (prev x e h).2) checked
  | joined j ins =>
    simp only [Ver.differing] at checked
    split at checked
    · next all =>
      cases checked
      exact joined_differs fun x hx => (prev x _ (beq_iff_eq.1 (List.all_eq_true.1 all x hx))).2
    · cases checked
  | header old places projected =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      cases checked
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      obtain ⟨⟨was, proj⟩, listed⟩ := test
      subst projected
      obtain ⟨typed, prior⟩ := prev _ _ was
      exact nested_differs ok listed typed prior
    · cases checked

/-- Every root taken in whole or in part from the entering state, including
an ordinary variable with an empty write list and a partially written
referent. The two values are read from their own states. In particular,
the write list alone makes no assertion that either value exists. -/
theorem backedge_differs (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {a : ArrivalAt σ} (wf : entering.WellFormed = true) (wi : input.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (next : input ∈ nexts) (cover : CoversUnder σ input a v) (part : h.takesPart r = true)
    {old now : String} (first : entering.rootVer r = some old) (last : input.rootVer r = some now)
    (typed : entering.tyOf old = some ty) {y : Owned}
    (start : contentValue (evalAll σ v entering) old = some o) (finish : contentValue (evalAll σ v input) now = some y) :
    DiffersAt (namedAt σ (h.placesOf r) (entering.projectionOf r).isSome ty)
      (roomsAt σ (h.placesOf r) (entering.projectionOf r).isSome ty) o y := by
  obtain ⟨ok, _, listed⟩ := backedge_listed kept next part first last
  have nodes := backedge_nodes laws kept next
  have has := has_of_tyOf typed
  have tyOld := (tyOf_cases wf wi nodes (.inl has)).trans typed
  have content := (contentValue_cases v wf wi nodes (.inl has)).trans start
  have headed := headerParts_of laws formed
  have shares : SharesRoots entering input :=
    ⟨wi, headed.known _ next, headed.roots _ next, fun k hk x hx => (headed.params k hk x hx).2.2 _ next⟩
  obtain ⟨apart, refers⟩ := backedge_projection laws wf shares cover first typed
  have result := listed_induction laws v wi typed tyOld listed
    (Tracks v (evalAll σ v input) (namedAt σ (h.placesOf r) (entering.projectionOf r).isSome ty)
      (roomsAt σ (h.placesOf r) (entering.projectionOf r).isSome ty) o)
    (by
      intro z got
      rw [contentValue_some content] at got
      cases got
      exact .same _)
    (fun known name k d prev check => version_tracks laws ok apart refers k prev check)
  exact result y (contentValue_some finish)

end HeaderPlaces
end StateProof
end Kernel
