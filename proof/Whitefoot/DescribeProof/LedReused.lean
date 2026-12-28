import Whitefoot.DescribeProof.LedCounts

/-!
# Type of an offset read again from a version (#2191)

A read of a formal root may have only a part of the version typed.
Use the observation that authorizes this read at its own cut.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
  {root ver i : String} {path : SPath} {base ty : σ.Ty} {u : Owned}

theorem version_part_typed (laws : StateLaws σ) (well : st.WellFormed = true)
    (covers : CoversUnder σ st a v) (version : st.rootVer root = some ver)
    (type : st.tyOf ver = some base) (plain : st.projectionOf root = none)
    (known : st.versionRead root path = true) (fixed : ∀ x ∈ path.subscripts, st.canon x = x)
    (result : pathTy σ base path = some ty)
    (value : readContent σ (evalAll σ v st) st.tyOf ver path = some (.owned u)) :
    typedHeld σ (.owned u) ty = true := by
  obtain ⟨V, q, t, present, walk, found⟩ := readContent_parts type value
  have same := Option.some.inj ((Writes.walk_type walk).symm.trans result)
  subst t
  obtain ⟨p, _, agreement⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ version)
  change RootAgreement st _ _ _ root ver p at agreement
  apply typedHeld_of_typed laws
  cases formal : st.formal? root with
  | none =>
    unfold RootAgreement at agreement
    rw [formal] at agreement
    have whole := agreement.2.1 _ base (agreement.1.trans (contentValue_some present)) type
    exact laws.parts _ _ _ _ _ _ _ (Bool.and_eq_true_iff.mp whole).2 walk found
  | some d =>
    have held := versionOf_of_agreement laws agreement
    unfold VersionOf at held
    rw [formal] at held
    obtain ⟨h, t, _, ht, _, rest⟩ := held
    rw [type] at ht
    cases ht
    rw [ite_eq_right Bool.false_ne_true] at rest
    obtain ⟨o, mem, follows⟩ := versionRead_follows
      (matchIndex_agrees st st a.entry (evalAll σ v st) d) formal known
    obtain ⟨eq, typed⟩ := region_agrees mem rest.1 rest.2.1
    rw [projection_of_formal formal] at plain
    have mode : d.mode.isSome = false := by
      split at plain
      · cases plain
      · exact Bool.eq_false_iff.mpr (by assumption)
    rw [eq, present, mode] at typed
    have indices : ∀ x ∈ path.subscripts,
        contentIndex (evalAll σ v st) x = matchIndex st (evalAll σ v st) x := by
      intro x hx
      obtain ⟨z, hz⟩ := walk_indexed path V base _ walk x hx
      rw [hz, matchIndex_of_content well (fixed x hx) rfl hz]
    rw [walkPath_congr V base path indices] at walk
    obtain ⟨_, _, _, _, fits⟩ := follows_walk_typed follows [] base V (some V) q ty u rfl typed walk found
    exact fits laws

/-- The two version constructors that let a read skip past a write. -/
def MaySkip (st : State σ) (ver : String) : Prop :=
  (∃ old place w t, WriteNode st ver old place w t) ∨
  ∃ c ch x y t, (⟨ver, .ver (.cond c ch x y), t⟩ : SNode σ) ∈ st.nodes

theorem linked_read (laws : StateLaws σ) (well : st.WellFormed = true) {n : SNode σ}
    (mem : n ∈ st.nodes) (link : HoldsRead st ver path n)
    (present : path ≠ [] → MaySkip st ver → (contentValue (evalAll σ v st) ver).isSome = true)
    (content : contentIn (evalAll σ v st) n.name = some (.owned u)) :
    readContent σ (evalAll σ v st) st.tyOf ver path = some (.owned u) := by
  by_cases same : n.kind = .val (.read ver path)
  · have value := val_content well mem same content
    unfold nodeContent at value
    rw [same] at value
    exact value
  refine holdsRead_content laws well mem link (fun ne => present ne ?_) content
  cases link with
  | read eq => exact absurd eq same
  | whole => exact absurd rfl ne
  | kept _ h | written _ h | part _ h => exact .inl ⟨_, _, _, _, h⟩
  | chosen _ h | unmet _ h => exact .inr ⟨_, _, _, _, _, h⟩

/-- For a nonempty path the older read can cross intervening writes.
The link to the current version needs that version to have a value. -/
theorem direct_reused (laws : StateLaws σ) (well : st.WellFormed = true)
    (covers : CoversUnder σ st a v) (formed : (Act.read i root path).formedIn st = true)
    (known : st.versionRead root path = true) (version : st.rootVer root = some ver)
    (plain : st.projectionOf root = none)
    (present : path ≠ [] → MaySkip st ver → (contentValue (evalAll σ v st) ver).isSome = true)
    (old : st.has ((st.perform (.read i root path)).canon i) = true)
    (content : contentIn (evalAll σ v st) ((st.perform (.read i root path)).canon i) = some (.owned u))
    (type : st.tyOf ((st.perform (.read i root path)).canon i) = some ty) :
    typedHeld σ (.owned u) ty = true := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have fresh := fresh_name formed.1.1
  have reads := capturePath_subscripts formed.1.2
  have has := subscripts_has reads
  have capture := formed.1.2
  unfold State.capturePath at capture
  obtain ⟨t, shape⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp capture).1
  obtain ⟨_, base, rootAt, ht, result⟩ := versionType_spec shape
  rw [version] at rootAt
  cases rootAt
  have pathType := (pathTy_canonical (σ := σ) st.canon path base).trans result
  have canonical : st.versionRead root (path.canonical st.canon) = true := by
    have same : st.versionRead root (path.canonical st.canon) = st.versionRead root path :=
      versionRead_congr rfl fun x hx =>
        positionMatches_congr (by rw [canon_of_has well (has_of_isVal (List.all_eq_true.1 reads x hx))])
    exact same.trans known
  simp only [State.perform, State.readPlace, known, ite_true, State.readInto, version, plain,
    readVer_eq, ht, Option.bind_some, pathType] at old content type
  cases older : olderRead st ver (path.canonical st.canon) t with
  | none =>
    simp only [older, addValue_canon_self fresh.free, fresh.new] at old
    cases old
  | some x =>
    obtain ⟨n, mem, rfl, rfl, _, link⟩ := olderRead_spec laws (readable_of_wf well) older
    simp only [older, aliased_canon fresh.new (wf_canon well) mem] at content type
    rw [tyOf_of_mem (wf_parts well).1 mem] at type
    cases type
    exact version_part_typed laws well covers version ht plain canonical (fun x h => canon_of_has well (has x h))
      pathType (linked_read laws well mem link (fun ne => present (fun empty => ne (by rw [empty]; rfl))) content)

end Kernel.LedAlike
