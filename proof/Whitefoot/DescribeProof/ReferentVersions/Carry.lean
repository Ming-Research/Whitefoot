import Whitefoot.DescribeProof.ReferentVersions.Entry
import Whitefoot.DescribeProof.VersionsKept

/-!
# The versions kept by a join and by transfers that keep the roots (#2199)

A join can rename a version. The capture, the type of the entry version
and the content of the selected arm are unchanged. This carries both the
type of a content and its agreement with the store at the places the
parameter writes. The input need only give them for the arm taken.
-/

namespace Kernel
namespace ReferentVersions

open StateProof StateProof.Growing FormsProof

variable {σ : StateSetting} {st T : State σ} {v w : SValuation} {a : ArrivalAt σ}

/-- Express a property in terms of the actual capture and the type fixed
at entry, so it is independent of which name a version has at a join. -/
def AtFormals (st : State σ) (v : SValuation)
    (P : String → FormalReads → σ.Ty → Held → Option Owned → Prop) : Prop :=
  ∀ r d, st.formal? r = some d → ∃ ver ty h,
    st.rootVer r = some ver ∧ st.tyOf (entryVerName r) = some ty ∧
    contentIn (evalAll σ v st) d.capture = some h ∧ P r d ty h (contentValue (evalAll σ v st) ver)

variable {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop}

/-- At entry, establish the property on the typed contents of the
captured place in the actual store, also for parameters with no row. -/
theorem atFormals_entry (laws : StateLaws σ) {sig : EntrySig σ} (entry : EntryArrival σ sig a)
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v)
    (init : ∀ r d ty p h, st.formal? r = some d → captureTyped σ ty d.mode a.store p h = true →
      P r d ty h (captureContents a.store h)) : AtFormals st v P := by
  intro r d formal
  obtain ⟨ver, _, _, root, _⟩ := (at_entry laws entry like cover formal).1
  have mem := mem_of_lookup _ root
  have name : ver = entryVerName r := (entryRoots_root_mem entry.1 (like.1.roots ▸ mem)).1
  subst ver
  obtain ⟨p, _, agreement⟩ := cover.2.2.2.1 (r, entryVerName r) (mem_of_lookup _ root)
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨h, ty, parts⟩ := Iterations.formalParts_of laws agreement
  refine ⟨_, ty, h, root, parts.entryTy, parts.capture, ?_⟩
  rw [parts.snapshot, entry.2.1]
  exact init r d ty p h formal (entry.2.1 ▸ parts.held)

/-- The value given by the chosen input, even for a root with no
observation in any contract. -/
theorem AtFormals.joined (before : AtFormals st v P) (joined : JoinedContents st T v w) :
    AtFormals T w P := by
  intro r d formal
  rw [joined.carries.formal r] at formal
  obtain ⟨old, ty, h, root, type, capture, holds⟩ := before r d formal
  obtain ⟨ver, mem⟩ := joined.carries.rooted r old (mem_of_lookup _ root) (by rw [formal]; rfl)
  have has : ∃ e, T.rootVer r = some e := by
    cases found : T.rootVer r with
    | none => exact absurd found (lookup_ne_none _ mem)
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, found⟩ := has
  obtain ⟨prev, input, value⟩ := joined.value r e (mem_of_lookup _ found)
  have same := Option.some.inj (input.symm.trans root)
  subst prev
  refine ⟨e, ty, h, found, (joined.entryTy r d formal).trans type,
    (joined.carries.capture r d formal).trans capture, ?_⟩
  rw [value]
  exact holds

/-- The state after reading measures, adding an invariant, or any other
extension that keeps the roots and the formals. -/
theorem AtFormals.kept (before : AtFormals st v P) (well : st.WellFormed = true) (after : T.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (roots : T.roots = st.roots) (known : T.known = st.known)
    (keeps : KeepsInputs st v w) : AtFormals T w P := by
  intro r d formal
  rw [JoinCovered.formal_same well after known r] at formal
  obtain ⟨ver, ty, h, root, type, capture, holds⟩ := before r d formal
  obtain ⟨entry, cap⟩ := wf_known well (r, d) (known_of_formal formal)
  have hv := wf_rootVer well (r, ver) (mem_of_lookup _ root)
  refine ⟨ver, ty, h, ?_, ?_, ?_, ?_⟩
  · unfold State.rootVer
    rw [roots]
    exact root
  · exact (tyOf_cases well after sub (.inl (has_of_isVer entry))).trans type
  · exact (content_carried well after sub keeps (has_of_isVal cap)).trans capture
  · unfold contentValue
    rw [content_carried well after sub keeps (has_of_isVer hv)]
    exact holds

/-- A quiet act leaves even the history unchanged. In particular a
measure read cannot end a capture between two cuts. -/
private theorem quiet_arrival {act : Act σ} {b : ArrivalAt σ}
    (quiet : act.quiet = true) (taken : ActTaken σ st v a b act) : b = a := by
  cases act with
  | branch => exact taken.2.2
  | constant | declare | write | through | atomic | leave => cases quiet
  | _ => exact taken.1

/-- Induct over the actual prefix, carrying a property of the contents
relative to the arrival. Only acts changing the root table or a version
need a local proof. At those cuts the earlier acts are available for
recovering placement and separation from the original frame. -/
theorem along_acts (laws : StateLaws σ)
    (inv : ArrivalAt σ → String → FormalReads → σ.Ty → Held → Option Owned → Prop)
    {acts : List (Act σ)} {b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (start : ∀ u, prior u → CoversUnder σ st a u → AtFormals st u (inv a))
    (change : ∀ pre act post, acts = pre ++ act :: post → act.quiet = false →
      ∀ c d inputs, ActsTaken σ st pre a c prior inputs →
      ∀ u, (∃ x batch, inputs x ∧ u = x.supply batch ∧
          ∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
        CoversUnder σ (st.applyAll pre) c u →
        AtFormals (st.applyAll pre) u (inv c) →
      ∀ v, ActTaken σ (st.applyAll pre) u c d act → ActOutput (st.applyAll pre) act u v →
        CoversUnder σ ((st.applyAll pre).perform act) d v →
        AtFormals ((st.applyAll pre).perform act) v (inv d)) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w → AtFormals (st.applyAll acts) w (inv b) := by
  induction taken with
  | nil => exact start
  | cons st act acts a b c prior out here _ ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf := (Identities.perform_ok laws well formed.1).2
    refine ih wf formed.2 ?_ ?_
    · rintro w ⟨u, batch, given, cov, fresh, one, output⟩ cover
      have old := start u given cov
      have supplied : AtFormals st (u.supply batch) (inv a) := by
        unfold AtFormals
        rw [evalAll_supply u st batch fresh]
        exact old
      cases quiet : act.quiet with
      | true =>
        have eq := quiet_arrival quiet one
        have keep := (Extend.perform_quiet laws (Extend.wellFormed_iff.1 well) act formed.1 quiet).1
        rw [eq]
        exact supplied.kept well wf keep.adds.nodes keep.roots keep.known output.1
      | false =>
        exact change [] act acts rfl quiet a b prior (.nil st a prior) (u.supply batch)
          ⟨u, batch, given, rfl, fresh⟩ (coversUnder_supply batch fresh cov) supplied w one output cover
    · intro pre next post eq quiet d e inputs earlier
      exact change (act :: pre) next post (congrArg (List.cons act) eq) quiet d e inputs
        (.cons st act pre a b d prior inputs here earlier)

theorem AtFormals.measures (before : AtFormals st v P) (laws : StateLaws σ) (well : st.WellFormed = true) :
    AtFormals st.readMeasures v P := by
  have more := StateProof.measuresCover laws well
  have kept := readMeasures_kept st
  exact before.kept well more.1 more.2.1.1.1 kept.roots kept.known (fun _ _ => rfl)

theorem AtFormals.invariant (before : AtFormals st v P) (laws : StateLaws σ) (well : st.WellFormed = true)
    (derives : State σ → Obligation → Bool) (inv : LocalInvariant) (site : String) (keeps : KeepsInputs st v w) :
    AtFormals (st.localInvariant derives inv site).readMeasures w P := by
  obtain ⟨quiet, wf⟩ := invariant_quiet laws derives st inv site well
  exact (before.kept well wf quiet.adds.nodes quiet.roots quiet.known keeps).measures laws wf

/-- Coverage gives the type of the current version from the type fixed
at entry. It does not have to give the type of the value in that version. -/
theorem AtFormals.current (before : AtFormals st v P) (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r : String} {d : FormalReads} (formal : st.formal? r = some d) :
    ∃ ver ty h, st.rootVer r = some ver ∧ st.tyOf ver = some ty ∧
      contentIn (evalAll σ v st) d.capture = some h ∧ P r d ty h (contentValue (evalAll σ v st) ver) := by
  obtain ⟨ver, ty, h, root, type, capture, holds⟩ := before r d formal
  obtain ⟨p, _, agreement⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agreement
  unfold RootAgreement at agreement
  rw [formal] at agreement
  obtain ⟨c, t, parts⟩ := Iterations.formalParts_of laws agreement
  have same := Option.some.inj (parts.entryTy.symm.trans type)
  subst t
  exact ⟨ver, ty, h, root, parts.verTy, capture, holds⟩

/-- Only direct walks below a parameter require the extra presence proof.
An indirect read of a target only uses the first conclusion. -/
theorem AtFormals.versions (before : AtFormals st v P) (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {later : List (Act σ)}
    (typed : ∀ r d ty h x, P r d ty h x → ReadBase σ ty x d.mode.isSome)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (slots : ∀ (r : String) (d : FormalReads) ty h x, d.mode.isSome = true → formalValid st a r = true →
      P r d ty h x → FilledSlots h x)
    (present : ∀ use ∈ later, ∀ r path, use.place? = some ⟨.root r, path⟩ → path ≠ [] →
      formalValid st a r = true → ∀ d ty h x, st.formal? r = some d → P r d ty h x → x.isSome = true) :
    ReferentVersionsAt st v a later := by
  constructor
  · intro r d e t formal root type
    obtain ⟨ver, ty, h, found, known, _, holds⟩ := before.current laws cover formal
    have same := Option.some.inj (found.symm.trans root)
    subst ver
    have eq := Option.some.inj (known.symm.trans type)
    subst ty
    rw [Iterations.projection_mode formal]
    exact typed r d t h _ holds
  · intro use mem r path place steps known valid
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    obtain ⟨ver, ty, h, root, type, _, holds⟩ := before.current laws cover formal
    obtain ⟨V, value⟩ := Option.isSome_iff_exists.mp (present use mem r path place steps valid d ty h _ formal holds)
    refine ⟨ver, ty, V, root, type, value, ?_⟩
    rw [Iterations.projection_mode formal, ← value]
    exact typed r d ty h _ holds
  · intro _ _ r i rest _ _ d formal mode valid b es ks cap z q _ _ slot e w root value
    obtain ⟨ver, ty, h, found, _, capture, holds⟩ := before.current laws cover formal
    have same := Option.some.inj (found.symm.trans root)
    subst ver
    have actual := captured laws cover formal root (params r d formal) capture
    exact slots r d ty h _ mode valid holds b es ks (Option.some.inj (actual.symm.trans cap)) z.toNat q slot w value

end ReferentVersions
end Kernel
