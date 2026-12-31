module

public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.ConcurrencyProof.JoinStorage
public import Whitefoot.DescribeProof.HostWriteBack
public import Whitefoot.DescribeProof.HostPassed
public import Whitefoot.DescribeProof.Returns.Typed

/-! # Typed replacement along a possibly short host answer -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open SerialMemberCalls (Puts)

variable {σ : StateSetting} {a b : Store}

/-- Each paired answer is owned. Unpaired targets and excess values
do not run a put, so neither can supply a fresh reference. -/
theorem reference_before_answer {p : Place} {ref : Held} :
    ∀ (targets : List (Place × σ.Ty)) (values : List Held) {a : Store}, hostWritesFit σ targets values = true →
      (hostWritten a ((targets.map Prod.fst).zip values)).get? p = some ref →
      ref.targets.isNone = false → a.get? p = some ref
  | [], _, _, _, found, _ => found
  | _ :: _, [], _, _, found, _ => found
  | (q, ty) :: rest, v :: vs, a, fit, found, isRef => by
    simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
    have before := reference_before_answer (a := (a.put q (some v)).getD a) rest vs fit.2 found isRef
    cases put : a.put q (some v) with
    | none => simpa only [put, Option.getD_none] using before
    | some b =>
      rw [put, Option.getD_some] at before
      refine FormsProof.put_no_reference put ?_ before isRef
      intro x eq
      rw [← Option.some.inj eq]
      have typed := fit.1
      cases v with
      | owned => rfl
      | _ => cases typed

/-- The value at one listed place either comes from the response at
that position or survives from the original store. -/
private theorem answer_at {p : Place} {ty : σ.Ty} :
    ∀ (targets : List (Place × σ.Ty)) (values : List Held),
      (p, ty) ∈ targets → hostWritesFit σ targets values = true →
      (∀ z ∈ (targets.map Prod.fst).zip values, b.get? z.1 = some z.2) →
      (∀ q ∈ (targets.map Prod.fst).drop values.length, b.get? q = a.get? q) →
      (∃ v, b.get? p = some (.owned v) ∧ σ.typed v ty = true) ∨ b.get? p = a.get? p
  | [], _, mem, _, _, _ => by cases mem
  | x :: xs, [], mem, _, _, suffix =>
    .inr (suffix p (List.mem_map.mpr ⟨_, mem, rfl⟩))
  | x :: xs, y :: ys, mem, fit, reads, suffix => by
    obtain ⟨q, t⟩ := x
    simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      obtain ⟨first, _⟩ := fit
      cases y with
      | owned v =>
        exact .inl ⟨v, reads (p, .owned v) List.mem_cons_self, (Bool.and_eq_true_iff.mp first).2⟩
      | _ => cases first
    · exact answer_at xs ys later fit.2 (fun z hz => reads z (List.mem_cons_of_mem _ hz)) suffix

/-- The parent comparison covers the whole physical path, including
parents outside the parameter's version. No other target can cover
such a parent because it would cover the parameter itself. -/
theorem written_part {targets : List (Place × σ.Ty)} {values : List Held} {p : Place} {ty : σ.Ty}
    (fit : hostWritesFit σ targets values = true)
    (apart : (targets.map Prod.fst).Pairwise (fun x y => x.overlaps y = false))
    (puts : Puts a ((targets.map Prod.fst).zip values) b)
    (mem : (p, ty) ∈ targets)
    (old : ∃ v, a.get? p = some (.owned v) ∧ σ.typed v ty = true) :
    Returns.Part (σ := σ) a b (p, ty) := by
  obtain ⟨v, found, typed⟩ := old
  obtain ⟨reads, suffix⟩ := puts_readback _ _ puts apart
  refine ⟨⟨v, found⟩, ?_, ?_⟩
  · rcases answer_at _ _ mem fit reads suffix with answer | kept
    · exact answer
    · exact ⟨v, kept.trans found, typed⟩
  · intro q above strict
    refine ((prefix_frames _ puts).2 q ?_).symm
    intro x hx hit
    have over : x.1.covers p = true := ov_covers_trans hit above
    have member : p ∈ targets.map Prod.fst := List.mem_map.mpr ⟨_, mem, rfl⟩
    rcases JoinStorage.pairwise_mem _ apart x.1 p (List.of_mem_zip hx).1 member with eq | left | right
    · rw [eq] at hit
      exact Bool.false_ne_true (strict.symm.trans hit)
    · simp [Place.overlaps, over] at left
    · simp [Place.overlaps, over] at right

/-- Recover the target type from the same occurrence of the parameter,
including the element type for a projected range. -/
theorem typed_group {params : List (RootEntry σ.toRelSetting)} {names : List String}
    {targets : List (Place × σ.Ty)} {e : RootEntry σ.toRelSetting} {ty : σ.Ty}
    (lookup : hostTargets? σ params names = some targets)
    (listed : e.name ∈ names) (found : params.find? (·.name == e.name) = some e)
    (refers : σ.referent e.ty = some ty) :
    ∀ x ∈ e.held.typedPlaces ty, x ∈ targets := by
  rw [targets_groups] at lookup
  obtain ⟨groups, mapped, eq⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp listed
  obtain ⟨group, made, index⟩ := FormsProof.mapM_get _ _ mapped i _ at_
  have same : group = e.held.typedPlaces ty := by
    cases held : e.held with
    | owned => simp [group?, found, refers, held] at made
    | ref p ks =>
      simp [group?, found, refers, held] at made
      simpa [Held.typedPlaces] using made.symm
    | range base es ks =>
      cases elem : σ.element ty with
      | none => simp [group?, found, refers, held, elem] at made
      | some el =>
        simp [group?, found, refers, held, elem] at made
        simpa [Held.typedPlaces, elem] using made.symm
  intro x hx
  rw [← Option.some.inj eq]
  exact List.mem_flatten.mpr ⟨group, List.mem_of_getElem? index, by rw [same]; exact hx⟩

theorem parameter_parts {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ}
    {args : List Owned} {writes : List Place} {targets : List (Place × σ.Ty)}
    {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {region : RowRegion} {values : List Held}
    (passed : HostPassed σ sig args writes params targets)
    (listed : (e.name, region) ∈ σ.rowWrites sig.fn)
    (found : params.find? (·.name == e.name) = some e) (refers : σ.referent e.ty = some ty)
    (there : ReferentThere σ a ty e.held) (fit : hostWritesFit σ targets values = true)
    (apart : writes.Pairwise (fun x y => x.overlaps y = false)) (puts : Puts a (writes.zip values) b) :
    ∀ y ∈ e.held.typedPlaces ty, Returns.Part (σ := σ) a b y := by
  obtain ⟨_, _, _, lookup, order⟩ := passed
  subst writes
  intro y hy
  have mem := typed_group lookup (List.mem_map.mpr ⟨_, listed, rfl⟩) found refers y hy
  exact written_part fit apart puts mem ((Returns.named_typed there).2 y hy).2

end Kernel.DescribeProof.HostCalls
