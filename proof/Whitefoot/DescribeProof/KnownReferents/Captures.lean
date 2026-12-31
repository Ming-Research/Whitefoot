module

public import Whitefoot.DescribeProof.KnownReferents.Places

/-!
# The capture of a whole borrow (part L8, #2193)

An entry gives a formal capture only to a range parameter. The two readings of
its declaration agree because a parameter writes a type directly. Thus a
borrow of a whole root, even through a copy, always has a plain capture:
`borrowsRun` excludes the one case in which it would need a formal one.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Each node_of)
open DeliveryProof (production_mem kid_ref)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {p : Tree} {R : String}

theorem param_type {t n : Tree} (shape : RootTypes.Derived t) (param : t.prod = "param")
    (ty : typeNodeAmong t.kids = some n) : t.kids.find? (·.prod == "type") = some n := by
  obtain ⟨ks, rfl⟩ := node_of param (by decide)
  obtain ⟨pr, hp, kids⟩ := shape
  have direct : ∀ a ∈ grammar, a.name = "param" → "rtype" ∉ DeliveryProof.refsE a.rhs := by decide +kernel
  obtain ⟨k, hk, eq⟩ := Option.map_eq_some_iff.1 ty
  have ne : k.prod ≠ "rtype" := by
    intro is
    obtain ⟨_, rfl⟩ := node_of is (by decide)
    exact direct pr (production_mem hp).1 (production_mem hp).2 (kid_ref kids (List.mem_of_find?_eq_some hk))
  have notResult : ¬ (k.prod == "rtype") = true := fun h => ne (eq_of_beq h)
  rw [ite_eq_right notResult] at eq
  subst n
  obtain ⟨test, i, hi, at_, before⟩ := List.find?_eq_some_iff_getElem.1 hk
  refine List.find?_eq_some_iff_getElem.2 ⟨by simpa [ne] using test, i, hi, at_, fun j hj => ?_⟩
  have prev := before j hj
  simp at prev
  simp [prev.1]

theorem range_written {d : Tree} (D : Each RootTypes.Derived d) {x : String} {mode : RangeMode}
    (mem : (x, mode) ∈ writtenRanges d) : x ∈ (readFn d).rangeParams := by
  obtain ⟨⟨y, n, ks⟩, hp, he⟩ := List.mem_filterMap.1 mem
  unfold writtenParams at hp
  split at hp
  · next pl found =>
    obtain ⟨t, ht, eq⟩ := List.mem_filterMap.1 hp
    obtain ⟨word, hw, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨ty, hty, eq⟩ := Option.bind_eq_some_iff.1 eq
    cases eq
    have first := param_type ((D.kid (List.mem_of_find?_eq_some found)).kid (List.mem_filter.1 ht).1).self
      (eq_of_beq (List.mem_filter.1 ht).2) hty
    unfold readFn
    dsimp only
    apply List.mem_filterMap.2
    refine ⟨t, by rw [found]; exact ht, ?_⟩
    dsimp only at he
    split at he
    · next amp =>
      split at he
      · next bracket =>
        cases he
        simp [writesRange, amp, bracket, hw]
      · split at he
        · next run =>
          cases he
          simp [writesRange, amp, first, run, hw]
        · cases he
    · cases he
  · cases hp

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
  {sig : EntrySig σ} (entry : sp.entry f = some sig) (formed : sig.formed = true)
include reads hf entry formed

theorem plain_of_not_range (no : f.rangeParams.any (referentName · == R) = false) :
    (sourceFixes (prm.storage src) sp f).capture R = .plain := by
  unfold Fixes.capture
  cases h : (sourceFixes (prm.storage src) sp f).known.lookup R with
  | none => rfl
  | some d =>
    have mem := lookup_some_mem h
    rw [(source_entry reads hf entry).known, (entryRoots_shape formed).known] at mem
    obtain ⟨param, _, eq⟩ := List.mem_map.1 mem
    cases eq
    change ((sig.ranges.lookup param.1).map Capture.formal).getD .plain = .plain
    cases mode : sig.ranges.lookup param.1 with
    | none => rfl
    | some m =>
      obtain ⟨decl, hd, fn, rfl⟩ := reads.functions f hf
      rw [reads.rows.ranges decl hd fn sig entry] at mode
      have written := range_written (RootTypes.declaration_derived reads hd) (lookup_some_mem mode)
      rw [List.any_eq_false] at no
      exact False.elim (no _ written (beq_self_eq_true _))

/-- An unprojected borrow is either of a binding or of a single referent
that the reading allows to be borrowed whole. -/
theorem borrow_plain (here : q ∈ fnPositions f) (takes : Takes f q p R) (allow : borrowsRun f q p = false) :
    (sourceFixes (prm.storage src) sp f).capture R = .plain := by
  apply plain_of_not_range reads hf entry formed
  obtain ⟨y, b, hb, ⟨_, rfl⟩ | ⟨step, hk, refer, got⟩⟩ := takes
  · apply Bool.eq_false_iff.2
    intro hit
    obtain ⟨x, _, eq⟩ := List.any_eq_true.1 hit
    exact RootTypes.binding_no_referent reads hf (RootTypes.scope_root here hb) x (eq_of_beq eq).symm
  · simpa [borrowsRun, hk, refer, hb, got, Option.any] using allow

end Kernel.DescribeProof.KnownReferents
