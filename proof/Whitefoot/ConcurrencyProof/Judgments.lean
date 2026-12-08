import Whitefoot.Concurrency

/-!
# The proofs of part L12's statements that read no step

`CertificateGivesDisjointness` [PAR-3] follows from the judgment of a
separation certificate, its steps judged as part L10 judges every
certificate's, and the soundness of the one derivation, and
`NoLinearSelfHandle` [SHARE-1] from the judgment of a linear state type and
the typing of the objects' states. Neither reads the step function, so
neither rests on a frame lemma of the machine.
`research/investigations/spec-redesign/LEAN-L12.md` describes the part.
-/

namespace Kernel

variable {Q : Type}

/-- When no pair of an iteration's accesses is left overlapping, every pair
of them leaves two iterations free to overlap. -/
theorem pairOk_of_firstOverlapping_none (sep : Q → Q → Derived) (acc : Nat → Option AccBy)
    (it : Member Q) (h : firstOverlapping sep acc it = none) (a b : FootAccess Q)
    (ha : a ∈ it.accesses) (hb : b ∈ it.accesses) : pairOk sep acc a b = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [firstOverlapping] at h
  have hmem : (i, j) ∈ (List.range it.accesses.length).flatMap
      (fun i => (List.range it.accesses.length).map fun j => (i, j)) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, hi, j, hj, rfl⟩
  have hnot := List.find?_eq_none.mp h (i, j) hmem
  have ei : it.accesses[i]? = some it.accesses[i] := List.getElem?_eq_getElem hi
  have ej : it.accesses[j]? = some it.accesses[j] := List.getElem?_eq_getElem hj
  simp only [ei, ej] at hnot
  simpa using hnot

/-- A rejection of a certificate's obligation is none only when its steps
hold, with relations under which the place it is judged at rejects
nothing. -/
theorem rejectCertificate_none {R : Type} (S : StepJudge) (basisDecides : Bool)
    (placeReject : List Stated → Option R) (steps : List ProofUse)
    (h : rejectCertificate S basisDecides placeReject steps = none) :
    ∃ rels, judgeProofSteps S basisDecides steps = .ok rels ∧ placeReject rels = none := by
  unfold rejectCertificate at h
  cases hj : judgeProofSteps S basisDecides steps with
  | error e => simp [hj] at h
  | ok rels =>
    refine ⟨rels, rfl, ?_⟩
    simpa [hj] using h

/-- A certificate that holds has steps that hold, and under their relations
leaves no pair of its iteration's accesses overlapping: a pair left
overlapping rejects it under [PAR-3]. -/
theorem steps_hold_of_certificate (J : Judges Q) (l : CertifiedLoop Q)
    (h : J.certificate l = none) :
    ∃ basisDecides rels, judgeProofSteps (J.steps l) basisDecides l.steps = .ok rels ∧
      firstOverlapping (J.separateWith rels) (J.accOf .certificate [l.iteration]) l.iteration =
        none := by
  simp only [Judges.certificate] at h
  split at h
  next hrej =>
    obtain ⟨rels, hj, hleft⟩ := rejectCertificate_none _ _ _ _ hrej
    exact ⟨_, rels, hj, by simpa using hleft⟩
  all_goals simp at h

theorem certificateGivesDisjointness : CertificateGivesDisjointness := by
  intro Q J V den l o n hsound hV hcert k k' a b hkk ha hb hao hbo hw hacc
  obtain ⟨bd, rels, hj, hfirst⟩ := steps_hold_of_certificate J l hcert
  have hpair := pairOk_of_firstOverlapping_none _ _ _ hfirst a b ha hb
  rcases hp : a.place with _ | p <;> rcases hq : b.place with _ | q <;>
    simp [pairOk, hao, hbo, hw, hacc, hp, hq] at hpair
  refine ⟨p, q, ?_, ?_, fun x y hx hy =>
    hsound o n k k' p q x y hkk hx hy (Or.inr ⟨l, bd, rels, hV, hj, hpair⟩)⟩
  · simp [hp]
  · simp [hq]

/-- A chain of held handles from object `a` to object `b` is an owned part of
`a`'s state type that is a handle to `b`'s state type: the first link by the
typing of the states, each further one by the table's closure through
handles. -/
theorem holdsHandle_part {P : Type} (T : TypeTable) (ty : ObjId → Nat) (m : Machine P)
    (hclosed : T.Closed) (htyped : StatesTyped T ty m) {a b : ObjId} (hh : HoldsHandle m a b) :
    ∃ p ∈ T.parts (ty a), (T.facts p).handleTo = some (ty b) := by
  induction hh with
  | direct o h v hv hmem => exact htyped o h v hv hmem
  | through o h h' _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, hpt⟩ := ih₁
    obtain ⟨p', hp', hp't⟩ := ih₂
    exact ⟨p', hclosed (ty o) p (ty h) hp hpt p' hp', hp't⟩

/-- [SHARE-1] refuses a linear state type with an owned part that is a
handle to a state of that type. -/
theorem shareTypes_refuses_self_handle (T : TypeTable) (loc : String) (t p : Nat)
    (hlin : (T.facts t).linear = true) (hp : p ∈ T.parts t) (hpt : (T.facts p).handleTo = some t) :
    shareTypes T (.typeArg loc .state [t]) ≠ none := by
  obtain ⟨p₀, hp₀⟩ :
      ∃ p₀, (T.parts t).find? (fun p => (T.facts p).handleTo == some t) = some p₀ := by
    cases hf : (T.parts t).find? (fun p => (T.facts p).handleTo == some t) with
    | some p₀ => exact ⟨p₀, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      exact (hf p hp (by simp [hpt])).elim
  intro hnone
  simp only [shareTypes, List.foldl_cons, List.foldl_nil, hp₀, hlin] at hnone
  cases hplace : (T.facts t).placesAsState <;> simp [hplace] at hnone

theorem noLinearSelfHandle : NoLinearSelfHandle := by
  intro C P _ c env T ty m hclosed htyped hjudge hreach o hlin hself
  obtain ⟨p, hp, hpt⟩ := holdsHandle_part T ty m hclosed (htyped m hreach) hself
  exact shareTypes_refuses_self_handle T "" (ty o) p hlin hp hpt (hjudge o "" hlin)

end Kernel
