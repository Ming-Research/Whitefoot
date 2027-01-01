module

public import Whitefoot.Concurrency
public import Whitefoot.OwnProofs.Overlap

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

@[expose] public section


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

theorem accumulatingPair_comm (acc : Nat → Option AccBy) (a b : Use) :
    accumulatingPair acc a b = accumulatingPair acc b a := by
  unfold accumulatingPair
  cases a.cell? <;> cases b.cell? <;> try rfl
  rename_i c d
  by_cases h : c = d
  · subst h
    rfl
  · have h' : d ≠ c := fun e => h e.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

/-- What the pair judgment gives of two accesses taken in the other order,
of which one writes and which are no pair of accumulating accesses. -/
theorem proved_of_pairOk {sep : Q → Q → Derived} {acc : Nat → Option AccBy} {a b : FootAccess Q}
    {p q : Q} (ha : a.own = false) (hb : b.own = false)
    (writes : (a.use.writes || b.use.writes) = true)
    (ordinary : accumulatingPair acc a.use b.use = false)
    (pa : a.place = some p) (pb : b.place = some q) (h : pairOk sep acc b a = true) :
    sep q p = .proved := by
  have writes' : (b.use.writes || a.use.writes) = true := by
    rw [Bool.or_comm]
    exact writes
  rw [accumulatingPair_comm] at ordinary
  simpa [pairOk, ha, hb, writes', ordinary, pa, pb] using h

/-- Two places of two distinct members are apart where the derivation proves
the pair in both orders: a certificate's proof is read in the order of the
two iterations, and one without a certificate in either. -/
theorem apart_of_proved {J : Judges Q} {V : Views Q} {den : Denotes Q} (sound : SeparationSound J V den)
    {o : StrandId} {n k k' : Nat} {sep : Q → Q → Derived}
    (valid : sep = J.separate ∨ ∃ l b rels, V o n = .certified l ∧
      judgeProofSteps (J.steps l) b l.steps = .ok rels ∧ sep = J.separateWith rels)
    {p q : Q} {x y : Place} (ne : k ≠ k') (hx : den o n k p x) (hy : den o n k' q y)
    (forth : sep p q = .proved) (back : sep q p = .proved) : x.clashes y = false := by
  rcases valid with rfl | ⟨l, b, rels, view, steps, rfl⟩
  · exact sound o n k k' p q x y ne hx hy (.inl forth)
  · rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact sound o n k k' p q x y ne hx hy (.inr ⟨lt, l, b, rels, view, steps, forth⟩)
    · have h := sound o n k' k q p y x ne.symm hy hx (.inr ⟨gt, l, b, rels, view, steps, back⟩)
      exact ov_clear_flip h

/-- Both comparisons give strict separation when either root is ordinary.
Physical writes supply this evidence after redirection and coverage. -/
theorem PositionReadsApart.ordinary {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (h : PositionReadsApart J V den) :
    PositionReadsRespect (fun x y => x.root.isFrozen = false ∨ y.root.isFrozen = false →
      x.overlaps y = false) J V den := by
  have strict {x y : Place} (ok : x.clashes y = false)
      (ordinary : x.root.isFrozen = false ∨ y.root.isFrozen = false) : x.overlaps y = false :=
    ordinary.elim (fun nf => ov_unfrozen nf ok) (fun nf => ov_unfrozen_right nf ok)
  exact ⟨fun o n i j p q w y ne words stands writes sep =>
    strict (h.1 o n i j p q w y ne words stands writes sep),
    fun o n i p x w found => strict (h.2 o n i p x w found)⟩

/-- What `PositionReadsApart` gives of a word the first member's place is found
through and a place the second member writes, where the pair is proved apart
in both orders. -/
theorem word_of_proved {J : Judges Q} {V : Views Q} {den : Denotes Q} (sound : PositionReadsApart J V den)
    {o : StrandId} {n k k' : Nat} {sep : Q → Q → Derived}
    (valid : sep = J.separate ∨ ∃ l b rels, V o n = .certified l ∧
      judgeProofSteps (J.steps l) b l.steps = .ok rels ∧ sep = J.separateWith rels)
    {p q : Q} {w y : Place} (ne : k ≠ k') (hw : (den o n).words k p w) (hy : den o n k' q y)
    (writes : ∃ v ∈ ((V o n).member k').accesses, v.own = false ∧ v.place = some q ∧ v.use.writes = true)
    (forth : sep p q = .proved) (back : sep q p = .proved) : w.clashes y = false := by
  rcases valid with rfl | ⟨l, b, rels, view, steps, rfl⟩
  · exact sound.1 o n k k' p q w y ne hw hy writes (.inl forth)
  · exact sound.1 o n k k' p q w y ne hw hy writes (.inr ⟨l, b, rels, view, steps, forth, back⟩)

/-- The word a member reads to find a place it reads or writes overlaps no ordinary
place another member's view writes, wherever the judgment permits the pair:
where the two places are proved apart, and where the two are uses of one
accumulated cell, whose places `cell` keeps off the word. -/
theorem word_of_pair {J : Judges Q} {V : Views Q} {den : Denotes Q} (sound : PositionReadsApart J V den)
    {o : StrandId} {n k k' : Nat} {sep : Q → Q → Derived}
    (valid : sep = J.separate ∨ ∃ l b rels, V o n = .certified l ∧
      judgeProofSteps (J.steps l) b l.steps = .ok rels ∧ sep = J.separateWith rels)
    {acc : Nat → Option AccBy} {u v : FootAccess Q} {p q : Q} {w y : Place} (ne : k ≠ k')
    (listed : v ∈ ((V o n).member k').accesses) (hu : u.own = false) (hv : v.own = false)
    (pu : u.place = some p) (pv : v.place = some q) (writes : v.use.writes = true)
    (hw : (den o n).words k p w) (hy : den o n k' q y)
    (cell : accumulatingPair acc u.use v.use = true → y.overlaps w = false)
    (forth : pairOk sep acc u v = true) (back : pairOk sep acc v u = true) : w.clashes y = false := by
  have either : (u.use.writes || v.use.writes) = true := by rw [writes, Bool.or_true]
  cases both : accumulatingPair acc u.use v.use with
  | true =>
    have h := cell both
    refine ov_outside_of fun _ => ?_
    simpa only [Place.overlaps, Bool.or_comm] using h
  | false =>
    have proved : sep p q = .proved := by
      simpa [pairOk, hu, hv, either, both, pu, pv] using forth
    exact word_of_proved sound valid ne hw hy ⟨v, listed, hv, pv, writes⟩ proved
      (proved_of_pairOk hu hv either both pu pv back)

theorem certificateGivesDisjointness : CertificateGivesDisjointness := by
  intro Q J V den l o n hsound hV hcert k k' a b hkk ha hb hao hbo hw hacc
  obtain ⟨bd, rels, hj, hfirst⟩ := steps_hold_of_certificate J l hcert
  have hpair := pairOk_of_firstOverlapping_none _ _ _ hfirst a b ha hb
  have hback := pairOk_of_firstOverlapping_none _ _ _ hfirst b a hb ha
  rcases hp : a.place with _ | p <;> rcases hq : b.place with _ | q <;>
    simp [pairOk, hao, hbo, hw, hacc, hp, hq] at hpair
  refine ⟨p, q, ?_, ?_, fun x y hx hy =>
    apart_of_proved (sep := J.separateWith rels) hsound (.inr ⟨l, bd, rels, hV, hj, rfl⟩) hkk hx hy hpair
      (proved_of_pairOk hao hbo hw hacc hp hq hback)⟩
  · simp
  · simp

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
