module

public import Whitefoot.ConcurrencyProof.MemberPrefixes
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.MemberPlaces

/-! # The family of launches along a finite prefix (#1132)

The family is carried forward one step at a time from the start, whose
machine has no members. Each step keeps the assignments of surviving keys and
assigns the committed successor to each pair it adds. A step of another
strand or of the host keeps each surviving position (#1135). The member's own step
advances its position or pauses it at a nested launch (the ordinary
transfer), or resumes a waiting starter from the launch it paused at (the
join transfer). A starter whose children have not all completed takes no
step, so no earlier member has to return first.
-/

@[expose] public section


namespace Kernel

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain}

open Classical in
/-- The launches after one step: the old pairs keep theirs, and each pair
the step adds is launched at the successor. -/
noncomputable def nextBirth (a a' : Machine P) (birth : StrandId → MemberKey → Machine P) :
    StrandId → MemberKey → Machine P :=
  fun z key => if (z, key) ∈ a.members then birth z key else a'

private theorem nextBirth_old {a a' : Machine P} {birth : StrandId → MemberKey → Machine P}
    {z : StrandId} {key : MemberKey} (h : (z, key) ∈ a.members) :
    nextBirth a a' birth z key = birth z key := by
  simp [nextBirth, h]

private theorem nextBirth_new {a a' : Machine P} {birth : StrandId → MemberKey → Machine P}
    {z : StrandId} {key : MemberKey} (h : (z, key) ∉ a.members) :
    nextBirth a a' birth z key = a' := by
  simp [nextBirth, h]

/-- A waiting starter keeps the records of the children it awaits:
the path from its launch grows by the step and the assigned launches of its
pair and its children are the old ones. -/
private theorem suspensionNext {a a' : Machine P} {src : StepSource}
    {birth : StrandId → MemberKey → Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    {b : MemberSite P} {ids : List StrandId} {n : Machine P}
    (pause : MemberSuspension c env a birth y k st b ids n) (old : (y, k) ∈ a.members)
    (step : stepAt c env a src = some a') (kept : StepRecords a a' src.concerns)
    (sound : Lineage.Sound a' st) :
    MemberSuspension c env a' (nextBirth a a' birth) y k st b ids n := by
  refine ⟨pause.incomplete, pause.saved, pause.path.tail step, ?_, ?_⟩
  · rw [nextBirth_old old]
    exact pause.paused
  · intro z listed key atLaunch fresh
    obtain ⟨member, taken, assigned⟩ := pause.added z listed key atLaunch fresh
    have present := ((sound.joining _ _ _ pause.saved.waiting).1 z listed).1
    exact ⟨Lineage.key_survives (src := src) kept present (Lineage.self _) member, taken, by rw [nextBirth_old member]; exact assigned⟩

/-- One step of an unended prefix carries the family to the successor. -/
private theorem familyStep (births : MemberBirths) (other : MemberOtherStepCases)
    (places : MemberPlacesStable) (ordinary : MemberStepTransfers) (join : MemberJoinTransfers)
    {a a' : Machine P} {src : StepSource}
    (facts : MemberFacts c env J V den T a) (later : MemberFacts c env J V den T a')
    (live : a.ended = none) (still : a'.ended = none) (step : stepAt c env a src = some a')
    {birth : StrandId → MemberKey → Machine P} (family : MemberPrefixFamily c env a birth) :
    MemberPrefixFamily c env a' (nextBirth a a' birth) := by
  obtain ⟨kept, fresh, launched⟩ := births C P Q c env J V den T a a' src facts later live still step
  intro y k member taken
  by_cases old : (y, k) ∈ a.members
  · obtain ⟨st, lookup, state⟩ := family y k old taken
    by_cases own : src = .strand y
    · subst own
      have step' : stepBy c env a y = some a' := step
      cases done : st.completed with
      | true => simp [stepBy, stepStrand, live, lookup, done] at step'
      | false =>
        have stable := places C P Q c env J V den T a facts y k st old taken live done
        rcases state with ⟨n, pos⟩ | ⟨b, ids, n, pause⟩
        · have result := ordinary C P Q c env J V den T a facts y k st (birth y k) n old taken live
            pos done (stable.1 (birth y k) n pos)
          obtain ⟨t, advance⟩ := result.preserved step'
          rcases advance with ⟨u, pos', _⟩ | ⟨b, ids, wait, incomplete, before, starter, start⟩
          · exact ⟨t, pos'.strand, .inl ⟨u, by rw [nextBirth_old old]; exact pos'⟩⟩
          · refine ⟨t, wait.current, .inr ⟨b, ids, n, incomplete, ?_, ?_, ?_, ?_⟩⟩
            · rw [start]; exact wait
            · rw [start]; exact .refl _
            · rw [before, starter, nextBirth_old old]; exact pos
            · intro z _ key atLaunch notBefore
              rw [start] at atLaunch
              rw [before] at notBefore
              exact ⟨atLaunch, launched b wait.launch before start z key atLaunch notBefore,
                by rw [nextBirth_new notBefore, start]⟩
        · cases ready : waitingAtJoin a ids with
          | some child =>
            cases exhausted : a.exhausted env <;>
              simp [stepBy, stepStrand, live, lookup, done, exhausted, pause.saved.pending,
                pause.saved.waiting, ready] at step'
          | none =>
            have wait := pause.waiting family lookup
            have result := join C P Q c env J V den T a facts y k st b ids n old taken live wait done
              ready (stable.2 b ids n wait)
            obtain ⟨t, u, pos', _⟩ := result.preserved step' (birth y k) pause.paused
            exact ⟨t, pos'.strand, .inl ⟨u, by rw [nextBirth_old old]; exact pos'⟩⟩
    · have keep := (other C P Q c env J V den T a a' src facts later live still step y k st old taken
        (fun h => own h.symm) lookup).resolve_right (fun lost => lost.1 member)
      refine ⟨st, keep.1, ?_⟩
      rcases state with ⟨n, pos⟩ | ⟨b, ids, n, pause⟩
      · exact .inl ⟨n, by rw [nextBirth_old old]; exact keep.2 (birth y k) n pos⟩
      · have state := (Lineage.trackedPrefix (n := a') later.faithful.stayLocal
          later.faithful.sites later.permitted still ⟨later.reached, .refl _⟩).state
        exact .inr ⟨b, ids, n, suspensionNext pause old step kept (state.get keep.1)⟩
  · obtain ⟨_, st, _, pos⟩ := fresh y k member old taken
    exact ⟨st, pos.strand, .inl ⟨a', by rw [nextBirth_new old]; exact pos⟩⟩

/-- Carry a family from a machine on the path to the endpoint. -/
private theorem familyAlong (restrict : MemberFactsRestrict) (births : MemberBirths)
    (other : MemberOtherStepCases) (places : MemberPlacesStable) (ordinary : MemberStepTransfers)
    (join : MemberJoinTransfers) {m : Machine P} (facts : MemberFacts c env J V den T m)
    (live : m.ended = none) :
    ∀ {a w : Machine P}, Reaches c env a w → w = m → Reaches c env (Machine.start c) a →
      ∀ birth, MemberPrefixFamily c env a birth → ∃ birth, MemberPrefixFamily c env m birth := by
  intro a w path
  induction path with
  | refl a =>
    intro same _ birth family
    subst same
    exact ⟨birth, family⟩
  | step a a' w src step rest ih =>
    intro same fromStart birth family
    subst same
    have toNext : Reaches c env (Machine.start c) a' := fromStart.tail step
    have factsHere := restrict C P Q c env J V den T w facts a ⟨fromStart, .step _ _ _ src step rest⟩
    have factsNext := restrict C P Q c env J V den T w facts a' ⟨toNext, rest⟩
    have stillNext : a'.ended = none := by
      cases ended : a'.ended with
      | none => rfl
      | some v =>
        have back := reaches_from_ended rest (by simp [ended])
        subst back
        simp [ended] at live
    have liveHere : a.ended = none := by
      cases ended : a.ended with
      | none => rfl
      | some v =>
        rw [endedTakesNoStep C P c env a src (by simp [ended])] at step
        cases step
    exact ih rfl toNext _ (familyStep births other places ordinary join factsHere factsNext
      liveHere stillNext step family)

end

/-- #1132. Every unended finite prefix has a family, given the ordinary and
join transfers. -/
theorem memberPrefixPositions_of_cases (restrict : MemberFactsRestrict) (births : MemberBirths)
    (other : MemberOtherStepCases) (places : MemberPlacesStable) (ordinary : MemberStepTransfers)
    (join : MemberJoinTransfers) : MemberPrefixPositions := by
  intro C P Q _ c env J V den T m facts live
  refine familyAlong restrict births other places ordinary join facts live facts.reached rfl
    (.refl _) (fun _ _ => Machine.start c) ?_
  intro y k member _
  simp [Machine.start, Machine.startAt] at member

/-- The original transfer law suffices when no member records retire. -/
theorem memberPrefixPositions_of (restrict : MemberFactsRestrict) (births : MemberBirths)
    (other : MemberOtherSteps) (places : MemberPlacesStable) (ordinary : MemberStepTransfers)
    (join : MemberJoinTransfers) : MemberPrefixPositions := by
  refine memberPrefixPositions_of_cases restrict births ?_ places ordinary join
  intro C P Q code c env J V den T a b src facts later live still step y k st mem tk ne get
  exact .inl (other C P Q c env J V den T a b src facts later live still step y k st mem tk ne get)

theorem memberPrefixInduction : MemberPrefixInduction := fun ordinary join =>
  memberPrefixPositions_of_cases memberFactsRestrict memberBirths memberOtherSteps memberPlacesStable
    ordinary join

/-- No member of a taken site is stuck, given only the ordinary and join
transfers: the places, the restriction, the births and the other strands'
steps are proved. -/
theorem takenMemberStepsDefined_of_transfers (ordinary : MemberStepTransfers)
    (join : MemberJoinTransfers) : TakenMemberStepsDefined :=
  takenMemberStepsDefined_of memberPlacesStable ordinary join
    (memberPrefixesMatch_of_positions (memberPrefixInduction ordinary join))

end Kernel
