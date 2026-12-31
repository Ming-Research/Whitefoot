module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.OpenOrders

/-!
# The three simulation statements from the pieces (block A, #514)

`PermissionKeepsInOrder`, `HostEffectsFollowSharedState` and
`NonCompletingIteration` follow from the three pieces of the simulation
(`SerialMatchesInOrder`, `TakenReordersToSerial`, `LateStepsLeave`) and
`ChapterTwelveRaceFree`, which gives the pieces the race freedom of the
execution they rearrange (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`,
section 6). Each theorem is `x_of`: the statement stays open (`open/`)
until the pieces are proved, and block Z (#822) then writes the
statement's theorem from it. Where every member of a taken site completed no
origin is late, so the rearrangement has no late step, and direction (b) of
`PermissionKeepsInOrder` is pieces 1 and 2; the other two statements take
their late host events from piece 3.
-/

@[expose] public section


namespace Kernel

variable {C P Q : Type} [Code C P]

/-- The premises of the pieces that rearrange an execution: no race in its
trace is `ChapterTwelveRaceFree`'s, which takes only the members' premises of
that execution. -/
private theorem takenFaithful (hRace : ChapterTwelveRaceFree) {c : C} {env : Env} {J : Judges Q}
    {T : CellDomain} {m : Machine P} (facts : ChoiceFaithful (P := P) c env J T)
    (handles : HandlesFaithful (P := P) c env) (r : Reaches c env (Machine.start c) m)
    (cov : OrdersCover env m) (nt : ¬ HostTerminated m) : TakenFaithful c env J T m :=
  have ⟨⟨V, den, h⟩, _⟩ := facts env m (.refl env) r
  ⟨facts, handles, r, cov, nt, hRace C P Q c env J V den m h.separation h.permitted h.values r h.faithful⟩

/-- Where no origin is late, the serial part is the whole rearrangement. -/
theorem LateAside.eq_of_none {c : C} {env : Env} {last m₁ m₂ : Machine P}
    (hno : ∀ x, ¬ AfterIncomplete last x) (h : LateAside c env last m₁ m₂) : m₂ = m₁ := by
  rcases h with h | ⟨u₁, u₂, s, _, h, h₁, h₂, _, _, _⟩
  · exact h.eq_of_none hno
  · have e := h.eq_of_none hno
    subst e
    exact Option.some.inj (h₂.symm.trans (openOrdersAllowEveryStep C P c env u₂ m₁ s h₁))

theorem permissionKeepsInOrder_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hRace : ChapterTwelveRaceFree) : PermissionKeepsInOrder := by
  intro C P Q _ c env J T facts handles
  refine ⟨fun m r fin ret => ?_, fun m r cov nt fin settled => ?_⟩
  · obtain ⟨m', s, fin', same, en, hist⟩ := (hSerial C P Q c env J T facts).1 m r fin ret
    exact ⟨m', s.reaches, fin', same, en, hist⟩
  · have tf := takenFaithful hRace facts handles r cov nt
    obtain ⟨env', m₁, m₂, re, hns⟩ := hReorder C P Q c env J T m tf
    have e : m₂ = m₁ := LateAside.eq_of_none (not_afterIncomplete_of_complete settled.complete) re.late
    subst e
    have same := re.matched settled.owes
    obtain ⟨m', r', en', hist', hfin⟩ :=
      (hSerial C P Q c env' J T (facts.within (re.reordering.within re.choice))).2 m₂ re.serial
        fun h => nt (re.hostOrder.hostTerminated h)
    obtain ⟨fin', _, hsame⟩ := hfin (hns fin fun _ => settled.owes)
    obtain ⟨h₁, hs, hp⟩ := re.hostOrder
    exact ⟨env', m', re.reordering, r', fin',
      fun x => (same.store x).symm.trans (hsame (same.settled.mpr settled) x), en'.trans re.ended,
      ⟨h₁, hs, hp.trans hist'⟩⟩

theorem hostEffectsFollowSharedState_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hLate : LateStepsLeave) (hRace : ChapterTwelveRaceFree) : HostEffectsFollowSharedState := by
  intro C P Q _ c env J T m facts handles r cov nt
  have tf := takenFaithful hRace facts handles r cov nt
  obtain ⟨env', m₁, m₂, re, _⟩ := hReorder C P Q c env J T m tf
  obtain ⟨_, _, _, late, hlate, hmerge⟩ := hLate C P Q c env J T m env' m₁ m₂ tf re
  obtain ⟨m', r', _, hist', _⟩ :=
    (hSerial C P Q c env' J T (facts.within (re.reordering.within re.choice))).2 m₁ re.serial
      fun h => nt (re.hostOrder.hostTerminated (hmerge.hostTerminated h))
  obtain ⟨merged, hm', hproj⟩ := Merge.along Event.proj hmerge hist'
  obtain ⟨h₁, hs, hp⟩ := re.hostOrder
  exact ⟨env', m', late, merged, re.reordering, r', hlate, hm', ⟨h₁, hs, hp.trans hproj.symm⟩⟩

theorem nonCompletingIteration_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hLate : LateStepsLeave) (hRace : ChapterTwelveRaceFree) : NonCompletingIteration := by
  intro C P Q _ c env J T m facts handles r cov nt fin owes _
  have tf := takenFaithful hRace facts handles r cov nt
  obtain ⟨env', m₁, m₂, re, hns⟩ := hReorder C P Q c env J T m tf
  obtain ⟨hend, hstate, hhold, late, hlate, hmerge⟩ := hLate C P Q c env J T m env' m₁ m₂ tf re
  obtain ⟨m', r', en', hist', hfin⟩ :=
    (hSerial C P Q c env' J T (facts.within (re.reordering.within re.choice))).2 m₁ re.serial
      fun h => nt (re.hostOrder.hostTerminated (hmerge.hostTerminated h))
  obtain ⟨fin', hheld, _⟩ := hfin (hns fin owes)
  obtain ⟨merged, hm', hproj⟩ := Merge.along Event.proj hmerge hist'
  obtain ⟨h₁, hs, hp⟩ := re.hostOrder
  refine ⟨env', m', late, merged, re.reordering, r', fin', en'.trans (hend.symm.trans re.ended),
    fun o hu => ?_, hlate, hm', ⟨h₁, hs, hp.trans hproj.symm⟩⟩
  have hno : ∀ st ∈ m₁.strands, o ∉ st.holding := by
    intro st hst ho
    obtain ⟨st', hst', ho'⟩ := ((hhold o).trans (re.holding o)).mp ⟨st, hst, ho⟩
    exact hu.1 st' hst' ho'
  exact (hheld o hno).trans ((hstate o hu).symm.trans (re.states o))

end Kernel
