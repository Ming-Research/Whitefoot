import Whitefoot.ConcurrencyLemmas

/-!
# The three simulation statements from the pieces (block A, #514)

`PermissionKeepsInOrder`, `HostEffectsFollowSharedState` and
`NonCompletingIteration` follow from the three pieces of the simulation
(`SerialMatchesInOrder`, `TakenReordersToSerial`, `LateStepsLeave`) and
`ChapterTwelveRaceFree`, which gives the pieces the race freedom of the
execution they rearrange (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`,
section 6). Each theorem is `x_of`: the statement stays open in
`theorems.txt` until the pieces are proved, and block Z (#822) then writes the
statement's theorem from it. Where every member of a taken site completed no
origin is late, so the rearrangement has no late step, and direction (b) of
`PermissionKeepsInOrder` is pieces 1 and 2; the other two statements take
their late host events from piece 3.
-/

namespace Kernel

theorem permissionKeepsInOrder_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hRace : ChapterTwelveRaceFree) : PermissionKeepsInOrder := by
  intro C P Q _ c env J V den T hsound hperm hstart hacc hnx
  obtain ⟨ha, hb⟩ := hSerial C P Q c env J V den T hsound hperm hstart hacc hnx
  refine ⟨fun m r f l fin ret => ?_, fun m r f l cov nt fin comp => ?_⟩
  · obtain ⟨m', s, fin', same, en, hist⟩ := ha m r f l fin ret
    exact ⟨m', s.reaches, fin', same, en, hist⟩
  · have tf : TakenFaithful c env J V den T m :=
      ⟨hsound, hperm, hstart, hacc, hnx, r, f, l, cov, nt, hRace C P Q c env J V den m hsound hperm hstart r f⟩
    obtain ⟨env', m₁, m₂, re, hns⟩ := hReorder C P Q c env J V den T m tf
    have e : m₂ = m₁ := re.late.eq_of_none (not_afterIncomplete_of_complete comp)
    obtain ⟨m', r', en', hist', hfin⟩ := hb m env' m₁ m₂ tf re
    obtain ⟨fin', _, hsame⟩ := hfin (hns fin)
    have comp₁ : MembersComplete m₁ := e ▸ re.matched.membersComplete comp
    have st₁ : SameStore m₁.store m.store := e ▸ re.matched.store
    have en₁ : m₁.ended = m.ended := e ▸ re.matched.ended
    have ho : HostOrderAdmits m (history m₁.trace) (history m.trace) := e ▸ re.hostOrder
    obtain ⟨h₁, hs, hp⟩ := ho
    exact ⟨env', m', re.reordering, r', fin', fun x => (st₁ x).symm.trans (hsame comp₁ x), en'.trans en₁,
      ⟨h₁, hs, hp.trans hist'⟩⟩

theorem hostEffectsFollowSharedState_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hLate : LateStepsLeave) (hRace : ChapterTwelveRaceFree) : HostEffectsFollowSharedState := by
  intro C P Q _ c env J V den T m hsound hperm hstart hacc hnx r f l cov nt
  have tf : TakenFaithful c env J V den T m :=
    ⟨hsound, hperm, hstart, hacc, hnx, r, f, l, cov, nt, hRace C P Q c env J V den m hsound hperm hstart r f⟩
  obtain ⟨env', m₁, m₂, re, _⟩ := hReorder C P Q c env J V den T m tf
  obtain ⟨_, _, _, late, hlate, hmerge⟩ := hLate C P Q c env J V den T m env' m₁ m₂ tf re
  obtain ⟨_, hb⟩ := hSerial C P Q c env J V den T hsound hperm hstart hacc hnx
  obtain ⟨m', r', _, hist', _⟩ := hb m env' m₁ m₂ tf re
  obtain ⟨merged, hm', hproj⟩ := Merge.along Event.proj hmerge hist'
  obtain ⟨h₁, hs, hp⟩ := re.hostOrder
  exact ⟨env', m', late, merged, re.reordering, r', hlate, hm', ⟨h₁, hs, hp.trans hproj.symm⟩⟩

theorem nonCompletingIteration_of (hSerial : SerialMatchesInOrder) (hReorder : TakenReordersToSerial)
    (hLate : LateStepsLeave) (hRace : ChapterTwelveRaceFree) : NonCompletingIteration := by
  intro C P Q _ c env J V den T m _ _ _ hsound hperm hstart hacc hnx r f l cov nt fin _ _ _ _
  have tf : TakenFaithful c env J V den T m :=
    ⟨hsound, hperm, hstart, hacc, hnx, r, f, l, cov, nt, hRace C P Q c env J V den m hsound hperm hstart r f⟩
  obtain ⟨env', m₁, m₂, re, hns⟩ := hReorder C P Q c env J V den T m tf
  obtain ⟨hend, hstate, hhold, late, hlate, hmerge⟩ := hLate C P Q c env J V den T m env' m₁ m₂ tf re
  obtain ⟨_, hb⟩ := hSerial C P Q c env J V den T hsound hperm hstart hacc hnx
  obtain ⟨m', r', en', hist', hfin⟩ := hb m env' m₁ m₂ tf re
  obtain ⟨fin', hheld, _⟩ := hfin (hns fin)
  obtain ⟨merged, hm', hproj⟩ := Merge.along Event.proj hmerge hist'
  obtain ⟨h₁, hs, hp⟩ := re.hostOrder
  refine ⟨env', m', late, merged, re.reordering, r', fin', en'.trans (hend.symm.trans re.matched.ended),
    fun o hu => ?_, hlate, hm', ⟨h₁, hs, hp.trans hproj.symm⟩⟩
  have hno : ∀ st ∈ m₁.strands, o ∉ st.holding := by
    intro st hst ho
    obtain ⟨st', hst', ho'⟩ := ((hhold o).trans (re.matched.holding o)).mp ⟨st, hst, ho⟩
    exact hu.1 st' hst' ho'
  exact (hheld o hno).trans ((hstate o hu).symm.trans (re.matched.store _))

end Kernel
