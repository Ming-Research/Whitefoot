import Whitefoot.CallProof.MemberTrace
import Whitefoot.ConcurrencyProof.LaunchAccesses
import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.LaunchPlacesProof

/-! # Comparing a member's access with a sibling write [PAR-1] -/

namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k l : MemberKey} {a d : Access}

/-- Two different indices suffice to rule out a singleton run. Nothing
about the form of another launch on this path is needed. -/
private theorem pair_view {views : SourcePt → SiteView Q}
    (read : ViewsHaveTheirMembers c.code J views)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (R : MemberLaunch c env ms p j st g members cells next z l)
    (ne : k.index ≠ l.index) :
    (views g.point).fitsLaunch true members.length = true ∧
      ∀ i, (views g.point).acc J i = none := by
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨s, here, ⟨_, _, entries⟩, _, _⟩ := SiteCode.launch_row (c := c.code) row
  obtain ⟨view, plain⟩ := read g.point s here
  refine ⟨?_, plain⟩
  unfold SourceSite.HasView at view
  cases form : s.form with
  | run =>
    simp only [form] at view entries
    obtain ⟨vs, view, length⟩ := view
    have count : members.length = s.count := by
      rw [mapM_ok_length entries]
      simp [SourceSite.positions]
    have hi := L.index
    have hj := R.index
    have more : s.count ≠ 1 := by omega
    rw [view]
    simp [SiteView.fitsLaunch, length, count, more]
  | loop | certified =>
    simp only [form] at view
    obtain ⟨_, view⟩ := view
    rw [view]
    rfl

/-- The writer need not be a call. Its actual mode forces resolution of
both external places, even when the left access only reads a position word. -/
theorem listed_apart (run : RunTo c env ms p)
    (read : ViewsHaveTheirMembers c.code J r.views)
    (permitted : PermittedLaunches c env J r.views (Machine.start c))
    (grounds : LaunchGroundsAt J r (ms j) g) (spared : WritesSpareWordsAt r (ms j) g)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (R : MemberLaunch c env ms p j st g members cells next z l)
    (ne : k.index ≠ l.index)
    (prospect : ListedAt r.views (launchDenotes r) (ms p) (ms j) g y k a)
    (actual : ListedAt r.views (launchDenotes r) (ms p) (ms j) g z l d)
    (writing : d.writes = true) : a.place.overlaps d.place = false := by
  by_cases root : a.place.root = d.place.root
  case neg => exact ov_overlaps_of_root root
  have mem := members_of_reaches (run.started L.begins.lt)
    (run.reaches L.begins.lt (Nat.le_refl _)) L.begins.listed
  have mem' := members_of_reaches (run.started R.begins.lt)
    (run.reaches R.begins.lt (Nat.le_refl _)) R.begins.listed
  obtain ⟨_, _, left, right⟩ := LaunchAccesses.sharedLaunch (run.started (Nat.le_refl _))
    mem mem' L.begins.taken R.begins.taken (L.origin.trans R.origin.symm) (L.count.trans R.count.symm)
  have notRight := Ordinary.notOtherRoot left right ne prospect mem'
  have notLeft := Ordinary.notOtherRoot right left ne.symm actual mem
  rw [root] at notRight
  rw [← root] at notLeft
  obtain ⟨u, hu, un, _, uc⟩ := prospect.listed notLeft (root.symm ▸ actual.notImmutable notRight writing)
  obtain ⟨_, v, hv, vn, vw, vc⟩ := (actual.ofWrite writing).resolve_left notRight
  obtain ⟨fits, plain⟩ := pair_view read L R ne
  have ok := permitted _ _ _ _ _ _ (run.started (Nat.le_of_lt L.begins.lt)) L.site L.choice
  obtain ⟨sep, valid, pairs, backs⟩ := Ordinary.permittedPairs _ fits ok L.index R.index ne
  have pair := pairs u hu v hv
  have back := backs u hu v hv
  have hw := vw writing
  have ordinary : accumulatingPair ((r.views g.point).acc J) u.use v.use = false := by
    unfold accumulatingPair
    split <;> simp [plain]
  rcases uc with ua | ⟨q, x, ua, hx, ca⟩ | ⟨_, q, x, ua, hx, ca, _⟩ <;>
    rcases vc with vb | ⟨b, t, vb, ht, cd⟩ <;>
    simp [pairOk, un, vn, hw, ordinary, ua, vb] at pair
  · exact ov_apart_of_covers (apart_of_proved grounds.separation (o := k.origin) (n := k.site)
      valid ne hx ht pair (proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary ua vb back)) ca cd
  · exact ov_apart_of_covers (word_of_proved (grounds.positions spared) (o := k.origin) (n := k.site)
      valid ne hx ht ⟨v, hv, vn, vb, hw⟩ pair
      (proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary ua vb back)) ca cd

end Kernel.CallProof
