module

public import Whitefoot.CallProof.MemberRedirect
public import Whitefoot.CallProof.PhysicalLaunch
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.LaunchPlacesProof

/-! # Comparing a member's access with a sibling write [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {r : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k l : MemberKey} {a d : Access}

/-- The writer need not be a call. Its actual mode forces resolution of
both external places, even when the left access only reads a position word. -/
theorem listed_apart (run : RunTo c env ms p)
    (W : WriterFacts J r (ms j) g members.length cells z l d)
    (grounds : LaunchGroundsAt J r (ms j) g) (spared : WritesSpareWordsAt r (ms j) g)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (R : MemberLaunch c env ms p j st g members cells next z l)
    (ne : k.index ≠ l.index)
    (prospect : ListedAt r.views (physical c r.views (launchDenotes r)) (ms p) (ms j) g y k a)
    (actual : ListedAt r.views (physical c r.views (launchDenotes r)) (ms p) (ms j) g z l d)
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
  obtain ⟨sep, valid, pairs, backs⟩ := Ordinary.permittedPairs _ W.fits W.permits L.index R.index ne
  have pair := pairs u hu v hv
  have back := backs u hu v hv
  have hw := vw writing
  have nf : d.place.root.isFrozen = false := by
    have writable := actual.notImmutable notRight writing
    cases h : d.place.root <;> first | rfl | simp [h, Root.immutableB] at writable
  have ordinary := W.ordinary (D := physical c r.views (launchDenotes r) (ms j) g) notRight hv vc
    (fun i hi use q x place selected => Physical.cell (v := r.views g.point)
      (count := cellCount c g.point) (r := starterRedirect (ms j) g)
      (by rw [cellCount_at L.site]; exact hi) hv place use selected) u.use
  rcases uc with ua | ⟨q, x, ua, hx, ca⟩ | ⟨_, q, x, ua, hx, ca, _⟩ <;>
    rcases vc with vb | ⟨b, t, vb, ht, cd⟩ <;>
    simp [pairOk, un, vn, hw, ordinary, ua, vb] at pair
  · obtain ⟨_, hx, ix⟩ := hx
    obtain ⟨_, ht, it⟩ := ht
    exact ov_unfrozen_right nf (ov_clear_covers (ix.clear it (apart_of_proved grounds.separation (o := k.origin) (n := k.site)
      valid ne hx ht pair (proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary ua vb back))) ca cd)
  · obtain ⟨_, hx, ix⟩ := hx
    obtain ⟨_, ht, it⟩ := ht
    exact ov_unfrozen_right nf (ov_clear_covers (ix.clear it (word_of_proved (grounds.positions spared) (o := k.origin) (n := k.site)
      valid ne hx ht ⟨v, hv, vn, vb, hw⟩ pair
      (proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary ua vb back))) ca cd)

end Kernel.CallProof
