module

public import Whitefoot.CallProof.AloneAtLaunch
public import Whitefoot.ReadValues

/-!
# A run alone as a visit from the chosen launch (PAR-1, PAR-2)

`denotesAt` chooses a launch for each site, which need not be the one that the
execution at hand passed. Where the two start the member alike (`Twins`), the
member's run alone from its own start has a twin from the chosen one. The twin is
a visit, so it gives the offsets of a statement the numbers that the member reads
there (`alone_value`). Of the store it compares the bindings these offsets name
and nothing else, since two launches of one member may find different stores.
An offset fixed when the member formed a reference keeps the number that the twin
has for it (`VisitSaved`).
-/

@[expose] public section


namespace Kernel.CallProof.AloneAtLaunch

open SoloAgreement PlaceWalk

variable {c : Started SiteCode} {env : Env} {m₀ start q₀ n u w : Machine SourcePt} {f g : Frame SourcePt}
  {y first : StrandId} {k : MemberKey}

/-- A visit goes on while its strand runs alone. -/
theorem visit_along {fn : String} {os : List SiteOffset} {regions : List SPos} {initial L : Ledger}
    {seen : List (Option Nat)} (run : StepsAlone c env.solo y (fun _ => True) u w)
    (path : MemberVisits c env fn os regions first start initial y u seen L) :
    ∃ seen' L', MemberVisits c env fn os regions first start initial y w seen' L' := by
  induction run generalizing seen L with
  | refl => exact ⟨_, _, path⟩
  | step _ _ _ _ edge _ ih => exact ih (path.stay edge)

/-- The strand stands at the same statement on both runs. -/
theorem same_stand {gone : ActId → Prop} (A : Agree gone y u w) (fn : String) (here : SPos) :
    standsAt y fn here w = standsAt y fn here u ∧ rowFrame? w (.strand y) = rowFrame? u (.strand y) := by
  have top : rowFrame? w (.strand y) = rowFrame? u (.strand y) := by
    simp only [rowFrame?, A.strand]
  exact ⟨by unfold standsAt; rw [top, A.strand], top⟩

/-- A binding of an activation that both hold alike has one number. -/
theorem same_count {gone : ActId → Prop} (A : Agree gone y u w) {r : String}
    (kept : ∀ act name, (memberBinding g r).root = .binding act name → ¬ gone act) :
    countIn w.store g r = countIn u.store g r := by
  have get : w.store.get? (memberBinding g r) = u.store.get? (memberBinding g r) := by
    unfold Store.get?
    rw [A.roots _ kept]
  unfold countIn
  rw [get]

/-- **The values of a statement of a member that runs alone**, as the chosen
launch's reading has them. `kept` asks that each offset's binding belongs to an
activation the two starts hold alike, as the member's own does (`own_kept`). -/
theorem alone_value {history : Machine SourcePt → Ledger} {q : SitePlace} {v : Valuation}
    (T : Twins c env m₀ f y k start q₀) (run : StepsAlone c env.solo y (fun _ => True) start n)
    (stands : standsAt y q.fn q.here n = true) (top : rowFrame? n (.strand y) = some g)
    (fixed : FixedBefore c env history m₀ f q v)
    (reads : ∀ n', Agree (fun act => ¬ Same act start q₀) y n n' →
      ReadHere n g q v (VisitSaved c env history m₀ f q y q₀ y n'))
    (kept : ∀ (i : Nat) (r : String), q.offsets[i]? = some (SiteOffset.value r q.here) →
      ∀ act name, (memberBinding g r).root = .binding act name → Same act start q₀) :
    SiteValue c env m₀ f k.index q v history := by
  obtain ⟨n', run', A⟩ := T.run run
  obtain ⟨seen, L, path⟩ := visit_along run' (MemberVisits.start (c := c) (env := env) (fn := q.fn) (os := q.offsets)
    (regions := q.nestedRegions) (first := y) (start := q₀) (initial := (history m₀).handoff c.code m₀ f q₀))
  obtain ⟨there, frame⟩ := same_stand A q.fn q.here
  refine visit_value T.begins path (there.trans stands) (frame.trans top) fixed fun i o hit here => ?_
  obtain ⟨r, rfl, count⟩ | saved := reads n' A i o hit here
  case inr => exact .inr saved
  exact .inl ⟨r, rfl, (same_count A fun act name root gone => gone (kept i r hit act name root)).trans count⟩

/-- The member's own activations are alike at the two starts. -/
theorem own_kept (T : Twins c env m₀ f y k start q₀) {act : ActId} (under : y <+: act.1) : Same act start q₀ :=
  Classical.byContradiction fun no => T.far act no under

#print axioms alone_value
#print axioms own_kept

end Kernel.CallProof.AloneAtLaunch
