module

public import Whitefoot.SoloOffsets
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-!
# The strands of a visit (PAR-1, PAR-2)

A visit (`MemberVisits`) starts at a member's birth and may go on as a member of a
site inside it. The strand that arrives descends from the member
(`MemberVisits.under`), and a strand entered began in one of the regions the
statement lies in, launched from the member's own statements
(`MemberVisits.entered`). `stages` finds the visits of an execution by computation.
-/

@[expose] public section


namespace Kernel

variable {c : Started SiteCode} {env : Env} {fn : String} {os : List SiteOffset} {regions : List SPos}
  {first y z : StrandId} {start u v : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}

/-! ## The strand that arrives -/

/-- The launch entered is one that `MemberStarts` names. -/
theorem MemberEnters.starts (e : MemberEnters c env fn regions u y v z) :
    ∃ g i, rowFrame? u (.strand y) = some g ∧ MemberStarts c env u g i z v := by
  obtain ⟨g, top⟩ := Option.isSome_iff_exists.mp e.stands
  obtain ⟨st, look, _⟩ := (Option.any_eq_true _ _).mp e.own
  obtain ⟨key, mem, new, taken⟩ := e.child
  have id : st.id = y := Lineage.foundId look
  refine ⟨g, key.index, top, ⟨st, by rw [id]; exact look, ?_, by rw [id]; exact e.step⟩, key, mem, new, taken, rfl⟩
  simp only [rowFrame?, look, Option.bind_some] at top
  split at top
  · exact top
  · cases top

/-- What the origins of a machine's strands keep under any step, of the member
alone or of a launch: a visit's machines need not be reached from the entry. -/
def VisitSound (m : Machine SourcePt) : Prop := FrameStep.Inv m ∧ StrandOrigins.Everyone m

theorem VisitSound.of_reaches (h : Reaches c env (Machine.start c) u) : VisitSound u :=
  reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) VisitSound
    ⟨FrameStep.inv_start c, StrandOrigins.everyone_start c⟩
    (fun _ _ _ _ h step => ⟨(FrameStep.stepAt_rel h.1 step).now, StrandOrigins.everyone_step h.1 h.2 step⟩) h

theorem VisitSound.step (h : VisitSound u) (step : stepBy c env u y = some v) : VisitSound v :=
  have at_ : stepAt c env u (.strand y) = some v := step
  ⟨(FrameStep.stepAt_rel h.1 at_).now, StrandOrigins.everyone_step h.1 h.2 at_⟩

/-- A member entered is numbered below the strand that launched it. -/
theorem MemberEnters.under (e : MemberEnters c env fn regions u y v z) (h : VisitSound u) : y <+: z := by
  have at_ : stepAt c env u (.strand y) = some v := e.step
  obtain ⟨_, top, _⟩ := (Option.any_eq_true _ _).mp e.region
  obtain ⟨t, look, _⟩ := Option.bind_eq_some_iff.mp top
  rcases StrandOrigins.moved h.1 h.2 at_ with bad | ⟨x, w, found, moved⟩
  · cases bad
  have found : u.strand? y = some x := found
  have ne : z ≠ y := by
    rintro rfl
    rw [e.fresh] at found
    cases found
  rcases moved.others z t ne look with old | ⟨_, j, _, eq⟩
  · rw [e.fresh] at old
    cases old
  · rw [eq]
    exact (((h.2 y x found).origin h.1 found).under).trans (List.prefix_append _ _)

/-- The strand that runs last is the member's or descends from it. -/
theorem MemberVisits.under (path : MemberVisits c env fn os regions first start initial y u seen L) (h : VisitSound start) :
    VisitSound u ∧ first <+: y := by
  induction path with
  | start => exact ⟨h, List.prefix_refl _⟩
  | stay _ edge ih => exact ⟨ih.1.step edge, ih.2⟩
  | enter _ e ih => exact ⟨ih.1.step e.step, ih.2.trans (e.under ih.1)⟩

/-- A strand that is not the member's own began in one of the regions, launched
from the member's own statements. -/
theorem MemberVisits.entered (path : MemberVisits c env fn os regions first start initial y u seen L) :
    y = first ∨ ∃ z a b, MemberEnters c env fn regions a z b y := by
  induction path with
  | start => exact .inl rfl
  | stay _ _ ih => exact ih
  | enter _ e _ => exact .inr ⟨_, _, _, e⟩

/-! ## Visits by computation -/

namespace MemberVisit

/-- The members a strand's launch begins that the statement lies in. `own` is
the test of its frames. -/
def entering (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (regions : List SPos) (y : StrandId) (u : Machine SourcePt) : List (StrandId × Machine SourcePt) :=
  match stepBy c env u y with
  | none => []
  | some v =>
    if own y u && (rowFrame? u (.strand y)).isSome then
      (v.members.filter fun (z, k) => k.taken && !u.members.contains (z, k) && (u.strand? z).isNone &&
        beginsIn fn regions z v).map fun x => (x.1, v)
    else []

theorem entering_sound {x : StrandId × Machine SourcePt}
    (h : x ∈ entering ownStatements c env fn regions y u) : MemberEnters c env fn regions u y x.2 x.1 := by
  unfold entering at h
  split at h
  · cases h
  · rename_i v step
    split at h
    · rename_i both
      obtain ⟨own, stands⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨⟨z, k⟩, mem, rfl⟩ := List.mem_map.mp h
      obtain ⟨listed, test⟩ := List.mem_filter.mp mem
      obtain ⟨rest, region⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨rest, fresh⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨taken, new⟩ := Bool.and_eq_true_iff.mp rest
      refine ⟨own, stands, step, ⟨k, listed, ?_, taken⟩, Option.isNone_iff_eq_none.mp fresh, region⟩
      intro old
      rw [List.contains_iff_mem.mpr old] at new
      cases new
    · cases h

/-- Where a visit is: the strand that runs, its machine, what it read and the
ledger. -/
structure Stage where
  strand : StrandId
  machine : Machine SourcePt
  seen : List (Option Nat)
  ledger : Ledger

/-- The machines one more step of a visit gives. -/
def Stage.next (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (os : List SiteOffset) (regions : List SPos) (a : Stage) : List Stage :=
  ((stepBy c env.solo a.machine a.strand).toList.map fun v =>
    Stage.mk a.strand v (seenAt a.strand fn os v a.seen) (a.ledger.step c.code a.machine (.strand a.strand) v)) ++
  (entering own c env fn regions a.strand a.machine).map fun x =>
    Stage.mk x.1 x.2 (seenAt x.1 fn os x.2 a.seen) (a.ledger.step c.code a.machine (.strand a.strand) x.2)

/-- Where the visits of at most so many steps are. -/
def stages (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (os : List SiteOffset) (regions : List SPos) : Nat → Stage → List Stage
  | 0, a => [a]
  | n + 1, a => a :: (a.next own c env fn os regions).flatMap (stages own c env fn os regions n)

theorem stages_sound {n : Nat} {a b : Stage}
    (path : MemberVisits c env fn os regions first start initial a.strand a.machine a.seen a.ledger)
    (h : b ∈ stages ownStatements c env fn os regions n a) :
    MemberVisits c env fn os regions first start initial b.strand b.machine b.seen b.ledger := by
  induction n generalizing a with
  | zero =>
    rw [List.mem_singleton.mp h]
    exact path
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | later
    · exact path
    · obtain ⟨d, mem, rest⟩ := List.mem_flatMap.mp later
      refine ih ?_ rest
      rcases List.mem_append.mp mem with stay | enter
      · obtain ⟨v, step, rfl⟩ := List.mem_map.mp stay
        exact .stay path (Option.mem_toList.mp step)
      · obtain ⟨x, entered, rfl⟩ := List.mem_map.mp enter
        exact .enter path (entering_sound entered)

#print axioms stages_sound

end MemberVisit

#print axioms MemberVisits.under
#print axioms MemberVisits.entered

end Kernel
