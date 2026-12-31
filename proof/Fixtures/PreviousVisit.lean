import Whitefoot.MemberVisit

/-! # The reading of a member by one strand's own run

`SiteValue` took a value only where one strand ran the whole member, so that a
member of an inner site had no value beside a sibling that never returns
(`Fixtures/NestedVisit.lean`). It also took what a deeper call of the member's
function read at the same statement. The definitions are kept here to state
both, and to state where the two readings agree (`value_iff`). -/

namespace PreviousVisit

open Kernel

def standsAt (y : StrandId) (fn : String) (here : SPos) (u : Machine SourcePt) : Bool :=
  (rowFrame? u (.strand y)).any fun g =>
    g.point.fn == fn && g.point.pos == here && g.point.phase == 0 &&
      (u.strand? y).any fun st => st.frames.all (·.point.caller.isSome)

def offsetAt (y : StrandId) (fn : String) (u : Machine SourcePt) : SiteOffset → Option Nat
  | .lit n => some n
  | .value r here =>
    (u.strand? y).bind fun st =>
      match st.frames with
      | [] => none
      | g :: _ =>
        if st.frames.all (·.point.caller.isSome) && g.point.fn == fn && g.point.pos == here && g.point.phase == 0 then
          countIn u.store g r
        else none
  | _ => none

def seenAt (y : StrandId) (fn : String) (os : List SiteOffset) (u : Machine SourcePt) (seen : List (Option Nat)) :
    List (Option Nat) :=
  os.zipIdx.map fun (o, i) => (offsetAt y fn u o).or (seen[i]?.join)

inductive OffsetsSeen (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (os : List SiteOffset)
    (start : Machine SourcePt) (initial : Ledger) : Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start : OffsetsSeen c env y fn os start initial start (seenAt y fn os start []) initial
  | step {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      OffsetsSeen c env y fn os start initial u seen L → stepBy c env.solo u y = some v →
      OffsetsSeen c env y fn os start initial v (seenAt y fn os v seen) (L.step c.code u (.strand y) v)

def Value (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat)
    (q : SitePlace) (v : Valuation) : Prop :=
  (∀ i o, q.offsets[i]? = some o → q.localOffset o = false →
    launchOffset (launchLedger c env m₀ f) f.act o = some (v (.at i))) ∧
  ∃ y start u seen, MemberStarts c env m₀ f k y start ∧
    ∃ L, OffsetsSeen c env y q.fn q.offsets start
      ((ledgerAt c env m₀).step c.code m₀ (.strand f.act.1) start) u seen L ∧
      standsAt y q.fn q.here u = true ∧
      ∀ i o, q.offsets[i]? = some o → q.localOffset o = true →
        memberOffset c.code.base.params c.code.base.source u L y seen i o = some (v (.at i))

/-- The reading of a source's sites with the values of one strand's run. -/
noncomputable def reading (c : Started SiteCode) (env : Env) : LaunchReading SourcePt SitePlace String :=
  { siteReading c env with value := Value c env }

variable {c : Started SiteCode} {env : Env} {fn : String} {os : List SiteOffset} {y : StrandId}
  {start u : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}

theorem memberRole_called {pt : SourcePt} (h : pt.memberRole = true) : pt.caller.isSome = true := by
  cases eq : pt.caller with
  | none => simp [SourcePt.memberRole, SourcePt.inside, SourcePt.callAct?, eq] at h
  | some _ => rfl

/-- An arrival in the member's own statements was one before. -/
theorem stands_before {here : SPos} (h : Kernel.standsAt y fn here u = true) : standsAt y fn here u = true := by
  obtain ⟨g, top, at_⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨point, own⟩ := Bool.and_eq_true_iff.mp at_
  obtain ⟨st, look, roles⟩ := (Option.any_eq_true _ _).mp own
  have called : st.frames.all (·.point.caller.isSome) = true :=
    List.all_eq_true.mpr fun f mem => memberRole_called (List.all_eq_true.mp roles f mem)
  unfold standsAt
  rw [top, look]
  simp only [Option.any_some, point, called, Bool.and_self]

theorem seen_eq (own : ∀ o ∈ os, offsetAt y fn u o = Kernel.offsetAt y fn u o) :
    seenAt y fn os u seen = Kernel.seenAt y fn os u seen := by
  unfold seenAt Kernel.seenAt
  refine List.map_congr_left fun x mem => ?_
  obtain ⟨o, i⟩ := x
  have among : o ∈ os := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  show (offsetAt y fn u o).or _ = (Kernel.offsetAt y fn u o).or _
  rw [own o among]

theorem OffsetsSeen.now
    (own : ∀ u seen L, OffsetsSeen c env y fn os start initial u seen L →
      ∀ o ∈ os, offsetAt y fn u o = Kernel.offsetAt y fn u o)
    (h : OffsetsSeen c env y fn os start initial u seen L) :
    Kernel.OffsetsSeen c env y fn os start initial u seen L := by
  induction h with
  | start =>
    rw [seen_eq (own _ _ _ .start)]
    exact .start
  | step path edge ih =>
    rw [seen_eq (own _ _ _ (.step path edge))]
    exact .step ih edge

theorem OffsetsSeen.before
    (own : ∀ u seen L, OffsetsSeen c env y fn os start initial u seen L →
      ∀ o ∈ os, offsetAt y fn u o = Kernel.offsetAt y fn u o)
    (h : Kernel.OffsetsSeen c env y fn os start initial u seen L) :
    OffsetsSeen c env y fn os start initial u seen L := by
  induction h with
  | start =>
    rw [← seen_eq (own _ _ _ .start)]
    exact .start
  | step _ edge ih =>
    rw [← seen_eq (own _ _ _ (.step ih edge))]
    exact .step ih edge

/-- Along every run of the member alone, the strand reads the offsets and
arrives in the member's own statements only. -/
def OwnRuns (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat)
    (q : SitePlace) : Prop :=
  ∀ y start, MemberStarts c env m₀ f k y start → ∀ u seen L,
    OffsetsSeen c env y q.fn q.offsets start
      ((ledgerAt c env m₀).step c.code m₀ (.strand f.act.1) start) u seen L →
    (∀ o ∈ q.offsets, offsetAt y q.fn u o = Kernel.offsetAt y q.fn u o) ∧
      (standsAt y q.fn q.here u = true → Kernel.standsAt y q.fn q.here u = true)

variable {m₀ : Machine SourcePt} {f : Frame SourcePt} {k : Nat} {q : SitePlace} {w : Valuation}

/-- Every value by such runs is still one, whatever inner sites the statement
lies in. -/
theorem Value.now (frame : rowFrame? m₀ (.strand f.act.1) = some f) (own : OwnRuns c env m₀ f k q)
    (h : Value c env m₀ f k q w) : SiteValue c env m₀ f k q w := by
  obtain ⟨fixed, y, start, u, seen, born, L, path, here, values⟩ := h
  have own := own y start born
  refine ⟨fixed, y, start, y, u, seen, born, L, ?_, (own u seen L path).2 here, values⟩
  rw [Ledger.handoff_eq frame]
  exact (path.now fun u seen L h => (own u seen L h).1).visit

/-- Where the statement lies in no inner member either, the two readings give
the same values. -/
theorem value_iff (frame : rowFrame? m₀ (.strand f.act.1) = some f) (own : OwnRuns c env m₀ f k q)
    (flat : q.nestedRegions = []) : Value c env m₀ f k q w ↔ SiteValue c env m₀ f k q w := by
  refine ⟨Value.now frame own, ?_⟩
  rintro ⟨fixed, y, start, z, u, seen, born, L, path, here, values⟩
  rw [flat, Ledger.handoff_eq frame] at path
  obtain ⟨rfl, path⟩ := path.flat
  exact ⟨fixed, _, start, u, seen, born, L, OffsetsSeen.before (fun u seen L h => (own _ start born u seen L h).1) path,
    stands_before here, values⟩

#print axioms Value.now
#print axioms value_iff

end PreviousVisit
