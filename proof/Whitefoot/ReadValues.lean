module

public import Whitefoot.OperandReads
public import Whitefoot.OrderedReading
public import Whitefoot.SoloOffsets

/-!
# The values of a statement's offsets where it is evaluated (PAR-1, PAR-2)

A row that evaluates a statement reads each offset in the binding that its frame
names (`counted`). Where the offsets of a place are those, and the ones fixed
before the launch have their number in the launch's ledger, the reading of the
member gives the place these values: of a taken member from the visit that
arrives at the statement (`visit_value`), of one left in order from the
execution itself (`ordered_value`).
-/

@[expose] public section


namespace Kernel.PlaceWalk

/-! ## The number a row reads -/

theorem home_binding {q : SourcePt} {g : Frame SourcePt} (at_ : g.point = q)
    (ordinary : ∀ a, q.caller ≠ some (.call a)) (r : String) :
    IndependentOperand.home q g.act (Place.binding g.act r) = memberBinding g r := by
  unfold IndependentOperand.home memberBinding
  rw [at_]
  cases caller : q.caller with
  | none => rfl
  | some b =>
    cases b with
    | call a => exact absurd caller (ordinary a)
    | member w => simp [MemberAt.place, Place.binding]
    | _ => rfl

/-- The number the row read for an offset is the one the frame's binding holds,
where the strand keeps no copy of that binding. -/
theorem counted {st : Strand SourcePt} {s : Store} {q : SourcePt} {g : Frame SourcePt} (at_ : g.point = q)
    (ordinary : ∀ a, q.caller ≠ some (.call a)) {r : String} {here : SPos} {n : Nat}
    (shared : st.reached (memberBinding g r) = memberBinding g r)
    (valued : Valued (seenBy st s q g.act) g.act (.value r here) n) : countIn s g r = some n := by
  obtain ⟨z, got, rfl⟩ := valued
  unfold seenBy at got
  rw [home_binding at_ ordinary r, shared] at got
  simp only [countIn, got]

/-! ## The values the readings give -/

section Values

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ u : Machine SourcePt}
  {f g : Frame SourcePt} {k : Nat} {q : SitePlace} {v : Valuation}

/-- Each offset that the member evaluates is one of the statement at hand, whose
binding holds the number, or was fixed when the member formed a reference
(`saved`). -/
def ReadHere (u : Machine SourcePt) (g : Frame SourcePt) (q : SitePlace) (v : Valuation)
    (saved : Nat → SiteOffset → Nat → Prop) : Prop :=
  ∀ i o, q.offsets[i]? = some o → q.localOffset o = true →
    (∃ r, o = .value r q.here ∧ countIn u.store g r = some (v (.at i))) ∨ saved i o (v (.at i))

/-- Each other offset has its number in the launch's ledger. -/
def FixedBefore (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ : Machine SourcePt)
    (f : Frame SourcePt) (q : SitePlace) (v : Valuation) : Prop :=
  ∀ i o, q.offsets[i]? = some o → q.localOffset o = false →
    launchOffset (launchLedger c env m₀ f history) f.act o = some (v (.at i))

/-- What each visit that is at `u` has for an offset of a member left in order. -/
def OrderedSaved (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ : Machine SourcePt)
    (q : SitePlace) (y s : StrandId) (u : Machine SourcePt) (i : Nat) (o : SiteOffset) (n : Nat) : Prop :=
  ∀ seen L, OrderedVisits c env y q.fn q.offsets m₀ (history m₀) false s u seen L →
    orderedOffset c.code.base.params c.code.base.source u L s seen i o = some n

/-- What each visit that is at `u` has for an offset of a member that runs alone. -/
def VisitSaved (c : Started SiteCode) (env : Env) (history : Machine SourcePt → Ledger) (m₀ : Machine SourcePt)
    (f : Frame SourcePt) (q : SitePlace) (first : StrandId) (start : Machine SourcePt) (y : StrandId)
    (u : Machine SourcePt) (i : Nat) (o : SiteOffset) (n : Nat) : Prop :=
  ∀ seen L, MemberVisits c env q.fn q.offsets q.nestedRegions first start ((history m₀).handoff c.code m₀ f start)
      y u seen L →
    memberOffset c.code.base.params c.code.base.source u L y seen i o = some n

theorem ordered_value {y s : StrandId} {pt : SourcePt} (run : Reaches c env m₀ u)
    (mem : (y, ({ origin := f.origin, site := (m₀.counts f.origin).sites, index := k, taken := false } : MemberKey)) ∈
      u.members)
    (row : u.ownRow? y s = some pt) (top : rowFrame? u (.strand s) = some g) (fn : pt.fn = q.fn)
    (pos : pt.pos = q.here) (phase : pt.phase = 0) (fixed : FixedBefore c env history m₀ f q v)
    (reads : ReadHere u g q v (OrderedSaved c env history m₀ q y s u)) : OrderedValue c env m₀ f k q v history := by
  obtain ⟨seen, L, path⟩ :=
    OrderedVisits.of_reaches (y := y) (fn := q.fn) (os := q.offsets) (L₀ := history m₀) s run
  refine ⟨fixed, y, false, s, u, seen, L, pt, path, mem, row, fn, pos, phase, fun i o hit here => ?_⟩
  obtain ⟨r, rfl, count⟩ | saved := reads i o hit here
  case inr => exact saved seen L path
  have now : orderedAt y s q.fn u (.value r q.here) = some (v (.at i)) := by
    simp [orderedAt, row, top, fn, pos, phase, count]
  have last := path.read_here hit now
  simpa [orderedOffset, SiteOffset.isRead] using last

theorem visit_value {first y : StrandId} {start : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger}
    (begins : MemberStarts c env m₀ f k first start)
    (path : MemberVisits c env q.fn q.offsets q.nestedRegions first start
      ((history m₀).handoff c.code m₀ f start) y u seen L)
    (stands : standsAt y q.fn q.here u = true) (top : rowFrame? u (.strand y) = some g)
    (fixed : FixedBefore c env history m₀ f q v)
    (reads : ReadHere u g q v (VisitSaved c env history m₀ f q first start y u)) :
    SiteValue c env m₀ f k q v history := by
  refine ⟨fixed, first, start, y, u, seen, begins, L, path, stands, fun i o hit here => ?_⟩
  obtain ⟨r, rfl, count⟩ | saved := reads i o hit here
  case inr => exact saved seen L path
  unfold standsAt at stands
  rw [top, Option.any_some] at stands
  obtain ⟨st, look, roles⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp stands).2
  have place := (Bool.and_eq_true_iff.mp stands).1
  have head : st.frames.head? = some g := by
    simp only [rowFrame?, look, Option.bind_some] at top
    split at top
    · exact top
    · cases top
  have now : offsetAt y q.fn u (.value r q.here) = some (v (.at i)) := by
    unfold offsetAt
    simp only [look, Option.bind_some]
    cases frames : st.frames with
    | nil =>
      rw [frames] at head
      cases head
    | cons h rest =>
      rw [frames] at head roles
      cases head
      dsimp only
      rw [roles, Bool.true_and, place, ite_eq_left rfl]
      exact count
  have last : seen[i]?.join = some (v (.at i)) := by
    cases path <;>
      exact (OffsetsSeen.update hit).trans (by rw [now]; rfl)
  simpa [memberOffset, SiteOffset.isRead] using last

end Values

#print axioms counted
#print axioms ordered_value
#print axioms visit_value

end Kernel.PlaceWalk
