module

public import Whitefoot.LaunchAnswers
public import Whitefoot.SafetyProof.MemberEntry

/-! # The origin of offsets on a taken member's path [PAR-1, PAR-2]

A read may precede the access. The suffix after that read has the same
ledger updates and no new observation of that offset. A visit that enters no
inner site is a run of the member by one strand (`OffsetsSeen`). -/

@[expose] public section


namespace Kernel

variable {c : Started SiteCode} {env : Env} {m start u : Machine SourcePt}
  {f : Frame SourcePt} {k : Nat} {y : StrandId} {fn : String}
  {os : List SiteOffset} {initial L : Ledger} {seen : List (Option Nat)}

/-- Use the launch transition itself for the birth. No in-order
hypothesis on the new member is needed. -/
theorem MemberStarts.entryAt (h : MemberStarts c env m f k y start)
    (reach : Reaches c env (Machine.start c) m) :
    ∃ key, key.index = k ∧ MemberEntry.Entry start y key ∧ ¬ NoneTaken start := by
  obtain ⟨st, _, _, step⟩ := h.launch
  obtain ⟨key, mem, new, taken, index⟩ := h.member
  have birth : MemberStart c env start y key start :=
    ⟨m, st.id, reach, step, .refl _, new, mem, taken⟩
  exact ⟨key, index, MemberEntry.entry birth, MemberEntry.taken birth⟩

namespace OffsetsSeen

inductive Unchanged (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (o : SiteOffset)
    (atRead : Machine SourcePt) (before : Ledger) : Machine SourcePt → Ledger → Prop where
  | refl : Unchanged c env y fn o atRead before atRead before
  | step {a b : Machine SourcePt} {l : Ledger} :
      Unchanged c env y fn o atRead before a l → stepBy c env.solo a y = some b →
      offsetAt y fn b o = none →
      Unchanged c env y fn o atRead before b (l.step c.code a (.strand y) b)

theorem update {i : Nat} {o : SiteOffset} (hit : os[i]? = some o) :
    (seenAt y fn os u seen)[i]?.join = (offsetAt y fn u o).or (seen[i]?.join) := by
  simp [seenAt, List.getElem?_zipIdx, hit]

theorem lastRead (path : OffsetsSeen c env y fn os start initial u seen L)
    {i v : Nat} {o : SiteOffset} (hit : os[i]? = some o) (value : seen[i]?.join = some v) :
    ∃ a prior l, OffsetsSeen c env y fn os start initial a prior l ∧
      offsetAt y fn a o = some v ∧ Unchanged c env y fn o a l u L := by
  induction path with
  | start =>
    rw [update hit] at value
    exact ⟨_, _, _, .start, by simpa using value, .refl⟩
  | @step a b xs l path step ih =>
    rw [update hit] at value
    cases read : offsetAt y fn b o with
    | some x =>
      rw [read] at value
      exact ⟨_, _, _, .step path step, read.trans value, .refl⟩
    | none =>
      rw [read] at value
      obtain ⟨atRead, prior, before, prefixPath, readAt, rest⟩ := ih value
      exact ⟨atRead, prior, before, prefixPath, readAt, .step rest step read⟩

/-- A run by one strand is a visit, whatever inner sites the statement lies in. -/
theorem visit {regions : List SPos} (path : OffsetsSeen c env y fn os start initial u seen L) :
    MemberVisits c env fn os regions y start initial y u seen L := by
  induction path with
  | start => exact .start
  | step _ edge ih => exact .stay ih edge

end OffsetsSeen

/-- With no region to enter there is no launch to enter. -/
theorem MemberEnters.flat {v : Machine SourcePt} {z : StrandId} (e : MemberEnters c env fn [] u y v z) : False := by
  obtain ⟨_, _, inside⟩ := (Option.any_eq_true _ _).mp e.region
  obtain ⟨_, _, both⟩ := (Option.any_eq_true _ _).mp inside
  exact Bool.false_ne_true (Bool.and_eq_true_iff.mp both).2

namespace MemberVisits

variable {regions : List SPos} {first : StrandId}

/-- Where the statement lies in no inner member, a visit is a run by one strand. -/
theorem flat (path : MemberVisits c env fn os [] first start initial y u seen L) :
    y = first ∧ OffsetsSeen c env first fn os start initial u seen L := by
  induction path with
  | start => exact ⟨rfl, .start⟩
  | stay _ edge ih =>
    obtain ⟨rfl, path⟩ := ih
    exact ⟨rfl, .step path edge⟩
  | enter _ e _ => exact e.flat.elim

/-- A continuation of a visit in which no strand that runs reads the offset. -/
inductive Unchanged (c : Started SiteCode) (env : Env) (fn : String) (regions : List SPos) (o : SiteOffset)
    (reader : StrandId) (atRead : Machine SourcePt) (before : Ledger) :
    StrandId → Machine SourcePt → Ledger → Prop where
  | refl : Unchanged c env fn regions o reader atRead before reader atRead before
  | stay {x : StrandId} {a b : Machine SourcePt} {l : Ledger} :
      Unchanged c env fn regions o reader atRead before x a l → stepBy c env.solo a x = some b →
      offsetAt x fn b o = none →
      Unchanged c env fn regions o reader atRead before x b (l.step c.code a (.strand x) b)
  | enter {x z : StrandId} {a b : Machine SourcePt} {l : Ledger} :
      Unchanged c env fn regions o reader atRead before x a l → MemberEnters c env fn regions a x b z →
      offsetAt z fn b o = none →
      Unchanged c env fn regions o reader atRead before z b (l.step c.code a (.strand x) b)

theorem lastRead (path : MemberVisits c env fn os regions first start initial y u seen L)
    {i v : Nat} {o : SiteOffset} (hit : os[i]? = some o) (value : seen[i]?.join = some v) :
    ∃ x a prior l, MemberVisits c env fn os regions first start initial x a prior l ∧
      offsetAt x fn a o = some v ∧ Unchanged c env fn regions o x a l y u L := by
  induction path with
  | start =>
    rw [OffsetsSeen.update hit] at value
    exact ⟨_, _, _, _, .start, by simpa using value, .refl⟩
  | @stay x a b xs l path step ih =>
    rw [OffsetsSeen.update hit] at value
    cases read : offsetAt x fn b o with
    | some n =>
      rw [read] at value
      exact ⟨_, _, _, _, .stay path step, read.trans value, .refl⟩
    | none =>
      rw [read] at value
      obtain ⟨r, atRead, prior, before, front, readAt, rest⟩ := ih value
      exact ⟨r, atRead, prior, before, front, readAt, .stay rest step read⟩
  | @enter x z a b xs l path entry ih =>
    rw [OffsetsSeen.update hit] at value
    cases read : offsetAt z fn b o with
    | some n =>
      rw [read] at value
      exact ⟨_, _, _, _, .enter path entry, read.trans value, .refl⟩
    | none =>
      rw [read] at value
      obtain ⟨r, atRead, prior, before, front, readAt, rest⟩ := ih value
      exact ⟨r, atRead, prior, before, front, readAt, .enter rest entry read⟩

end MemberVisits

namespace SoloOffset

/-- A visit by one strand. Both ledgers are explicit. The launch ledger is the
pending frame's, while the initial ledger already records the handoff to this
strand. -/
structure Visit (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (f : Frame SourcePt)
    (k : Nat) (p : SitePlace) (history : Ledger) where
  strand : StrandId
  first : Machine SourcePt
  last : Machine SourcePt
  seen : List (Option Nat)
  ledger : Ledger
  begins : MemberStarts c env m f k strand first
  path : OffsetsSeen c env strand p.fn p.offsets first
    (history.handoff c.code m f first) last seen ledger
  here : standsAt strand p.fn p.here last = true

variable {p : SitePlace} {history : Ledger}

def Visit.observed (a : Visit c env m f k p history) (launch : Ledger) (i : Nat) (o : SiteOffset) :
    Option Nat :=
  if p.localOffset o then
    memberOffset c.code.base.params c.code.base.source a.last a.ledger a.strand a.seen i o
  else launchOffset launch f.act o

/-- A visit to an access that may lie in members of inner sites. -/
structure Arrival (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (f : Frame SourcePt)
    (k : Nat) (p : SitePlace) (history : Ledger) where
  member : StrandId
  first : Machine SourcePt
  strand : StrandId
  last : Machine SourcePt
  seen : List (Option Nat)
  ledger : Ledger
  begins : MemberStarts c env m f k member first
  path : MemberVisits c env p.fn p.offsets p.nestedRegions member first
    (history.handoff c.code m f first) strand last seen ledger
  here : standsAt strand p.fn p.here last = true

def Arrival.observed (a : Arrival c env m f k p history) (launch : Ledger) (i : Nat) (o : SiteOffset) :
    Option Nat :=
  if p.localOffset o then
    memberOffset c.code.base.params c.code.base.source a.last a.ledger a.strand a.seen i o
  else launchOffset launch f.act o

theorem arrival {v : Valuation} {record : Machine SourcePt → Ledger} (h : SiteValue c env m f k p v record) :
    ∃ a : Arrival c env m f k p (record m), ∀ i o, p.offsets[i]? = some o →
      a.observed (launchLedger c env m f record) i o = some (v (.at i)) := by
  obtain ⟨fixed, x, first, s, last, xs, birth, l, path, here, localRead⟩ := h
  refine ⟨⟨x, first, s, last, xs, l, birth, path, here⟩, ?_⟩
  intro i o hit
  unfold Arrival.observed
  split
  · rename_i own
    exact localRead i o hit own
  · rename_i other
    exact fixed i o hit (by simpa using other)

/-- Where the access lies in no inner member, one strand makes the visit. -/
theorem actual {v : Valuation} {record : Machine SourcePt → Ledger} (flat : p.nestedRegions = [])
    (h : SiteValue c env m f k p v record) :
    ∃ a : Visit c env m f k p (record m), ∀ i o, p.offsets[i]? = some o →
      a.observed (launchLedger c env m f record) i o = some (v (.at i)) := by
  obtain ⟨⟨x, first, s, last, xs, l, birth, path, here⟩, values⟩ := arrival h
  have one := path
  rw [flat] at one
  obtain ⟨rfl, one⟩ := one.flat
  exact ⟨⟨_, first, last, xs, l, birth, one, here⟩, values⟩

/-- What one strand reads at an access is a value of the access. -/
theorem Visit.value {record : Machine SourcePt → Ledger} (a : Visit c env m f k p (record m)) {v : Valuation}
    (values : ∀ i o, p.offsets[i]? = some o → a.observed (launchLedger c env m f record) i o = some (v (.at i))) :
    SiteValue c env m f k p v record := by
  refine ⟨fun i o hit given => ?_, a.strand, a.first, a.strand, a.last, a.seen, a.begins, a.ledger,
    a.path.visit, a.here, fun i o hit own => ?_⟩
  · have read := values i o hit
    rw [Visit.observed, given] at read
    simpa using read
  · have read := values i o hit
    rw [Visit.observed, own] at read
    simpa using read

theorem Arrival.origin (a : Arrival c env m f k p history) {launch : Ledger} {i v : Nat} {o : SiteOffset}
    (hit : p.offsets[i]? = some o) (read : o.isRead = true) (value : a.observed launch i o = some v) :
    ∃ x atRead prior l, MemberVisits c env p.fn p.offsets p.nestedRegions a.member a.first
      (history.handoff c.code m f a.first) x atRead prior l ∧
      offsetAt x p.fn atRead o = some v ∧
      MemberVisits.Unchanged c env p.fn p.nestedRegions o x atRead l a.strand a.last a.ledger := by
  have own : p.localOffset o = true := by
    cases o <;> simp [SiteOffset.isRead, SitePlace.localOffset] at read ⊢
  apply a.path.lastRead hit
  simpa only [Arrival.observed, own, ite_true, memberOffset, read] using value

theorem Visit.origin (a : Visit c env m f k p history) {launch : Ledger} {i v : Nat} {o : SiteOffset}
    (hit : p.offsets[i]? = some o) (read : o.isRead = true) (value : a.observed launch i o = some v) :
    ∃ atRead prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (history.handoff c.code m f a.first) atRead prior l ∧
      offsetAt a.strand p.fn atRead o = some v ∧
      OffsetsSeen.Unchanged c env a.strand p.fn o atRead l a.last a.ledger := by
  have own : p.localOffset o = true := by
    cases o <;> simp [SiteOffset.isRead, SitePlace.localOffset] at read ⊢
  apply a.path.lastRead hit
  simpa only [Visit.observed, own, ite_true, memberOffset, read] using value

theorem fixed {j : Nat} {q : SitePlace} (a : Arrival c env m f k p history)
    (b : Arrival c env m f j q history) (launch : Ledger) (i t : Nat) (o : SiteOffset)
    (left : p.localOffset o = false) (right : q.localOffset o = false) :
    a.observed launch i o = b.observed launch t o := by
  simp [Arrival.observed, left, right]

#print axioms MemberStarts.entryAt
#print axioms fixed
#print axioms Visit.origin
#print axioms actual
#print axioms Arrival.origin
#print axioms Visit.value

end SoloOffset

end Kernel
