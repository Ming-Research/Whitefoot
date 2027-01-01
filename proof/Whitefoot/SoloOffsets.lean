module

public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.LaunchAnswers
public import Whitefoot.SafetyProof.MemberEntry

/-! # The origin of offsets on a taken member's path [PAR-1, PAR-2]

A read may precede the access. The suffix after that read has the same
strand and ledger updates and no new observation of that offset. -/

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

/-- For a nonwaiting host row on this particular strand, both the ordered
writes and the destination use the frame origin and its count *before*
the step. A nested ordered member may have a different origin from y.
This identifies the inputs. It says nothing about their contracts. -/
def Delivered (c : Started SiteCode) (env : Env) (y : StrandId)
    (u w : Machine SourcePt) : Prop :=
  ∀ (st : Strand SourcePt) (g : Frame SourcePt) rest store evs name args dest writes next,
    u.strand? y = some st → st.pending = [] → st.mode = .run → st.frames = g :: rest →
    execRow st.reach (Code.rowAt c g.point g.act) u.store [] =
      .ok store evs (.host name args false dest writes next) →
    let accs := RowEvent.accesses evs
    let row := (({ u with store } : Machine SourcePt).emit st.id (evs.map RowEvent.toEvKind)).noteClaims accs
    let count := u.counts g.origin
    let begun := row.setCounts g.origin { count with hostCalls := count.hostCalls + 1 }
    let result := env.inputs.hostOutcome g.origin count.hostCalls
    let pairs := (writes.map st.reached).zip (env.inputs.hostWrites g.origin count.hostCalls)
    let sent := begun.emit st.id [.hostNow name args count.hostCalls result (pairs.map Prod.snd) accs]
    let effects := (accs.filter Access.shared).map fun _ => Effect.shared
    ∃ changed bound, writePairs sent st.id st.writes pairs = .ok changed ∧
      lifecycleWrite changed st.id st.writes (st.reached dest) result = .ok bound ∧
      w = commit (bound.setStrand { st with steps := st.steps + 1, frames := { g with point := next } :: rest }) (effects ++ [.host])

theorem delivered {w : Machine SourcePt} (step : stepBy c env.solo u y = some w) :
    Delivered c env y u w := by
  intro st g rest store evs name args dest writes next lookup pending mode frames ran
  obtain ⟨after, effects, raw⟩ := stepBy_next step
  obtain ⟨ended, ⟨other, look, active⟩, free⟩ := stepStrand_next_shape raw
  have same := Option.some.inj (look.symm.trans lookup)
  subst other
  unfold stepBy at step
  rw [raw] at step
  dsimp only at step
  split at step
  · cases step
    simp only [stepStrand, ended, lookup, active, free, Bool.false_eq_true, ↓reduceIte,
      pending, mode, rowStep, frames] at raw
    have run := ran
    change execRow ({ st with steps := st.steps + 1 } : Strand SourcePt).reach
      (Code.rowAt c g.point g.act) u.store [] = _ at run
    simp only [frames, mode, pending, active] at run
    simp only [run, applyControl, Bool.false_eq_true, ↓reduceIte, Strands.noteClaims_counts,
      StepWalk.counts_emit] at raw
    split at raw
    · cases raw
    · rename_i changed pairs
      split at raw
      · rename_i bound wrote
        cases raw
        simp only [ended, mode, pending, active]
        exact ⟨changed, bound, pairs, wrote, rfl⟩
      · cases raw
  · cases step

#print axioms delivered

inductive Unchanged (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (o : SiteOffset)
    (atRead : Machine SourcePt) (before : Ledger) : Machine SourcePt → Ledger → Prop where
  | refl : Unchanged c env y fn o atRead before atRead before
  | step {a b : Machine SourcePt} {l : Ledger} :
      Unchanged c env y fn o atRead before a l → stepBy c env.solo a y = some b →
      offsetAt y fn b o = none →
      Unchanged c env y fn o atRead before b (l.step c.code a (.strand y) b)

private theorem update {i : Nat} {o : SiteOffset} (hit : os[i]? = some o) :
    (seenAt y fn os u seen)[i]?.join = (offsetAt y fn u o).or (seen[i]?.join) := by
  simp [seenAt, List.getElem?_zipIdx, hit]

/-- Keep the evidence at the current cut and at the most recent successful
read of each slot. The evidence can depend on the ledger at that cut. A
failed read extends the suffix without replacing its earlier witness. -/
theorem carry (path : OffsetsSeen c env y fn os start initial u seen L)
    (P : Machine SourcePt → Ledger → Prop) (birth : P start initial)
    (advance : ∀ a b l, P a l → stepBy c env.solo a y = some b →
      P b (l.step c.code a (.strand y) b)) :
    P u L ∧ ∀ (i : Nat) o v, os[i]? = some o → seen[i]?.join = some v →
      ∃ a prior l, OffsetsSeen c env y fn os start initial a prior l ∧ P a l ∧
        offsetAt y fn a o = some v ∧ Unchanged c env y fn o a l u L := by
  induction path with
  | start =>
    refine ⟨birth, ?_⟩
    intro i o v hit value
    rw [update hit] at value
    exact ⟨_, _, _, .start, birth, by simpa using value, .refl⟩
  | @step a b xs l path step ih =>
    have now := advance a b l ih.1 step
    refine ⟨now, ?_⟩
    intro i o v hit value
    rw [update hit] at value
    cases read : offsetAt y fn b o with
    | some x =>
      rw [read] at value
      exact ⟨_, _, _, .step path step, now, read.trans value, .refl⟩
    | none =>
      rw [read] at value
      obtain ⟨atRead, prior, before, reached, old, found, rest⟩ := ih.2 i o v hit value
      exact ⟨atRead, prior, before, reached, old, found, .step rest step read⟩

/-- A successful current read replaces even a different earlier value. -/
theorem current (path : OffsetsSeen c env y fn os start initial u seen L)
    {i v : Nat} {o : SiteOffset} (hit : os[i]? = some o) (now : offsetAt y fn u o = some v) :
    seen[i]?.join = some v := by
  cases path <;> rw [update hit, now] <;> rfl

theorem lastRead (path : OffsetsSeen c env y fn os start initial u seen L)
    {i v : Nat} {o : SiteOffset} (hit : os[i]? = some o) (value : seen[i]?.join = some v) :
    ∃ a prior l, OffsetsSeen c env y fn os start initial a prior l ∧
      offsetAt y fn a o = some v ∧ Unchanged c env y fn o a l u L := by
  obtain ⟨a, prior, l, reached, _, found, rest⟩ :=
    (path.carry (fun _ _ => True) trivial (fun _ _ _ _ _ => trivial)).2 i o v hit value
  exact ⟨a, prior, l, reached, found, rest⟩

#print axioms carry

end OffsetsSeen

namespace SoloOffset

/-- Both ledgers are explicit. The launch ledger is the pending frame's,
while the initial ledger already records the handoff to this strand. -/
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

theorem actual {v : Valuation} {record : Machine SourcePt → Ledger} (h : SiteValue c env m f k p v record) :
    ∃ a : Visit c env m f k p (record m), ∀ i o, p.offsets[i]? = some o →
      a.observed (launchLedger c env m f record) i o = some (v (.at i)) := by
  obtain ⟨fixed, s, first, last, xs, birth, l, path, here, localRead⟩ := h
  refine ⟨⟨s, first, last, xs, l, birth, path, here⟩, ?_⟩
  intro i o hit
  unfold Visit.observed
  split
  · rename_i own
    exact localRead i o hit own
  · rename_i other
    exact fixed i o hit (by simpa using other)

/-- Use one birth key for the endpoint and all the direct reads of a visit.
Only the endpoint needs to be ready to execute a row. -/
theorem Visit.carry_delivered (a : Visit c env m f k p history) (reach : Reaches c env (Machine.start c) m)
    (P : MemberKey → Machine SourcePt → Ledger → Prop)
    (birth : ∀ key : MemberKey, key.index = k → MemberEntry.Entry a.first a.strand key →
      P key a.first (history.handoff c.code m f a.first))
    (advance : ∀ key u w l, P key u l → stepBy c env.solo u a.strand = some w →
      OffsetsSeen.Delivered c env a.strand u w → P key w (l.step c.code u (.strand a.strand) w)) :
    ∃ key : MemberKey, key.index = k ∧ MemberEntry.Entry a.first a.strand key ∧
      P key a.last a.ledger ∧ standsAt a.strand p.fn p.here a.last = true ∧
      ∀ launch (i : Nat) r pos v, p.offsets[i]? = some (.value r pos) →
        a.observed launch i (.value r pos) = some v →
        ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
          (history.handoff c.code m f a.first) u prior l ∧ P key u l ∧
          offsetAt a.strand p.fn u (.value r pos) = some v ∧
          OffsetsSeen.Unchanged c env a.strand p.fn (.value r pos) u l a.last a.ledger := by
  obtain ⟨key, index, entry, _⟩ := a.begins.entryAt reach
  obtain ⟨last, reads⟩ := a.path.carry (P key) (birth key index entry)
    (fun _ _ _ h step => advance key _ _ _ h step (OffsetsSeen.delivered step))
  refine ⟨key, index, entry, last, a.here, ?_⟩
  intro launch i r pos v hit value
  exact reads i _ v hit value

#print axioms Visit.carry_delivered

theorem Visit.carry (a : Visit c env m f k p history) (reach : Reaches c env (Machine.start c) m)
    (P : MemberKey → Machine SourcePt → Ledger → Prop)
    (birth : ∀ key : MemberKey, key.index = k → MemberEntry.Entry a.first a.strand key →
      P key a.first (history.handoff c.code m f a.first))
    (advance : ∀ key u w l, P key u l → stepBy c env.solo u a.strand = some w →
      P key w (l.step c.code u (.strand a.strand) w)) :
    ∃ key : MemberKey, key.index = k ∧ MemberEntry.Entry a.first a.strand key ∧
      P key a.last a.ledger ∧ standsAt a.strand p.fn p.here a.last = true ∧
      ∀ launch (i : Nat) r pos v, p.offsets[i]? = some (.value r pos) →
        a.observed launch i (.value r pos) = some v →
        ∃ u prior l, OffsetsSeen c env a.strand p.fn p.offsets a.first
          (history.handoff c.code m f a.first) u prior l ∧ P key u l ∧
          offsetAt a.strand p.fn u (.value r pos) = some v ∧
          OffsetsSeen.Unchanged c env a.strand p.fn (.value r pos) u l a.last a.ledger :=
  a.carry_delivered reach P birth fun key u w l prior step _ => advance key u w l prior step

#print axioms Visit.carry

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

theorem fixed {j : Nat} {q : SitePlace} (a : Visit c env m f k p history)
    (b : Visit c env m f j q history) (launch : Ledger) (i t : Nat) (o : SiteOffset)
    (left : p.localOffset o = false) (right : q.localOffset o = false) :
    a.observed launch i o = b.observed launch t o := by
  simp [Visit.observed, left, right]

#print axioms MemberStarts.entryAt
#print axioms fixed
#print axioms Visit.origin
#print axioms actual

end SoloOffset

end Kernel
