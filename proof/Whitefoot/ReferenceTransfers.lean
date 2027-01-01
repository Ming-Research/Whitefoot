module

public import Whitefoot.ReferencePrefixes
public import Whitefoot.ReferenceRecords
public import Whitefoot.ReferenceDeliveryProof

/-! # Moving the recorded selection to another activation -/

@[expose] public section


namespace Kernel.ReferenceSelection

variable {L : Ledger} {own : ActId} {r : String} {v : MemberAt} {st next : Store}
  {q : TargetPlace} {p : RPlace String} {w : RefFlow}

/-- A new member takes the records after the header. This test of
membership applies to the appended members in both launch modes. -/
theorem copiedCapture {c : SiteCode} {m n : M} {s : StepSource} {f : Frame SourcePt}
    (running : n.ended = none) (row : rowFrame? m s = some f)
    (flow : flowOf c.base.params c.base.source f.point = some w)
    (fresh : own ∉ m.store.acts) (child : firstAmong (n.members.drop m.members.length) own = true) :
    capture (L.step c m s n) own q = capture (L.leave w f) f.act q := by
  have offset : ∀ o, launchOffset (L.step c m s n) own o = launchOffset (L.leave w f) f.act o := by
    intro o
    cases o <;> simp [launchOffset, Ledger.step, Ledger.stepIn, running, row, flow, fresh, child]
  apply capture_transferred (fun o _ => offset o) _ (fun _ _ _ _ _ _ o _ => offset o)
  intro t _
  simp [Ledger.step, Ledger.stepIn, running, row, flow, fresh, child]

/-- A newly saved key travels with the record. For a key inherited from
the launcher, only that key's compatibility is needed. -/
theorem deliveredHeader {e : LastBound} {key : String}
    (sent : L.sends v own r = true) (record : L.refs own r = some e)
    (uses : e.usesHeader key = true)
    (compatible : L.saved own key = false → L.headers (v.owner own r) key = L.headers own key) :
    (L.deliver v own).headers (v.owner own r) key = L.headers own key := by
  cases saved : L.saved own key with
  | true => exact (Ledger.sent_header sent record uses saved).1
  | false => exact (Ledger.inherited_header saved).trans (compatible saved)

/-- A hand-back reads the member's binding before removal and writes to
the immediate receiver. Captured numbers come from the delivered record.
Header names need not be the name now being delivered. -/
theorem deliveredChange {before : Request → Prop} {home dest : Homes} {ds : List Place}
    (sent : L.sends v own r = true)
    (actual : (L.now w.reads own r).target.place = some q) (decoded : capture L own q = some p)
    (captured : ∀ x pos holder, .captured x pos holder ∈ q.offsets → holder = r)
    (keys : ∀ loop holder, (∃ root i, .header loop holder root i ∈ q.offsets) ∨
        (∃ t, q.current = some t ∧ t.loop = loop ∧ t.holder = holder) →
      (L.deliver v own).headers (v.owner own r) (targetName loop holder) =
        L.headers own (targetName loop holder))
    (counted : ∀ t, q.current = some t → ∀ e, L.headers own (targetName t.loop t.holder) = some e →
      ∀ b, e.whole = some b → ∀ o ∈ b.offsets, ∃ i, o = SiteOffset.lit i)
    (prior : before ⟨.binding own r, home, p, ds⟩)
    (read : next.root? (.binding (v.owner own r) r) = st.root? (.binding own r))
    (keep : KeepsRoot st next home dest p.root) :
    ((L.deliver v own).now w.reads (v.owner own r) r).target.place = some q ∧
      capture (L.deliver v own) (v.owner own r) q = some p ∧
      Change st next before ⟨.binding (v.owner own r) r, dest, p, ds⟩ := by
  refine ⟨?_, ?_, .transfer _ _ _ prior read keep⟩
  · rw [Ledger.delivered sent]
    exact actual
  refine Eq.trans (capture_transferred ?_ ?_ ?_) decoded
  · intro o mem
    cases o with
    | lit | value => rfl
    | captured x pos holder =>
      rw [captured x pos holder mem]
      simp [launchOffset, Ledger.deliver, sent]
    | header loop holder root i =>
      simp only [launchOffset, keys loop holder (.inl ⟨root, i, mem⟩)]
  · intro t cur
    exact keys _ _ (.inr ⟨t, cur, rfl, rfl⟩)
  · intro t cur e saved b whole o mem
    obtain ⟨i, rfl⟩ := counted t cur e saved b whole o mem
    rfl

/-- The actual hand-back runs before activation removal. Removal must
preserve the receiver, but the row's result is derived from its execution.
The row tests the stored places and the ledger tests the recorded target.
`ReturnRow.change` takes both results, and `handBackAgrees` derives the first
from the second and the evidence of the prefix. -/
structure ReturnRow (c : SiteCode) (pt : SourcePt) (v : MemberAt) (own : ActId) (st next : Store) (r : String)
    (L : Ledger) (p : RPlace String) : Prop where
  execution : ∃ reach mid evs ctl,
    v.Direct own reach (v.bound.filter fun n => (Place.binding own n).outsideCopies) ∧
    execRow reach (v.handBack own) st [] = .ok mid evs ctl ∧
    next.root? (.binding (v.owner own r) r) = mid.root? (.binding (v.owner own r) r)
  record : ∃ w q, flowOf c.base.params c.base.source pt = some w ∧
    (L.now w.reads own r).target.place = some q ∧
    capture L own q = some p ∧
    (∀ x pos holder, .captured x pos holder ∈ q.offsets → holder = r) ∧
    (∀ loop holder, (∃ root i, .header loop holder root i ∈ q.offsets) ∨
        (∃ t, q.current = some t ∧ t.loop = loop ∧ t.holder = holder) →
      (L.deliver v own).headers (v.owner own r) (targetName loop holder) =
        L.headers own (targetName loop holder)) ∧
    (∀ t, q.current = some t → ∀ e, L.headers own (targetName t.loop t.holder) = some e →
      ∀ b, e.whole = some b → ∀ o ∈ b.offsets, ∃ i, o = SiteOffset.lit i)

theorem ReturnRow.change {c : SiteCode} {pt : SourcePt} {before : Request → Prop} {home dest : Homes} {ds : List Place}
    (row : ReturnRow c pt v own st next r L p) (writes : v.delivers own st r = true)
    (sent : L.sends v own r = true)
    (prior : before ⟨.binding own r, home, p, ds⟩) (keep : KeepsRoot st next home dest p.root) :
    Change st next before ⟨.binding (v.owner own r) r, dest, p, ds⟩ := by
  obtain ⟨_, _, _, _, direct, ok, survives⟩ := row.execution
  have read := (MemberAt.handBack_lookup direct ok (v.owner own r) r).2
  simp [writes] at read
  obtain ⟨flow, _, _, actual, decoded, captured, keys, counted⟩ := row.record
  exact (deliveredChange (w := flow) sent actual decoded captured keys counted prior
    (survives.trans read) keep).2.2

#print axioms copiedCapture
#print axioms deliveredChange

end Kernel.ReferenceSelection
