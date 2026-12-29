import Whitefoot.ReferenceLedgerProof
import Whitefoot.ConcurrencyProof.CellRows
import Whitefoot.OwnProofs.Store

/-! # The bindings written by a returning member

The member's return row reads each binding from its own activation. Its
writes to the direct owner are interleaved with these reads. The equations
below compare the resulting store and the ledger with their inputs to the
row, including the cases where a name or a short-lived place is filtered.
-/

namespace Kernel
namespace MemberAt

variable {v : MemberAt} {own : ActId} {reach : StrandReach} {s t : Store}
  {acc evs : List RowEvent} {ctl : Control SourcePt}

/-- Accumulation must not redirect the binding read or written at return. -/
def Direct (v : MemberAt) (own : ActId) (reach : StrandReach) (names : List String) : Prop :=
  ∀ r ∈ names, (Place.binding own r).redirectBy reach.redirect = .binding own r ∧
    (Place.binding (v.owner own r) r).redirectBy reach.redirect = .binding (v.owner own r) r

private def short (own : ActId) (h : Held) : Bool :=
  h.places.any fun p => match p.root with
    | .binding a _ => a == own
    | _ => false

private theorem written {a : ActId} {r : String} {h : Held} {row : Row SourcePt}
    (direct : (Place.binding a r).redirectBy reach.redirect = .binding a r)
    (ok : execRow reach (.write (.binding a r) h row) s acc = .ok t evs ctl) :
    ∃ more, execRow reach row (s.setRoot (.binding a r) (some h)) more = .ok t evs ctl := by
  simp only [execRow, direct] at ok
  split at ok <;> try contradiction
  rename_i _ put
  change some (s.setRoot (.binding a r) (some h)) = _ at put
  cases put
  exact ⟨_, ok⟩

private theorem each {names : List String} (direct : v.Direct own reach names)
    (ok : execRow reach (v.handBackEach own names) s acc = .ok t evs ctl) (a : ActId) (r : String) :
    (r ∈ names → (s.root? (.binding own r)).isSome = true) ∧
    t.root? (.binding a r) =
      if a = v.owner own r ∧ r ∈ names ∧ (s.root? (.binding own r)).any (fun h => !short own h) = true
      then s.root? (.binding own r) else s.root? (.binding a r) := by
  induction names generalizing s acc with
  | nil =>
    simp only [handBackEach, execRow] at ok
    cases ok
    simp
  | cons x xs ih =>
    obtain ⟨rd, wr⟩ := direct x List.mem_cons_self
    have tail : v.Direct own reach xs := fun y hy => direct y (List.mem_cons_of_mem _ hy)
    rw [handBackEach] at ok
    obtain ⟨_, h, got, rest⟩ := Varied.of_read rd ok
    change execRow reach (if short own h then v.handBackEach own xs else
      .write (.binding (v.owner own x) x) h (v.handBackEach own xs)) s _ = _ at rest
    cases life : short own h with
    | true =>
      rw [ite_eq_left life] at rest
      have recd := ih tail rest
      by_cases same : r = x
      · subst r
        simpa [got, life] using recd
      · simpa [same] using recd
    | false =>
      rw [ite_eq_right (by rw [life]; decide)] at rest
      obtain ⟨_, ran⟩ := written wr rest
      have recd := ih tail ran
      by_cases same : r = x
      · subst r
        have kept : (s.setRoot (.binding (v.owner own x) x) (some h)).root? (.binding own x) = some h := by
          by_cases e : own = v.owner own x
          · rw [← e, Store.root?_setRoot_self]
          · rw [Store.root?_setRoot_other _ _ (by simp [e]), got]
        by_cases toOwner : a = v.owner own x
        · subst a
          simpa [kept, got, life, Store.root?_setRoot_self] using recd
        · have other : Root.binding a x ≠ .binding (v.owner own x) x := by simp [toOwner]
          simpa [toOwner, got, Store.root?_setRoot_other _ _ other] using recd.2
      · have ne : ∀ b, Root.binding b r ≠ .binding (v.owner own x) x := by intro b; simp [same]
        simpa [same, Store.root?_setRoot_other _ _ (ne own), Store.root?_setRoot_other _ _ (ne a)] using recd

/-- The input lookup used by the ledger suffices even for a binding read
after another binding has already been delivered. -/
theorem handBack_lookup
    (direct : v.Direct own reach (v.bound.filter fun n => (Place.binding own n).outsideCopies))
    (ok : execRow reach (v.handBack own) s acc = .ok t evs ctl) (a : ActId) (r : String) :
    (r ∈ v.bound → (Place.binding own r).outsideCopies = true → (s.root? (.binding own r)).isSome = true) ∧
    t.root? (.binding a r) =
      if a = v.owner own r ∧ v.delivers own s r = true
      then s.root? (.binding own r) else s.root? (.binding a r) := by
  obtain ⟨read, result⟩ := each direct ok a r
  refine ⟨fun mem pass => read (List.mem_filter.mpr ⟨mem, pass⟩), ?_⟩
  change t.root? (.binding a r) = if a = v.owner own r ∧
    (v.bound.contains r && (Place.binding own r).outsideCopies &&
      (s.root? (.binding own r)).any (fun h => !short own h)) = true then _ else _
  simpa only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, and_assoc] using result

end MemberAt

namespace Ledger

variable {c : SiteCode} {m n : Machine SourcePt} {src : StepSource} {L : Ledger} {f : Frame SourcePt}
  {w : RefFlow} {a : ActId} {v : MemberAt} {d : ReferenceDelivery}

/-- The new member inherits the launch input after the header. It starts
with no header changes of its own. The member key is read from the new
part of the execution's member list, never from a previous launch. -/
theorem atBirth (live : n.ended = none) (frame : rowFrame? m src = some f)
    (flow : flowOf c.base.params c.base.source f.point = some w) (fresh : a ∉ m.store.acts)
    (born : firstAmong (n.members.drop m.members.length) a = true) :
    let next := L.step c m src n
    next.refs a = (L.leave w f).refs f.act ∧ next.headers a = (L.leave w f).headers f.act ∧
    (∀ key, next.saved a key = false) ∧ next.owed a = c.delivery f (n.members.drop m.members.length) a := by
  simp [step, stepIn, live, frame, flow, fresh, born]

/-- A hand-back discharges this member alone. A nested starter that in
turn owes a binding to its parent retains that obligation. -/
theorem atReturn (live : n.ended = none) (frame : rowFrame? m src = some f)
    (flow : flowOf c.base.params c.base.source f.point = some w)
    (outside : c.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (due : L.owed f.act = some d) (alive : a ∈ m.store.acts) :
    let next := L.step c m src n
    next.owed a = (if a = f.act then none else L.owed a) ∧
    (∀ r, next.refs a r = if a = v.owner f.act r ∧ v.delivers f.act m.store r = true
      then L.refs f.act r else L.refs a r) ∧
    (∀ key, next.headers a key = if L.sendsHeader v f.act m.store a key
      then L.headers f.act key else L.headers a key) := by
  have back : L.row c w f m.store = L.deliver v f.act m.store :=
    returning outside role member last due
  simp [step, stepIn, live, frame, flow, alive, back, deliver]

end Ledger

#print axioms Ledger.atBirth
#print axioms Ledger.atReturn
#print axioms MemberAt.handBack_lookup

end Kernel
