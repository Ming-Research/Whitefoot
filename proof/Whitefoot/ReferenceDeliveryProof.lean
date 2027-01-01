module

public import Whitefoot.ReferenceLedgerProof
public import Whitefoot.ConcurrencyProof.CellRows
public import Whitefoot.OwnProofs.Store

/-! # The bindings written by a returning member

The member's return row reads each binding from its own activation. Its
writes to the direct owner are interleaved with these reads. The equations
below compare the resulting store and the ledger with their inputs to the
row, including the cases where a name or a short-lived place is filtered.
-/

@[expose] public section


namespace Kernel
namespace MemberAt

variable {v : MemberAt} {own : ActId} {reach : StrandReach} {s t : Store}
  {acc evs : List RowEvent} {ctl : Control SourcePt}

/-- Accumulation must not redirect the binding read or written at return. -/
def Direct (v : MemberAt) (own : ActId) (reach : StrandReach) (names : List String) : Prop :=
  ∀ r ∈ names, (Place.binding own r).redirectBy reach.redirect = .binding own r ∧
    (Place.binding (v.owner own r) r).redirectBy reach.redirect = .binding (v.owner own r) r

def short (own : ActId) (h : Held) : Bool :=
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
    (ok : execRow reach (Row.handBackEach own (v.owner own) names) s acc = .ok t evs ctl) (a : ActId) (r : String) :
    (r ∈ names → (s.root? (.binding own r)).isSome = true) ∧
    t.root? (.binding a r) =
      if a = v.owner own r ∧ r ∈ names ∧ (s.root? (.binding own r)).any (fun h => !short own h) = true
      then s.root? (.binding own r) else s.root? (.binding a r) := by
  induction names generalizing s acc with
  | nil =>
    simp only [Row.handBackEach, execRow] at ok
    cases ok
    simp
  | cons x xs ih =>
    obtain ⟨rd, wr⟩ := direct x List.mem_cons_self
    have tail : v.Direct own reach xs := fun y hy => direct y (List.mem_cons_of_mem _ hy)
    rw [Row.handBackEach] at ok
    obtain ⟨_, h, got, rest⟩ := Varied.of_read rd ok
    change execRow reach (if short own h then Row.handBackEach own (v.owner own) xs else
      .write (.binding (v.owner own x) x) h (Row.handBackEach own (v.owner own) xs)) s _ = _ at rest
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
  simp [step, stepIn, stepFrame, live, frame, flow, fresh, born]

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
  simp [step, stepIn, stepFrame, live, frame, flow, alive, back, deliver]

end Ledger

#print axioms Ledger.atBirth
#print axioms Ledger.atReturn
#print axioms MemberAt.handBack_lookup

end Kernel

namespace Kernel.Ledger

variable {L : Ledger} {v w : MemberAt} {a b : ActId} {s t : Store}

/-- A sibling does not receive any of this member's outputs. -/
def Spares (v : MemberAt) (a : ActId) (s : Store) (b : ActId) : Prop :=
  ∀ r, v.delivers a s r = true → b ≠ v.owner a r

theorem Spares.keeps (h : Spares v a s b) (L : Ledger) :
    (L.deliver v a s).refs b = L.refs b ∧
    (L.deliver v a s).headers b = L.headers b ∧
    (L.deliver v a s).saved b = L.saved b := by
  have noKey (key : String) : L.sendsHeader v a s b key = false := by
    cases e : L.sendsHeader v a s b key with
    | false => rfl
    | true =>
      obtain ⟨r, _, used⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp e).2
      simp only [Bool.and_eq_true, beq_iff_eq] at used
      exact (h r used.1.2 used.1.1).elim
  have noName (r : String) : ¬(b = v.owner a r ∧ v.delivers a s r = true) :=
    fun pair => h r pair.2 pair.1
  exact ⟨funext fun r => ite_eq_right (noName r), funext fun key => by simp [deliver, noKey],
    funext fun key => by simp [deliver, noKey]⟩

private theorem sends_same (h : Spares v a s b) (L : Ledger) (w : MemberAt) (t : Store) :
    (L.deliver v a s).sendsHeader w b t = L.sendsHeader w b t := by
  obtain ⟨refs, _, saved⟩ := h.keeps L
  funext x k
  unfold sendsHeader
  rw [refs, saved]

private theorem swap_if {α : Type} {p q : Prop} [Decidable p] [Decidable q]
    (apart : p → ¬q) (x y z : α) :
    (if p then x else if q then y else z) = if q then y else if p then x else z := by
  by_cases hp : p
  · simp [hp, apart hp]
  · simp [hp]

private theorem sameLedger {x y : Ledger} (refs : x.refs = y.refs) (heads : x.headers = y.headers)
    (saved : x.saved = y.saved) (owed : x.owed = y.owed) (opened : x.opened = y.opened) : x = y := by
  cases x
  cases y
  simp only at refs heads saved owed opened
  cases refs
  cases heads
  cases saved
  cases owed
  cases opened
  rfl

/-- The order of two deliveries cannot change the ledger when their
recipients are outside the two writers and their output names and saved
header keys are disjoint at each recipient. The stores here are the
respective inputs of the hand-back rows. -/
theorem deliver_commute (left : Spares v a s b) (right : Spares w b t a)
    (names : ∀ r, w.delivers b t r = true → v.delivers a s r = true →
      w.owner b r ≠ v.owner a r)
    (keys : ∀ x k, L.sendsHeader w b t x k = true → L.sendsHeader v a s x k ≠ true) :
    (L.deliver v a s).deliver w b t = (L.deliver w b t).deliver v a s := by
  obtain ⟨rb, hb, _⟩ := left.keeps L
  obtain ⟨ra, ha, _⟩ := right.keeps L
  apply sameLedger
  · funext x r
    change (if x = w.owner b r ∧ w.delivers b t r = true then (L.deliver v a s).refs b r
      else (L.deliver v a s).refs x r) =
      if x = v.owner a r ∧ v.delivers a s r = true then (L.deliver w b t).refs a r
      else (L.deliver w b t).refs x r
    rw [rb, ra]
    exact swap_if (p := x = w.owner b r ∧ w.delivers b t r = true)
      (q := x = v.owner a r ∧ v.delivers a s r = true)
      (fun h g => names r h.2 g.2 (h.1.symm.trans g.1)) (L.refs b r) (L.refs a r) (L.refs x r)
  · funext x k
    change (if (L.deliver v a s).sendsHeader w b t x k then (L.deliver v a s).headers b k
      else (L.deliver v a s).headers x k) =
      if (L.deliver w b t).sendsHeader v a s x k then (L.deliver w b t).headers a k
      else (L.deliver w b t).headers x k
    rw [sends_same left, sends_same right, hb, ha]
    exact swap_if (keys x k) (L.headers b k) (L.headers a k) (L.headers x k)
  · funext x k
    change ((L.deliver v a s).sendsHeader w b t x k || (L.deliver v a s).saved x k) =
      ((L.deliver w b t).sendsHeader v a s x k || (L.deliver w b t).saved x k)
    rw [sends_same left, sends_same right]
    simp only [deliver]
    cases L.sendsHeader w b t x k <;> cases L.sendsHeader v a s x k <;> rfl
  · funext x
    simp only [deliver]
    split <;> split <;> simp_all only
  · rfl

#print axioms deliver_commute

end Kernel.Ledger
