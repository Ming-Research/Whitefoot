module

public import Whitefoot.OwnProofs.Reach
public import Whitefoot.OwnProofs.ReachRoots

/-!
# The handles a reference into a frozen value stands on [SHARE-1, REF-1]

A reference records the handle its path crosses into frozen storage, or the
ones of the reference or argument it starts from. So each frozen value it names
a place of is one that a handle it records leads to (`Held.anchored`), and that
handle lies in no frozen value. A reference the entry's caller lent may record
none: then the caller keeps a handle of the object (`LentIn`). A step that keeps the reference's handles and
the frozen values stored handles name keeps this (`live_moved`).
-/

@[expose] public section


namespace Kernel
namespace Anchors

variable {lent : ObjId → Bool} {s t : Store} {h : Held}

theorem holdsHandle_iff {v : Option Held} : holdsHandle v = true ↔ ∃ o, v = some (.owned (.handle o)) := by
  constructor
  · intro yes
    unfold holdsHandle at yes
    split at yes
    · exact ⟨_, rfl⟩
    · cases yes
  · rintro ⟨o, rfl⟩
    rfl

/-- What a handle in the value of one of the objects `lent` names is one of
them too [SHARE-1]. -/
def LentClosed (lent : ObjId → Bool) (s : Store) : Prop :=
  ∀ o, lent o = true → ∀ p x, p.root = .frozen o → HandleIn s p x → lent x = true

/-- The entry's caller keeps the objects `lent` [PROG-3, SHARE-1]: each has a
stored handle, and what a handle in its value names is one of them too. -/
structure LentIn (lent : ObjId → Bool) (s : Store) : Prop where
  alive : ∀ o, lent o = true → ∃ p, HandleIn s p o
  closed : LentClosed lent s

/-- A program whose entry receives nothing from a caller is lent nothing. -/
theorem LentIn.none : LentIn (fun _ => false) s := ⟨fun _ no => absurd no (by simp), fun _ no => absurd no (by simp)⟩

theorem LentClosed.leads (L : LentClosed lent s) {p : Place} {xs : List ObjId} {x : ObjId} (chain : Leads s p xs x) :
    ∀ o, p.root = .frozen o → lent o = true → lent x = true := by
  induction chain with
  | last held => exact fun o root is => L o is _ _ root held
  | past held _ ih => exact fun o root is => ih _ rfl (L o is _ _ root held)

/-- It reads the frozen values alone. -/
theorem LentClosed.same (L : LentClosed lent s) (same : ∀ x, t.root? (.frozen x) = s.root? (.frozen x)) :
    LentClosed lent t := by
  rintro o is ⟨r, path⟩ x rfl ⟨v, get, mem⟩
  refine L o is ⟨.frozen o, path⟩ x rfl ⟨v, ?_, mem⟩
  rw [← get]
  cases path <;> simp only [Store.get?, same]

/-- A place in a frozen value is kept by a handle the reference `h` records, or
by one the entry's caller keeps. -/
def Stands (lent : ObjId → Bool) (s : Store) (h : Held) (z : Place) : Prop :=
  (∃ o, z.root = .frozen o ∧ lent o = true) ∨
    ∃ q ∈ h.selectors, q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧ EnteredFrom s q z

/-- So is what lies below it and what a handle there leads to. -/
theorem Stands.on (L : LentClosed lent s) {z w : Place} (stands : Stands lent s h z)
    (on : z.covers w = true ∨ EnteredFrom s z w) : Stands lent s h w := by
  rcases stands with ⟨o, root, is⟩ | ⟨q, hq, nf, handle, enters⟩
  · rcases on with cover | ⟨xs, x, eq, chain⟩
    · exact .inl ⟨o, (ov_covers_iff.mp cover).1.trans root, is⟩
    · exact .inl ⟨x, eq, L.leads chain o root is⟩
  · exact .inr ⟨q, hq, nf, handle, on.elim enters.under enters.trans⟩

/-- The record of another reference that holds this one's keeps it too. -/
theorem Stands.more {h' : Held} {z : Place} (stands : Stands lent s h z)
    (more : ∀ q ∈ h.selectors, q ∈ h'.selectors) : Stands lent s h' z :=
  stands.imp id fun ⟨q, hq, rest⟩ => ⟨q, more q hq, rest⟩

/-- What `Held.anchored` says. -/
theorem anchored_iff : h.anchored lent s = true ↔
    ∀ z ∈ h.named, z.root.isFrozen = true → Stands lent s h z := by
  unfold Held.anchored
  rw [List.all_eq_true]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  cases root : z.root with
  | frozen o =>
    show (lent o || h.selectors.any _) = true ↔ _
    rw [Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (is | ⟨q, hq, parts⟩) _
      · exact .inl ⟨o, root, is⟩
      · obtain ⟨nf, rest⟩ := Bool.and_eq_true_iff.mp parts
        obtain ⟨handle, enters⟩ := Bool.and_eq_true_iff.mp rest
        exact .inr ⟨q, hq, by simpa using nf, holdsHandle_iff.mp handle, entered_iff.mp enters⟩
    · intro all
      rcases all rfl with ⟨o', eq, is⟩ | ⟨q, hq, nf, handle, enters⟩
      · obtain rfl := Root.frozen.inj (root.symm.trans eq)
        exact .inl is
      · exact .inr ⟨q, hq, Bool.and_eq_true_iff.mpr
          ⟨by simp [nf], Bool.and_eq_true_iff.mpr ⟨holdsHandle_iff.mpr handle, entered_iff.mpr enters⟩⟩⟩
  | _ => exact ⟨fun _ inside => (by cases inside), fun _ => rfl⟩

theorem live_iff : selectorRootsLive lent s h = true ↔
    (∀ q ∈ h.selectors, selectorBacked (s.get? q) = true) ∧ h.anchored lent s = true := by
  unfold selectorRootsLive
  rw [Bool.and_eq_true, List.all_eq_true]

/-- Lent every object, a reference needs only its key sets and handles. -/
theorem live_all (backed : ∀ q ∈ h.selectors, selectorBacked (s.get? q) = true) :
    selectorRootsLive (fun _ => true) s h = true := by
  refine live_iff.mpr ⟨backed, anchored_iff.mpr fun z _ inside => ?_⟩
  cases root : z.root with
  | frozen o => exact .inl ⟨o, root, rfl⟩
  | _ => simp [root, Root.isFrozen] at inside

theorem backed_of (live : selectorRootsLive lent s h = true) {q : Place} (hq : q ∈ h.selectors) :
    selectorBacked (s.get? q) = true := (live_iff.mp live).1 q hq

/-- A held handle names an object. -/
theorem handle_in {q : Place} {o : ObjId} (get : s.get? q = some (.owned (.handle o))) : HandleIn s q o :=
  ⟨_, get, by simp [Owned.handles]⟩

/-- A value that holds nothing of a frozen object needs no handle. -/
theorem anchored_plain (plain : ∀ z ∈ h.named, z.root.isFrozen = false) : h.anchored lent s = true :=
  anchored_iff.mpr fun z hz inside => by
    rw [plain z hz] at inside
    cases inside

/-- An owned value names no place. -/
theorem live_owned (v : Owned) : selectorRootsLive lent s (.owned v) = true := rfl

/-- A live reference names a frozen value only where some stored handle names
its object. -/
theorem object_held (L : LentIn lent s) (live : selectorRootsLive lent s h = true) {z : Place} (hz : z ∈ h.named)
    {o : ObjId} (root : z.root = .frozen o) : ∃ p, HandleIn s p o := by
  rcases anchored_iff.mp (live_iff.mp live).2 z hz (by rw [root]; rfl) with
    ⟨o', eq, is⟩ | ⟨q, _, _, _, _, o', eq, chain⟩ <;> obtain rfl : o = o' := Root.frozen.inj (root.symm.trans eq)
  · exact L.alive _ is
  · exact chain.held

/-- Each frozen value the store `s` holds and has a handle of is as it was in
the store `t`. -/
def ValuesKept (s t : Store) : Prop :=
  ∀ x v, s.root? (.frozen x) = some (.owned v) → (∃ p, HandleIn s p x) → t.root? (.frozen x) = some (.owned v)

theorem ValuesKept.of_handles (kept : HandlesKept s t) : ValuesKept s t :=
  fun x _ root ⟨p, held⟩ => (kept p x held).trans root

theorem ValuesKept.of_all (same : ∀ x, t.root? (.frozen x) = s.root? (.frozen x)) : ValuesKept s t :=
  .of_handles (.of_all same)

theorem ValuesKept.of_roots (same : t.frozenRoots = s.frozenRoots) : ValuesKept s t :=
  .of_all (RowEdit.frozen_root same)

theorem ValuesKept.refl : ValuesKept s s := .of_all fun _ => rfl

/-- Unlike preservation for all currently held objects, preservation
along a fixed head composes when that head survives the intermediate store. -/
def Along (q : Place) (s t : Store) : Prop :=
  ∀ x v, s.root? (.frozen x) = some (.owned v) → (∃ ys, Leads s q ys x) →
    t.root? (.frozen x) = some (.owned v)

theorem Along.of_kept {q : Place} (kept : ValuesKept s t) : Along q s t :=
  fun x v root ⟨_, chain⟩ => kept x v root chain.held

theorem Along.refl {q : Place} : Along q s s := .of_kept .refl

theorem Along.trans {q : Place} {u : Store} (first : Along q s t) (same : t.get? q = s.get? q)
    (next : Along q t u) : Along q s u := by
  rintro x v root ⟨ys, chain⟩
  exact next x v (first x v root ⟨ys, chain⟩)
    ⟨ys, chain.carry (fun _ ⟨w, get, mem⟩ => ⟨w, same.trans get, mem⟩) first⟩

/-- A chain of handles goes on in a store that keeps where it starts and the
frozen values it passes. -/
theorem entered_moved {q z : Place} (kept : ValuesKept s t) (here : ∀ x, HandleIn s q x → HandleIn t q x)
    (h : EnteredFrom s q z) : EnteredFrom t q z :=
  h.carry here fun x v root ⟨_, chain⟩ => kept x v root chain.held

/-- Where each handle a reference records stays and the frozen values handles
name do, the reference stays anchored. -/
theorem anchored_moved
    (handles : ∀ q ∈ h.selectors, q.root.isFrozen = false → ∀ o, s.get? q = some (.owned (.handle o)) →
      t.get? q = some (.owned (.handle o)))
    (kept : ValuesKept s t) (old : h.anchored lent s = true) : h.anchored lent t = true := by
  refine anchored_iff.mpr fun z hz inside => ?_
  refine (anchored_iff.mp old z hz inside).imp id fun ⟨q, hq, nf, ⟨o, get⟩, enters⟩ => ?_
  have now := handles q hq nf o get
  exact ⟨q, hq, nf, ⟨o, now⟩, entered_moved kept (fun x ⟨v, get', mem⟩ => ⟨v, by rw [now, ← get, get'], mem⟩) enters⟩

/-- `anchored_moved` with the key sets and handles still held. -/
theorem live_moved (backed : ∀ q ∈ h.selectors, selectorBacked (s.get? q) = true → selectorBacked (t.get? q) = true)
    (handles : ∀ q ∈ h.selectors, q.root.isFrozen = false → ∀ o, s.get? q = some (.owned (.handle o)) →
      t.get? q = some (.owned (.handle o)))
    (kept : ValuesKept s t) (live : selectorRootsLive lent s h = true) : selectorRootsLive lent t h = true :=
  have ⟨all, anchored⟩ := live_iff.mp live
  live_iff.mpr ⟨fun q hq => backed q hq (all q hq), anchored_moved handles kept anchored⟩

/-- The same where the places a reference depends on hold what they did. -/
theorem live_kept (same : ∀ q ∈ h.selectors, t.get? q = s.get? q) (kept : ValuesKept s t)
    (live : selectorRootsLive lent s h = true) : selectorRootsLive lent t h = true :=
  live_moved (fun q hq back => by rw [same q hq]; exact back) (fun q hq _ _ get => (same q hq).trans get) kept live

/-- Whether a reference is live reads the places it depends on and the frozen
values stored handles name. -/
theorem live_same (same : ∀ q ∈ h.selectors, t.get? q = s.get? q) (kept : HandlesKept s t) :
    selectorRootsLive lent t h = selectorRootsLive lent s h := by
  refine Bool.eq_iff_iff.mpr ⟨fun live => ?_, live_kept same (.of_handles kept)⟩
  obtain ⟨all, anchored⟩ := live_iff.mp live
  refine live_iff.mpr ⟨fun q hq => by rw [← same q hq]; exact all q hq, anchored_iff.mpr fun z hz inside => ?_⟩
  refine (anchored_iff.mp anchored z hz inside).imp id fun ⟨q, hq, nf, ⟨o, get⟩, xs, x, root, chain⟩ => ?_
  have there := (same q hq).symm.trans get
  refine ⟨q, hq, nf, ⟨o, there⟩, xs, x, root, ?_⟩
  have back : ∀ {p : Place} {ys : List ObjId} {y : ObjId}, Leads t p ys y →
      (∀ w, HandleIn t p w → HandleIn s p w) → Leads s p ys y := by
    intro p ys y chain
    induction chain with
    | last held => exact fun start => .last (start _ held)
    | @past p x o xs held _ ih =>
      intro start
      have here := start _ held
      refine .past here (ih fun w ⟨v, get', mem⟩ => ⟨v, ?_, mem⟩)
      exact (show s.root? (.frozen x) = t.root? (.frozen x) from (kept p x here).symm).trans get'
  exact back chain fun w ⟨v, get', mem⟩ => ⟨v, (same q hq).symm.trans get', mem⟩

end Anchors
end Kernel
