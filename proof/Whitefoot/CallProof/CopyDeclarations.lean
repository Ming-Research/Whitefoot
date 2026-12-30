import Whitefoot.SafetyProof.LaunchBatch
import Whitefoot.SafetyProof.LaunchCopies
import Whitefoot.ConcurrencyProof.MemberLineage.Paths
import Whitefoot.CallProof.MemberHistory
import Whitefoot.LiveRootTypes

/-! # First matching accumulation copies on a run [WAIT-2, PAR-4] -/

namespace Kernel.CallProof
open MemberEntry

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p t : Nat} {z : Strand SourcePt} {d dst : Place} {cell : CellPlaces}

/-- A strand retains the ordered list installed at birth even after returning.
A miss in the new entries therefore uses the starter's first hit before birth. -/
theorem firstCopyLaunch (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (hit : z.redirect.find? (fun e => e.1.covers d) = some (cell, dst)) :
    ∃ i st g es cs q y k, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      (newCopies cs (y,0)).find? (fun e => e.1.covers d) = some (cell, dst) := by
  induction t using Nat.strongRecOn generalizing z with
  | _ t ih =>
    have tail := run.reaches le (Nat.le_refl p)
    have state := steps.state ⟨run.started le, tail⟩
    cases mem : z.member with
    | false =>
      rw [((state.sound z look).within mem).2] at hit
      cases hit
    | true =>
      obtain ⟨k, listed, taken⟩ := state.marked z look mem
      obtain ⟨i, st, g, es, cs, q, L⟩ := member_launched (run.before le) listed taken
      have lt := L.begins.lt
      have ip : i + 1 ≤ p := Nat.le_trans lt le
      obtain ⟨_, _, _, ready⟩ := L.running
      have ok := Launch.reachedValid (run.started (Nat.le_of_lt ip))
      have left := Launch.takenExact ready L.choice L.begins.begins.step
      have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
        (List.getElem?_eq_getElem L.index)
      rw [← L.id] at child
      have start := run.started ip
      have span := (steps.interval start (steps.state ⟨start, run.reaches ip (Nat.le_refl p)⟩)
        (run.reaches (show i+1 ≤ t from lt) le) tail).2
      obtain ⟨v, now, same⟩ := span.strand _ _ child
      have eq := Option.some.inj (now.symm.trans look)
      subst v
      have order := congrArg StrandReach.redirect (same.inheritReach rfl)
      simp only [Lineage.reachRedirect] at order
      change z.redirect = newCopies cs (g.origin ++ [((ms i).counts g.origin).started + k.index],0)
        ++ st.reach.redirect at order
      rw [← L.id, Lineage.reachRedirect] at order
      rw [order, List.find?_append] at hit
      cases h : (newCopies cs (z.id,0)).find? (fun e => e.1.covers d) with
      | some pair =>
        rw [h] at hit
        have pairEq : some pair = some (cell, dst) := hit
        exact ⟨i, st, g, es, cs, q, z.id, k, lt, L.within (Nat.lt_of_lt_of_le lt le), h.trans pairEq⟩
      | none =>
        rw [h] at hit
        obtain ⟨j, a, f, xs, cells, next, y, l, ji, launch, first⟩ :=
          ih i lt (z := st) (Nat.le_of_lt ip) ready.lookup hit
        exact ⟨j, a, f, xs, cells, next, y, l, Nat.lt_trans ji lt, launch, first⟩

/-- The value here is at creation only. No assertion about its current value
or the lifetime of the activation follows from the redirect. -/
theorem numberedOrigin (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (hit : z.redirect.find? (fun e => e.1.covers d) = some (cell, dst))
    (batches : ∀ i st g es cs q y k, MemberLaunch c env ms p i st g es cs q y k →
      Batch (ms i) (ms (i+1)) st g es cs q) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ cell = cl.places ∧ dst = copyPlace (y,0) n ∧
      (ms (i+1)).store.root? dst.root = cl.family.initialCopy := by
  obtain ⟨i, st, g, es, cs, q, y, k, lt, L, first⟩ := firstCopyLaunch run steps le look hit
  have copies := (batches i st g es cs q y k L).copies k.index _ (List.getElem?_eq_getElem L.index)
  rw [← L.id] at copies
  obtain ⟨n, cl, atCell, same, dest, initial⟩ := copyHit L copies d cell dst first
  exact ⟨i, st, g, es, cs, q, y, k, n, cl, lt, L, atCell, same, dest, initial⟩

/-- A joining read has no redirect lookup of its own. Only a write can
use this projection from the layer record. -/
theorem LayerRecord.numberedWrite {Q T : Type} {view : LaunchReading SourcePt Q T}
    {last start : Machine SourcePt} {g : Frame SourcePt} {y s : StrandId}
    {k : MemberKey} {a : Access}
    (record : LayerRecord c env view last start (ms t) g y s k a)
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p)
    (copy : CopyRoot a.place.root) (write : a.writes = true)
    (batches : ∀ i st f es cs q w l, MemberLaunch c env ms p i st f es cs q w l →
      Batch (ms i) (ms (i+1)) st f es cs q) :
    ∃ i st f es cs q w l n cl, i < t ∧ MemberLaunch c env ms p i st f es cs q w l ∧
      cs[n]? = some cl ∧ a.place.root = (copyPlace (w,0) n).root ∧
      (ms (i+1)).store.root? a.place.root = cl.family.initialCopy ∧
      ∃ actor, (ms t).strand? s = some actor ∧
        actor.redirect.find? (fun e => e.1.covers ((ms t).standsFor a.place)) =
          some (cl.places, copyPlace (w,0) n) := by
  obtain ⟨actor, look, origin⟩ := record.origin copy
  rcases origin with ⟨d, cell, dst, _, _, hit, root, original⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩
  · have here : (ms t).strand? actor.id = some actor := by rw [Lineage.foundId look, look]
    obtain ⟨i, st, f, es, cs, q, w, l, n, cl, lt, L, atCell, rfl, rfl, initial⟩ :=
      numberedOrigin run steps le here hit batches
    exact ⟨i, st, f, es, cs, q, w, l, n, cl, lt, L, atCell, root, root.symm ▸ initial,
      actor, look, by rw [original]; exact hit⟩
  · rw [eq] at write
    cases write

#print axioms firstCopyLaunch
#print axioms numberedOrigin
#print axioms LayerRecord.numberedWrite


/-- Physical existence checks the last index and every strict prefix,
including the base of a descriptor. The leaf itself may be empty. -/
def CopySelection {T : Type} (tc : TypeCells T) (store : Store) (q : Place)
    (root selected : Option T) : Prop :=
  store.placeExists q = true ∧ ∃ ty u, root = some ty ∧ selected = some u ∧
    ((q.path = [] ∧ u = ty) ∨ ∃ v, store.root? q.root = some (.owned v) ∧
      (typeAtPath tc ty v q.path = some u ∨ (u = tc.word ∧ DescriptorWordAt tc ty v q.path)))

/-- Installation preserves the entire current root, not just the value at
the selected leaf. This also transports a selection of a vacant field. -/
theorem copyMissSelection {T : Type} {tc : TypeCells T} {root selected : Option T}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell}
    {pc : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch c env ms p t st g es cs pc y k)
    (miss : (newCopies cs (y,0)).find? (fun e => e.1.covers d) = none)
    (before : CopySelection tc (ms t).store (st.reached d) root selected) :
    ∃ child, (ms (t+1)).strand? y = some child ∧ child.reached d = st.reached d ∧
      (ms (t+1)).store.get? (child.reached d) = (ms t).store.get? (st.reached d) ∧
      CopySelection tc (ms (t+1)).store (child.reached d) root selected := by
  have live := (Bool.and_eq_true.mp (Bool.and_eq_true.mp before.1).1).1
  obtain ⟨child, look, same, get⟩ := copyMiss L d miss live
  have inv := FrameStep.inv_reaches L.begins.begins.running.1 (FrameStep.inv_start c)
  have away (i : Nat) (_ : i < es.length) (name : String) :
      (st.reached d).root ≠ .binding (g.origin ++ [((ms t).counts g.origin).started + i], 0) name := by
    intro eq
    rw [eq, Store.rootExists, List.contains_iff_mem] at live
    have used := (inv.acts _ live).2 g.origin (((ms t).counts g.origin).started + i) (List.prefix_refl _)
    omega
  have existsEq := (L.installed.agrees (st.reached d) away).1
  let base : Place := ⟨(st.reached d).root, []⟩
  have roots : (ms t).store.root? (st.reached d).root = (ms (t+1)).store.root? (st.reached d).root :=
    (L.installed.agrees base away).2 base (ov_covers_refl _)
  refine ⟨child, look, same, get, ?_⟩
  rw [same]
  unfold CopySelection at before ⊢
  rw [← existsEq, ← roots]
  exact before

#print axioms copyMissSelection

end Kernel.CallProof
