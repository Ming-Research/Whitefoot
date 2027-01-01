module

public import Whitefoot.CallProof.MemberRedirect
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.SafetyProof.LaunchCopies
public import Whitefoot.ConcurrencyProof.MemberLineage.Paths
public import Whitefoot.CallProof.MemberHistory
public import Whitefoot.LiveRootTypes

/-! # First matching accumulation copies on a run [WAIT-2, PAR-4] -/

@[expose] public section


namespace Kernel.CallProof
open MemberEntry

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p t : Nat} {z : Strand SourcePt} {d dst : Place} {cell : CellPlaces}

/-- Waiting rows suffice here because no word is classified by this induction. -/
theorem copyLineage {Q : Type} {m : Machine SourcePt}
    {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env m) (running : m.ended = none)
    (fit : LaunchesFitIn c J V den env m) (waits : WaitingRowsIn c V env m)
    (permission : PermittedChoice J V env) :
    Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows rows running
  intro u v st turn mode pending run
  exact turn.rowOfWaitingRows rows fit waits permission
    (Lineage.controls c env running) mode pending run

#print axioms copyLineage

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
    (names : CopiesUnnamedIn c env (ms p)) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ cell = cl.places ∧ dst = copyPlace (y,0) n ∧
      (ms (i+1)).store.root? dst.root = cl.family.initialCopy := by
  obtain ⟨i, st, g, es, cs, q, y, k, lt, L, first⟩ := firstCopyLaunch run steps le look hit
  obtain ⟨b, occurs, starts, start, _, _, cells⟩ := L.occurs run L.begins.lt (Nat.le_refl p)
  have copies (n : Nat) (cl : Cell) (atCell : cs[n]? = some cl) :
      (ms (i+1)).store.root? (copyPlace (y,0) n).root = cl.initialCopy := by
    rw [← start]
    exact JoinProtection.copyRoot names occurs starts (by rw [cells]; exact atCell)
  obtain ⟨n, cl, atCell, same, dest, initial⟩ := copyHit L copies d cell dst first
  exact ⟨i, st, g, es, cs, q, y, k, n, cl, lt, L, atCell, same, dest, initial⟩

/-- A joining read has no redirect lookup of its own. Only a write can
use this projection from the layer record. -/
theorem LayerRecord.numberedWrite {Q T : Type} [DecidableEq T] {view : LaunchReading SourcePt Q T}
    {last start : Machine SourcePt} {g : Frame SourcePt} {y s : StrandId}
    {k : MemberKey} {a : Access}
    (record : LayerRecord c env view last start (ms t) g y s k a)
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p)
    (copy : CopyRoot a.place.root) (write : a.writes = true)
    (names : CopiesUnnamedIn c env (ms p)) :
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
      numberedOrigin run steps le here hit names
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
  have live : (ms t).store.rootExists (st.reached d).root = true := by
    have existsAt := before.1
    simp only [Store.placeExists, Bool.and_eq_true] at existsAt
    first | exact existsAt.1 | exact existsAt.1.1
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

/-- A numbered activation cannot disappear and then be allocated again.
Keep its declaration even across writes that change every stored part. -/
theorem MemberLaunch.keepBindingType {T : Type} {i : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell}
    {pc : SourcePt} {y : StrandId} {k : MemberKey} {name : String} {ty : T}
    {rootTy : Machine SourcePt → Root → Option T}
    {declared : Machine SourcePt → Root → T → Prop}
    (L : MemberLaunch c env ms p i st g es cs pc y k)
    (run : RunTo c env ms p) (live : LiveRootTypes c env rootTy declared)
    (it : i < t) (tp : t ≤ p) (present : (y,0) ∈ (ms t).store.acts)
    (born : declared (ms (i+1)) (.binding (y,0) name) ty) :
    rootTy (ms t) (.binding (y,0) name) = some ty := by
  have first : (y,0) ∈ (ms (i+1)).store.acts := by
    rw [L.id]
    exact (L.installed.entry k.index _ (List.getElem?_eq_getElem L.index)).2.2.1
  have keep : FrameStep.Allocated (ms t) (y,0) ∧
      ((y,0) ∈ (ms t).store.acts → declared (ms t) (.binding (y,0) name) ty) := by
    clear present
    induction t with
    | zero => omega
    | succ j ih =>
      by_cases prior : i < j
      · have jp : j < p := tp
        obtain ⟨alloc, prev⟩ := ih prior (Nat.le_of_lt jp)
        obtain ⟨src, step⟩ := run.2 j jp
        have reach := run.started (Nat.le_of_lt jp)
        have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step
        refine ⟨⟨Nat.lt_of_lt_of_le alloc.1 (rel.grow y).1,
          FrameStep.reservedGrow alloc.2 (fun o => (rel.grow o).2)⟩, ?_⟩
        intro now
        have old := (rel.numbered _ now).resolve_right (fun no => no alloc)
        exact live.survives _ _ src (reaches_unordered reach)
          (openOrdersAllowEveryStep _ _ c env _ _ src step) (.binding (y,0) name) old now ty (prev old)
      · have eq : j = i := by omega
        subst j
        exact ⟨(FrameStep.inv_reaches (run.started tp) (FrameStep.inv_start c)).acts _ first,
          fun _ => born⟩
  exact (live.reads _ (reaches_unordered (run.started tp)) (.binding (y,0) name) ty present).mpr (keep.2 present)

#print axioms MemberLaunch.keepBindingType

/-- Recover the source occurrence at the same index, including the home
activation chosen for a binding outside a nested member. -/
theorem MemberLaunch.sourceCopyCell {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Entries} {cs : List Cell} {pc : SourcePt} {y : StrandId} {k : MemberKey}
    {n : Nat} {cl : Cell} (L : MemberLaunch c env ms p t st g es cs pc y k)
    (atCell : cs[n]? = some cl) :
    ∃ site x, c.code.siteAt g.point = some site ∧
      (site.cells c.code.base.params c.code.base.source)[n]? = some x ∧
      cl = { cell := Place.binding ((g.point.inside.map fun w => w.home g.act x.root).getD g.act) x.root,
             family := x.family } := by
  obtain ⟨_, _, _, ready⟩ := L.running
  obtain ⟨site, found, _, same, _⟩ := SiteCode.launch_row (c := c.code) ready.row
  rw [same, SourceSite.launchCells, List.getElem?_map, Option.map_eq_some_iff] at atCell
  obtain ⟨x, atSource, eq⟩ := atCell
  exact ⟨site, x, found, atSource, eq.symm⟩

/-- The source cell covers a whole binding. Its copy preserves the entire
suffix, so a descendant with the listed path is the listed place itself. -/
theorem physicalCopyOrigin {original physical : Place} {allow : Prop}
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (image : Physical.Image z.redirect allow original physical)
    (copy : CopyRoot physical.root) (path : physical.path = original.path)
    (names : CopiesUnnamedIn c env (ms p)) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ original.root = cl.cell.root ∧
      physical.root = (copyPlace (y,0) n).root ∧
      z.redirect.find? (fun e => e.1.covers original) = some (cl.places, copyPlace (y,0) n) := by
  cases image with
  | plain outside => exact (outside copy).elim
  | copy _ _ d below outside inside =>
    unfold Place.redirectBy at inside path ⊢
    cases hit : z.redirect.find? (fun (x, _) => x.covers d) with
    | none =>
      rw [hit] at inside
      obtain ⟨a, n, eq⟩ := (show CopyRoot d.root from inside)
      have name : (copyName n).startsWith copyPrefix = true := by
        rw [copyName, String.startsWith_string_iff, String.toList_append]
        exact ⟨_, rfl⟩
      simp [Place.outsideCopies, eq, name] at outside
    | some pair =>
      obtain ⟨cell, dst⟩ := pair
      obtain ⟨i, st, g, es, cs, q, y, k, n, cl, lt, L, atCell, rfl, rfl, _⟩ :=
        numberedOrigin run steps le look hit names
      obtain ⟨_, _, _, _, eq⟩ := L.sourceCopyCell atCell
      have whole : cl.cell.path = [] := by rw [eq]; rfl
      have single : cl.elements = none := by rw [eq]
      have matched := List.find?_some hit
      have covers : cl.places.covers d = true := matched
      have cover : cl.cell.covers d = true := by
        simpa only [Cell.places, single, CellPlaces.covers_place] using covers
      have suffix : cl.places.below d = some d.path := by
        unfold Cell.places CellPlaces.below
        simp only [cover, ite_true, single, whole, List.length_nil, List.drop_zero]
      rw [hit] at path
      have paths : d.path = original.path := by
        change (cl.places.below d).getD [] = original.path at path
        rw [suffix] at path
        exact path
      have equal : d = original := by
        have roots := (ov_covers_iff.mp below).1
        cases d
        cases original
        rw [Place.mk.injEq]
        exact ⟨roots, paths⟩
      subst d
      exact ⟨i, st, g, es, cs, q, y, k, n, cl, lt, L, atCell, (ov_covers_iff.mp cover).1,
        rfl, hit⟩

#print axioms MemberLaunch.sourceCopyCell
#print axioms physicalCopyOrigin

end Kernel.CallProof
