module

public import Whitefoot.OwnProofs.CallAccess
public import Whitefoot.OwnProofs.CallReplay
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.StructuralRow

/-!
# Where a copied update target lies

An update reads a target whose type has copy, and its callee's return writes
over the value that stays there [OP-12]. The read is checked to be at an
address of the target's type, or at a descriptor word (`CallAccess.copiedRead`).
The accesses that follow only read or empty places, so the target still holds
a value at that address when the row ends (`RowOwners.Copied.placed`).
-/

@[expose] public section


namespace Kernel

namespace RowHeldFit

/-- A place above one that holds a value holds one. -/
theorem holds_of_below {s : Store} {x : Place} {r : Path} (h : s.holds (x.below r) = true) :
    s.holds x = true := by
  cases r with
  | nil => simpa [RowLastBinding.below_nil] using h
  | cons i rest =>
    obtain ⟨xr, xp⟩ := x
    unfold Store.holds at h ⊢
    cases hr : s.root? xr with
    | none => cases xp <;> simp [Place.below, Store.get?, hr] at h
    | some hd =>
      cases hd with
      | ref _ => cases xp <;> simp [Place.below, Store.get?, hr] at h
      | range _ _ => cases xp <;> simp [Place.below, Store.get?, hr] at h
      | owned v0 =>
        cases xp with
        | nil => simp [Store.get?, hr]
        | cons y ys =>
          simp only [Place.below, List.cons_append, Store.get?, hr] at h ⊢
          rw [← List.cons_append, ov_at?_append] at h
          cases hv : v0.at? (y :: ys) with
          | none => simp [hv] at h
          | some _ => simp

end RowHeldFit

namespace RowShape

/-- A place whose last step names a stored word has the word's type. -/
theorem measure_ty {Ty : Type} {tc : TypeCells Ty} {b : Body Ty} {p : RPlace Ty} {i : Nat} {T : Ty}
    (last : p.steps.getLast? = some (.measure i)) (h : b.placeTy tc p = some T) : T = tc.word := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp last
  unfold Body.placeTy at h
  obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp h
  unfold stepsTy at ht
  rw [hys, List.foldl_append] at ht
  simp only [List.foldl_cons, List.foldl_nil] at ht
  obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp ht
  exact (Option.some.inj e).symm

end RowShape

variable {C P Ty : Type}

namespace RowEdits

variable [DecidableEq Ty] {q : Place}

/-- The control of a step whose node ends with an update calls, or calls the
host. -/
theorem update_call {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) (pending : ctl.pendingDest = [q])
    {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (last : evs.getLast? = some (.update p f args ws)) :
    (∃ entry actual resume, ctl = .call entry actual [q] resume) ∨
      ∃ name actual waits writes next, ctl = .host name actual waits q writes next := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  cases ctl
  case call entry actual dests resume =>
    have eq : dests = [q] := pending
    rw [eq]
    exact .inl ⟨entry, actual, resume, rfl⟩
  case host name actual waits dest writes next =>
    have eq : dest = q := List.singleton_inj.mp pending
    rw [eq]
    exact .inr ⟨name, actual, waits, writes, next, rfl⟩
  case create kind walk value dest n => cases kind <;> simp [last] at hc
  all_goals first | (simp [last] at hc; done) | (simp [Control.pendingDest] at pending; done)

/-- An update of either control saves the place its target selects in the
store the row leaves, and passes what that place held. -/
theorem update_passed {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store} {act : ActId}
    {ctl : Control P} (hc : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (hm : callArgsMatch c prog val store act st0 evs rows ctl = true) (pending : ctl.pendingDest = [q])
    {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (last : evs.getLast? = some (.update p f args ws)) :
    resolvePlace c.tc c.body val store act p = some (.one q) ∧
      ∃ v, updateMatches c val store act st0 (stateBeforeLast c st0 evs) evs rows p [q] v = true := by
  rcases update_call hc pending last with ⟨entry, actual, resume, rfl⟩ | ⟨name, actual, waits, writes, next, rfl⟩
  · obtain ⟨_, dest, eq, selected⟩ := callArgsMatch_update last hm
    obtain rfl : q = dest := (List.cons.inj eq).1
    exact ⟨selected, callArgsMatch_value last hm⟩
  · simp only [callArgsMatch, last, Bool.and_eq_true] at hm
    have front := hm.1
    split at front
    · have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp front).1).2
      refine ⟨?_, _, old⟩
      unfold updateMatches at old
      split at old
      · rename_i dest selected
        have eq : [q] = [dest] := beq_iff_eq.mp (Bool.and_eq_true_iff.mp old).1
        rw [List.singleton_inj.mp eq]
        exact selected
      · cases old
    · cases front

end RowEdits

namespace RowOwners

/-- A place under one that a step empties holds nothing after it. -/
theorem emptied {s u : Store} {p q : Place} (put : s.put p none = some u) (cover : p.covers q = true) :
    u.get? q = none := by
  have gone : u.get? p = none := vacant_put put (.inl rfl)
  obtain ⟨root, r, path⟩ := ov_covers_iff.mp cover
  have eq : q = p.below r := by
    obtain ⟨qr, qp⟩ := q
    obtain ⟨pr, pp⟩ := p
    cases (show qr = pr from root)
    cases (show pp ++ r = qp from path)
    rfl
  cases held : u.get? q with
  | none => rfl
  | some v =>
    have holds : u.holds p = true := RowHeldFit.holds_of_below (r := r) (by
      rw [← eq]
      simp [Store.holds, held])
    simp [Store.holds, gone] at holds

/-- Emptying a place leaves another one empty, or at its address. -/
private theorem empty_or_placed [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty} {t : Ty}
    {s u : Store} {p q : Place} (put : s.put p none = some u)
    (old : s.get? q = none ∨ RowEdit.addressTy tc s rt q = some t) :
    u.get? q = none ∨ RowEdit.addressTy tc u rt q = some t := by
  by_cases cover : p.covers q = true
  · exact .inl (emptied put cover)
  rcases old with gone | typed
  · exact .inl (vacant_put put (.inr gone))
  · exact .inr ((RowEdit.addressTy_put put fun c => absurd c cover).trans typed)

end RowOwners

variable [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}

/-- A begin is its node's only event, so a node that ends in a call or an
update begins no atomic statement. -/
theorem callBeginsNothing (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) :
    d.node.beginsAtomic = false := by
  cases begins : d.node.beginsAtomic with
  | false => rfl
  | true =>
    unfold Node.beginsAtomic at begins
    obtain ⟨ev, mem, is⟩ := List.any_eq_true.mp begins
    cases ev with
    | atomicBegin x p g =>
      rw [d.toRowRun.atomic_only mem] at last
      have eq : Ev.atomicBegin x p g = e := Option.some.inj last
      rw [← eq] at callee
      cases callee
    | _ => cases is

/-- The accesses of the call's event, from the boundary before it. -/
theorem RowDone.callSpan (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    {before : Store} {prior : List RowEvent} (cut : d.boundary d.node.evs.dropLast before prior) :
    CallReplay.Interval d (d.captures d.node.evs.dropLast).accesses
      (RowEvent.accesses d.events).length before d.store := by
  obtain ⟨start, stop⟩ := CallAccess.bounds (r := d.toRowRun) (StructuralRow.split_last last) callee 0
  obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
  exact ⟨(d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1, path.storeBefore,
    Nat.le_trans start (Nat.le_trans (Nat.le_add_right _ _) stop), Nat.le_refl _⟩

namespace RowOwners

/-- A row that ends with an update leaves the types of the roots. -/
theorem Copied.roots {q : Place} {p : RPlace Ty} {t : Ty} (h : Copied d q p t) :
    d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames d.m.store := by
  obtain ⟨_, _, _, last⟩ := h.last
  exact RowShares.boundary_types d.toRowContext.toInput (callBeginsNothing (d := d) last rfl) d.finalBoundary

/-- What a copied target holds when the row ends is at an address of the
target's type, or the type is a primitive one. A target that names a
descriptor word has the word's type, and a word has no address (`addressTy`). -/
theorem Copied.placed {q : Place} {p : RPlace Ty} {t : Ty} (h : Copied d q p t) (nf : q.root.isFrozen = false) :
    d.R.tc.primitive t = true ∨
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some t := by
  obtain ⟨f, args, ws, last⟩ := h.last
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨selected, old, matched⟩ :=
    RowEdits.update_passed acts.2 (stepLeaves_parts d.stepChecks.2).callArgsMatch h.pending last
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists d.node.evs.dropLast (List.dropLast_prefix _)
  obtain ⟨value, placed⟩ := CallAccess.copiedRead (r := d.toRowRun) (StructuralRow.split_last last) cut
    nf selected matched h.read
  have law : LawfulCells d.R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
    exact law
  rcases placed with ⟨i, measure⟩ | ⟨ty, type, placed⟩
  · left
    rw [RowShape.measure_ty measure h.type]
    exact law.word_primitive
  obtain rfl : ty = t := Option.some.inj (type.symm.trans h.type)
  unfold RowEdit.selectionPlaced at placed
  rcases Bool.or_eq_true_iff.mp placed with address | word
  case inr =>
    left
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp word).1]
    exact law.word_primitive
  right
  have noBegin := callBeginsNothing (d := d) last rfl
  have start : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames d.m.store) q = some ty := by
    rw [← RowShares.boundary_types d.toRowContext.toInput noBegin cut]
    exact beq_iff_eq.mp address
  rw [h.roots]
  have final := (RowDone.callSpan (d := d) last rfl cut).forward
    (fun u => u.get? q = none ∨ RowEdit.addressTy d.R.tc u (d.R.rootTy d.st.frames d.m.store) q = some ty)
    (.inr start) (fun x lo _ before => by
      rcases CallAccess.classify (r := d.toRowRun) (StructuralRow.split_last last) rfl x lo with
        same | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
      · rw [← same]
        exact before
      · exact empty_or_placed take.put before
      · exact empty_or_placed take.put before)
  rcases final with gone | typed
  · rw [value] at gone
    cases gone
  · exact typed

end RowOwners
end Kernel
