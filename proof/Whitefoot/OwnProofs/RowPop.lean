import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.RowPopComparison
import Whitefoot.OwnProofs.RowPrefixes

/-! # Preserving reference selections during an end take [OP-10, REF-2] -/

namespace Kernel.RowPop
open Joins RowComparison

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
  {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
  {G : TargetMap} {h : Holder Ty} {y : Sel}

private theorem window_typed (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (operand : k.len.operandAt (wordRead (resolve (d.captures pre).input p) p Layout.len)) :
    RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some (.one k.window) ∧
    ∃ t, RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window = some t := by
  obtain ⟨_, _, _, fresh, _⟩ := operand (p.extend [.measure Layout.len]) rfl
  rw [k.lenStore, k.lenRefs] at fresh
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ p (.measure Layout.len) (by simp)] at fresh
  obtain ⟨z, hz, last⟩ := Option.bind_eq_some_iff.mp fresh
  have first : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some z := hz
  have same := Option.some.inj ((RowEdit.fresh_resolves first).symm.trans k.resolves)
  subst z
  simp only [RowEdit.freshStep] at last
  split at last
  · rename_i fits
    refine ⟨first, ?_⟩
    change (RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window).isSome &&
      decide (Layout.len < Layout.slots) = true at fits
    cases ht : RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window with
    | none => simp [ht] at fits
    | some t => exact ⟨t, rfl⟩
  · contradiction

private theorem entry_witness
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none) :
    ∃ w : RowSelection Ty, w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s
      (d.R.rootTy d.st.frames s) d.b h := by
  have hit := List.all_eq_true.mp shared h member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases stored : s.root? (.binding d.f.act h.name) with
  | none => simp [stored] at hit
  | some held =>
    cases targets : held.targets with
    | none => simp [stored, targets] at hit
    | some ts =>
      simp only [stored, targets, Bool.and_eq_true, List.any_eq_true] at hit
      obtain ⟨qualified, l, member, ⟨holds, typed⟩, below⟩ := hit
      exact ⟨⟨held, ts, l⟩, ⟨stored, targets, member, holds, qualified, typed⟩, below⟩

/-- At the operation's entry the actual window is neither a strict
ancestor of a surviving reference's selection nor an ancestor of its
range base. Both selections use the same target map. -/
theorem window_noProper (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    (selectedAtEntry : (s.root? (.binding d.f.act h.name)).bind Held.sel? = some y) :
    RowComparison.NoProper (.one k.window) y := by
  have facts := (rowPrefixCorrespondence C P Ty d).2.2.1 k.len _ _ _ k.lenEvent
  obtain ⟨fresh, wt, storage⟩ := window_typed k facts.2.2.2.1
  obtain ⟨roots, held, grounds⟩ := facts.2.2.2.2
  rw [k.lenStore] at roots held grounds
  have checked := RowBinding.take_checked (d := d) events
  obtain ⟨l, hl, window⟩ := RowBinding.take_location events boundary k.type roots shared fresh
  obtain ⟨w, witness⟩ := entry_witness shared member valid
  have paths := (RowEdit.prefix_good (d := d.toRowRun) boundary.1).holders.paths h member w.loc witness.1.2.2.1
  obtain ⟨y', hy, places, base, holder⟩ := RowEditAccess.selected_witness witness
    (fun hm => paths.known _ hm rfl) paths.suffix
  have same : y' = y := by
    rw [witness.1.1, Option.bind_some, hy] at selectedAtEntry
    exact Option.some.inj selectedAtEntry
  subst y'
  have cells := RowEditAccess.lawful d
  have answers := d.reached.2.1 d.m d.strand d.st d.f d.fn d.j d.running d.point
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  have comp := rowComparisonSound Ty d.context (d.R.val d.m d.f) d.m.store s d.f.act
    cells entryHeld.1.2.2 held roots answers grounds
  have f : Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store s d.f.act :=
    ⟨cells, held, answers, fun _ _ _ _ ha hx hy => comp.1 _ _ _ _ ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have test := RowEditAccess.pop_survives d.context (d.captures pre).input p dest h k.windowTy valid
    checked k.type survives l hl w.loc witness.1.2.2.1
  apply noProper_of_survival f comp roots window holder paths.knownParts paths.suffixParts test
  intro i hi enclosed
  have typed := RowEditAccess.targets_typed witness.1.2.1 witness.1.2.2.2.2.1
  cases y with
  | one z =>
    have mem : z ∈ w.targets := by rw [← places]; simp [Sel.places]
    obtain ⟨zt, addr⟩ := typed.1 z mem
    obtain ⟨a, ha, covers⟩ := enclosed.1 z (by simp [Sel.places])
    obtain rfl := ov_mem_one.mp ha
    rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) addr] at covers
    contradiction
  | elems b es =>
    have mem : b ∈ w.held.base := by rw [← base]; rfl
    obtain ⟨bt, bs⟩ := typed.2 b mem
    rcases enclosed.2 b rfl with ⟨a, ha, covers⟩ | ⟨_, impossible⟩
    · obtain rfl := ov_mem_one.mp ha
      rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) (RowEdit.storage_facts bs).1] at covers
      contradiction
    · cases impossible

end Kernel.RowPop
