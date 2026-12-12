import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Overlap

/-!
# Part L4, block E (#926): joins and loop heads keep the frame invariant, and the start agrees

The forward pass reads only earlier outputs. Its final tables therefore give
the inputs used at every node. At a loop head the settled summary also
accounts for every backedge, including one back to node zero.
-/

namespace Kernel

namespace Joins

variable {Ty : Type} [DecidableEq Ty]

abbrev Summaries (Ty : Type) := List (Nat × List (Holder Ty))

variable {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
  {extra : Summaries Ty} {po : PassOut Ty}

def incoming (b : Body Ty) (po : PassOut Ty) (j : Nat) :=
  (preds b j).filterMap fun i => (po.outs[i]?).bind id

def input (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passInput (ctxAt tc pr b j) (incoming b po j) (summaryAt extra j)

def output (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passEvents (ctxAt tc pr b j) (input tc pr b extra po j).1 ((b.nodes[j]?).getD {}).evs

structure Recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) : Prop where
  before : po.ins[j]? = some (some (input tc pr b extra po j).1)
  after : po.outs[j]? = some (some (output tc pr b extra po j).1)
  clean : po.rejections = [] → (input tc pr b extra po j).2 = []

omit [DecidableEq Ty] in
theorem earlier {i j : Nat} (hi : i ∈ preds b j) : i < j :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem read_old {α : Type} (xs : List α) (x : α) {i j : Nat} (h : i < j) :
    (xs.set j x)[i]? = xs[i]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons a xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem read_new {α : Type} (xs : List α) (x : α) {j : Nat} (h : j < xs.length) :
    (xs.set j x)[j]? = some x := by
  induction xs generalizing j with
  | nil => simp at h
  | cons a xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem filter_eq {α β : Type} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem input_step {j k : Nat} (h : j ≤ k) :
    input tc pr b extra (passStep tc pr b extra po k) j = input tc pr b extra po j := by
  unfold input incoming
  congr 1
  apply filter_eq
  intro i hi
  simp only [passStep, read_old _ _ (Nat.lt_of_lt_of_le (earlier hi) h)]

def firstNodes (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) : PassOut Ty :=
  (List.range n).foldl (passStep tc pr b extra)
    { ins := List.replicate b.nodes.length none, outs := List.replicate b.nodes.length none, rejections := [] }

theorem recorded_first (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) (hn : n ≤ b.nodes.length) :
    let p := firstNodes tc pr b extra n
    p.ins.length = b.nodes.length ∧ p.outs.length = b.nodes.length ∧
      ∀ j < n, Recorded tc pr b extra p j := by
  induction n with
  | zero => simp [firstNodes]
  | succ k ih =>
    have heq : firstNodes tc pr b extra (k + 1) =
        passStep tc pr b extra (firstNodes tc pr b extra k) k := by
      simp [firstNodes, List.range_succ]
    rw [heq]
    obtain ⟨hi, ho, prev⟩ := ih (by omega)
    let p := firstNodes tc pr b extra k
    refine ⟨by simp only [passStep, List.length_set, hi], by simp only [passStep, List.length_set, ho], ?_⟩
    intro j hj
    have he := input_step (tc := tc) (pr := pr) (b := b) (extra := extra) (po := p) (Nat.le_of_lt_succ hj)
    have hout : output tc pr b extra (passStep tc pr b extra p k) j = output tc pr b extra p j := by
      unfold output
      rw [he]
    have clean : (passStep tc pr b extra p k).rejections = [] →
        p.rejections = [] ∧ (input tc pr b extra p k).2 = [] := by
      change p.rejections ++ (input tc pr b extra p k).2 ++ (output tc pr b extra p k).2 = [] → _
      simp only [List.append_eq_nil_iff]
      exact fun h => h.1
    by_cases hjk : j = k
    · subst j
      constructor
      · rw [he]
        exact read_new p.ins _ (by rw [show p.ins.length = _ from hi]; omega)
      · rw [hout]
        exact read_new p.outs _ (by rw [show p.outs.length = _ from ho]; omega)
      · rw [he]
        exact fun h => (clean h).2
    · have lt : j < k := by omega
      have recj := prev j lt
      constructor
      · rw [he]
        exact (read_old p.ins (some (input tc pr b extra p k).1) lt).trans recj.before
      · rw [hout]
        exact (read_old p.outs (some (output tc pr b extra p k).1) lt).trans recj.after
      · rw [he]
        exact fun h => recj.clean (clean h).1

theorem recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) {j : Nat} (hj : j < b.nodes.length) :
    Recorded tc pr b extra (runPass tc pr b extra) j :=
  (recorded_first tc pr b extra _ (Nat.le_refl _)).2.2 j hj

theorem settle_pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (n : Nat) (extra : Summaries Ty) :
    (settle tc pr b n extra).1 = runPass tc pr b (settle tc pr b n extra).2.1 := by
  induction n generalizing extra with
  | zero => rfl
  | succ n ih =>
    rw [settle]
    dsimp only
    split
    · rfl
    · exact ih _

theorem entry_empty (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (hp : b.params = []) (hn : 0 < b.nodes.length) :
    (analyzeBody tc pr b).pass.ins[0]? = some (some {}) := by
  change (settle tc pr b (summaryFuel b) []).1.ins[0]? = _
  rw [settle_pass, (recorded tc pr b _ hn).before]
  simp [input, passInput, entryState, hp, ctxAt, enterHolders]

theorem empty_agrees (tc : TypeCells Ty) (val : Valuation) (rt : Root → Option Ty)
    (b : Body Ty) (hp : b.params = []) :
    frameAgrees tc val { acts := [([], 0)] } #[] rt b ([], 0) [] [] {} = true := by
  have hr : rowsApartHeld { acts := [([], 0)] } b ([], 0) = true := by
    simp [rowsApartHeld, List.all_eq_true, hp, Store.root?]
  simp [frameAgrees, hr, fitsIn, ownersLive, refsTyped, heldWellFormed, entryTargetsOutside,
    rangesWellFormed, Store.activationRoots, hp]

end Joins

theorem startAgrees : StartAgrees := by
  intro C P Ty code dec R hr
  have he : R.nodeOf (Code.entry R.code) = some (0, 0) := hr.2.2.2.2.2.2.2.2.2.2.1
  have hp : entryTakesNothing R.prog = true := hr.2.2.2.2.2.2.2.2.2.2.2.1
  let f : Frame P := { point := Code.entry R.code, act := ([], 0), origin := [] }
  let st : Strand P := { id := [], frames := [f] }
  have hrun : RunningFrame R.code R.env (Machine.start R.code) [] st f :=
    ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩
  obtain ⟨fn, j, hpoint, hs⟩ := realizes_at hr hrun
  change R.nodeOf (Code.entry R.code) = _ at hpoint
  rw [he] at hpoint
  cases hpoint
  unfold stepRealizes at hs
  cases ha : nodeAt? R.tc R.prog R.pr 0 0 with
  | none => rw [ha] at hs; contradiction
  | some triple =>
    unfold nodeAt? at ha
    cases hb : R.prog[0]? with
    | none => simp [hb] at ha
    | some b =>
      have hem : b.params = [] := by simpa [entryTakesNothing, hb] using hp
      have hn : 0 < b.nodes.length := by
        cases h : b.nodes with
        | nil => simp [hb, h] at ha
        | cons => simp
      have hin := Realized.stateAt_of (R := R) hb (Joins.entry_empty R.tc (R.pr 0) b hem hn)
      refine ⟨rfl, ?_⟩
      intro _ s strand hst
      have hx : strand ∈ [st] := List.mem_of_find?_eq_some (show [st].find? (·.id == s) = _ from hst)
      have heq := List.mem_singleton.mp hx
      subst strand
      exact ⟨⟨0, 0, b, {}, he, hb, hin, Joins.empty_agrees _ _ _ b hem⟩, trivial⟩

end Kernel
