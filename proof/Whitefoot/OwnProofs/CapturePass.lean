module

public import Whitefoot.OwnProofs.CaptureJoins

/-! # Excluding a symbol at its introduction in the settled pass [REF-1] -/

@[expose] public section


namespace Kernel.CaptureFresh

open Joins

variable {Ty : Type} {b : Body Ty} {i : Sym} {k j n : Nat} {x : String}

def Other (i : Sym) (j : Nat) := ∀ g r path e, i ≠ .header j g r path e

/-- The written source cannot introduce this position before its own node. -/
structure Origin (b : Body Ty) (i : Sym) (k : Nat) : Prop where
  ordered : Continuing.Ordered b
  earlierHeads : ∀ j < k, Other i j
  events : ∀ j < k, ∀ node, b.nodes[j]? = some node → ∀ e ∈ node.evs,
    ∀ x ∈ e.boundRefs, i ∉ operands e

/-- This name cannot be rebound on a path returning to the earlier head.
The node may be later than the symbol's introduction. -/
def Fixed (b : Body Ty) (k j : Nat) (x : String) : Prop :=
  ∃ h ≤ k, h ∈ heads b ∧ j ∈ continuing b h ∧ x ∉ reboundAt b h

def Before (b : Body Ty) (i : Sym) (k j : Nat) (x : String) : Prop :=
  (j ≤ k ∧ (Other i j ∨ x ∉ reboundAt b j)) ∨ Fixed b k j x

def After (b : Body Ty) (k j : Nat) (x : String) : Prop := j < k ∨ Fixed b k j x

theorem Origin.safe (o : Origin b i k) (q : Before b i k j x) (rb : x ∈ reboundAt b j) :
    Other i j := by
  rcases q with ⟨_, other | fixed⟩ | ⟨h, _, head, hj, fixed⟩
  · exact other
  · exact False.elim (fixed rb)
  · exact False.elim (fixed (Continuing.rebound o.ordered head hj rb))

theorem Origin.pred (o : Origin b i k) (hn : n ∈ preds b j) (q : Before b i k j x) :
    After b k n x := by
  rcases q with ⟨le, _⟩ | ⟨h, bound, head, hj, fixed⟩
  · exact .inl (Nat.lt_of_lt_of_le (earlier hn) le)
  by_cases ge : h ≤ n
  · refine .inr ⟨h, bound, head, Continuing.before o.ordered ge ?_ hj, fixed⟩
    have mem := (List.mem_filter.mp hn).2
    cases get : b.nodes[n]? with
    | none => simp [get] at mem
    | some node => exact ⟨node, get, .inl (by simpa [get] using mem)⟩
  · exact .inl (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge ge) bound)

theorem Origin.back (o : Origin b i k) (head : j ∈ heads b) (hn : n ∈ backPreds b j)
    (q : Before b i k j x) (fixed : x ∉ reboundAt b j) : After b k n x := by
  have mem := Continuing.back o.ordered hn
  rcases q with ⟨le, _⟩ | ⟨h, bound, outer, hj, old⟩
  · exact .inr ⟨j, le, head, mem, fixed⟩
  · exact .inr ⟨h, bound, outer, Continuing.nested o.ordered hj mem, old⟩

variable [DecidableEq Ty]

theorem cleanInput (c : Ctx Ty) (o : Origin c.body i k) {ps : List (AState Ty)}
    {summary : List (Holder Ty)} (hs : All i (Before c.body i k c.node) summary)
    (h : ∀ a ∈ ps, All i (Before c.body i k c.node) a.holders) :
    All i (Before c.body i k c.node) (passInput c ps summary).1.holders := by
  have safe := fun x => o.safe (x := x) (j := c.node)
  unfold passInput
  split
  · exact (((convert (entry c.body) safe).entering _ _).enter _ hs).keys _ _
  · have hj : All i (Before c.body i k c.node) (joinEdges (ps.map (·.holders))) := by
      apply joined
      intro hs' hm
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hm
      exact h s hs'
    split
    · exact (((convert (hj.weaken (fun _ q => q.1)) safe).entering _ _).enter _ hs).keys _ _
    · exact hj

def Summarized (b : Body Ty) (i : Sym) (k : Nat) (extra : Summaries Ty) :=
  ∀ j, All i (Before b i k j) (summaryAt extra j)

theorem pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (o : Origin b i k)
    {extra : Summaries Ty} (hex : Summarized b i k extra) (j : Nat) (hj : j < b.nodes.length) :
    let p := runPass tc pr b extra
    All i (Before b i k j) (input tc pr b extra p j).1.holders ∧
      All i (After b k j) (output tc pr b extra p j).1.holders := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    let p := runPass tc pr b extra
    have hi : All i (Before b i k j) (input tc pr b extra p j).1.holders := by
      apply cleanInput (ctxAt tc pr b j) o (hex j)
      intro a ha
      obtain ⟨n, hm, he⟩ := List.mem_filterMap.mp ha
      have lt := earlier hm
      have le := Nat.lt_trans lt hj
      rw [(recorded tc pr b extra le).after] at he
      have eq : (output tc pr b extra p n).1 = a := Option.some.inj he
      rw [← eq]
      exact (ih n lt le).2.weaken fun _ => o.pred hm
    refine ⟨hi, ?_⟩
    unfold output
    rw [passEvents_fst]
    apply All.events (hi.weaken (R := After b k j) ?_)
    · intro e he x hx q
      rw [List.getElem?_eq_getElem hj] at he
      rcases q with lt | ⟨h, _, head, mem, fixed⟩
      · exact ⟨fun _ => .inl lt, o.events j lt _ (List.getElem?_eq_getElem hj) e he x hx⟩
      · exact False.elim (Continuing.not_bound head fixed mem (List.getElem?_eq_getElem hj) e he hx)
    · intro x q
      exact q.elim (fun lt => .inl ⟨Nat.le_of_lt lt, .inl (o.earlierHeads j lt)⟩) Or.inr

theorem next (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (o : Origin b i k)
    {extra : Summaries Ty} (hex : Summarized b i k extra) :
    Summarized b i k (nextSummaries b (runPass tc pr b extra) extra) := by
  intro j
  by_cases hj : j ∈ heads b
  · rw [next_at hj (recorded tc pr b extra (head_lt hj)).before]
    apply (hex j).keep
    apply (hex j).header
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, hm, he⟩ := List.mem_filterMap.mp ha0
    have lt := List.mem_range.mp (List.mem_filter.mp hm).1
    rw [(recorded tc pr b extra lt).after] at he
    simp only [Option.bind_some, id, Option.some.injEq] at he
    subst a0
    exact convert ((pass tc pr o hex n lt).2.weaken (fun _ q => o.back hj hm q.1 q.2))
      (fun _ => o.safe)
  · have hn : (nextSummaries b (runPass tc pr b extra) extra).find? (·.1 == j) = none := by
      apply List.find?_eq_none.mpr
      intro pair h
      obtain ⟨n, hi, rfl⟩ := List.mem_map.mp h
      have : n ≠ j := fun e => hj (e ▸ hi)
      simp [this]
    unfold summaryAt
    rw [hn]
    intro x hx
    simp at hx

theorem settled (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (o : Origin b i k)
    (fuel : Nat) {extra : Summaries Ty} (hex : Summarized b i k extra) :
    Summarized b i k (settle tc pr b fuel extra).2.1 := by
  induction fuel generalizing extra with
  | zero => exact hex
  | succ n ih =>
    rw [settle]
    split
    · exact hex
    · exact ih (next tc pr o hex)

theorem at_input {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} (o : Origin b i k)
    {a : AState Ty} (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {g : Holder Ty} (hg : g ∈ a.holders) (guarded : Other i k ∨ g.name ∉ reboundAt b k) : Clean i g := by
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra := settle_pass tc pr b (summaryFuel b) []
  have hex : Summarized b i k extra :=
    settled tc pr o (summaryFuel b) (fun _ x hx => by simp [summaryAt] at hx)
  rw [hp] at ha
  have len : (runPass tc pr b extra).ins.length = b.nodes.length :=
    (recorded_first tc pr b extra _ (Nat.le_refl _)).1
  have hk := (List.getElem?_eq_some_iff.mp ha).1
  rw [len] at hk
  rw [(recorded tc pr b extra hk).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)] at hg
  exact (pass tc pr o hex k hk).1 g hg (.inl ⟨Nat.le_refl _, guarded⟩)

end Kernel.CaptureFresh
