module

public import Whitefoot.OwnProofs.CaptureTerminal
public import Whitefoot.OwnProofs.CaptureRenewal

/-! # The names a final row can use at a settled head -/

@[expose] public section


namespace Kernel.CaptureArrival

open Joins

variable {Ty : Type} {b : Body Ty} {j : Nat} {i : Sym} {x : String}

/-- Ignore selector dependencies here. Their keyed symbols are separate
from the positions used to select a holder's own targets. -/
def Excludes (i : Sym) (x : String) (xs : List (Holder Ty)) :=
  ∀ g ∈ xs, g.name = x → CaptureFresh.Paths i g.targets

private theorem converted [DecidableEq Ty] (xs : List (Holder Ty)) {rb : List String} (reb : x ∈ rb)
    (away : ∀ r p e, i ≠ .header j x r p e) :
    Excludes i x (xs.map (Holder.atHeader j rb)) := by
  intro g hg eq
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
  rw [Holder.atHeader_name] at eq
  unfold Holder.atHeader
  rw [ite_eq_left (List.contains_iff_mem.mpr (eq.symm ▸ reb : u.name ∈ rb))]
  intro l hl hi
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
  have mem : i ∈ (headerSteps j u.name w.known.root [] w.known.steps).flatMap StepR.syms := by
    cases w <;> simpa [Loc.syms, Loc.atHeader, RPlace.atHeader, Loc.known] using hi
  obtain ⟨p, e, he⟩ := CaptureTransport.named _ _ _ _ _ i mem
  rw [eq] at he
  exact away _ p e he

variable [DecidableEq Ty]

private theorem summarized {xs cur : List (Holder Ty)} {backs : List (AState Ty)}
    (old : Excludes i x xs) (back : ∀ s ∈ backs, Excludes i x s.holders) :
    Excludes i x (headerHolders xs cur j backs) := by
  intro u hu
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hu
  unfold summarizeHolder
  dsimp only
  suffices ∀ was : Holder Ty, was.name = g.name ∧ (was.name = x → CaptureFresh.Paths i was.targets) →
      let y := backs.foldl (addBack g j) was
      y.name = x → CaptureFresh.Paths i y.targets by
    apply this
    cases hf : xs.find? (·.name == g.name) with
    | none => exact ⟨rfl, by simp [CaptureFresh.Paths]⟩
    | some z => exact ⟨by simpa using List.find?_some hf, old z (List.mem_of_find?_eq_some hf)⟩
  intro was start
  let I := fun z : Holder Ty => z.name = g.name ∧ (z.name = x → CaptureFresh.Paths i z.targets)
  suffices I (backs.foldl (addBack g j) was) from this.2
  refine fold_inv I start ?_
  rintro z ⟨hz, before⟩ s hs
  refine ⟨hz, fun eq => ?_⟩
  unfold addBack
  dsimp only
  have found : CaptureFresh.Paths i ((s.holders.find? (·.name == g.name)).getD
      (unboundOnEdge { name := g.name, targets := [] })).targets := by
    cases hf : s.holders.find? (·.name == g.name) with
    | none => simp [unboundOnEdge, CaptureFresh.Paths]
    | some h =>
      have hn : h.name = g.name := by simpa using List.find?_some hf
      exact back s hs h (List.mem_of_find?_eq_some hf) (hn.trans (hz.symm.trans eq))
  exact fold_inv (CaptureFresh.Paths i) (before eq)
    (fun _ acc l hl => acc.add (found l (List.mem_filter.mp hl).1))

omit [DecidableEq Ty] in
private theorem kept_excludes {xs ys : List (Holder Ty)} (old : Excludes i x xs)
    (now : Excludes i x ys) : Excludes i x (keepHolders xs ys) := by
  intro h hh
  rcases List.mem_append.mp hh with hm | hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    cases hf : ys.find? (·.name == g.name) with
    | none => exact old g hg
    | some y => exact now y (List.mem_of_find?_eq_some hf)
  · exact now h (List.mem_filter.mp hm).1

private theorem settled_excludes (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool)
    (head : j ∈ heads b) (reb : x ∈ reboundAt b j) (away : ∀ r p e, i ≠ .header j x r p e)
    (fuel : Nat) {extra : Summaries Ty} (old : Excludes i x (summaryAt extra j)) :
    Excludes i x (summaryAt (settle tc pr b fuel extra).2.1 j) := by
  induction fuel generalizing extra with
  | zero => exact old
  | succ n ih =>
    rw [settle]
    split
    · exact old
    apply ih
    rw [next_at head (recorded tc pr b extra (head_lt head)).before]
    have back (s : AState Ty) (hs : s ∈ (backs b (runPass tc pr b extra) j).map
        (AState.atHeader j (reboundAt b j))) : Excludes i x s.holders := by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
      exact converted a.holders reb away
    exact kept_excludes old (summarized old back)

private theorem terminal_names {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ha : (analyzeBody tc pr b).pass.ins[j]? = some (some a))
    {g : Holder Ty} (hg : g ∈ a.holders) (reb : g.name ∈ reboundAt b j)
    {l : Loc Ty} (hl : l ∈ g.targets) (hi : i ∈ l.known.steps.flatMap StepR.syms) :
    ∃ r p e, i = .header j g.name r p e := by
  classical
  apply Classical.byContradiction
  intro no
  have away : ∀ r p e, i ≠ .header j g.name r p e := fun r p e eq => no ⟨r, p, e, eq⟩
  have head : j ∈ heads b := by
    by_cases h : j ∈ heads b
    · exact h
    simp [reboundAt, h] at reb
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hs : Excludes i g.name (summaryAt extra j) :=
    settled_excludes tc pr head reb away (summaryFuel b) (extra := [])
      (by simp [Excludes, summaryAt])
  have entry (xs : List (Holder Ty)) (live : List String) :
      Excludes i g.name ((enterHolders j live
        ((xs.map (Holder.atHeader j (reboundAt b j))).map (Holder.joinEntering j (reboundAt b j)))
        (summaryAt extra j)).map (Holder.joinKeySets j (reboundAt b j))) := by
    intro w hw eq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [Holder.joinKeySets_name] at eq
    rw [Holder.joinKeySets_targets]
    obtain ⟨e, he, eu⟩ := List.mem_map.mp hu
    have seed : e.name = g.name → CaptureFresh.Paths i e.targets := by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      rw [Holder.joinEntering_name]
      intro same
      have keep := converted xs reb away v hv same
      exact joinEntering_inv (I := CaptureFresh.Paths i) j _ v keep (by simp [CaptureFresh.Paths])
        (fun _ acc t ht => acc.add (keep t ht))
    cases hf : (summaryAt extra j).find? (·.name == e.name) with
    | none =>
      simp only [hf] at eu
      subst u
      exact seed eq
    | some y =>
      simp only [hf] at eu
      subst u
      have same : y.name = e.name := by simpa using List.find?_some hf
      have more := hs y (List.mem_of_find?_eq_some hf) (same.trans eq)
      exact fold_inv (CaptureFresh.Paths i) (seed eq) (fun _ acc t ht => acc.add (more t ht))
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra := settle_pass tc pr b (summaryFuel b) []
  rw [hp, (recorded tc pr b extra (head_lt head)).before] at ha
  have all : Excludes i g.name a.holders := by
    rw [← Option.some.inj (Option.some.inj ha)]
    unfold input passInput
    split
    · exact entry _ _
    · split
      · exact entry _ _
      · rename_i noHead
        exact (noHead (List.contains_iff_mem.mpr head)).elim
  exact all g hg rfl l hl (Loc.mem_syms_of_known hi)

/-- All the final-store obligations at one point follow from the
source formation and input facts, even if the final row rebound a name. -/
theorem terminal_input {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (shape : CaptureFresh.sourceShape b = true) (ordinary : CaptureFresh.ordinaryTargets tc pr b = true)
    (ha : (analyzeBody tc pr b).pass.ins[j]? = some (some a))
    (good : Joins.Good (fun _ => True) a)
    (old : Valuation) (s : Store) (rt : Root → Option Ty) (act : ActId) :
    ∃ v, CapturesCarried tc (reboundAt b j) a old v s act ∧
      HeaderLayouts tc b (reboundAt b j) a v s rt act := by
  apply terminal_captures tc b a old s rt act j _ good.holders.unique (CaptureFresh.ordinary_at ordinary ha)
  · exact fun _ hg _ reb _ hl _ hi => terminal_names ha hg reb hl hi
  intro v other g hg fixed
  have same (i : Sym) (used : CaptureFresh.Clean i g → False) : v i = old i := by
    apply other
    rintro x r p e rfl
    exact used (CaptureFresh.at_input (CaptureFresh.header_origin shape x r p e) ha hg (.inr fixed))
  exact ⟨fun l hl i hi => same i (fun clean => clean.targets l hl hi),
    fun d hd i hi _ => same i (fun clean => clean.selectors d hd hi)⟩

end Kernel.CaptureArrival
