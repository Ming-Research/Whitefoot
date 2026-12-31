module

public import Whitefoot.OwnProofs.KeySetEdges

/-!
# Part L4, block D. A key set of a frame that stays at a head [REF-1, PRE-1]

A head converts each key set a reference it may rebind depends on, so the
location it holds names only identities of key sets: those the entering edges
deliver, and those the backedges add, are converted alike, and a summary
keeps a location or a prefix of one. A valuation of the key set's own
therefore reads the location the same under any valuation of the frame
(`stay_keys`).
-/

@[expose] public section


namespace Kernel
namespace KeySets

open Joins TargetIdentities SelectorIdentities

variable {Ty : Type}

/-- Every symbol of a location is the identity of a key set. -/
def AllKeyed (l : Loc Ty) : Prop := ∀ i ∈ l.syms, i.keyed = true

/-- The key sets each description of a variable in `rb` depends on have
only identities of key sets. -/
def HeadKeyed (rb : List String) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, x.name ∈ rb → ∀ d ∈ x.dependencies, AllKeyed d.selector

variable {rb : List String} {xs : List (Holder Ty)} {j : Nat}

theorem AllKeyed.known {l : Loc Ty} {p : RPlace Ty} {t : Nat × String} {crossed : PathCrossings}
    (h : AllKeyed l)
    (hp : p.steps <+: l.known.steps) : AllKeyed (.cover p t [] crossed) := by
  intro i hi
  have hi' : i ∈ p.steps.flatMap StepR.syms := by
    simpa only [Loc.syms, List.flatMap_nil, List.append_nil] using hi
  obtain ⟨rest, eq⟩ := hp
  apply h i
  apply Loc.mem_syms_of_known
  rw [← eq, List.flatMap_append]
  exact List.mem_append.mpr (.inl hi')

variable [DecidableEq Ty]

theorem HeadKeyed.atHeader (j : Nat) (rb : List String) (xs : List (Holder Ty)) :
    HeadKeyed rb (xs.map (Holder.atHeader j rb)) := by
  intro x hx named d hd
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rw [Holder.atHeader_name] at named
  unfold Holder.atHeader at hd
  rw [ite_eq_left (List.contains_iff_mem.mpr named)] at hd
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
  exact fun i hi => (header_loc_syms u.selector i hi).trans (keys_machine _)

theorem HeadKeyed.entering (h : HeadKeyed rb xs) (names : List String) :
    HeadKeyed rb (xs.map (Holder.joinEntering j names)) := by
  intro x hx named d hd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinEntering_name] at named
  rw [Holder.joinEntering_dependencies] at hd
  exact h y hy named d hd

/-- A contribution to one description of each root keeps its location or a
prefix of it. -/
theorem keyed_add {t : Nat × String} {cur : List (Loc Ty)} (h : ∀ l ∈ cur, AllKeyed l) {l : Loc Ty}
    (hl : AllKeyed l) : ∀ u ∈ contribute t cur l, AllKeyed u := by
  intro u hu
  unfold contribute at hu
  split at hu
  · exact h u hu
  dsimp only at hu
  split at hu
  · rcases List.mem_append.mp hu with hm | hm
    · exact h u hm
    · rw [List.mem_singleton.mp hm]
      cases l with
      | path => exact hl
      | cover p s suf _ => exact hl.known (List.prefix_refl _)
  · split at hu
    · exact h u hu
    · rcases List.mem_append.mp hu with hm | hm
      · exact h u (List.mem_filter.mp hm).1
      · rw [List.mem_singleton.mp hm]
        exact hl.known (anchor_pre (cur.filter (·.root == l.root)) l.known.steps).1

/-- The one description of each root the key sets of a reference are joined
to has only identities of key sets where each of them has. -/
theorem HeadKeyed.keySets (h : HeadKeyed rb xs) (names : List String) :
    HeadKeyed rb (xs.map (Holder.joinKeySets j names)) := by
  intro x hx named d hd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinKeySets_name] at named
  have old := h y hy named
  unfold Holder.joinKeySets at hd
  split at hd
  · refine fold_inv (fun ls : List (Loc Ty) => ∀ l ∈ ls, AllKeyed l) (by simp) ?_ _ (joinSelectors_mem hd).1
    intro ls hls l hl u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
    exact keyed_add hls (old w hw) u hu
  · exact old d hd

theorem keyed_part {t : Nat × String} {same : List (Loc Ty)} (_hs : ∀ x ∈ same, AllKeyed x) {l : Loc Ty}
    (hl : AllKeyed l) : AllKeyed (summarizePart t same l) := by
  unfold summarizePart
  split
  · cases l with
    | path => exact hl
    | cover p s suf _ => exact hl.known (List.prefix_refl _)
  · split
    · exact hl
    · exact hl.known (anchor_pre same l.known.steps).1

theorem keyed_contribute {name : String} {cur : List (SelectionDep Ty)}
    (h : ∀ d ∈ cur, AllKeyed d.selector) {d : SelectionDep Ty} (hd : AllKeyed d.selector) :
    ∀ u ∈ contributeDep j name cur d, AllKeyed u.selector := by
  intro u hu
  unfold contributeDep at hu
  split at hu
  · exact h u hu
  dsimp only at hu
  split at hu
  · exact h u hu
  · rcases List.mem_append.mp hu with hm | hm
    · exact h u (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      refine keyed_part ?_ hd
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact h w (List.mem_filter.mp hw).1

theorem HeadKeyed.enter (h : HeadKeyed rb xs) (live : List String) {summary : List (Holder Ty)}
    (hs : HeadKeyed rb summary) : HeadKeyed rb (enterHolders j live xs summary) := by
  intro x hx named
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
  cases hf : summary.find? (·.name == e.name) with
  | none =>
    simp only [hf] at eq
    subst x
    exact h e he named
  | some g =>
    simp only [hf] at eq
    subst x
    have named : e.name ∈ rb := named
    have same : g.name = e.name := by simpa using List.find?_some hf
    exact fold_inv (fun ds : List (SelectionDep Ty) => ∀ d ∈ ds, AllKeyed d.selector) (h e he named)
      (fun _ hds d hd => keyed_contribute hds
        (hs g (List.mem_of_find?_eq_some hf) (by rw [same]; exact named) d hd))

omit [DecidableEq Ty] in
theorem HeadKeyed.keep {old new : List (Holder Ty)} (ho : HeadKeyed rb old) (hn : HeadKeyed rb new) :
    HeadKeyed rb (keepHolders old new) := by
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    cases hf : new.find? (·.name == g.name) with
    | none => exact ho g hg
    | some y => exact hn y (List.mem_of_find?_eq_some hf)
  · exact hn x (List.mem_filter.mp hm).1

theorem HeadKeyed.header {old : List (Holder Ty)} (ho : HeadKeyed rb old) (cur : List (Holder Ty)) (h : Nat)
    {backs : List (AState Ty)} (hb : ∀ s ∈ backs, HeadKeyed rb s.holders) :
    HeadKeyed rb (headerHolders old cur h backs) := by
  intro x hx
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
  unfold summarizeHolder
  dsimp only
  have main : ∀ was : Holder Ty, was.name = g.name →
      (was.name ∈ rb → ∀ d ∈ was.dependencies, AllKeyed d.selector) →
      let y := backs.foldl (addBack g h) was
      y.name = g.name ∧ (y.name ∈ rb → ∀ d ∈ y.dependencies, AllKeyed d.selector) := by
    intro was name start
    refine fold_inv (fun y : Holder Ty => y.name = g.name ∧
      (y.name ∈ rb → ∀ d ∈ y.dependencies, AllKeyed d.selector)) ⟨name, start⟩ ?_
    rintro y ⟨hy, keyed⟩ s hs
    refine ⟨hy, fun named => ?_⟩
    have named' : y.name ∈ rb := named
    unfold addBack
    dsimp only
    have found : ∀ d ∈ ((s.holders.find? (·.name == g.name)).getD
        (unboundOnEdge { name := g.name, targets := [] })).dependencies, AllKeyed d.selector := by
      cases hf : s.holders.find? (·.name == g.name) with
      | none => intro d hd; simp [unboundOnEdge] at hd
      | some z =>
        have same : z.name = g.name := by simpa using List.find?_some hf
        exact hb s hs z (List.mem_of_find?_eq_some hf) (by rw [same, ← hy]; exact named')
    exact fold_inv (fun ds : List (SelectionDep Ty) => ∀ d ∈ ds, AllKeyed d.selector) (keyed named')
      (fun _ hds d hd => keyed_contribute hds (found d (List.mem_filter.mp hd).1))
  refine (main _ ?_ ?_).2
  · cases hf : old.find? (·.name == g.name) with
    | none => rfl
    | some y => simpa using List.find?_some hf
  · cases hf : old.find? (·.name == g.name) with
    | none => intro _ d hd; simp at hd
    | some y => exact ho y (List.mem_of_find?_eq_some hf)

theorem input_keyed (c : Ctx Ty) (ps : List (AState Ty)) {summary : List (Holder Ty)}
    (hs : HeadKeyed (reboundAt c.body c.node) summary) :
    HeadKeyed (reboundAt c.body c.node) (passInput c ps summary).1.holders := by
  unfold passInput
  split
  · exact (((HeadKeyed.atHeader c.node _ _).entering _).enter _ hs).keySets _
  · split
    · exact (((HeadKeyed.atHeader c.node _ _).entering _).enter _ hs).keySets _
    · rename_i hh
      have hrb : reboundAt c.body c.node = [] := by
        unfold reboundAt
        rw [ite_eq_right hh]
      rw [hrb]
      intro x _ named
      cases named

theorem next_keyed (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty} {extra : Summaries Ty}
    (hex : ∀ j, HeadKeyed (reboundAt b j) (summaryAt extra j)) :
    ∀ j, HeadKeyed (reboundAt b j) (summaryAt (nextSummaries b (runPass tc pr b extra) extra) j) := by
  intro j
  by_cases hj : j ∈ heads b
  · rw [next_at hj (recorded tc pr b extra (head_lt hj)).before]
    refine (hex j).keep ((hex j).header _ _ ?_)
    intro a ha
    obtain ⟨a0, _, rfl⟩ := List.mem_map.mp ha
    exact HeadKeyed.atHeader j _ _
  · have hn : (nextSummaries b (runPass tc pr b extra) extra).find? (·.1 == j) = none := by
      apply List.find?_eq_none.mpr
      intro pair h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have : i ≠ j := fun e => hj (e ▸ hi)
      simp [this]
    unfold summaryAt
    rw [hn]
    intro x hx
    simp at hx

theorem settle_keyed (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) {b : Body Ty} (fuel : Nat)
    {extra : Summaries Ty} (hex : ∀ j, HeadKeyed (reboundAt b j) (summaryAt extra j)) :
    ∀ j, HeadKeyed (reboundAt b j) (summaryAt (settle tc pr b fuel extra).2.1 j) := by
  induction fuel generalizing extra with
  | zero => exact hex
  | succ n ih =>
    intro j
    rw [settle]
    split
    · exact hex j
    · exact ih (next_keyed tc pr hex) j

/-- On entry to a head, a key set a variable the head may rebind depends on
has only identities of key sets. -/
theorem analysis_keyed {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty} {j : Nat} {a : AState Ty}
    (ha : (analyzeBody tc pr b).pass.ins[j]? = some (some a)) : HeadKeyed (reboundAt b j) a.holders := by
  let extra := (settle tc pr b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc pr b).pass = runPass tc pr b extra := settle_pass tc pr b (summaryFuel b) []
  have hex : ∀ j, HeadKeyed (reboundAt b j) (summaryAt extra j) :=
    settle_keyed tc pr (summaryFuel b) (fun _ x hx => by simp [summaryAt] at hx)
  rw [hp] at ha
  have len : (runPass tc pr b extra).ins.length = b.nodes.length :=
    (recorded_first tc pr b extra _ (Nat.le_refl _)).1
  have hj := (List.getElem?_eq_some_iff.mp ha).1
  rw [len] at hj
  rw [(recorded tc pr b extra hj).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)]
  exact input_keyed (ctxAt tc pr b j) _ (hex j)

/-- `keysShared` of a frame that stays at its node, under the valuation a
step carries it to and the map renewed there. -/
theorem stay_keys {tc : TypeCells Ty} {val val' : Valuation} {s : Store} {rt : Root → Option Ty} {act : ActId}
    {G : TargetMap} {k : Nat} {a : AState Ty} {b : Body Ty} (keyed : HeadKeyed rb a.holders)
    (own : OnEntry k rb a.holders) (sep : AllSeparate (k + 1) k a.holders)
    (resolved : ∀ x ∈ a.holders, ∀ l ∈ x.targets, Joins.Resolved l) (hc : CapturesCarried tc rb a val val' s act)
    (layouts : HeaderLayouts tc b rb a val' s rt act)
    (hs : keysShared tc val s rt b act G a) : keysShared tc val' s rt b act (renew k s act G) a := by
  intro x hx hv
  refine holder_kept rfl (fun _ _ _ old => old) (fun _ _ _ _ v old => ⟨v, old⟩) ?_ (own x hx) (resolved x hx)
    (fun hm => ((hc x hx hv).2 hm).1) (fun named => (layouts x hx hv named).2) (hs x hx hv)
  rintro T carried ⟨d, hd, v, vals, old⟩
  refine ⟨d, hd, rekey val' v, rekey_vals _ _, carried.moved ((sep x hx).selectors d hd) (carried.congr ?_ old)⟩
  intro i hi
  cases hk : i.keyed with
  | true => exact rekey_keyed hk
  | false =>
    by_cases hm : x.name ∈ rb
    · have := keyed x hx hm d hd i hi
      rw [hk] at this
      cases this
    · rw [rekey_vals val' v i hk, ((hc x hx hv).2 hm).2 d hd i hi hk]
      exact (vals i hk).symm

end KeySets
end Kernel
