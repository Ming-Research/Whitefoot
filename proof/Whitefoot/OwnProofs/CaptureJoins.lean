module

public import Whitefoot.OwnProofs.CaptureEvents
public import Whitefoot.OwnProofs.CaptureTransport

/-! # Capture symbols in alternative locations and loop summaries [REF-1] -/

@[expose] public section


namespace Kernel.CaptureFresh

open Joins

variable {Ty : Type} {xs ys : List (Holder Ty)} {i : Sym} {Q : String → Prop} {j : Nat}

theorem All.weaken {R : String → Prop} (h : All i Q xs) (sub : ∀ x, R x → Q x) : All i R xs :=
  fun x hx q => h x hx (sub _ q)

theorem Free.anchor {l : Loc Ty} (hl : Free i l) {p : RPlace Ty} {t : Nat × String} {m : PathCrossings}
    (pre : p.steps <+: l.known.steps) : Free i (.cover p t [] m) := by
  intro hi
  apply hl
  apply Loc.mem_syms_of_known
  obtain ⟨rest, eq⟩ := pre
  rw [← eq, List.flatMap_append]
  exact List.mem_append.mpr (.inl (by simpa only [Loc.syms, List.flatMap_nil, List.append_nil] using hi))

theorem renamed (l : Loc Ty) (g : String) (away : ∀ g r path e, i ≠ .header j g r path e) :
    Free i (l.atHeader j g) := by
  intro hi
  have mem : i ∈ (headerSteps j g l.known.root [] l.known.steps).flatMap StepR.syms := by
    cases l <;> simpa [Loc.syms, Loc.atHeader, RPlace.atHeader, Loc.known] using hi
  obtain ⟨p, e, eq⟩ := CaptureTransport.named _ _ _ _ _ i mem
  exact away _ _ p e eq

variable [DecidableEq Ty]

theorem All.join (hx : All i Q xs) (hy : All i Q ys) : All i Q (joinHolders xs ys) := by
  intro x hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    split
    · rename_i v hv
      intro q
      have same : v.name = u.name := by simpa using List.find?_some hv
      have a := hx u hu q
      have b := hy v (List.mem_of_find?_eq_some hv) (same.symm ▸ (show Q u.name from q))
      constructor
      · intro l hl
        change l ∈ (u.targets ++ v.targets).eraseDups at hl
        exact (List.mem_append.mp (List.mem_eraseDups.mp hl)).elim (a.targets l) (b.targets l)
      · intro d hd
        change d ∈ (u.dependencies ++ v.dependencies).eraseDups at hd
        exact (List.mem_append.mp (List.mem_eraseDups.mp hd)).elim (a.selectors d) (b.selectors d)
    · exact fun q => ⟨(hx u hu q).targets, (hx u hu q).selectors⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have old := hy v (List.mem_filter.mp hv).1
    exact fun q => ⟨(old q).targets, (old q).selectors⟩

theorem joined {es : List (List (Holder Ty))} (h : ∀ hs ∈ es, All i Q hs) :
    All i Q (joinEdges es) := by
  cases es with
  | nil => intro x hx; simp [joinEdges] at hx
  | cons xs es =>
    exact fold_inv (All i Q) (h xs (by simp)) (fun _ g ys hy => g.join (h ys (by simp [hy])))

theorem convert {rb : List String}
    (old : All i (fun x => Q x ∧ x ∉ rb) xs)
    (safe : ∀ x, Q x → x ∈ rb → ∀ g r path e, i ≠ .header j g r path e) :
    All i Q (xs.map (Holder.atHeader j rb)) := by
  intro x hx q
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  rw [Holder.atHeader_name] at q
  unfold Holder.atHeader
  split
  · rename_i yes
    have away := safe _ q (List.contains_iff_mem.mp yes)
    constructor
    · intro l hl
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
      exact renamed w _ away
    · intro d hd
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
      exact renamed w.selector _ away
  · rename_i no
    exact old u hu ⟨q, fun h => no (List.contains_iff_mem.mpr h)⟩

def Paths (i : Sym) (ls : List (Loc Ty)) := ∀ l ∈ ls, Free i l
def Sets (i : Sym) (ds : List (SelectionDep Ty)) := ∀ d ∈ ds, Free i d.selector

theorem Paths.add {ls : List (Loc Ty)} {l : Loc Ty} {t : Nat × String}
    (h : Paths i ls) (hl : Free i l) : Paths i (contribute t ls l) := by
  intro u hu
  rcases SelectorIdentities.contribute_cases t ls l u hu with old | ⟨rfl, _⟩ | ⟨p, _, rfl, pre⟩
  · exact h u old
  · exact hl
  · exact hl.anchor pre

theorem Sets.add {ds : List (SelectionDep Ty)} {d : SelectionDep Ty} {x : String}
    (h : Sets i ds) (hd : Free i d.selector) : Sets i (contributeDep j x ds d) := by
  intro u hu
  unfold contributeDep at hu
  split at hu
  · exact h u hu
  dsimp only at hu
  split at hu
  · exact h u hu
  rcases List.mem_append.mp hu with hm | hm
  · exact h u (List.mem_filter.mp hm).1
  rw [List.mem_singleton.mp hm]
  let same := (ds.filter d.matchesRoots).map (·.selector)
  change Free i (summarizePart (j, "$keys" ++ x) same d.selector)
  unfold summarizePart
  split
  · generalize d.selector = l at hd ⊢
    cases l with
    | path => exact hd
    | cover => exact hd.anchor (List.prefix_refl _)
  · split
    · exact hd
    · exact hd.anchor (anchor_pre same d.selector.known.steps).1

theorem All.entering (h : All i Q xs) (j : Nat) (rb : List String) :
    All i Q (xs.map (Holder.joinEntering j rb)) := by
  intro x hx q
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinEntering_name] at q
  have old := h e he q
  constructor
  · exact joinEntering_inv (I := Paths i) j rb e old.targets (by simp [Paths])
      (fun _ hls l hl => hls.add (old.targets l hl))
  · rw [Holder.joinEntering_dependencies]
    exact old.selectors

theorem All.keys (h : All i Q xs) (j : Nat) (rb : List String) :
    All i Q (xs.map (Holder.joinKeySets j rb)) := by
  intro x hx q
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [Holder.joinKeySets_name] at q
  have old := h e he q
  constructor
  · rw [Holder.joinKeySets_targets]
    exact old.targets
  · unfold Holder.joinKeySets
    split
    · intro d hd
      apply fold_inv (Paths i) (by simp [Paths]) ?_ _ (joinSelectors_mem hd).1
      intro ls hls l hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      exact hls.add (old.selectors w hw)
    · exact old.selectors

theorem All.enter (h : All i Q xs) (live : List String) (hs : All i Q ys) :
    All i Q (enterHolders j live xs ys) := by
  intro x hx
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hx
  cases hf : ys.find? (·.name == e.name) with
  | none =>
    simp only [hf] at eq
    subst x
    exact h e he
  | some g =>
    simp only [hf] at eq
    subst x
    intro q
    have old := h e he q
    have same : g.name = e.name := by simpa using List.find?_some hf
    have more := hs g (List.mem_of_find?_eq_some hf) (by rw [same]; exact q)
    exact ⟨fold_inv (Paths i) old.targets (fun _ acc l hl => acc.add (more.targets l hl)),
      fold_inv (Sets i) old.selectors (fun _ acc d hd => acc.add (more.selectors d hd))⟩

omit [DecidableEq Ty] in
theorem All.keep (ho : All i Q xs) (hn : All i Q ys) : All i Q (keepHolders xs ys) := by
  intro x hx
  rcases List.mem_append.mp hx with hm | hm
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    cases hf : ys.find? (·.name == g.name) with
    | none => exact ho g hg
    | some y => exact hn y (List.mem_of_find?_eq_some hf)
  · exact hn x (List.mem_filter.mp hm).1

theorem All.header (ho : All i Q xs) (cur : List (Holder Ty)) (h : Nat)
    {backs : List (AState Ty)} (hb : ∀ s ∈ backs, All i Q s.holders) :
    All i Q (headerHolders xs cur h backs) := by
  intro x hx
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
  unfold summarizeHolder
  dsimp only
  suffices ∀ was : Holder Ty, was.name = g.name → (Q was.name → Clean i was) →
      let y := backs.foldl (addBack g h) was
      Q y.name → Clean i y by
    apply this
    · cases hf : xs.find? (·.name == g.name) with
      | none => rfl
      | some y => simpa using List.find?_some hf
    · cases hf : xs.find? (·.name == g.name) with
      | none => intro _; constructor <;> simp
      | some y => exact ho y (List.mem_of_find?_eq_some hf)
  intro was name start
  suffices ∀ y : Holder Ty, y.name = g.name ∧ (Q y.name → Clean i y) →
      let z := backs.foldl (addBack g h) y
      z.name = g.name ∧ (Q z.name → Clean i z) from (this was ⟨name, start⟩).2
  intro y init
  refine fold_inv (fun z : Holder Ty => z.name = g.name ∧ (Q z.name → Clean i z)) init ?_
  rintro z ⟨hz, before⟩ s hs
  refine ⟨hz, fun q => ?_⟩
  have old := before q
  unfold addBack
  dsimp only
  have found : Clean i ((s.holders.find? (·.name == g.name)).getD
      (unboundOnEdge { name := g.name, targets := [] })) := by
    cases hf : s.holders.find? (·.name == g.name) with
    | none => constructor <;> simp [unboundOnEdge]
    | some u =>
      have same : u.name = g.name := by simpa using List.find?_some hf
      exact hb s hs u (List.mem_of_find?_eq_some hf) (by rw [same, ← hz]; exact q)
  exact ⟨fold_inv (Paths i) old.targets (fun _ acc l hl => acc.add (found.targets l (List.mem_filter.mp hl).1)),
    fold_inv (Sets i) old.selectors (fun _ acc d hd => acc.add (found.selectors d (List.mem_filter.mp hd).1))⟩

end Kernel.CaptureFresh
