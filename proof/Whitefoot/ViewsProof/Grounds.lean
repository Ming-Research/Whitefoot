import Whitefoot.ViewsProof.Covered

/-!
# What a row holds apart, in chapter 7's view

Where chapter 9's answers hold two places apart by the function's row alone
(`RowAloneSeparates`), entries of chapter 7's row cover both, and
`apartGround` holds as far as it speaks of the row. What it asks of the store
is `EntriesApartAt`.
-/

namespace Kernel
namespace ViewsProof

variable {T K : Type} [DecidableEq T] [ContractReads K] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
  {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

omit [ContractReads K] in
/-- The entry of chapter 7's row over a place that one of chapter 9's
covers. -/
theorem entry_over (rows : rowsAgree bodies prog states vm = true) {fn j : Nat} {b : Body T} {node : Node T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) {f : Fn T K} (hf : prog.fn? (vm.name fn) = some f)
    {e : Entry} (he : e ∈ f.boundary.row) {p : RPlace T}
    (covers : (states (vm.name fn) (vm.node fn j)).covers ⟨.refParam e.root, e.steps⟩ p = true) :
    p.root = .refParam e.root ∧ ∃ x ∈ b.row, x.path.param = e.root ∧ (e.cat = .writes → x.cat = .writes) ∧
      (x.path.place (Ty := T)).steps <+: p.steps := by
  have here := functionsAll_at rows hb hf
  have same := List.all_eq_true.mp here j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e he
  obtain ⟨found, stepped⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨x, hx, entry⟩ := List.any_eq_true.mp found
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨cats, param⟩, res⟩ := entry
  unfold OverlapAt.covers at covers
  cases hw : (states (vm.name fn) (vm.node fn j)).resolve ⟨.refParam e.root, e.steps⟩ with
  | none => rw [hw] at covers; cases covers
  | some l =>
    cases l with
    | cover _ _ _ => rw [hw] at covers; cases covers
    | path w =>
      rw [hw] at covers
      dsimp only at covers
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at covers
      obtain ⟨_, whole⟩ := covers
      have whole := ov_judge_same whole
      obtain ⟨root, _, prefixes⟩ := stepwise_at stepped hw
      have cut := prefixes _ (static_anchor e.steps)
      rw [static_take] at cut
      have place : x.path.place (Ty := T) = w.take (staticSteps e.steps).length :=
        Loc.path.inj (Option.some.inj (res.symm.trans cut))
      have root : w.root = .refParam e.root := root
      refine ⟨?_, x, hx, param, ?_, ?_⟩
      · have eq := congrArg RPlace.root whole
        exact eq.symm.trans root
      · intro write
        rw [write] at cats
        exact beq_iff_eq.mp cats
      · have steps : w.steps = p.steps.take w.steps.length := congrArg RPlace.steps whole
        rw [place]
        exact (List.take_prefix _ _).trans (steps ▸ List.take_prefix _ _)

/-- A function's covers with its contract left out are its row's. -/
theorem row_covers {self : Boundary T K} {o : OverlapAt T} {r : RPlace T} {write : Bool}
    (h : ((comparedCovers ({ self with requires := [], ensures := [] } : Boundary T K)).any fun (w, c) =>
      (!write || w) && o.covers c r) = true) :
    ∃ e ∈ self.row, (write = true → e.cat = .writes) ∧ o.covers ⟨.refParam e.root, e.steps⟩ r = true := by
  obtain ⟨⟨w, c⟩, hc, says⟩ := List.any_eq_true.mp h
  obtain ⟨kind, covers⟩ := Bool.and_eq_true_iff.mp says
  unfold comparedCovers at hc
  rcases List.mem_append.mp hc with row | foot
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp row
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨e, he, ?_, covers⟩
    intro write'
    rw [write', Bool.not_true, Bool.false_or] at kind
    exact beq_iff_eq.mp kind
  · obtain ⟨x, hx, _⟩ := List.mem_map.mp foot
    simp [selfFootprint, footprintAt] at hx

/-- The part of `RealizesProgram` about an answer that two places are apart,
from the row and what the entries select. -/
theorem apartGround_of_views (va : ViewsAgree tc pr bodies prog states vm) (alone : RowAloneSeparates prog states)
    {fn j : Nat} {b : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {f : Fn T K} (hf : prog.fn? (vm.name fn) = some f) {v : BodyView T} (hv : f.body = some v) {p q : RPlace T}
    (answer : pr fn j (.apart p q) = true) {val : Valuation} {st : Store} {act : ActId}
    (selects : EntriesApartAt tc (pr fn j) b val st act p q)
    (selects' : (∃ k, p.root = .constant k) → EntriesApartAt tc (pr fn j) b val st act q p) :
    apartGround tc (pr fn j) b val st act p q = true := by
  have cl := clauses va.program
  obtain ⟨listed, name⟩ := fn_name hf
  have says : rowApart f.boundary (states (vm.name fn) (vm.node fn j)) p q = true := by
    rw [va.answers fn f (List.getElem?_eq_some_iff.mp hb).1 hf j] at answer
    exact answer
  have row := alone f listed (vm.node fn j) p q (by rw [name]; exact says)
  rw [name] at row
  have over : ∀ {r : RPlace T} {write : Bool} {x : String}, r.root = .refParam x →
      ((comparedCovers ({ f.boundary with requires := [], ensures := [] } : Boundary T K)).any fun (w, c) =>
        (!write || w) && (states (vm.name fn) (vm.node fn j)).covers c r) = true →
      ∃ e ∈ b.row, (write = true → e.cat = .writes) ∧
        ∀ w, (w = true → e.cat = .writes) → entryCovers tc (pr fn j) x w r e = true := by
    intro r write x root h
    obtain ⟨e, he, cat, covers⟩ := row_covers (self := f.boundary) h
    obtain ⟨root', y, hy, param, cat', steps⟩ := entry_over cl.rows hb hn hf he covers
    have eq : e.root = x := by
      rw [root] at root'
      exact (SRoot.refParam.inj root').symm
    exact ⟨y, hy, fun h => cat' (cat h), fun w hw => entry_covers (param.trans eq) hw root steps⟩
  unfold rowApart at row
  dsimp only at row
  obtain ⟨resolved, row⟩ := Bool.and_eq_true_iff.mp row
  unfold apartGround
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨resolved, ?_⟩
  have opened : ∀ x s, besideOpened ({ f.boundary with requires := [], ensures := [] } : Boundary T K)
      (states (vm.name fn) (vm.node fn j)) ⟨.refParam x, []⟩ ⟨.state s, []⟩ = true → (b.isRefParam x && b.atomicBinders.contains s) = true := by
    intro x s h
    unfold besideOpened at h
    dsimp only at h
    obtain ⟨isParam, isOpened⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have num := functionsAll_at cl.numbered hb hf
    try dsimp only at num
    rw [hv] at num
    have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp num).2 j
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
    have binders := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp here).2).1
    rw [binders] at isOpened
    refine Bool.and_eq_true_iff.mpr ⟨?_, isOpened⟩
    have sig := functionsAll_at cl.signatures hb hf
    try dsimp only at sig
    have params : b.params = f.boundary.bodyParams :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).2
    have mem := List.contains_iff_mem.mp isParam
    unfold Boundary.refParams at mem
    obtain ⟨y, hy, named⟩ := List.mem_map.mp mem
    obtain ⟨listed', mode⟩ := List.mem_filter.mp hy
    unfold Body.isRefParam
    rw [params]
    refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨y, listed', rfl⟩, ?_⟩
    have mode : (y.mode == .owned) = false := by simpa using mode
    dsimp only
    rw [mode, named]
    simp
  have twoStates : ∀ s u, statesApart (states (vm.name fn) (vm.node fn j)) ⟨.state s, []⟩ ⟨.state u, []⟩ = true →
      (b.atomicBinders.contains s && b.atomicBinders.contains u && b.decl? s != b.decl? u) = true := by
    intro s u h
    unfold statesApart at h
    dsimp only at h
    have num := functionsAll_at cl.numbered hb hf
    try dsimp only at num
    rw [hv] at num
    have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp num).2 j
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
    obtain ⟨names, types⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp here).2
    have binders := of_decide_eq_true names
    obtain ⟨⟨x, t⟩, memS, h⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨atS, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨y, t'⟩, memU, h⟩ := List.any_eq_true.mp h
    obtain ⟨atU, differ⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl : x = s := beq_iff_eq.mp atS
    obtain rfl : y = u := beq_iff_eq.mp atU
    have typeS := of_decide_eq_true (List.all_eq_true.mp types _ memS)
    have typeU := of_decide_eq_true (List.all_eq_true.mp types _ memU)
    dsimp only at typeS typeU
    rw [typeS, typeU, ← binders]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, memS, rfl⟩),
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, memU, rfl⟩)⟩, ?_⟩
    have ne : t ≠ t' := bne_iff_ne.mp differ
    exact bne_iff_ne.mpr fun eq => ne (Prod.mk.inj (Option.some.inj eq)).1
  cases hp : p.root with
  | refParam x =>
    cases hq : q.root with
    | refParam y =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      obtain ⟨differ, either⟩ := Bool.and_eq_true_iff.mp row
      refine Bool.and_eq_true_iff.mpr ⟨differ, ?_⟩
      rcases Bool.or_eq_true_iff.mp either with both | both
      · obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨e, he, cat, coversE⟩ := over hp one
        obtain ⟨g, hg, _, coversG⟩ := over hq two
        have ce := coversE false (fun h => nomatch h)
        have cg := coversG false (fun h => nomatch h)
        refine List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr ⟨ce, List.any_eq_true.mpr ⟨g, hg, ?_⟩⟩⟩
        rw [cg, cat rfl, (selects e he x hp).1 g hg y hq ce cg (.inl (cat rfl))]
        rfl
      · obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨e, he, _, coversE⟩ := over hp one
        obtain ⟨g, hg, cat, coversG⟩ := over hq two
        have ce := coversE false (fun h => nomatch h)
        have cg := coversG false (fun h => nomatch h)
        refine List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr ⟨ce, List.any_eq_true.mpr ⟨g, hg, ?_⟩⟩⟩
        rw [cg, cat rfl, (selects e he x hp).1 g hg y hq ce cg (.inr (cat rfl))]
        simp
    | constant c =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      obtain ⟨e, he, cat, covers⟩ := over hp row
      have ce := covers true cat
      exact List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr ⟨ce, (selects e he x hp).2 c hq ce⟩⟩
    | state s =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      refine opened x s ?_
      unfold besideOpened at row ⊢
      rw [hp, hq] at row
      exact Bool.and_eq_true_iff.mpr ⟨rfl, (Bool.and_eq_true_iff.mp row).2⟩
    | binding y => rw [hp, hq] at row; cases row
  | constant c =>
    cases hq : q.root with
    | refParam y =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      obtain ⟨e, he, cat, covers⟩ := over hq row
      have ce := covers true cat
      exact List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr ⟨ce, (selects' ⟨c, hp⟩ e he y hq).2 c hp ce⟩⟩
    | _ => rw [hp, hq] at row; cases row
  | state s =>
    cases hq : q.root with
    | refParam y =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      refine opened y s ?_
      unfold besideOpened at row ⊢
      rw [hp, hq] at row
      exact Bool.and_eq_true_iff.mpr ⟨rfl, (Bool.and_eq_true_iff.mp row).2⟩
    | state u =>
      rw [hp, hq] at row
      dsimp only at row ⊢
      refine twoStates s u ?_
      unfold statesApart at row ⊢
      rw [hp, hq] at row
      exact Bool.and_eq_true_iff.mpr ⟨rfl, (Bool.and_eq_true_iff.mp row).2⟩
    | _ => rw [hp, hq] at row; cases row
  | binding x => cases hq : q.root <;> rw [hp, hq] at row <;> cases row

end ViewsProof
end Kernel
