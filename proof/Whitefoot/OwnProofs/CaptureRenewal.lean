import Whitefoot.OwnProofs.CapturePass

/-! # Updating formation and header positions without changing earlier captures -/

namespace Kernel.CaptureFresh

open CaptureTransport

variable {Ty : Type} {b : Body Ty} {k : Nat}

/-- The node order and the symbols actually written in formation operands.
Only the loop analysis itself can mint a header symbol. -/
def sourceShape (b : Body Ty) : Bool :=
  (List.range b.nodes.length).all fun j =>
    let node := (b.nodes[j]?).getD {}
    node.back.all (fun h => decide (h ≤ j)) &&
    node.evs.all fun e => e.boundRefs.isEmpty || (operands e).all fun
      | .at _ => true
      | .header .. => false

theorem ordered (ok : sourceShape b = true) : Continuing.Ordered b := by
  intro h j hj
  obtain ⟨mem, hit⟩ := List.mem_filter.mp hj
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok j mem)).1
  cases hn : b.nodes[j]? with
  | none => simp [hn] at hit
  | some n =>
    have hb : n.back = some h := by simpa [hn] using hit
    simpa [hn, hb] using check

theorem header_origin (ok : sourceShape b = true) (g : String) (r : SRoot) (path : List StepTag) (e : Nat) :
    Origin b (.header k g r path e) k := by
  refine ⟨ordered ok, ?_, ?_⟩
  · intro j lt a t p n eq
    exact (Nat.ne_of_lt lt) (Sym.header.inj eq).1.symm
  intro j _ node hn ev he x hx mem
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok j
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1))).2
  rw [hn] at check
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check ev he) with empty | clean
  · have : ev.boundRefs = [] := by simpa using empty
    simp [this] at hx
  · exact Bool.noConfusion (List.all_eq_true.mp clean _ mem)

def freshAt (b : Body Ty) (k n : Nat) : Bool :=
  (List.range k).all fun j => ((b.nodes[j]?).getD {}).evs.all fun e =>
    e.boundRefs.isEmpty || !(operands e).contains (.at n)

theorem occurrence_origin (ok : sourceShape b = true) {n : Nat} (fresh : freshAt b k n = true) :
    Origin b (.at n) k := by
  refine ⟨ordered ok, fun _ _ _ _ _ _ => by nofun, ?_⟩
  intro j lt node hn ev he x hx mem
  have check := List.all_eq_true.mp fresh j (List.mem_range.mpr lt)
  rw [hn] at check
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check ev he) with empty | absent
  · have : ev.boundRefs = [] := by simpa using empty
    simp [this] at hx
  · simp [mem] at absent

/-- Recorded operand values for one occurrence have to agree, including
when more than one operation in a formation uses that occurrence. -/
def compatible (b : Body Ty) (k : Nat) (reads : List (Nat × Nat)) : Bool :=
  reads.all fun pair => freshAt b k pair.1 && reads.lookup pair.1 == some pair.2

def renew (k : Nat) (picked : String → Option (Loc Ty)) (reads : List (Nat × Nat))
    (old : Valuation) : Valuation
  | .at n => (reads.lookup n).getD (old (.at n))
  | .header j g r p e => combine k picked old (.header j g r p e)

theorem formed {reads : List (Nat × Nat)} (ok : compatible b k reads = true)
    (picked : String → Option (Loc Ty)) (old : Valuation) {n v : Nat} (mem : (n, v) ∈ reads) :
    renew k picked reads old (.at n) = v := by
  have eq : reads.lookup n = some v := by
    simpa using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).2
  simp [renew, eq]

variable [DecidableEq Ty]

theorem preserves {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ok : sourceShape b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {reads : List (Nat × Nat)} (comp : compatible b k reads = true)
    (picked : String → Option (Loc Ty)) (old : Valuation)
    {g : Holder Ty} (hg : g ∈ a.holders) (fixed : g.name ∉ reboundAt b k) :
    let v := renew k picked reads old
    (∀ l ∈ g.targets, ∀ i ∈ l.syms, v i = old i) ∧
      ∀ d ∈ g.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → v i = old i := by
  have same (i : Sym) (absent : Clean i g → False) : renew k picked reads old i = old i := by
    cases i with
    | «at» n =>
      by_cases fresh : freshAt b k n = true
      · exact False.elim (absent (at_input (occurrence_origin ok fresh) ha hg (.inr fixed)))
      have none : reads.lookup n = none := by
        have all : ∀ p ∈ reads, n ≠ p.1 := by
          intro p hp eq
          apply fresh
          rw [eq]
          exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp comp p hp)).1
        clear comp
        induction reads with
        | nil => rfl
        | cons p xs ih =>
          rw [List.lookup_cons]
          have ne := all p List.mem_cons_self
          simp [ne, Ne.symm ne, ih (fun q mem => all q (List.mem_cons_of_mem _ mem))]
      simp [renew, none]
    | header j y r path e =>
      by_cases eq : j = k
      · subst j
        exact False.elim (absent (at_input (header_origin ok y r path e) ha hg (.inr fixed)))
      · simp [renew, combine, eq]
  exact ⟨fun l hl i hi => same i (fun clean => clean.targets l hl hi),
    fun d hd i hi _ => same i (fun clean => clean.selectors d hd hi)⟩

end Kernel.CaptureFresh
