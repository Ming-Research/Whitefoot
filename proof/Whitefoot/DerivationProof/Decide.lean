import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1 step 4 and of the basis

The proof of `DerDecisionSound`, that the decision closes no branch a
valuation makes true where the theory step is sound, and of
`DerBasisWithinDerivation`, from `DerContradictionMonotone`, that what the
basis decides the derivation proves.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The decision keeps one invariant: a valuation that makes the completed
problem true makes some branch true (`Decide.Sat`), its literals, a case of
each join choice not yet down to one, and each fact or instance not yet
asserted. Settling keeps it: probing drops only cases the theory step finds
contradictory with the literals, so never the true one, and asserting adds a
conclusion only where the premises are entailed, so true. Splitting keeps it:
the cases of each open item cover every valuation, an exclusion's gaps by the
first member of its set above the value, sorted or not (`Decide.gaps_cover`).
A branch made true is never closed, so the decision closes no problem a
valuation makes true.

The basis's literals and reads are the completed problem's root literals and
the first of its reads (`Decide.elaborate_grows`), and settling only adds
literals (`Decide.settle_ext`), so a set the basis finds contradictory stays
so at the root once settled, and the decision closes it at its first test.
-/

namespace Kernel.Der.Decide

/-! ## Lists -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc x, P acc → P (f acc x)) :
    ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc)
  | [], _, h => h
  | x :: l, acc, h => foldl_inv P f hf l (f acc x) (hf acc x h)

theorem foldl_inv_eq {α β : Type} (P : β → Prop) {f : β → α → β} {l : List α} {acc res : β}
    (heq : l.foldl f acc = res) (h0 : P acc) (hf : ∀ a x, P a → P (f a x)) : P res := by
  rw [← heq]
  exact foldl_inv P f hf l acc h0

theorem all_false_of {α : Type} {l : List α} {p : α → Bool} {x : α} (hx : x ∈ l)
    (hp : p x = false) : l.all p = false :=
  List.all_eq_false.2 ⟨x, hx, by rw [hp]; exact Bool.false_ne_true⟩

theorem any_false_of {α : Type} {l : List α} {p : α → Bool} (h : ∀ x ∈ l, p x = false) :
    l.any p = false :=
  List.any_eq_false.2 (fun x hx => by rw [h x hx]; exact Bool.false_ne_true)

/-- The element `takeAt` takes and the elements it leaves are the list's. -/
theorem takeAt_mem {α : Type} (l : List α) :
    ∀ (i : Nat) (x : α) (r : List α) (h : r.length < l.length),
      takeAt l i = some (x, ⟨r, h⟩) → x ∈ l ∧ ∀ y ∈ r, y ∈ l := by
  induction l with
  | nil => intro i x r h ht; simp [takeAt] at ht
  | cons a rest ih =>
    intro i x r h ht
    cases i with
    | zero =>
      simp only [takeAt, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨List.mem_cons_self, fun y hy => List.mem_cons_of_mem _ hy⟩
    | succ i =>
      rcases hr : takeAt rest i with _ | ⟨x', r', h'⟩
      · simp [takeAt, hr] at ht
      · simp only [takeAt, hr, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨h1, h2⟩ := ih i x' r' h' hr
        refine ⟨List.mem_cons_of_mem _ h1, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 y hy)

/-- The element `takeNthWhere` takes satisfies its predicate. -/
theorem takeNthWhere_spec {α : Type} (p : α → Bool) (l : List α) :
    ∀ (k : Nat) (x : α) (r : List α) (h : r.length < l.length),
      takeNthWhere p k l = some (x, ⟨r, h⟩) → p x = true := by
  induction l with
  | nil => intro k x r h ht; simp [takeNthWhere] at ht
  | cons a rest ih =>
    intro k x r h ht
    by_cases hc : (p a && k == 0) = true
    · rw [takeNthWhere, ite_eq_left hc] at ht
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact (Bool.and_eq_true_iff.1 hc).1
    · rw [takeNthWhere, ite_eq_right hc] at ht
      rcases hr : takeNthWhere p (if p a then k - 1 else k) rest with _ | ⟨x', r', h'⟩
      · rw [hr] at ht
        simp at ht
      · rw [hr] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, -⟩ := ht
        exact ih _ x' r' h' hr

/-- What `below` gives is its first argument. -/
theorem below_val {α : Type} {f : α → Nat} {a b : α} {x : {x : α // f x < f b}}
    (h : below f a b = some x) : x.1 = a := by
  unfold below at h
  by_cases hf : f a < f b
  · rw [dite_eq_left hf] at h
    cases h
    rfl
  · rw [dite_eq_right hf] at h
    cases h

/-! ## The invariant of the decision -/

/-- `I` makes what the decision reads of the completed problem true: its
reads are the contents of their versions, and its bounds and definitions
hold. -/
structure CtxSat (c : Ctx) (I : Interp) : Prop where
  reads : ReadsCoherent I c.reads
  bounds : ∀ l ∈ c.bounds, l.holds I
  defs : ∀ d ∈ c.defs, ∃ cs ∈ d.cases, ∀ l ∈ cs, l.holds I

/-- `I` makes a branch true: its literals, a case of each of its join
choices, and each fact and instance not yet asserted where its premises
hold. -/
structure Sat (I : Interp) (b : Branch) : Prop where
  lits : ∀ l ∈ b.lits, l.holds I
  choices : ∀ ch ∈ b.choices, ∃ cs ∈ ch.cases, ∀ l ∈ cs, l.holds I
  pending : ∀ i ∈ b.pending, (∀ q ∈ i.prem, q.holds I) → i.concl.holds I

theorem sat_addLits {I : Interp} {b : Branch} (hb : Sat I b) {cs : List Lit}
    (hcs : ∀ l ∈ cs, l.holds I) : Sat I { b with lits := b.lits ++ cs } :=
  ⟨fun l hl => (List.mem_append.1 hl).elim (hb.lits l) (hcs l), hb.choices, hb.pending⟩

theorem sat_addChoice {I : Interp} {b : Branch} (hb : Sat I b) {ch : Choice}
    (hch : ∃ cs ∈ ch.cases, ∀ l ∈ cs, l.holds I) :
    Sat I { b with choices := b.choices ++ [ch] } := by
  refine ⟨hb.lits, ?_, hb.pending⟩
  intro ch' hch'
  rcases List.mem_append.1 hch' with h | h
  · exact hb.choices ch' h
  · rw [List.mem_singleton] at h
    subst h
    exact hch

theorem sat_addPending {I : Interp} {b : Branch} (hb : Sat I b) {i : Impl}
    (hi : (∀ q ∈ i.prem, q.holds I) → i.concl.holds I) :
    Sat I { b with pending := b.pending ++ [i] } := by
  refine ⟨hb.lits, hb.choices, ?_⟩
  intro j hj hprem
  rcases List.mem_append.1 hj with h | h
  · exact hb.pending j h hprem
  · rw [List.mem_singleton] at h
    subst h
    exact hi hprem

/-! ## The theory step on a branch made true -/

/-- Where the theory step is sound, it finds no set of true literals
contradictory with the bounds. -/
theorem contra_false (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {ls : List Lit} (hls : ∀ l ∈ ls, l.holds I) : c.contra ls = false := by
  cases h : c.contra ls with
  | false => rfl
  | true =>
    exfalso
    exact hT c.strat.theory c.reads (c.bounds ++ ls) I h hc.reads
      (fun l hl => (List.mem_append.1 hl).elim (hc.bounds l) (hls l))

/-- What true literals entail holds. -/
theorem entails_holds (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {ls : List Lit} (hls : ∀ l ∈ ls, l.holds I) {l : Lit} (he : c.entails ls l = true) :
    l.holds I := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨w, hw, hall⟩ := (Lit.holds_iff_ways I l.neg).1 ((Lit.holds_neg I l).2 hn)
  have he' : (Lit.ways l.neg).all (fun w => c.contra (ls ++ w)) = true := he
  have hcw : c.contra (ls ++ w) = true := List.all_eq_true.1 he' w hw
  rw [contra_false hT hc (ls := ls ++ w)
    (fun m hm => (List.mem_append.1 hm).elim (hls m) (hall m))] at hcw
  exact Bool.false_ne_true hcw

/-- The theory step finds a set contradictory whose equalities solving
finds no solution for. -/
theorem contra_of_solve_none {c : Ctx} {ls : List Lit}
    (h : solve c.strat.theory c.reads (c.bounds ++ ls) = none) : c.contra ls = true := by
  simp [Ctx.contra, theory, h]

/-- A branch made true is not closed. -/
theorem closed_false (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {b : Branch} (hb : Sat I b) : c.closed b = false := by
  unfold Ctx.closed
  rw [contra_false hT hc hb.lits, Bool.false_or]
  apply any_false_of
  intro ch hch
  show ch.cases.isEmpty = false
  obtain ⟨cs, hcs, _⟩ := hb.choices ch hch
  cases h : ch.cases with
  | nil => rw [h] at hcs; cases hcs
  | cons x xs => rfl

/-! ## Settling keeps the invariant -/

theorem probeOne_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    (near : Atom → Bool) {b : Branch} (hb : Sat I b) {ch : Choice}
    (hch : ∃ cs ∈ ch.cases, ∀ l ∈ cs, l.holds I) : Sat I (c.probeOne near b ch) := by
  obtain ⟨cs0, hcs0, hall0⟩ := hch
  have hcf : c.contra (b.lits ++ cs0) = false :=
    contra_false hT hc (fun l hl => (List.mem_append.1 hl).elim (hb.lits l) (hall0 l))
  have hmem : cs0 ∈ ch.cases.filter (fun cs => !c.contra (b.lits ++ cs)) :=
    List.mem_filter.2 ⟨hcs0, by
      show (!c.contra (b.lits ++ cs0)) = true
      rw [hcf, Bool.not_false]⟩
  simp only [Ctx.probeOne]
  split
  · generalize hleft : List.filter (fun cs => !c.contra (b.lits ++ cs)) ch.cases = left
    rw [hleft] at hmem
    rcases left with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · cases hmem
    · rw [List.mem_singleton] at hmem
      subst hmem
      exact sat_addLits hb hall0
    · show Sat I { b with choices := b.choices ++ [{ ch with cases := x :: y :: zs }] }
      exact sat_addChoice hb ⟨cs0, hmem, hall0⟩
  · exact sat_addChoice hb ⟨cs0, hcs0, hall0⟩

theorem probeEach_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    (near : Atom → Bool) :
    ∀ (n : Nat) (b : Branch) (todo : List Choice), todo.length < n → Sat I b →
      (∀ ch ∈ todo, ∃ cs ∈ ch.cases, ∀ l ∈ cs, l.holds I) → Sat I (c.probeEach near b todo)
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, todo, hn, hb, ht => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · exact hb
    · obtain ⟨hmem, hrest⟩ := takeAt_mem todo _ ch rest hlt htk
      exact probeEach_sat hT hc near n (c.probeOne near b ch) rest (by omega)
        (probeOne_sat hT hc near hb (ht ch hmem)) (fun ch' h => ht ch' (hrest ch' h))

theorem probePass_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {b : Branch} (hb : Sat I b) : Sat I (c.probePass b) := by
  unfold Ctx.probePass
  exact probeEach_sat hT hc _ (b.choices.length + 1) { b with choices := [] } b.choices (by omega)
    ⟨hb.lits, fun _ h => (List.not_mem_nil h).elim, hb.pending⟩ hb.choices

/-- One step of asserting: a fact or instance whose premises the literals
entail adds its conclusion, and any other waits. -/
def assertStep (c : Ctx) (b : Branch) (i : Impl) : Branch :=
  if i.prem.all (c.entails b.lits) then { b with lits := b.lits ++ [i.concl] }
  else { b with pending := b.pending ++ [i] }

theorem assertPass_eq (c : Ctx) (b : Branch) :
    c.assertPass b = b.pending.foldl (assertStep c) { b with pending := [] } := rfl

theorem assertStep_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {b : Branch} (hb : Sat I b) {i : Impl} (hi : (∀ q ∈ i.prem, q.holds I) → i.concl.holds I) :
    Sat I (assertStep c b i) := by
  unfold assertStep
  split
  · rename_i h
    apply sat_addLits hb
    intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    exact hi (fun q hq => entails_holds hT hc hb.lits (List.all_eq_true.1 h q hq))
  · exact sat_addPending hb hi

theorem assertFold_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) :
    ∀ (is : List Impl) (b : Branch), Sat I b →
      (∀ i ∈ is, (∀ q ∈ i.prem, q.holds I) → i.concl.holds I) →
      Sat I (is.foldl (assertStep c) b)
  | [], _, hb, _ => hb
  | i :: is, _, hb, his =>
    assertFold_sat hT hc is _ (assertStep_sat hT hc hb (his i List.mem_cons_self))
      (fun j hj => his j (List.mem_cons_of_mem i hj))

theorem assertPass_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {b : Branch} (hb : Sat I b) : Sat I (c.assertPass b) := by
  rw [assertPass_eq]
  exact assertFold_sat hT hc b.pending _
    ⟨hb.lits, hb.choices, fun _ h => (List.not_mem_nil h).elim⟩ hb.pending

theorem settle_sat_lt (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) :
    ∀ (n : Nat) (b : Branch), b.measure < n → Sat I b → Sat I (c.settle b)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, hb => by
    have hb' : Sat I (c.assertPass (c.probePass b)) :=
      assertPass_sat hT hc (probePass_sat hT hc hb)
    unfold Ctx.settle
    try dsimp only
    rcases hbel : below Branch.measure (c.assertPass (c.probePass b)) b with _ | ⟨b'', hlt⟩
    · exact hb'
    · have he : b'' = c.assertPass (c.probePass b) := below_val hbel
      subst he
      exact settle_sat_lt hT hc n _ (by omega) hb'

theorem settle_sat (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {b : Branch} (hb : Sat I b) : Sat I (c.settle b) :=
  settle_sat_lt hT hc (b.measure + 1) b (by omega) hb

/-! ## The cases of an open item cover every valuation -/

/-- The last member of `x :: t`. -/
def lastOf (x : Int) : List Int → Int
  | [] => x
  | y :: t => lastOf y t

theorem lastOf_mem : ∀ (x : Int) (t : List Int), lastOf x t ∈ x :: t
  | _, [] => List.mem_cons_self
  | _, y :: t => List.mem_cons_of_mem _ (lastOf_mem y t)

theorem getLast?_getD (x : Int) : ∀ (t : List Int), t.getLast?.getD x = lastOf x t
  | [] => rfl
  | y :: t => by
    rw [List.getLast?_cons]
    exact getLast?_getD y t

/-- A value above the first member of a list and below its last lies
strictly between two adjacent members, where it is no member. -/
theorem cross (v : Int) : ∀ (x : Int) (t : List Int), x < v → v ∉ t → v < lastOf x t →
    ∃ a b, (a, b) ∈ (x :: t).zip t ∧ a < v ∧ v < b
  | x, [], hx, _, hl => absurd hl (by show ¬ v < x; omega)
  | x, y :: t, hx, hv, hl => by
    rw [List.zip_cons_cons]
    by_cases hy : v < y
    · exact ⟨x, y, List.mem_cons_self, hx, hy⟩
    · have hyv : y ≠ v := fun h => hv (by rw [h]; exact List.mem_cons_self)
      obtain ⟨a, b, hab, ha, hb⟩ :=
        cross v y t (by omega) (fun h => hv (List.mem_cons_of_mem y h)) hl
      exact ⟨a, b, List.mem_cons_of_mem _ hab, ha, hb⟩

/-- The gap between two adjacent members of an exclusion's set. -/
def gapOf (e : Affine) (ab : Int × Int) : Option (List Lit) :=
  if ab.2 - ab.1 ≥ 2 then
    some [Lit.le (Affine.ofConst ab.1 - e + 1), Lit.le (e - Affine.ofConst ab.2 + 1)]
  else none

theorem gapOf_some (e : Affine) {a b : Int} (h : b - a ≥ 2) :
    gapOf e (a, b) = some [Lit.le (Affine.ofConst a - e + 1), Lit.le (e - Affine.ofConst b + 1)] := by
  unfold gapOf
  exact ite_eq_left h

theorem gaps_cons (e : Affine) (s0 : Int) (t : List Int) :
    gaps e (s0 :: t) = [[Lit.le (e - Affine.ofConst s0 + 1)]] ++
      ((s0 :: t).zip t).filterMap (gapOf e) ++
      [[Lit.le (Affine.ofConst ((s0 :: t).getLast?.getD s0) - e + 1)]] := rfl

/-- The gaps of an exclusion cover every value outside its set, whether the
set is sorted or not: below its first member, above its last, or between
the two adjacent members that the first member above the value and the one
before it are. -/
theorem gaps_cover (I : Interp) (e : Affine) (s : List Int) (hv : e.eval I.val ∉ s) :
    ∃ cs ∈ gaps e s, ∀ l ∈ cs, l.holds I := by
  cases s with
  | nil => exact ⟨[], List.mem_singleton.2 rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons s0 t =>
    rw [gaps_cons, getLast?_getD, show lastOf s0 (s0 :: t) = lastOf s0 t from rfl]
    have hne0 : e.eval I.val ≠ s0 := fun h => hv (by rw [h]; exact List.mem_cons_self)
    by_cases h1 : e.eval I.val < s0
    · refine ⟨[Lit.le (e - Affine.ofConst s0 + 1)],
        List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_singleton.2 rfl)))), ?_⟩
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      show (e - Affine.ofConst s0 + 1).eval I.val ≤ 0
      simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
        Affine.eval_sub, Affine.eval_ofConst]
      omega
    · by_cases h2 : lastOf s0 t < e.eval I.val
      · refine ⟨[Lit.le (Affine.ofConst (lastOf s0 t) - e + 1)],
          List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)), ?_⟩
        intro l hl
        rw [List.mem_singleton] at hl
        subst hl
        show (Affine.ofConst (lastOf s0 t) - e + 1).eval I.val ≤ 0
        simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
          Affine.eval_sub, Affine.eval_ofConst]
        omega
      · have hneL : e.eval I.val ≠ lastOf s0 t :=
          fun h => hv (by rw [h]; exact lastOf_mem s0 t)
        have hnt : e.eval I.val ∉ t := fun h => hv (List.mem_cons_of_mem s0 h)
        obtain ⟨a, b, hab, ha, hb⟩ := cross (e.eval I.val) s0 t (by omega) hnt (by omega)
        refine ⟨[Lit.le (Affine.ofConst a - e + 1), Lit.le (e - Affine.ofConst b + 1)],
          List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
            (List.mem_filterMap.2 ⟨(a, b), hab, gapOf_some e (by omega)⟩)))), ?_⟩
        intro l hl
        rcases List.mem_cons.1 hl with hl | hl
        · subst hl
          show (Affine.ofConst a - e + 1).eval I.val ≤ 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
            Affine.eval_sub, Affine.eval_ofConst]
          omega
        · rw [List.mem_singleton] at hl
          subst hl
          show (e - Affine.ofConst b + 1).eval I.val ≤ 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
            Affine.eval_sub, Affine.eval_ofConst]
          omega

/-- Some case of an item open in a branch made true holds: a combination's
ways, an exclusion's gaps, a disequality as `<` and as `>`, a definition's
cases, and two reads at equal subscripts or apart at one position. -/
theorem itemCases_cover {c : Ctx} {I : Interp} (hc : CtxSat c I) {b : Branch} (hb : Sat I b)
    (sol : Sol) : ∀ (it : Item), c.isOpen b sol it = true →
      ∃ cs ∈ c.itemCases sol it, ∀ l ∈ cs, l.holds I
  | .comb l, hopen => by
    have h : b.lits.contains l = true := hopen
    show ∃ cs ∈ Lit.ways l, ∀ m ∈ cs, m.holds I
    exact (Lit.holds_iff_ways I l).1 (hb.lits l (List.contains_iff_mem.1 h))
  | .excl e s, hopen => by
    have h : (b.lits.contains (Lit.excl e s) && !(sol.apply e).isConst) = true := hopen
    have hm : Lit.excl e s ∈ b.lits := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 h).1
    show ∃ cs ∈ gaps e s, ∀ l ∈ cs, l.holds I
    exact gaps_cover I e s (hb.lits _ hm)
  | .ne e, hopen => by
    have h : (b.lits.contains (Lit.ne e) && !(sol.apply e).isConst) = true := hopen
    have hm : Lit.ne e ∈ b.lits := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 h).1
    have hne : e.eval I.val ≠ 0 := hb.lits _ hm
    show ∃ cs ∈ [[Lit.le (e + 1)], [Lit.le (1 - e)]], ∀ l ∈ cs, l.holds I
    by_cases hneg : e.eval I.val < 0
    · refine ⟨[Lit.le (e + 1)], List.mem_cons_self, ?_⟩
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      show (e + 1).eval I.val ≤ 0
      simp only [Affine.add_def, Affine.one_def, Affine.eval_add, Affine.eval_ofConst]
      omega
    · refine ⟨[Lit.le (1 - e)], List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      show (1 - e).eval I.val ≤ 0
      simp only [Affine.sub_def, Affine.one_def, Affine.eval_sub, Affine.eval_ofConst]
      omega
  | .defn a, hopen => by
    simp only [Ctx.itemCases]
    cases hf : List.find? (fun d => d.atom == a) c.defs with
    | none => simp only [Ctx.isOpen, hf] at hopen <;> exact absurd hopen (by decide)
    | some d => exact hc.defs d (List.mem_of_find?_eq_some hf)
  | .pair r r', _ => by
    show ∃ cs ∈ List.map Lit.eq (pairDiffs sol r r') ::
      List.map (fun d => [Lit.ne d]) (pairDiffs sol r r'), ∀ l ∈ cs, l.holds I
    generalize pairDiffs sol r r' = ds
    by_cases hall : ∀ d ∈ ds, d.eval I.val = 0
    · refine ⟨ds.map Lit.eq, List.mem_cons_self, ?_⟩
      intro l hl
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
      exact hall d hd
    · have hex : ∃ d ∈ ds, d.eval I.val ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro d hd
        apply Classical.byContradiction
        intro hd0
        exact hno ⟨d, hd, hd0⟩
      obtain ⟨d, hd, hd0⟩ := hex
      refine ⟨[Lit.ne d], List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hd, rfl⟩), ?_⟩
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      exact hd0

/-! ## The decision closes no branch made true -/

theorem decideBranch_false (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) :
    ∀ (n : Nat) (items : List Item) (b0 : Branch), items.length < n → Sat I b0 →
      c.decideBranch items b0 = false
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, items, b0, hn, hb0 => by
    have hs0 : Sat I (c.settle b0) := settle_sat hT hc hb0
    have hnc : ¬ (c.closed (c.settle b0) = true) := by
      rw [closed_false hT hc hs0]
      exact Bool.false_ne_true
    unfold Ctx.decideBranch
    try dsimp only
    rw [ite_eq_right hnc]
    generalize hbdef : c.settle b0 = b
    rw [hbdef] at hs0
    rcases hsol : solve c.strat.theory c.reads (c.bounds ++ b.lits) with _ | sol
    · exfalso
      have h1 := contra_of_solve_none hsol
      rw [contra_false hT hc hs0.lits] at h1
      exact Bool.false_ne_true h1
    · try dsimp only
      split
      · rfl
      · rcases htk : takeNthWhere (c.isOpen b sol)
            (c.strat.split (List.filter (c.isOpen b sol) items) %
              (List.filter (c.isOpen b sol) items).length) items with _ | ⟨it, rest, hrest⟩
        · rfl
        · have hopen := takeNthWhere_spec (c.isOpen b sol) items _ it rest hrest htk
          obtain ⟨cs, hcs, hcsh⟩ := itemCases_cover hc hs0 sol it hopen
          show (c.itemCases sol it).all (fun cs => c.decideBranch rest { b with lits := b.lits ++ cs }) = false
          exact all_false_of hcs (decideBranch_false hT hc n rest _ (by omega) (sat_addLits hs0 hcsh))

/-! ## Steps 1 and 2 keep the basis's literals and reads -/

/-- `st` keeps `base`'s literals and bounds and extends its reads. -/
structure Grows (base st : St) : Prop where
  reads : ∃ rs, st.reads = base.reads ++ rs
  lits : st.lits = base.lits
  bounds : st.bounds = base.bounds

theorem grows_refl (st : St) : Grows st st := ⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl⟩

theorem grows_of_eq {base st st' : St} (h : Grows base st) (h1 : st'.reads = st.reads)
    (h2 : st'.lits = st.lits) (h3 : st'.bounds = st.bounds) : Grows base st' := by
  obtain ⟨⟨rs, hrs⟩, hl, hb⟩ := h
  exact ⟨⟨rs, h1.trans hrs⟩, h2.trans hl, h3.trans hb⟩

/-- A state built with the reads, literals and bounds of `s` grows from what
`s` grows from. -/
theorem grows_mk {base s : St} (h : Grows base s) (next : Atom) (facts insts : List Impl)
    (defs : List Def) (choices : List Choice) (seen : List Atom)
    (formed : List (Nat × List Affine)) (below : List (Nat × Impl × List Step)) :
    Grows base ⟨s.reads, next, s.lits, s.bounds, facts, insts, defs, choices, seen, formed, below⟩ :=
  grows_of_eq h rfl rfl rfl

theorem register_grows {base st : St} (h : Grows base st) (ver : Nat) (path : List Step) :
    Grows base (st.register ver path).2 := by
  unfold St.register
  split
  · exact h
  · obtain ⟨⟨rs, hrs⟩, hl, hb⟩ := h
    refine ⟨⟨rs ++ [⟨st.next, ver, path⟩], ?_⟩, hl, hb⟩
    show st.reads ++ [⟨st.next, ver, path⟩] = base.reads ++ (rs ++ [⟨st.next, ver, path⟩])
    rw [hrs, List.append_assoc]

theorem atValue_grows {base st : St} (h : Grows base st) (r : Read) (place : List Step)
    (w : WVal) : Grows base (atValue st r place w).2 := by
  unfold atValue
  split
  · exact h
  · cases w with
    | atom x =>
      try dsimp only
      split
      · exact h
      · exact h
    | read v' p' =>
      exact grows_of_eq (register_grows h v' (p' ++ r.path.drop place.length)) rfl rfl rfl
    | own => exact h

theorem openRead_grows (p : Problem) (r : Read) {base st : St} (h : Grows base st) :
    Grows base (openRead p st r) := by
  unfold openRead
  cases hf : p.vers.find? (fun d => d.1 == r.ver) with
  | none => exact h
  | some d =>
    obtain ⟨n, vd⟩ := d
    cases vd with
    | write old place w =>
      try dsimp only
      split
      · exact grows_of_eq (register_grows h old r.path) rfl rfl rfl
      · rcases hav : atValue st r place w with ⟨valLits, st1⟩
        have h1 : Grows base st1 := by
          have h2 := atValue_grows h r place w
          rw [hav] at h2
          exact h2
        try dsimp only
        split
        · exact grows_of_eq h1 rfl rfl rfl
        · exact grows_of_eq (register_grows h1 old r.path) rfl rfl rfl
    | joined j vers =>
      try dsimp only
      cases hj : p.joins.find? (fun jn => jn.id == j) with
      | none => exact h
      | some jn =>
        try dsimp only
        refine grows_mk ?_ _ _ _ _ _ _ _ _
        refine foldl_inv (fun acc : List (List Lit) × St => Grows base acc.2) _ ?_ _ _ h
        intro acc i ha
        try dsimp only at ha ⊢
        cases hv : vers.getD i none with
        | none =>
          try dsimp only
          exact ha
        | some v' =>
          try dsimp only
          exact grows_of_eq (register_grows ha v' r.path) rfl rfl rfl

theorem openPass_grows (p : Problem) {base st : St} (h : Grows base st) :
    Grows base (openPass p st) := by
  unfold openPass
  try dsimp only
  refine foldl_inv (Grows base) _ ?_ _ _ ?_
  · intro st' jn h'
    refine foldl_inv (Grows base) _ ?_ _ _ h'
    intro st'' v h''
    try dsimp only
    split
    · exact h''
    · exact grows_of_eq h'' rfl rfl rfl
  · refine foldl_inv (Grows base) _ ?_ _ _ ?_
    · intro st' t h'
      try dsimp only
      split
      · exact h'
      · exact grows_of_eq h' rfl rfl rfl
    refine foldl_inv (Grows base) _ ?_ _ _ h
    intro st' r h'
    try dsimp only
    split
    · exact h'
    · exact openRead_grows p r (grows_of_eq h' rfl rfl rfl)

theorem openAll_grows (p : Problem) {base : St} :
    ∀ (n : Nat) (st : St), st.room < n → Grows base st → Grows base (openAll p st)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, st, hn, h => by
    have h' := openPass_grows p h
    unfold openAll
    try dsimp only
    split
    · rcases hb : below St.room (openPass p st) st with _ | ⟨st'', hlt⟩
      · exact h'
      · have he : st'' = openPass p st := below_val hb
        subst he
        exact openAll_grows p n _ (by omega) h'
    · exact h'

theorem openAll_grows' (p : Problem) {base st : St} (h : Grows base st) :
    Grows base (openAll p st) :=
  openAll_grows p (st.room + 1) st (by omega) h

theorem bindSchema_grows {base st : St} (h : Grows base st) (s : Schema) (ts : List Affine) :
    Grows base (bindSchema st s ts).2 := by
  unfold bindSchema
  try dsimp only
  refine foldl_inv (fun acc : List (Atom × Affine) × St => Grows base acc.2) _ ?_ _ _ h
  intro acc r ha
  try dsimp only at ha ⊢
  exact grows_of_eq (register_grows ha r.ver (r.path.map (Step.subst acc.1))) rfl rfl rfl

theorem instantiate_grows {base st : St} (h : Grows base st) (s : Schema) (ts : List Affine) :
    Grows base (instantiate st s ts).2 := by
  unfold instantiate
  exact grows_of_eq (bindSchema_grows h s ts) rfl rfl rfl

theorem instRound_grows (schemas : List Schema) (reads : List Read) (ls : List Lit)
    {base st : St} (h : Grows base st) : Grows base (instRound schemas st reads ls).1 := by
  unfold instRound
  refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ h
  intro acc ix ha
  try dsimp only at ha ⊢
  refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ ha
  intro acc' ts ha'
  try dsimp only at ha' ⊢
  split
  · exact ha'
  · exact grows_of_eq (instantiate_grows ha' ix.2 ts) rfl rfl rfl

theorem instRound_grows_eq {schemas : List Schema} {st : St} {reads : List Read}
    {ls : List Lit} {st' : St} {new : List (Nat × Impl)}
    (heq : instRound schemas st reads ls = (st', new)) {base : St} (h : Grows base st) :
    Grows base st' := by
  have h' := instRound_grows schemas reads ls h
  rw [heq] at h'
  exact h'

theorem belowStep_grows (reads : List Read) {base : St} (acc : St × List (Nat × Impl))
    (f : Nat × Impl) (h : Grows base acc.1) : Grows base (belowStep reads acc f).1 := by
  unfold belowStep
  split
  · refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ h
    intro acc' q ha
    try dsimp only at ha ⊢
    split
    · exact ha
    · exact grows_of_eq (register_grows (register_grows ha _ _) _ _) rfl rfl rfl
  · exact h

theorem belowRound_grows_eq {froms : List (Nat × Impl)} {st : St} {reads : List Read}
    {st' : St} {new : List (Nat × Impl)}
    (heq : belowRound froms st reads = (st', new)) {base : St} (h : Grows base st) :
    Grows base st' := by
  have h' : Grows base (belowRound froms st reads).1 :=
    foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _
      (fun acc f ha => belowStep_grows reads acc f ha) froms _ h
  rw [heq] at h'
  exact h'

/-- Steps 1 and 2 keep the problem's literals and bounds as `St.init` gives
them and only add reads after its own. -/
theorem elaborate_grows (p : Problem) (u : Use) : Grows (St.init p u).1 (elaborate p u).st := by
  unfold elaborate
  rcases hinit : St.init p u with ⟨st0, schemas⟩
  try dsimp only
  have g1 : Grows st0 (openAll p st0) := openAll_grows' p (grows_refl st0)
  rcases h2 : instRound schemas (openAll p st0) (openAll p st0).reads (openAll p st0).allLits
    with ⟨st2, inst1⟩
  have g2 : Grows st0 st2 := instRound_grows_eq h2 g1
  try dsimp only
  rcases h2b : belowRound (statedImpls p schemas.length ++ inst1) st2 (openAll p st0).reads
    with ⟨st2b, below1⟩
  have g2b : Grows st0 st2b := belowRound_grows_eq h2b g2
  try dsimp only
  have g3 : Grows st0 (openAll p st2b) := openAll_grows' p g2b
  rcases h4 : instRound schemas (openAll p st2b)
    ((openAll p st2b).reads.filter
      (fun r => (implAtoms ((inst1 ++ below1).map (·.2))).contains r.atom))
    (implLits ((inst1 ++ below1).map (·.2)))
    with ⟨st4, inst2⟩
  have g4 : Grows st0 st4 := instRound_grows_eq h4 g3
  try dsimp only
  rcases h4b : belowRound (statedImpls p schemas.length ++ inst1 ++ inst2) st4
    ((openAll p st2b).reads.filter
      (fun r => (implAtoms ((inst1 ++ below1).map (·.2))).contains r.atom))
    with ⟨st4b, x⟩
  have g4b : Grows st0 st4b := belowRound_grows_eq h4b g4
  simp only [h4, h4b]
  exact openAll_grows' p g4b

/-! ## Settling only adds literals -/

/-- `b`'s literals extend `base`'s. -/
abbrev Ext (base b : Branch) : Prop := ∃ xs, b.lits = base.lits ++ xs

theorem ext_same {base b b' : Branch} (h : Ext base b) (he : b'.lits = b.lits) : Ext base b' := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨xs, he.trans hx⟩

theorem ext_add {base b : Branch} (h : Ext base b) (cs : List Lit) :
    Ext base { b with lits := b.lits ++ cs } := by
  obtain ⟨xs, hx⟩ := h
  refine ⟨xs ++ cs, ?_⟩
  show b.lits ++ cs = base.lits ++ (xs ++ cs)
  rw [hx, List.append_assoc]

theorem probeOne_ext (c : Ctx) (near : Atom → Bool) {base b : Branch} (h : Ext base b)
    (ch : Choice) : Ext base (c.probeOne near b ch) := by
  simp only [Ctx.probeOne]
  split
  · split
    · exact ext_add h _
    · exact ext_same h rfl
  · exact ext_same h rfl

theorem probeEach_ext (c : Ctx) (near : Atom → Bool) {base : Branch} :
    ∀ (n : Nat) (b : Branch) (todo : List Choice), todo.length < n → Ext base b →
      Ext base (c.probeEach near b todo)
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, todo, hn, h => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · exact h
    · exact probeEach_ext c near n _ rest (by omega) (probeOne_ext c near h ch)

theorem probePass_ext (c : Ctx) {base b : Branch} (h : Ext base b) : Ext base (c.probePass b) := by
  unfold Ctx.probePass
  exact probeEach_ext c _ (b.choices.length + 1) { b with choices := [] } b.choices (by omega)
    (ext_same h rfl)

theorem assertStep_ext (c : Ctx) {base b : Branch} (h : Ext base b) (i : Impl) :
    Ext base (assertStep c b i) := by
  unfold assertStep
  split
  · exact ext_add h _
  · exact ext_same h rfl

theorem assertFold_ext (c : Ctx) {base : Branch} :
    ∀ (is : List Impl) (b : Branch), Ext base b → Ext base (is.foldl (assertStep c) b)
  | [], _, h => h
  | i :: is, _, h => assertFold_ext c is _ (assertStep_ext c h i)

theorem assertPass_ext (c : Ctx) {base b : Branch} (h : Ext base b) :
    Ext base (c.assertPass b) := by
  rw [assertPass_eq]
  exact assertFold_ext c b.pending _ (ext_same h rfl)

theorem settle_ext_lt (c : Ctx) {base : Branch} :
    ∀ (n : Nat) (b : Branch), b.measure < n → Ext base b → Ext base (c.settle b)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, h => by
    have h' : Ext base (c.assertPass (c.probePass b)) := assertPass_ext c (probePass_ext c h)
    unfold Ctx.settle
    try dsimp only
    rcases hbel : below Branch.measure (c.assertPass (c.probePass b)) b with _ | ⟨b'', hlt⟩
    · exact h'
    · have he : b'' = c.assertPass (c.probePass b) := below_val hbel
      subst he
      exact settle_ext_lt c n _ (by omega) h'

theorem settle_ext (c : Ctx) (b : Branch) : Ext b (c.settle b) :=
  settle_ext_lt c (b.measure + 1) b (by omega) ⟨[], (List.append_nil _).symm⟩

/-! ## The basis within the derivation -/

theorem decideBranch_true_of_closed {c : Ctx} {items : List Item} {b0 : Branch}
    (h : c.closed (c.settle b0) = true) : c.decideBranch items b0 = true := by
  unfold Ctx.decideBranch
  try dsimp only
  rw [ite_eq_left h]

/-- Where contradiction is monotone, a problem the basis decides is closed
at the root of the derivation's decision. -/
theorem allClosed_of_basis (hM : DerContradictionMonotone) (s : Strategy) (p : Problem)
    (hb : basis s.theory p = true) : (elaborate p .negated).allClosed s = true := by
  obtain ⟨⟨rs, hrs⟩, hlits, hbounds⟩ := elaborate_grows p .negated
  obtain ⟨xs, hxs⟩ := settle_ext ((elaborate p .negated).ctx s) (elaborate p .negated).root
  have hb' : theory s.theory (St.init p .negated).1.reads
      ((St.init p .negated).1.bounds ++ (St.init p .negated).1.lits) = true := hb
  have hm := hM s.theory _ rs _ xs hb'
  rw [List.append_assoc, ← hrs, ← hbounds, ← hlits] at hm
  show ((elaborate p .negated).ctx s).decideBranch (itemUniverse (elaborate p .negated).st)
    (elaborate p .negated).root = true
  apply decideBranch_true_of_closed
  have hc : ((elaborate p .negated).ctx s).contra
      (((elaborate p .negated).ctx s).settle (elaborate p .negated).root).lits = true := by
    rw [hxs]
    exact hm
  unfold Ctx.closed
  rw [hc, Bool.true_or]

end Kernel.Der.Decide

namespace Kernel

open Der

/-- DER-1 step 4: where the theory step is sound, the decision closes no
completed problem a valuation makes true. -/
theorem derDecisionSound : DerDecisionSound := by
  intro hT s e I hst hall
  obtain ⟨hreads, hlits, himpl, hdefs, hchoices⟩ := hst
  have hc : Der.Decide.CtxSat (e.ctx s) I :=
    ⟨hreads, fun l hl => hlits l (List.mem_append.2 (Or.inr hl)), hdefs⟩
  have hroot : Der.Decide.Sat I e.root :=
    ⟨fun l hl => hlits l (List.mem_append.2 (Or.inl hl)), hchoices, himpl⟩
  have hf := Der.Decide.decideBranch_false hT hc ((itemUniverse e.st).length + 1)
    (itemUniverse e.st) e.root (by omega) hroot
  have ht : (e.ctx s).decideBranch (itemUniverse e.st) e.root = true := hall
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- DER-3, where contradiction is monotone: what the basis decides, the
derivation proves, unless the problem is over a ceiling. -/
theorem derBasisWithinDerivation_of_monotone :
    DerContradictionMonotone → DerBasisWithinDerivation := by
  intro hM s p _ hb hceil
  have hall := Der.Decide.allClosed_of_basis hM s p hb
  simp only [derive, hceil, hall, ite_true]

end Kernel
