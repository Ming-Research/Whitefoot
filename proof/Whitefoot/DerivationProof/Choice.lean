module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationProof.Solve
public import Whitefoot.DerivationProof.FM
public import Whitefoot.DerivationProof.Theory
public import Whitefoot.DerivationProof.Decide
public import Whitefoot.DerivationStatements

/-!
# The proof that the derivation's outcome is the same under every strategy

The proofs of `DerTrialMonotone` and `DerChoiceFree` from the two statements
of the theory step over sets of literals, `DerTheorySetMonotone` and
`DerSolvedSetMonotone`; they do not read `Problem.WellFormed`.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The route: the pairs of reads that are items are fixed at the problem's root
and are the same under every choice of the theory step (`openPairs_eq`). More
literals, and a higher level, find no less contradictory, so each source
leaves fewer of the same cases there (`left_fewer`) and none is lost
(`sources_mono`). A set settled under one strategy therefore holds whatever
settling a set within it adds under any other (`close_within`): a case left
alone there is left alone at the settled set, which then holds it. So a set
no strategy refutes at a level, none refutes at a lower one or with fewer
literals (`refutes_mono`), and two strategies settle one set to the same
literals.
-/

@[expose] public section


namespace Kernel.Der.Order

/-! ## Expressions -/

theorem foldl_keys (P : Atom → Prop) :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1
  | [], _, hl, _ => hl
  | u :: q, l, hl, hq => by
    rw [List.foldl_cons]
    exact foldl_keys P q _ (Affine.addTerm_keys P l u.1 u.2 (hq u List.mem_cons_self) hl)
      (fun v hv => hq v (List.mem_cons_of_mem _ hv))

theorem atoms_add (p q : Affine) : ∀ a ∈ (Affine.add p q).atoms, a ∈ p.atoms ∨ a ∈ q.atoms := by
  intro a ha
  unfold Affine.atoms at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact foldl_keys (fun x => x ∈ p.atoms ∨ x ∈ q.atoms) q.coeffs p.coeffs
    (fun u hu => Or.inl (List.mem_map_of_mem hu)) (fun u hu => Or.inr (List.mem_map_of_mem hu)) t ht

theorem atoms_scale (k : Int) (p : Affine) : ∀ a ∈ (Affine.scale k p).atoms, a ∈ p.atoms := by
  intro a ha
  unfold Affine.atoms at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  unfold Affine.scale at ht
  split at ht
  · simp [Affine.ofConst] at ht
  · dsimp only at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    unfold Affine.atoms
    exact List.mem_map.2 ⟨u, hu, rfl⟩

theorem atoms_ofConst (k : Int) : ∀ a ∈ (Affine.ofConst k).atoms, False := by
  intro a ha
  simp [Affine.atoms, Affine.ofConst] at ha

theorem atoms_sub_in {p q : Affine} {A : List Atom} (hp : ∀ a ∈ p.atoms, a ∈ A)
    (hq : ∀ a ∈ q.atoms, a ∈ A) : ∀ a ∈ (p - q).atoms, a ∈ A := by
  intro a ha
  rcases atoms_add p (Affine.scale (-1) q) a ha with h | h
  · exact hp a h
  · exact hq a (atoms_scale (-1) q a h)

theorem atoms_const_in (k : Int) {A : List Atom} : ∀ a ∈ (Affine.ofConst k).atoms, a ∈ A :=
  fun a ha => (atoms_ofConst k a ha).elim

theorem atoms_one_in {A : List Atom} : ∀ a ∈ (1 : Affine).atoms, a ∈ A := atoms_const_in 1

theorem atoms_zero_in {A : List Atom} : ∀ a ∈ (0 : Affine).atoms, a ∈ A := atoms_const_in 0

theorem apply_eval_sub (sol : Sol) (p q : Affine) (t : Atom → Int) :
    (sol.apply (p - q)).eval t = (sol.apply p).eval t - (sol.apply q).eval t := by
  rw [Sol.eval_apply, Sol.eval_apply, Sol.eval_apply, Affine.sub_def, Affine.eval_sub]

theorem apply_eq_iff (sol : Sol) (p q : Affine) :
    sol.apply p = sol.apply q ↔ ∀ t, (sol.apply p).eval t = (sol.apply q).eval t :=
  (Affine.eval_eq_iff (Sol.apply_normal sol p) (Sol.apply_normal sol q)).symm

theorem apply_zero_iff (sol : Sol) (p : Affine) :
    sol.apply p = 0 ↔ ∀ t, (sol.apply p).eval t = 0 :=
  (Affine.eval_eq_zero_iff (Sol.apply_normal sol p)).symm

theorem apply_sub_zero (sol : Sol) (p q : Affine) :
    sol.apply (p - q) = 0 ↔ sol.apply p = sol.apply q := by
  rw [apply_zero_iff, apply_eq_iff]
  constructor
  · intro h t
    have := h t
    rw [apply_eval_sub] at this
    omega
  · intro h t
    rw [apply_eval_sub, h t]
    omega

theorem sameUpToSign_iff (sol : Sol) (e d : Affine) :
    sameUpToSign sol e d = true ↔ sol.apply e = sol.apply d ∨ sol.apply e = sol.apply (0 - d) := by
  unfold sameUpToSign
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

/-! ## What the solutions fix as literals are added -/

/-- Every expression over the atoms `A` that `sol` fixes at zero, or at a
constant, `sol'` fixes the same way. -/
def Finer (sol sol' : Sol) (A : List Atom) : Prop :=
  ∀ e : Affine, (∀ a ∈ e.atoms, a ∈ A) →
    (sol.apply e = 0 → sol'.apply e = 0) ∧
    ((sol.apply e).isConst = true →
      (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const)

theorem finer_of (H : DerSolvedSetMonotone) {ch ch' : TheoryChoice} {reads : List Read}
    {ls ls' : List Lit} {sol sol' : Sol} (hs : solve ch reads ls = some sol)
    (hs' : solve ch' reads ls' = some sol') (hsub : ∀ l ∈ ls, l ∈ ls') :
    Finer sol sol' (litAtoms ls ++ readAtoms reads) :=
  (H ch ch' reads ls ls' hsub).2 sol sol' hs hs'

theorem Finer.zero {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (h0 : sol.apply e = 0) : sol'.apply e = 0 :=
  (h e he).1 h0

theorem Finer.const {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hk : (sol.apply e).isConst = true) :
    (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const :=
  (h e he).2 hk

/-- Two expressions the solutions write alike are written alike by finer
solutions. -/
theorem Finer.same {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e d : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hd : ∀ a ∈ d.atoms, a ∈ A) (hed : sol.apply e = sol.apply d) :
    sol'.apply e = sol'.apply d :=
  (apply_sub_zero sol' e d).1 (h.zero (atoms_sub_in he hd) ((apply_sub_zero sol e d).2 hed))

theorem Finer.sign {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e d : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hd : ∀ a ∈ d.atoms, a ∈ A)
    (hed : sol.apply e = sol.apply d ∨ sol.apply e = sol.apply (0 - d)) :
    sol'.apply e = sol'.apply d ∨ sol'.apply e = sol'.apply (0 - d) := by
  rcases hed with hed | hed
  · exact Or.inl (h.same he hd hed)
  · exact Or.inr (h.same he (atoms_sub_in atoms_zero_in hd) hed)

/-- A difference held apart by coarser solutions is held apart by finer
ones, where they do not make it zero. -/
theorem heldApart_lift {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A)
    {ls ls' : List Lit} (hsub : ∀ l ∈ ls, l ∈ ls') (hA : ∀ a ∈ litAtoms ls, a ∈ A)
    {d : Affine} (hd : ∀ a ∈ d.atoms, a ∈ A) (hh : heldApart sol ls d = true) :
    heldApart sol' ls' d = true := by
  unfold heldApart at hh ⊢
  rcases Bool.or_eq_true_iff.1 hh with hk | hany
  · rw [(hF.const hd hk).1, Bool.true_or]
  · obtain ⟨l, hl, hm⟩ := List.any_eq_true.1 hany
    have hlA : ∀ a ∈ l.atoms, a ∈ A := fun a ha =>
      hA a (List.mem_flatMap.2 ⟨l, hl, ha⟩)
    refine Bool.or_eq_true_iff.2 (Or.inr (List.any_eq_true.2 ⟨l, hsub l hl, ?_⟩))
    cases l with
    | ne e =>
      exact (sameUpToSign_iff sol' e d).2 (hF.sign hlA hd ((sameUpToSign_iff sol e d).1 hm))
    | le e =>
      exact (sameUpToSign_iff sol' (e - 1) d).2
        (hF.sign (atoms_sub_in hlA atoms_one_in) hd ((sameUpToSign_iff sol (e - 1) d).1 hm))
    | _ => simp at hm

/-! ## The atoms of a set of literals -/

theorem mem_litAtoms {ls : List Lit} {l : Lit} (hl : l ∈ ls) {a : Atom} (ha : a ∈ l.atoms) :
    a ∈ litAtoms ls :=
  List.mem_flatMap.2 ⟨l, hl, ha⟩

theorem litAtoms_sub {ls ls' : List Lit} (h : ∀ l ∈ ls, l ∈ ls') :
    ∀ a ∈ litAtoms ls, a ∈ litAtoms ls' := by
  intro a ha
  unfold litAtoms at ha
  obtain ⟨l, hl, hal⟩ := List.mem_flatMap.1 ha
  exact mem_litAtoms (h l hl) hal

/-! ## Pairs of reads -/

theorem any_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.any_cons, List.any_cons, h x List.mem_cons_self,
      any_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The atoms of a difference of two reads' subscripts are their paths'. -/
theorem subDiffs_atoms {r r' : Read} {d : Affine} (hd : d ∈ subDiffs r r') :
    ∀ a ∈ d.atoms, a ∈ pathAtoms r.path ++ pathAtoms r'.path := by
  obtain ⟨a, b, hab, rfl⟩ := TheoryProof.mem_stepDiffs (p := r.path) (q := r'.path) hd
  have hz := List.of_mem_zip hab
  exact atoms_sub_in (fun x hx => List.mem_append_left _ (TheoryProof.mem_pathAtoms hz.1 hx))
    (fun x hx => List.mem_append_right _ (TheoryProof.mem_pathAtoms hz.2 hx))

theorem pair_paths_in {reads : List Read} {r r' : Read} (hr : r ∈ reads) (hr' : r' ∈ reads) :
    ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ readAtoms reads := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ h⟩
  · exact List.mem_flatMap.2 ⟨r', hr', List.mem_cons_of_mem _ h⟩

theorem readPairs_mem : ∀ {reads : List Read} {r r' : Read}, (r, r') ∈ readPairs reads →
    r ∈ reads ∧ r' ∈ reads
  | [], _, _, h => by simp [readPairs] at h
  | x :: rest, r, r', h => by
    unfold readPairs at h
    rcases List.mem_append.1 h with h1 | h1
    · obtain ⟨s, hs, he⟩ := List.mem_map.1 h1
      cases he
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_filter.1 hs).1⟩
    · obtain ⟨h2, h3⟩ := readPairs_mem h1
      exact ⟨List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩

theorem mem_pairDiffs {sol : Sol} {r r' : Read} {d : Affine} :
    d ∈ pairDiffs sol r r' ↔ d ∈ subDiffs r r' ∧ sol.apply d ≠ 0 := by
  unfold pairDiffs
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

theorem heldApart_eq {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A) (hF' : Finer sol' sol A)
    {ls : List Lit} (hA : ∀ a ∈ litAtoms ls, a ∈ A) {d : Affine} (hd : ∀ a ∈ d.atoms, a ∈ A) :
    heldApart sol ls d = heldApart sol' ls d := by
  cases h1 : heldApart sol ls d
  · cases h2 : heldApart sol' ls d
    · rfl
    · have h3 := heldApart_lift hF' (fun l hl => hl) hA hd h2
      rw [h1] at h3
      cases h3
  · exact (heldApart_lift hF (fun l hl => hl) hA hd h1).symm

/-- Solutions that fix the same expressions open the same pairs of reads. -/
theorem pairOpen_eq {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A) (hF' : Finer sol' sol A)
    {ls : List Lit} (hA : ∀ a ∈ litAtoms ls, a ∈ A) {r r' : Read}
    (hd : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ A) :
    pairOpen sol ls r r' = pairOpen sol' ls r r' := by
  have hds : pairDiffs sol r r' = pairDiffs sol' r r' := by
    unfold pairDiffs
    apply List.filter_congr
    intro d hdm
    by_cases h0 : sol.apply d = 0
    · rw [h0, hF.zero (hd d hdm) h0]
    · have h1 : ¬ sol'.apply d = 0 := fun h => h0 (hF'.zero (hd d hdm) h)
      have e1 : (sol.apply d == 0) = false := by simpa using h0
      have e2 : (sol'.apply d == 0) = false := by simpa using h1
      rw [e1, e2]
  unfold pairOpen
  rw [hds, any_congr' (l := pairDiffs sol' r r')
    (fun d hdm => heldApart_eq hF hF' hA (hd d (mem_pairDiffs.1 hdm).1))]

/-- The pairs of reads that are items do not depend on the theory step's
choices. -/
theorem openPairs_eq (H : DerSolvedSetMonotone) (ch ch' : TheoryChoice) (reads : List Read)
    (bounds ls : List Lit) : openPairs ch reads bounds ls = openPairs ch' reads bounds ls := by
  unfold openPairs
  rcases h1 : solve ch reads (bounds ++ ls) with _ | sol
  · rw [(H ch ch' reads _ _ (fun l hl => hl)).1 h1]
  · rcases h2 : solve ch' reads (bounds ++ ls) with _ | sol'
    · have h3 := (H ch' ch reads _ _ (fun l hl => hl)).1 h2
      rw [h1] at h3
      cases h3
    · have hF := finer_of H h1 h2 (fun l hl => hl)
      have hF' := finer_of H h2 h1 (fun l hl => hl)
      dsimp only
      apply List.filter_congr
      intro pr hpr
      obtain ⟨r, r'⟩ := pr
      obtain ⟨hr1, hr2⟩ := readPairs_mem hpr
      exact pairOpen_eq hF hF'
        (fun a ha => List.mem_append_left _ (litAtoms_sub (fun l hl => List.mem_append_right _ hl) a ha))
        (fun d hd a ha => List.mem_append_right _ (pair_paths_in hr1 hr2 a (subDiffs_atoms hd a ha)))

/-! ## What more literals find -/

/-- What the decision reads of a problem, under another strategy. -/
abbrev under (c : Ctx) (s : Strategy) : Ctx := { c with strat := s }

theorem ctx_under (H : DerSolvedSetMonotone) (e : Elab) (s s' : Strategy) :
    e.ctx s' = under (e.ctx s) s' := by
  unfold Elab.ctx
  rw [openPairs_eq H s'.theory s.theory]
  rfl

section

variable {c : Ctx} {s s' : Strategy} {ls ls' : List Lit}

theorem append_sub (h : ∀ l ∈ ls, l ∈ ls') (w : List Lit) : ∀ l ∈ ls ++ w, l ∈ ls' ++ w := by
  intro l hl
  rcases List.mem_append.1 hl with h1 | h1
  · exact List.mem_append_left _ (h l h1)
  · exact List.mem_append_right _ h1

/-- Inclusion of all the inputs to settling and trials. The clash field
allows both a change of strategy and additional reads and bounds. -/
structure Included (c d : Ctx) : Prop where
  clash : ∀ (s s' : Strategy) (l m : List Lit), (∀ x ∈ l, x ∈ m) →
    (under c s).clash l = true → (under d s').clash m = true
  facts : c.facts ⊆ d.facts
  insts : c.insts ⊆ d.insts
  defs : c.defs ⊆ d.defs
  choices : c.choices ⊆ d.choices
  pairs : c.pairs ⊆ d.pairs
  gains : c.gains ⊆ d.gains

theorem clash_mono (H : DerTheorySetMonotone) (h : ∀ l ∈ ls, l ∈ ls')
    (hc : (under c s).clash ls = true) : (under c s').clash ls' = true := by
  refine H s.theory s'.theory c.reads (c.bounds ++ ls) (c.bounds ++ ls') (fun l hl => ?_) hc
  rcases List.mem_append.1 hl with h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (h l h1)

theorem Included.self (H : DerTheorySetMonotone) (c : Ctx) : Included c c :=
  ⟨fun _ _ _ _ h => clash_mono H h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h⟩

variable {d : Ctx}

theorem contra_mono (H : Included c d) (h : ∀ l ∈ ls, l ∈ ls') (w : List Lit)
    (hc : (under c s).contra ls w = true) : (under d s').contra ls' w = true := by
  unfold Ctx.contra at hc ⊢
  exact H.clash s s' _ _ (append_sub h w) hc

theorem entails_mono (H : Included c d) (h : ∀ l ∈ ls, l ∈ ls') (l : Lit)
    (hc : (under c s).entails ls l = true) : (under d s').entails ls' l = true :=
  List.all_eq_true.2 (fun w hw => contra_mono H h w (List.all_eq_true.1 hc w hw))

/-- An instance that takes part at some literals does at more. -/
theorem live_mono (H : Included c d) (h : ∀ l ∈ ls, l ∈ ls') :
    ∀ i ∈ (under c s).live ls, i ∈ (under d s').live ls' := by
  intro i hi
  unfold Ctx.live at hi ⊢
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  exact List.mem_filter.2 ⟨H.insts h1, List.all_eq_true.2
    (fun q hq => entails_mono H h q (List.all_eq_true.1 h2 q hq))⟩

theorem near_mono (H : Included c d) (h : ∀ l ∈ ls, l ∈ ls') (ch : Choice)
    (hn : (under c s).near ls ch = true) : (under d s').near ls' ch = true := by
  unfold Ctx.near at hn ⊢
  obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 hn
  refine List.any_eq_true.2 ⟨a, ha, List.contains_iff_mem.2 ?_⟩
  have h2 := List.contains_iff_mem.1 h1
  unfold Ctx.nearAtoms at h2 ⊢
  rcases List.mem_append.1 h2 with h3 | h3
  · exact List.mem_append_left _ (litAtoms_sub h a h3)
  · refine List.mem_append_right _ ?_
    rcases List.mem_append.1 h3 with h3 | h3
    · refine List.mem_append_left _ ?_
      rcases List.mem_append.1 h3 with h3 | h3
      · obtain ⟨i, hi, h4⟩ := List.mem_flatMap.1 h3
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, live_mono H h i hi, h4⟩)
      · obtain ⟨cs, hm, hx⟩ := List.mem_flatMap.1 h3
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨cs, H.defs hm, hx⟩)
    · obtain ⟨pr, hm, hx⟩ := List.mem_flatMap.1 h3
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨pr, H.pairs hm, hx⟩)

/-- A source at some literals is one at more, and where trials are made. -/
theorem sources_included (H : Included c d) (h : ∀ l ∈ ls, l ∈ ls') {t t' : Bool}
    (ht : t = true → t' = true) :
    ∀ src ∈ (under c s).sources t ls, src ∈ (under d s').sources t' ls' := by
  intro src hs
  unfold Ctx.sources at hs ⊢
  rcases List.mem_append.1 hs with hs | hs
  · refine List.mem_append_left _ ?_
    rcases List.mem_append.1 hs with hs | hs
    · refine List.mem_append_left _ ?_
      rcases List.mem_append.1 hs with hs | hs
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.1 hs with hs | hs
        · refine List.mem_append_left _ ?_
          rcases List.mem_append.1 hs with hs | hs
          · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 hs
            exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, live_mono H h i hi, he⟩)
          · refine List.mem_append_right _ ?_
            obtain ⟨i, hi, he⟩ := List.mem_map.1 hs
            obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
            refine List.mem_map.2 ⟨i, List.mem_filter.2
              ⟨live_mono H h i h1, List.all_eq_true.2 (fun q hq => ?_)⟩, he⟩
            exact List.contains_iff_mem.2 (h q (List.contains_iff_mem.1 (List.all_eq_true.1 h2 q hq)))
        · obtain ⟨i, hm, hx⟩ := List.mem_map.1 hs
          exact List.mem_append_right _ (List.mem_map.2 ⟨i, H.facts hm, hx⟩)
      · obtain ⟨cs, hm, hx⟩ := List.mem_map.1 hs
        exact List.mem_append_right _ (List.mem_map.2 ⟨cs, H.defs hm, hx⟩)
    · refine List.mem_append_right _ ?_
      obtain ⟨ch, hch, he⟩ := List.mem_map.1 hs
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hch
      exact List.mem_map.2 ⟨ch, List.mem_filter.2 ⟨H.choices h1, near_mono H h ch h2⟩, he⟩
  · refine List.mem_append_right _ ?_
    cases t with
    | false => exact absurd hs List.not_mem_nil
    | true =>
      rw [ht rfl]
      obtain ⟨cs, hcs, he⟩ := List.mem_map.1 hs
      refine List.mem_map.2 ⟨cs, ?_, he⟩
      unfold Ctx.items at hcs ⊢
      rcases List.mem_append.1 hcs with h1 | h1
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.1 h1 with h1 | h1
        · refine List.mem_append_left _ ?_
          rcases List.mem_append.1 h1 with h1 | h1
          · obtain ⟨i, hi, h2⟩ := List.mem_map.1 h1
            exact List.mem_append_left _ (List.mem_map.2 ⟨i, live_mono H h i hi, h2⟩)
          · exact List.mem_append_right _ (H.defs h1)
        · obtain ⟨pr, hm, hx⟩ := List.mem_map.1 h1
          exact List.mem_append_right _ (List.mem_map.2 ⟨pr, H.pairs hm, hx⟩)
      · obtain ⟨l, hl, h2⟩ := List.mem_filterMap.1 h1
        exact List.mem_append_right _ (List.mem_filterMap.2 ⟨l, h l hl, h2⟩)

theorem sources_mono (H : DerTheorySetMonotone) (h : ∀ l ∈ ls, l ∈ ls') {t t' : Bool}
    (ht : t = true → t' = true) :
    ∀ src ∈ (under c s).sources t ls, src ∈ (under c s').sources t' ls' :=
  sources_included (Included.self H c) h ht

end

/-! ## The cases a source leaves at more literals -/

/-- The first list's elements are the second's, and it is no longer. -/
structure Fewer {α : Type} (l' l : List α) : Prop where
  sub : ∀ x ∈ l', x ∈ l
  len : l'.length ≤ l.length

theorem Fewer.refl {α : Type} (l : List α) : Fewer l l := ⟨fun _ h => h, Nat.le_refl _⟩

theorem Fewer.append {α : Type} {a a' b b' : List α} (h : Fewer a' a) (h' : Fewer b' b) :
    Fewer (a' ++ b') (a ++ b) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with h1 | h1
    · exact List.mem_append_left _ (h.sub x h1)
    · exact List.mem_append_right _ (h'.sub x h1)
  · rw [List.length_append, List.length_append]
    exact Nat.add_le_add h.len h'.len

theorem Fewer.unless {α : Type} {b b' : Bool} (h : b = true → b' = true) (l : List α) :
    Fewer (if b' = true then [] else l) (if b = true then [] else l) := by
  cases b with
  | true =>
    rw [h rfl]
    exact Fewer.refl _
  | false =>
    cases b' with
    | true => exact ⟨fun _ hx => absurd hx List.not_mem_nil, Nat.zero_le _⟩
    | false => exact Fewer.refl _

theorem Fewer.filter {α : Type} {p q : α → Bool} (h : ∀ x, q x = true → p x = true) :
    ∀ l : List α, Fewer (l.filter q) (l.filter p) := by
  intro l
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    exact List.mem_filter.2 ⟨h1, h x h2⟩
  · induction l with
    | nil => exact Nat.le_refl _
    | cons y l ih =>
      by_cases h1 : q y = true
      · rw [List.filter_cons_of_pos h1, List.filter_cons_of_pos (h y h1), List.length_cons,
          List.length_cons]
        exact Nat.succ_le_succ ih
      · rw [List.filter_cons_of_neg h1]
        by_cases h2 : p y = true
        · rw [List.filter_cons_of_pos h2, List.length_cons]
          exact Nat.le_succ_of_le ih
        · rw [List.filter_cons_of_neg h2]
          exact ih

theorem not_mono {a b : Bool} (h : a = true → b = true) : (!b) = true → (!a) = true := by
  cases a <;> cases b <;> simp_all

/-- At more literals, and with trials that refute no less, a source leaves
fewer of the same cases. -/
theorem left_fewer {c d : Ctx} (H : Included c d) {s s' : Strategy} {ls ls' : List Lit}
    (h : ∀ l ∈ ls, l ∈ ls') {lower lower' : List Lit → Bool}
    (hlow : ∀ m m', (∀ l ∈ m, l ∈ m') → lower m = true → lower' m' = true) (src : Source) :
    Fewer ((under d s').left lower' ls' src) ((under c s).left lower ls src) := by
  cases src with
  | prem q =>
    exact Fewer.append (Fewer.unless (contra_mono H h [q]) _) (Fewer.unless (entails_mono H h q) _)
  | fact i =>
    exact Fewer.append (Fewer.refl [[i.concl]]) (Fewer.unless (fun h1 =>
      List.all_eq_true.2 (fun q hq => entails_mono H h q (List.all_eq_true.1 h1 q hq))) _)
  | concl l => exact Fewer.refl _
  | cases cs => exact Fewer.filter (fun w => not_mono (contra_mono H h w)) cs
  | trial cs => exact Fewer.filter (fun w => not_mono (hlow _ _ (append_sub h w))) cs

/-! ## Settling within a settled set -/

theorem close_within {c d : Ctx} (H : Included c d) {s s' : Strategy} {t t' : Bool}
    (ht : t = true → t' = true) {lower lower' : List Lit → Bool}
    (hlow : ∀ m m', (∀ l ∈ m, l ∈ m') → lower m = true → lower' m' = true) {M : List Lit}
    (hM : Decide.Settled (under d s') t' lower' M) :
    ∀ (n : Nat) (ls : List Lit), c.room ls < n → (∀ l ∈ ls, l ∈ M) →
      ∃ N, (under c s).close t lower ls = some N ∧ ∀ l ∈ N, l ∈ M
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, ls, hn, hls => by
    rcases Decide.close_step (under c s) t lower ls with
      ⟨h1, _⟩ | ⟨_, ⟨_, e⟩ | ⟨hx, _⟩ | ⟨w, rest, hx, hr, e⟩ | ⟨w, rest, _, _, e⟩⟩
    · have h2 := H.clash s s' _ _ hls h1
      rw [hM.clash] at h2
      cases h2
    · exact ⟨ls, e, hls⟩
    · obtain ⟨src, hs, h1, _⟩ := Decide.next_some hx
      have hs' : src ∈ (under d s').sources t' M := sources_included H hls ht src hs
      have hf := left_fewer (c := c) (s := s) (s' := s') H hls hlow src
      rw [h1] at hf
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hf.len)) (hM.keeps hs').1
    · obtain ⟨src, hs, h1, hch⟩ := Decide.next_some hx
      have hs' : src ∈ (under d s').sources t' M := sources_included H hls ht src hs
      have hf := left_fewer (c := c) (s := s) (s' := s') H hls hlow src
      obtain ⟨hk1, hk2⟩ := hM.keeps hs'
      rcases Decide.changes_true hch with h2 | ⟨v, h2, hu, _⟩
      · cases h2
      · cases h2
        rw [h1] at hf
        have hw : ∀ l ∈ w, l ∈ M := by
          rcases hl : (under d s').left lower' M src with _ | ⟨x, _ | ⟨y, zs⟩⟩
          · exact absurd hl hk1
          · have hxw : x = w := List.mem_singleton.1 (hf.sub x (by rw [hl]; exact List.mem_cons_self))
            rw [hxw] at hl
            exact hk2 w hl (fun l hm => H.gains (hu l hm))
          · have h3 := hf.len
            rw [hl] at h3
            simp at h3
        rw [e]
        exact close_within H ht hlow hM n (ls ++ w) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hn))
          (Decide.sub_append hls hw)
    · exact ⟨ls, e, hls⟩

theorem isNone_false {α : Type} {o : Option α} (h : o.isNone = false) : ∃ a, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

/-- A set refuted at a level is refuted at every higher one, with every
literal added and under every strategy. -/
theorem refutes_included {c d : Ctx} (H : Included c d) : ∀ (n m : Nat) (s s' : Strategy)
    (ls ls' : List Lit), n ≤ m → (∀ l ∈ ls, l ∈ ls') → (under c s).refutes n ls = true →
      (under d s').refutes m ls' = true := by
  have key : ∀ {s s' : Strategy} {t t' : Bool} {lower lower' : List Lit → Bool} {ls ls' : List Lit},
      (t = true → t' = true) →
      (∀ m m', (∀ l ∈ m, l ∈ m') → lower m = true → lower' m' = true) → (∀ l ∈ ls, l ∈ ls') →
      ((under c s).close t lower ls).isNone = true →
      ((under d s').close t' lower' ls').isNone = true := by
    intro s s' t t' lower lower' ls ls' ht hlow hsub h
    cases h1 : ((under d s').close t' lower' ls').isNone with
    | true => rfl
    | false =>
      obtain ⟨M, hM⟩ := isNone_false h1
      obtain ⟨h2, h3⟩ := Decide.close_settled _ _ (Nat.lt_succ_self _) M hM
      obtain ⟨N, h4, _⟩ := close_within (s := s) H ht hlow h3 (c.room ls + 1) ls (Nat.lt_succ_self _)
        (fun l hl => h2 l (hsub l hl))
      rw [h4] at h
      cases h
  intro n
  induction n with
  | zero =>
    intro m s s' ls ls' _ hsub h
    cases m with
    | zero => exact key (t := false) (t' := false) (fun h => h) (fun _ _ _ h => h) hsub h
    | succ m => exact key (t := false) (t' := true) (fun h => by cases h) (fun _ _ _ h => by cases h) hsub h
  | succ n ih =>
    intro m s s' ls ls' hle hsub h
    cases m with
    | zero => exact absurd hle (Nat.not_succ_le_zero _)
    | succ m =>
      exact key (t := true) (t' := true) (fun h => h)
        (fun a b hab h1 => ih m s s' a b (Nat.le_of_succ_le_succ hle) hab h1) hsub h

theorem refutes_mono (H : DerTheorySetMonotone) (c : Ctx) : ∀ (n m : Nat) (s s' : Strategy)
    (ls ls' : List Lit), n ≤ m → (∀ l ∈ ls, l ∈ ls') → (under c s).refutes n ls = true →
      (under c s').refutes m ls' = true :=
  refutes_included (Included.self H c)

/-! ## The joins left undecided -/

theorem bool_eq {a b : Bool} (h : a = true → b = true) (h' : b = true → a = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem decided_eq (H : DerTheorySetMonotone) {c : Ctx} {s s' : Strategy} {ls ls' : List Lit}
    (h : ∀ l ∈ ls, l ∈ ls') (h' : ∀ l ∈ ls', l ∈ ls) (ch : Choice) :
    (under c s).decided ls ch = (under c s').decided ls' ch := by
  unfold Ctx.decided
  have h1 : (under c s).near ls ch = (under c s').near ls' ch :=
    bool_eq (near_mono (Included.self H c) h ch) (near_mono (Included.self H c) h' ch)
  have h2 : ch.cases.filter (fun w => !(under c s).contra ls w) =
      ch.cases.filter (fun w => !(under c s').contra ls' w) := by
    apply List.filter_congr
    intro w _
    rw [bool_eq (contra_mono (s := s) (s' := s') (Included.self H c) h w) (contra_mono (s := s') (s' := s) (Included.self H c) h' w)]
  rw [h1, h2]

theorem undecided_same (H : DerTheorySetMonotone) (HS : DerSolvedSetMonotone) (e : Elab)
    (s s' : Strategy) : e.undecided s = e.undecided s' := by
  unfold Elab.undecided
  rw [ctx_under HS e s s']
  have hself : e.ctx s = under (e.ctx s) s := rfl
  rw [hself]
  generalize e.ctx s = c
  have hlow : ∀ m m' : List Lit, (∀ l ∈ m, l ∈ m') → (fun _ => false : List Lit → Bool) m = true →
      (fun _ => false : List Lit → Bool) m' = true := fun _ _ _ h => h
  have hnone : ∀ s s' : Strategy, (under c s').close false (fun _ => false) e.st.lits = none →
      (under c s).close false (fun _ => false) e.st.lits = none := by
    intro s s' h
    cases h1 : (under c s).close false (fun _ => false) e.st.lits with
    | none => rfl
    | some M =>
      obtain ⟨h2, h3⟩ := Decide.close_settled _ _ (Nat.lt_succ_self _) M h1
      obtain ⟨N, h4, _⟩ := close_within (s := s') (t := false) (Included.self H c) (fun h => h) hlow h3
        (c.room e.st.lits + 1) e.st.lits (Nat.lt_succ_self _) h2
      rw [h] at h4
      cases h4
  rcases h1 : (under c s).close false (fun _ => false) e.st.lits with _ | M
  · rw [hnone s' s h1]
  · rcases h2 : (under c s').close false (fun _ => false) e.st.lits with _ | M'
    · rw [hnone s s' h2] at h1
      cases h1
    · have hsub : ∀ (s s' : Strategy) (M M' : List Lit),
          (under c s).close false (fun _ => false) e.st.lits = some M →
          (under c s').close false (fun _ => false) e.st.lits = some M' → ∀ l ∈ M, l ∈ M' := by
        intro s s' M M' h h'
        obtain ⟨h3, h4⟩ := Decide.close_settled _ _ (Nat.lt_succ_self _) M' h'
        obtain ⟨N, h5, h6⟩ := close_within (s := s) (t := false) (Included.self H c) (fun h => h) hlow h4
          (c.room e.st.lits + 1) e.st.lits (Nat.lt_succ_self _) h3
        rw [h] at h5
        cases h5
        exact h6
      dsimp only
      congr 1
      apply List.filter_congr
      intro ch _
      rw [decided_eq H (hsub s s' M M' h1 h2) (hsub s' s M' M h2 h1) ch]

end Kernel.Der.Order

namespace Kernel

open Der

/-- DER-1 step 4: more trials and more literals refute no less, under every
strategy. -/
theorem derTrialMonotone_of (H : DerTheorySetMonotone) (HS : DerSolvedSetMonotone) :
    DerTrialMonotone := by
  intro e s s' n m ls ls' hle hsub h
  rw [Der.Order.ctx_under HS e s s']
  exact Der.Order.refutes_mono H (e.ctx s) n m s s' ls ls' hle hsub h

/-- DER-1 step 4: the order of settling and of trials, and the theory step's
choices, do not change the outcome of a problem. -/
theorem derChoiceFree_of (H : DerTheorySetMonotone) (HS : DerSolvedSetMonotone) : DerChoiceFree := by
  intro s s' p _
  have hR : ∀ e : Elab, e.refuted s = e.refuted s' := fun e =>
    Der.Order.bool_eq
      (derTrialMonotone_of H HS e s s' _ _ _ _ (Nat.le_refl _) (fun _ h => h))
      (derTrialMonotone_of H HS e s' s _ _ _ _ (Nat.le_refl _) (fun _ h => h))
  have hU : ∀ e : Elab, e.undecided s = e.undecided s' := fun e => Der.Order.undecided_same H HS e s s'
  unfold derive
  simp only [hR, hU]

end Kernel
