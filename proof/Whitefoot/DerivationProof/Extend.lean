module

public import Whitefoot.DerivationProof.Setwise

/-!
# A set of literals kept with its solution

`Ctx.clash` solves the equalities of a set of literals from the first each
time it is asked. The decision asks it of one set with each case of each
source, so most of what it solves is the same equalities. `Held` keeps a set
with the solution of its equalities, and `Ctx.add` solves only what a case
adds, going on from that solution.

The theory step's verdict reads the solutions only through the valuations
they give (`tests_lift`), and going on from a solution gives the same
valuations as solving all the equalities together (`Exact`): it leaves each
equality and each link of the larger set zero, and gives every valuation that
makes them so. `add_spec` and `start_spec` say what the two functions give:
none exactly where `Ctx.clash` finds the literals contradictory, and else a
set with its exact solution.
-/

@[expose] public section


namespace Kernel.Der

open SolveProof (eqsOf)
open TheoryProof (fails)

/-- A set of literals not contradictory, the bound its atoms are below and its
solution's parameters are not, the solution, and the links it was solved
with. -/
structure Held where
  ls : List Lit
  base : Atom
  sol : Sol
  links : List Link

/-- The set with the solution found for it, unless there is none or a test of
the theory step fails. -/
def Ctx.holding (c : Ctx) (base : Atom) (ls : List Lit) (lk : List Link) : Option Sol → Option Held
  | none => none
  | some sol => if fails c.strat.theory sol (c.bounds ++ ls) = true then none else some ⟨ls, base, sol, lk⟩

/-- The bound a set is started with: above its atoms and those of every
literal the decision can add. -/
def Ctx.above (c : Ctx) (ls : List Lit) : Atom :=
  freshAbove (litAtoms (c.bounds ++ ls ++ c.gains) ++ readAtoms c.reads)

/-- A set of literals solved, or none where it is contradictory. -/
def Ctx.start (c : Ctx) (ls : List Lit) : Option Held :=
  c.holding (c.above ls) ls (links (c.bounds ++ ls) c.reads)
    (solveWork c.strat.theory ⟨[], c.above ls⟩ (eqsOf (c.bounds ++ ls)) (links (c.bounds ++ ls) c.reads))

/-- The literals of a case that a set does not hold. -/
def Held.lacks (p : Held) (w : List Lit) : List Lit := w.filter fun l => !p.ls.contains l

/-- The set with a case's literals, or none where they are contradictory with
it. Only what the case adds is solved. A case that names an atom the bound
is not above could name a parameter, so the set is then solved anew. -/
def Ctx.add (c : Ctx) (p : Held) (w : List Lit) : Option Held :=
  if (p.lacks w).all (fun l => l.atoms.all (fun a => decide (a < p.base))) = true then
    c.holding p.base (p.ls ++ p.lacks w) (p.links ++ sameLinks (p.lacks w) c.reads)
      (solveWork c.strat.theory p.sol (eqsOf (p.lacks w)) (p.links ++ sameLinks (p.lacks w) c.reads))
  else c.start (p.ls ++ p.lacks w)

namespace Extend

open SolveProof (Inv AtomsIn LinkIn eval_on apply_eval apply_var_eval eval_zero vals vals_init eq_atoms_in links_in
  links_mono sameLinks_mono mem_eqsOf run_some run_complete fresh_inv init_inv lt_freshAbove solve_eq)
open TheoryProof (Tests tests_lift theory_eq_true theory_none fails_iff mem_A_of_lit)

variable {reads : List Read} {A : List Atom} {L L' : List Lit} {S : (Atom → Int) → Prop}

/-- A nonempty set of valuations makes each equality of the literals true, and
each link whose differences vanish on the whole set one value. -/
structure Meets (reads : List Read) (L : List Lit) (S : (Atom → Int) → Prop) : Prop where
  any : ∃ v, S v
  zero : ∀ v, S v → ∀ e, Lit.eq e ∈ L → e.eval v = 0
  link : ∀ l ∈ links L reads, (∀ d ∈ l.diffs, ∀ v, S v → d.eval v = 0) → ∀ v, S v → l.eq.eval v = 0

theorem Meets.sub (hsub : ∀ l ∈ L, l ∈ L') (h : Meets reads L' S) : Meets reads L S :=
  ⟨h.any, fun v hv e he => h.zero v hv e (hsub _ he),
    fun l hl => h.link l (links_mono (List.Sublist.refl _) hsub hl)⟩

/-- A solution over the atoms `A` leaves the equalities and links of the
literals zero, and gives every valuation that makes them so. -/
structure Exact (reads : List Read) (A : List Atom) (L : List Lit) (sol : Sol) : Prop where
  inv : Inv A sol
  atoms : ∀ a ∈ litAtoms L ++ readAtoms reads, a ∈ A
  zero : ∀ e, Lit.eq e ∈ L → sol.apply e = 0
  link : ∀ l ∈ links L reads, (∀ d ∈ l.diffs, sol.apply d = 0) → sol.apply l.eq = 0
  all : ∀ S, Meets reads L S → ∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals sol t a

/-- The valuations an exact solution gives meet its literals. -/
theorem Exact.meets {sol : Sol} (h : Exact reads A L sol) :
    Meets reads L (fun v => ∃ t, ∀ a ∈ A, v a = vals sol t a) := by
  refine ⟨⟨vals sol (fun _ => 0), fun _ => 0, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro v hv e he
    obtain ⟨t, ht⟩ := hv
    have hin : AtomsIn A e := fun u hu => h.atoms _ (eq_atoms_in he (reads := reads) u hu)
    rw [eval_on hin ht, ← apply_eval, h.zero e he, eval_zero]
  · intro l hl hd v hv
    obtain ⟨t, ht⟩ := hv
    have hin : AtomsIn A l.eq := fun u hu => h.atoms _ ((links_in hl).1 u hu)
    have hz : ∀ d ∈ l.diffs, sol.apply d = 0 := fun d hdd => by
      apply (Affine.eval_eq_zero_iff (Sol.apply_normal sol d)).mp
      intro t'
      rw [apply_eval]
      exact hd d hdd (vals sol t') ⟨t', fun _ _ => rfl⟩
    rw [eval_on hin ht, ← apply_eval, h.link l hl hz, eval_zero]

/-- A run that goes on from a solution, over the equalities it leaves and
every link: none only where nothing meets the literals, and else an exact
solution. -/
theorem run_spec {ch : TheoryChoice} {sol : Sol} {eqs : List Affine} {lk : List Link} (hinv : Inv A sol)
    (hA : ∀ a ∈ litAtoms L ++ readAtoms reads, a ∈ A)
    (hsol : ∀ S, Meets reads L S → ∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals sol t a)
    (heq : ∀ e, Lit.eq e ∈ L → e ∈ eqs ∨ sol.apply e = 0) (heq' : ∀ e ∈ eqs, Lit.eq e ∈ L)
    (hlk : ∀ k, k ∈ lk ↔ k ∈ links L reads) :
    (solveWork ch sol eqs lk = none → ∀ S, ¬ Meets reads L S) ∧
      ∀ res, solveWork ch sol eqs lk = some res → Exact reads A L res := by
  have hE : ∀ e ∈ eqs, AtomsIn A e := fun e he u hu =>
    hA _ (eq_atoms_in (heq' e he) (reads := reads) u hu)
  have hL : ∀ l ∈ lk, LinkIn A l := fun l hl => by
    have h := links_in ((hlk l).1 hl)
    exact ⟨fun u hu => hA _ (h.1 u hu), fun d hd u hu => hA _ (h.2 d hd u hu)⟩
  have hC : ∀ S, Meets reads L S → ∃ res, solveWork ch sol eqs lk = some res ∧
      ∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals res t a := fun S hS =>
    run_complete A ch sol eqs lk S hS.any hinv hE hL (fun v hv e he => hS.zero v hv e (heq' e he))
      (fun l hl => hS.link l ((hlk l).1 hl)) (hsol S hS)
  constructor
  · intro h S hS
    obtain ⟨res, hr, _⟩ := hC S hS
    rw [h] at hr
    cases hr
  · intro res h
    obtain ⟨h1, h2, h3, h4⟩ := run_some A ch sol eqs lk res h hinv hE hL
    refine ⟨h1, hA, fun e he => ?_, fun l hl => h3 l ((hlk l).2 hl), fun S hS => ?_⟩
    · rcases heq e he with h5 | h5
      · exact h2 e h5
      · exact h4 e h5
    · obtain ⟨res', hr, h5⟩ := hC S hS
      rw [h] at hr
      cases hr
      exact h5

/-- Solving a whole set gives the same: none only where nothing meets it, and
else an exact solution over its own atoms. -/
theorem solve_run (ch : TheoryChoice) (reads : List Read) (L : List Lit) :
    (solve ch reads L = none → ∀ S, ¬ Meets reads L S) ∧
      ∀ res, solve ch reads L = some res → Exact reads (litAtoms L ++ readAtoms reads) L res := by
  rw [solve_eq]
  exact run_spec (init_inv _) (fun _ h => h) (fun _ _ v _ => ⟨v, fun a _ => by rw [vals_init]⟩)
    (fun _ he => Or.inl (mem_eqsOf.2 he)) (fun _ he => mem_eqsOf.1 he) (fun _ => Iff.rfl)

theorem theory_of_none {ch : TheoryChoice} (h : ∀ S, ¬ Meets reads L S) : theory ch reads L = true := by
  cases hs : solve ch reads L with
  | none => exact theory_none hs
  | some sol => exact absurd ((solve_run ch reads L).2 sol hs).meets (h _)

/-- The tests of an exact solution are the theory step's verdict. -/
theorem exact_verdict {ch : TheoryChoice} {sol : Sol} (h : Exact reads A L sol) :
    fails ch sol L = theory ch reads L := by
  cases hs : solve ch reads L with
  | none => exact absurd h.meets ((solve_run ch reads L).1 hs _)
  | some sol' =>
    have h' := (solve_run ch reads L).2 sol' hs
    have R : ∀ v, sol.gives A v → sol'.gives (litAtoms L ++ readAtoms reads) v := by
      intro v hv
      obtain ⟨t, ht⟩ := hv
      obtain ⟨t', ht'⟩ := h'.all _ h.meets v ⟨t, fun a ha => (ht a ha).trans (apply_var_eval sol a t)⟩
      exact ⟨t', fun a ha => (ht' a ha).trans (apply_var_eval sol' a t').symm⟩
    have R' : ∀ v, sol'.gives (litAtoms L ++ readAtoms reads) v →
        sol.gives (litAtoms L ++ readAtoms reads) v := by
      intro v hv
      obtain ⟨t, ht⟩ := hv
      obtain ⟨t', ht'⟩ := h.all _ h'.meets v ⟨t, fun a ha => (ht a ha).trans (apply_var_eval sol' a t)⟩
      exact ⟨t', fun a ha => (ht' a (h.atoms a ha)).trans (apply_var_eval sol a t').symm⟩
    have hA : ∀ l ∈ L, ∀ a ∈ l.atoms, a ∈ litAtoms L ++ readAtoms reads :=
      fun l hl a ha => mem_A_of_lit reads hl ha
    have h1 : Tests sol L → Tests sol' L := tests_lift R' hA (fun _ hl => hl)
    have h2 : Tests sol' L → Tests sol L := tests_lift R hA (fun _ hl => hl)
    exact Bool.eq_iff_iff.2
      ⟨fun hf => (theory_eq_true derFMDecidesRational hs).2 (h1 ((fails_iff derFMDecidesRational).1 hf)),
        fun hf => (fails_iff derFMDecidesRational).2 (h2 ((theory_eq_true derFMDecidesRational hs).1 hf))⟩

variable {c : Ctx} {p q : Held} {w ls : List Lit}

/-- A set kept with its exact solution and its links, not contradictory. -/
structure Good (c : Ctx) (p : Held) : Prop where
  solved : Exact c.reads (List.range p.base) (c.bounds ++ p.ls) p.sol
  links : ∀ k, k ∈ p.links ↔ k ∈ Der.links (c.bounds ++ p.ls) c.reads
  clash : c.clash p.ls = false

theorem holding_spec {base : Atom} {lk : List Link} {o : Option Sol}
    (hlk : ∀ k, k ∈ lk ↔ k ∈ links (c.bounds ++ ls) c.reads)
    (h0 : o = none → ∀ S, ¬ Meets c.reads (c.bounds ++ ls) S)
    (h1 : ∀ s, o = some s → Exact c.reads (List.range base) (c.bounds ++ ls) s) :
    (c.holding base ls lk o = none → c.clash ls = true) ∧
      ∀ q, c.holding base ls lk o = some q → Good c q ∧ q.ls = ls := by
  cases o with
  | none => exact ⟨fun _ => theory_of_none (h0 rfl), fun _ h => by cases h⟩
  | some s =>
    have hv : fails c.strat.theory s (c.bounds ++ ls) = c.clash ls := exact_verdict (h1 s rfl)
    have e : c.holding base ls lk (some s) = if c.clash ls = true then none else some ⟨ls, base, s, lk⟩ := by
      rw [← hv]
      rfl
    by_cases hc : c.clash ls = true
    · rw [ite_eq_left hc] at e
      rw [e]
      exact ⟨fun _ => hc, fun _ h => by cases h⟩
    · rw [ite_eq_right hc] at e
      rw [e]
      refine ⟨fun h => (by cases h), fun q h => ?_⟩
      cases h
      exact ⟨⟨h1 s rfl, hlk, Bool.eq_false_iff.2 hc⟩, rfl⟩

theorem mem_litAtoms {a : Atom} : a ∈ litAtoms L ↔ ∃ l ∈ L, a ∈ l.atoms := by
  unfold litAtoms
  exact List.mem_flatMap

/-- What starting a set gives. -/
theorem start_spec (c : Ctx) (ls : List Lit) :
    (c.start ls = none → c.clash ls = true) ∧ ∀ q, c.start ls = some q → Good c q ∧ q.ls = ls := by
  have hlt : ∀ a ∈ List.range (c.above ls), a < c.above ls := fun a ha => List.mem_range.1 ha
  have hA : ∀ a ∈ litAtoms (c.bounds ++ ls) ++ readAtoms c.reads, a ∈ List.range (c.above ls) := by
    intro a ha
    refine List.mem_range.2 (lt_freshAbove ?_)
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨l, hl, h1⟩ := mem_litAtoms.1 h
      exact List.mem_append_left _ (mem_litAtoms.2 ⟨l, List.mem_append_left _ hl, h1⟩)
    · exact List.mem_append_right _ h
  have h := run_spec (ch := c.strat.theory) (fresh_inv hlt) hA (fun _ _ v _ => ⟨v, fun a _ => by rw [vals_init]⟩)
    (fun _ he => Or.inl (mem_eqsOf.2 he)) (fun _ he => mem_eqsOf.1 he) (fun _ => Iff.rfl)
  exact holding_spec (fun _ => Iff.rfl) h.1 h.2

theorem lacks_sub (p : Held) (w : List Lit) : ∀ l ∈ p.lacks w, l ∈ w :=
  fun _ hl => (List.mem_filter.1 hl).1

theorem held_or_lacks (p : Held) {l : Lit} (hl : l ∈ w) : l ∈ p.ls ++ p.lacks w := by
  cases h : p.ls.contains l with
  | true => exact List.mem_append_left _ (List.contains_iff_mem.1 h)
  | false =>
    refine List.mem_append_right _ (List.mem_filter.2 ⟨hl, ?_⟩)
    show (!p.ls.contains l) = true
    rw [h]
    rfl

/-- Going on from a set's solution over what a case adds. -/
theorem add_run (hp : Good c p)
    (hb : (p.lacks w).all (fun l => l.atoms.all (fun a => decide (a < p.base))) = true) :
    (c.add p w = none → c.clash (p.ls ++ p.lacks w) = true) ∧
      ∀ q, c.add p w = some q → Good c q ∧ q.ls = p.ls ++ p.lacks w := by
  have split : ∀ {l : Lit}, l ∈ c.bounds ++ (p.ls ++ p.lacks w) → l ∈ c.bounds ++ p.ls ∨ l ∈ p.lacks w := by
    intro l hl
    rw [← List.append_assoc] at hl
    exact List.mem_append.1 hl
  have old : ∀ l ∈ c.bounds ++ p.ls, l ∈ c.bounds ++ (p.ls ++ p.lacks w) := by
    intro l hl
    rw [← List.append_assoc]
    exact List.mem_append_left _ hl
  have new : ∀ l ∈ p.lacks w, l ∈ c.bounds ++ (p.ls ++ p.lacks w) := by
    intro l hl
    rw [← List.append_assoc]
    exact List.mem_append_right _ hl
  have hA : ∀ a ∈ litAtoms (c.bounds ++ (p.ls ++ p.lacks w)) ++ readAtoms c.reads, a ∈ List.range p.base := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨l, hl, h1⟩ := mem_litAtoms.1 h
      rcases split hl with h2 | h2
      · exact hp.solved.atoms a (List.mem_append_left _ (mem_litAtoms.2 ⟨l, h2, h1⟩))
      · have h3 : l.atoms.all (fun a => decide (a < p.base)) = true := List.all_eq_true.1 hb l h2
        have h4 : decide (a < p.base) = true := List.all_eq_true.1 h3 a h1
        exact List.mem_range.2 (of_decide_eq_true h4)
    · exact hp.solved.atoms a (List.mem_append_right _ h)
  have hlk : ∀ k, k ∈ p.links ++ sameLinks (p.lacks w) c.reads ↔
      k ∈ links (c.bounds ++ (p.ls ++ p.lacks w)) c.reads := by
    intro k
    constructor
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact links_mono (List.Sublist.refl _) old ((hp.links k).1 h)
      · exact List.mem_append_right _ (sameLinks_mono new (fun _ hr => hr) h)
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ ((hp.links k).2 (List.mem_append_left _ h))
      · unfold sameLinks at h
        obtain ⟨l, hl, h1⟩ := List.mem_flatMap.1 h
        rcases split hl with h2 | h2
        · refine List.mem_append_left _ ((hp.links k).2 (List.mem_append_right _ ?_))
          unfold sameLinks
          exact List.mem_flatMap.2 ⟨l, h2, h1⟩
        · refine List.mem_append_right _ ?_
          unfold sameLinks
          exact List.mem_flatMap.2 ⟨l, h2, h1⟩
  have h := run_spec (ch := c.strat.theory) (eqs := eqsOf (p.lacks w)) hp.solved.inv hA
    (fun S hS => hp.solved.all S (hS.sub old))
    (fun e he => (split he).elim (fun h => Or.inr (hp.solved.zero e h)) (fun h => Or.inl (mem_eqsOf.2 h)))
    (fun e he => new _ (mem_eqsOf.1 he)) hlk
  have e : c.add p w = c.holding p.base (p.ls ++ p.lacks w) (p.links ++ sameLinks (p.lacks w) c.reads)
      (solveWork c.strat.theory p.sol (eqsOf (p.lacks w)) (p.links ++ sameLinks (p.lacks w) c.reads)) := ite_eq_left hb
  rw [e]
  exact holding_spec hlk h.1 h.2

/-- What adding a case gives where the case is not contradictory. -/
structure Added (c : Ctx) (p : Held) (w : List Lit) (q : Held) : Prop where
  good : Good c q
  old : ∀ l ∈ p.ls, l ∈ q.ls
  new : ∀ l ∈ w, l ∈ q.ls
  only : ∀ l ∈ q.ls, l ∈ p.ls ++ w

/-- Adding a case gives none exactly where the theory step finds it
contradictory with the set. -/
theorem add_spec (hp : Good c p) (w : List Lit) :
    (c.add p w = none → c.contra p.ls w = true) ∧ ∀ q, c.add p w = some q → Added c p w q := by
  have h : (c.add p w = none → c.clash (p.ls ++ p.lacks w) = true) ∧
      ∀ q, c.add p w = some q → Good c q ∧ q.ls = p.ls ++ p.lacks w := by
    by_cases hb : (p.lacks w).all (fun l => l.atoms.all (fun a => decide (a < p.base))) = true
    · exact add_run hp hb
    · have e : c.add p w = c.start (p.ls ++ p.lacks w) := ite_eq_right hb
      rw [e]
      exact start_spec c _
  have hsub : ∀ l ∈ p.ls ++ p.lacks w, l ∈ p.ls ++ w := by
    intro l hl
    rcases List.mem_append.1 hl with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (lacks_sub p w l h1)
  refine ⟨fun hn => ?_, fun q hq => ?_⟩
  · refine derTheorySetMonotone _ _ _ _ _ (fun l hl => ?_) (h.1 hn)
    rcases List.mem_append.1 hl with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (hsub l h1)
  · obtain ⟨h1, h2⟩ := h.2 q hq
    refine ⟨h1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · rw [h2]
      exact List.mem_append_left _ hl
    · rw [h2]
      exact held_or_lacks p hl
    · rw [h2] at hl
      exact hsub l hl

end Extend

end Kernel.Der
