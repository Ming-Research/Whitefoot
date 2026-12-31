module

public import Whitefoot.DerivationProof.Compose

/-!
# The decision evaluated with fewer trials

`Ctx.refutes` tries every case of every item at each level, also where the
problem is not refuted, so a problem with ten items costs hundreds of
settlings at level two. `Ctx.tries` gives the same answer (`tries_eq`) from
two facts of the decision:

- What a level refutes, each higher one does (`Order.refutes_mono`), so the
  levels are asked from the lowest.
- A set that already holds one case of everything that could add a literal is
  refuted at no level (`complete_open`). `Ctx.fill` looks for such a set, a
  case of one source after another, and `Ctx.complete` checks what it finds,
  so nothing rests on how it looks. Where it finds none, the trials decide.

`provedBy` is what the state's derivation asks. Compiled code evaluates
`provedFast` in its place, by the equation `provedBy_eq_fast`; the kernel and
every statement read DER-1's own decision.
-/

@[expose] public section


namespace Kernel.Der

/-- Whether a set holds each literal of a case and the negation of none. -/
def holdsCase (M w : List Lit) : Bool := w.all fun l => M.contains l && !M.contains l.neg

/-- Whether a set already holds a case a source leaves it, or for a fact under
a condition that the condition is not entailed. -/
def Ctx.kept (c : Ctx) (M : List Lit) : Source → Bool
  | .prem q => holdsCase M [q] || (M.contains q.neg && (failing q).any (holdsCase M))
  | .fact i => M.contains i.concl || !((i.cond ++ i.prem).all (c.entails M))
  | .concl l => M.contains l
  | .cases cs => cs.any (holdsCase M)
  | .trial cs => cs.any (holdsCase M)

/-- Whether a set is not contradictory and holds a case of every source. -/
def Ctx.complete (c : Ctx) (M : List Lit) : Bool := !c.clash M && (c.sources true M).all (c.kept M)

/-- The cases that would make a set hold one of a source. -/
def Ctx.offers (M : List Lit) : Source → List (List Lit)
  | .prem q => if M.contains q.neg then failing q else [[q], [q.neg]]
  | .fact i => [[i.concl]]
  | .concl l => [[l]]
  | .cases cs => cs
  | .trial cs => cs

/-- Looks for a complete set above one of the sets listed, depth first, within
a number of steps. -/
def Ctx.fill (c : Ctx) : Nat → List (List Lit) → Option (List Lit)
  | 0, _ => none
  | _, [] => none
  | n + 1, M :: todo =>
    match (c.sources true M).find? (fun s => !c.kept M s) with
    | none => some M
    | some src =>
      c.fill n (((Ctx.offers M src).filter (fun w => !c.contra M w)).map
        (fun w => M ++ w.filter (fun l => !M.contains l)) ++ todo)

/-- Whether a complete set above the literals is found. -/
def Ctx.completes (c : Ctx) (ls : List Lit) : Bool :=
  match c.close false (fun _ => false) ls with
  | none => false
  | some N =>
    match c.fill 200 [N] with
    | none => false
    | some M => ls.all (fun l => M.contains l) && c.complete M

/-- `Ctx.refutes`, the levels asked from the lowest and the trials left out
where a complete set is found. -/
def Ctx.tries (c : Ctx) : Nat → List Lit → Bool
  | 0, ls => c.refutes 0 ls
  | n + 1, ls => c.tries n ls || (!c.completes ls && (c.close true (c.tries n) ls).isNone)

namespace Evaluate

open Decide (close_step next_some)

variable {c : Ctx} {M w : List Lit}

theorem holdsCase_sub (h : holdsCase M w = true) : ∀ l ∈ w, l ∈ M := by
  intro l hl
  have h1 : (M.contains l && !M.contains l.neg) = true := List.all_eq_true.1 h l hl
  rw [Bool.and_eq_true] at h1
  exact List.contains_iff_mem.1 h1.1

/-- A case a set holds is not contradictory with it. -/
theorem holdsCase_contra (hcl : c.clash M = false) (h : holdsCase M w = true) : c.contra M w = false := by
  unfold Ctx.contra
  cases h3 : c.clash (M ++ w) with
  | false => rfl
  | true =>
    have h4 : c.clash M = true := Order.clash_mono (c := c) (s := c.strat) (s' := c.strat)
      derTheorySetMonotone (Decide.sub_append (fun _ hl => hl) (holdsCase_sub h)) h3
    rw [hcl] at h4
    cases h4

/-- Cases left that include one the set holds change nothing. -/
theorem changes_false {left : List (List Lit)} (hw : w ∈ left) (h : ∀ l ∈ w, l ∈ M) :
    c.changes M left = false := by
  cases left with
  | nil => exact absurd hw List.not_mem_nil
  | cons x rest =>
    cases rest with
    | nil =>
      have hx : w = x := List.mem_singleton.1 hw
      subst hx
      have h1 : w.all (fun l => M.contains l) = true :=
        List.all_eq_true.2 fun l hl => List.contains_iff_mem.2 (h l hl)
      show (w.all (fun l => c.gains.contains l) && !w.all (fun l => M.contains l)) = false
      rw [h1, Bool.not_true, Bool.and_false]
    | cons y zs => rfl

theorem kept_unchanged (hcl : c.clash M = false) {lower : List Lit → Bool}
    (hlow : ∀ m, (∀ l ∈ m, l ∈ M) → lower m = false) {src : Source} (h : c.kept M src = true) :
    c.changes M (c.left lower M src) = false := by
  have hone : ∀ {l : Lit}, M.contains l = true → ∀ m ∈ [l], m ∈ M := by
    intro l hl m hm
    rw [List.mem_singleton.1 hm]
    exact List.contains_iff_mem.1 hl
  cases src with
  | prem q =>
    have h' : (holdsCase M [q] || (M.contains q.neg && (failing q).any (holdsCase M))) = true := h
    rcases Bool.or_eq_true_iff.1 h' with h1 | h1
    · refine changes_false (w := [q]) ?_ (holdsCase_sub h1)
      have hc := holdsCase_contra hcl h1
      simp only [Ctx.left, hc, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_singleton.2 rfl)
    · rw [Bool.and_eq_true] at h1
      refine changes_false (w := [q.neg]) ?_ (hone h1.1)
      obtain ⟨v, hv, h2⟩ := List.any_eq_true.1 h1.2
      have he : c.entails M q = false := by
        cases h3 : c.entails M q with
        | false => rfl
        | true =>
          have h4 := List.all_eq_true.1 h3 v hv
          rw [holdsCase_contra hcl h2] at h4
          cases h4
      simp only [Ctx.left, he, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | fact i =>
    have h' : (M.contains i.concl || !((i.cond ++ i.prem).all (c.entails M))) = true := h
    rcases Bool.or_eq_true_iff.1 h' with h1 | h1
    · exact changes_false (w := [i.concl]) List.mem_cons_self (hone h1)
    · have h2 : (i.cond ++ i.prem).all (c.entails M) = false := by
        cases h3 : (i.cond ++ i.prem).all (c.entails M) with
        | false => rfl
        | true =>
          rw [h3] at h1
          exact absurd h1 (by decide)
      simp only [Ctx.left, h2, Bool.false_eq_true, ↓reduceIte]
      rfl
  | concl l => exact changes_false (w := [l]) (List.mem_singleton.2 rfl) (hone h)
  | cases cs =>
    obtain ⟨v, hv, h1⟩ := List.any_eq_true.1 (show cs.any (holdsCase M) = true from h)
    refine changes_false (w := v) (List.mem_filter.2 ⟨hv, ?_⟩) (holdsCase_sub h1)
    show (!c.contra M v) = true
    rw [holdsCase_contra hcl h1]
    rfl
  | trial cs =>
    obtain ⟨v, hv, h1⟩ := List.any_eq_true.1 (show cs.any (holdsCase M) = true from h)
    refine changes_false (w := v) (List.mem_filter.2 ⟨hv, ?_⟩) (holdsCase_sub h1)
    show (!lower (M ++ v)) = true
    rw [hlow _ (Decide.sub_append (fun _ hl => hl) (holdsCase_sub h1))]
    rfl

/-- Settling adds nothing to a complete set. -/
theorem complete_close (h : c.complete M = true) (t : Bool) {lower : List Lit → Bool}
    (hlow : ∀ m, (∀ l ∈ m, l ∈ M) → lower m = false) : c.close t lower M = some M := by
  unfold Ctx.complete at h
  rw [Bool.and_eq_true] at h
  have hcl : c.clash M = false := by
    cases h1 : c.clash M with
    | false => rfl
    | true =>
      rw [h1] at h
      exact absurd h.1 (by decide)
  have hno : ∀ left, c.next t lower M ≠ some left := by
    intro left hx
    obtain ⟨src, hs, h1, hch⟩ := next_some hx
    have hs' : src ∈ c.sources true M := Order.sources_mono (c := c) (s := c.strat) (s' := c.strat)
      derTheorySetMonotone (fun _ hl => hl) (t := t) (t' := true) (fun _ => rfl) src hs
    have h2 := kept_unchanged hcl hlow (List.all_eq_true.1 h.2 src hs')
    rw [h1, hch] at h2
    cases h2
  rcases close_step c t lower M with
    ⟨h1, _⟩ | ⟨_, ⟨_, e⟩ | ⟨hx, _⟩ | ⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩⟩
  · rw [hcl] at h1
    cases h1
  · exact e
  · exact absurd hx (hno _)
  · exact absurd hx (hno _)
  · exact absurd hx (hno _)

/-- No level refutes a complete set. -/
theorem complete_open (h : c.complete M = true) : ∀ n, c.refutes n M = false
  | 0 => by
    show (c.close false (fun _ => false) M).isNone = false
    rw [complete_close h false fun _ _ => rfl]
    rfl
  | n + 1 => by
    have hlow : ∀ m, (∀ l ∈ m, l ∈ M) → c.refutes n m = false := by
      intro m hm
      cases h1 : c.refutes n m with
      | false => rfl
      | true =>
        have h2 : c.refutes n M = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat m M
          (Nat.le_refl _) hm h1
        rw [complete_open h n] at h2
        cases h2
    show (c.close true (c.refutes n) M).isNone = false
    rw [complete_close h true hlow]
    rfl

theorem completes_open {ls : List Lit} (h : c.completes ls = true) (n : Nat) : c.refutes n ls = false := by
  unfold Ctx.completes at h
  split at h
  · cases h
  · split at h
    · cases h
    · next N _ =>
      rw [Bool.and_eq_true] at h
      cases h1 : c.refutes n ls with
      | false => rfl
      | true =>
        have h2 := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat ls N (Nat.le_refl _)
          (fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 h.1 l hl)) h1
        have h3 : c.refutes n N = true := h2
        rw [complete_open h.2 n] at h3
        cases h3

/-- The evaluation is the decision. -/
theorem tries_eq (c : Ctx) : ∀ n, c.tries n = c.refutes n
  | 0 => funext fun _ => rfl
  | n + 1 => by
    funext ls
    show (c.tries n ls || (!c.completes ls && (c.close true (c.tries n) ls).isNone)) = c.refutes (n + 1) ls
    rw [tries_eq c n]
    show (c.refutes n ls || (!c.completes ls && c.refutes (n + 1) ls)) = c.refutes (n + 1) ls
    cases h1 : c.refutes n ls with
    | true =>
      have h2 : c.refutes (n + 1) ls = true := Order.refutes_mono derTheorySetMonotone c n (n + 1)
        c.strat c.strat ls ls (Nat.le_succ n) (fun _ hl => hl) h1
      rw [h2]
      rfl
    | false =>
      cases h2 : c.completes ls with
      | true =>
        rw [completes_open h2 (n + 1)]
        rfl
      | false => cases c.refutes (n + 1) ls <;> rfl

end Evaluate

/-- Whether the derivation, each order its first, proves a problem. -/
def provedBy (p : Problem) : Bool := decide (deriveCanon p = .proved)

theorem proved_of_provedBy {p : Problem} (h : provedBy p = true) : deriveCanon p = .proved := by
  unfold provedBy at h
  exact of_decide_eq_true h

/-- In a problem with instances, eliminating an atom shared by several
operations first can multiply their inequalities together. Estimate the
neighbours of each parameter once, after solving the initial equalities.
Prefer a parameter with few remaining neighbours. This only orders the
choices of DER-1. Every trial still solves its own equalities and eliminates
all its parameters. -/
def Elab.sparseOrder (e : Elab) : Strategy := Id.run do
  if e.st.insts.isEmpty then return Strategy.canon
  let ch := { TheoryChoice.first with pivot := TheoryChoice.last.pivot }
  let some sol := solve ch e.st.reads (e.st.bounds ++ e.st.lits) | return Strategy.canon
  let groups := dedup (e.st.allLits.filterMap fun
    | .le r => some (sol.apply r).atoms
    | _ => none)
  let neighbours := (dedup groups.flatten).map fun x =>
    (x, dedup ((groups.filter (·.contains x)).flatten))
  let pick := fun (xs : List Atom) =>
    let cost := fun (x : Atom) => ((neighbours.lookup x).getD []).countP xs.contains
    let best := xs.zipIdx.foldl (fun (best : Nat × Nat) (x, i) =>
      let n := cost x
      if n <= best.1 then (n, i) else best) (xs.length + 1, 0)
    best.2
  return { Strategy.canon with theory := { ch with elim := pick } }

/-- The same trials in the sparse order. Trial monotonicity in both
directions applies even before checking the problem's formation. -/
theorem Elab.sparse_trials (e : Elab) :
    (e.ctx e.sparseOrder).tries trialLevels e.st.lits = e.refuted Strategy.canon := by
  rw [Evaluate.tries_eq]
  exact Order.bool_eq
    (derTrialMonotone e e.sparseOrder Strategy.canon _ _ _ _ (Nat.le_refl _) (fun _ h => h))
    (derTrialMonotone e Strategy.canon e.sparseOrder _ _ _ _ (Nat.le_refl _) (fun _ h => h))

/-- `provedBy`, evaluated by `Ctx.tries` and without asking whether the
obligation is refuted. -/
def provedFast (p : Problem) : Bool :=
  let e := elaborate p .negated
  e.ceiling.isNone && (e.ctx e.sparseOrder).tries trialLevels e.st.lits

@[csimp] theorem provedBy_eq_fast : @provedBy = @provedFast := by
  funext p
  have ht := (elaborate p .negated).sparse_trials
  unfold provedBy provedFast
  dsimp only
  rw [ht]
  cases hc : (elaborate p .negated).ceiling with
  | some w =>
    have hd : deriveCanon p ≠ .proved := by simp [deriveCanon, derive, hc]
    rw [decide_eq_false hd]
    rfl
  | none =>
    cases hr : (elaborate p .negated).refuted Strategy.canon with
    | true =>
      have hd : deriveCanon p = .proved := by simp [deriveCanon, derive, hc, hr]
      rw [decide_eq_true hd]
      rfl
    | false =>
      have hd : deriveCanon p ≠ .proved := by
        intro h
        have h1 := ComposeProof.derive_proved h
        rw [hr] at h1
        cases h1
      rw [decide_eq_false hd]
      rfl

end Kernel.Der
