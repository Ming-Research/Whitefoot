module

public import Whitefoot.DerivationProof.Compose

/-!
# The decision evaluated with fewer trials

`Ctx.refutes` tries every case of every item at each level and each time a
literal is added, so an open problem with forty items costs thousands of
settlings at level two. `Ctx.tries` gives the same answer (`tries_eq`) from
four facts of the decision:

- A source that leaves two cases adds nothing, so `Ctx.settle` asks for no
  third survivor (`firstTwo_eq`).
- A source of which the set already holds a case adds nothing, unless a trial
  refutes the set itself. Where no other source changes a set, no level up to
  the one asked refutes it (`unheld_settled`), so `Ctx.settle` skips such a
  source, trials among them.
- What a source leaves at a level it leaves, or less, at each higher one, so
  a level goes on from the literals the level below settled
  (`refutes_of_one`), and what a level refutes each higher one does.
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
  match c.fill 200 [ls] with
  | none => false
  | some M => ls.all (fun l => M.contains l) && c.complete M

/-- Whether a set already holds a case of a source, read off the literals
alone. -/
def Source.heldIn (M : List Lit) : Source → Bool
  | .prem q => holdsCase M [q] || (M.contains q.neg && (failing q).any (holdsCase M))
  | .fact i => M.contains i.concl
  | .concl l => M.contains l
  | .cases cs => cs.any (holdsCase M)
  | .trial cs => cs.any (holdsCase M)

/-- The first `n` elements that pass, none asked after them. -/
def surviving {α : Type} (p : α → Bool) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => if p x then x :: surviving p n xs else surviving p (n + 1) xs
termination_by structural _ xs => xs

/-- The first two cases a source leaves. -/
def Ctx.firstTwo (c : Ctx) (lower : List Lit → Bool) (ls : List Lit) : Source → List (List Lit)
  | .cases cs => surviving (fun w => !c.contra ls w) 2 cs
  | .trial cs => surviving (fun w => !lower (ls ++ w)) 2 cs
  | src => (c.left lower ls src).take 2

/-- `Ctx.next` over the sources of which the set holds no case. -/
def Ctx.pending (c : Ctx) (trying : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    Option (List (List Lit)) :=
  firstOf (c.firstTwo lower ls) (c.changes ls) ((c.sources trying ls).filter (fun s => !s.heldIn ls))

/-- `Ctx.close` by the sources of which the set holds no case. -/
def Ctx.settle (c : Ctx) (trying : Bool) (lower : List Lit → Bool) (ls : List Lit) : Option (List Lit) :=
  if c.clash ls = true then none
  else
    match c.pending trying lower ls with
    | none => some ls
    | some [] => none
    | some (w :: _) =>
      if _h : c.room (ls ++ w) < c.room ls then c.settle trying lower (ls ++ w) else some ls
termination_by c.room ls

/-- `Ctx.refutes`, none where the level refutes the literals and else a set
the level does not refute, reached from them by what the levels add. Each
level goes on from the set of the one below, unless a complete set is found
above that. -/
def Ctx.tries (c : Ctx) : Nat → List Lit → Option (List Lit)
  | 0, ls => c.settle false (fun _ => false) ls
  | n + 1, ls =>
    match c.tries n ls with
    | none => none
    | some N => if c.completes N = true then some N else c.settle true (fun w => (c.tries n w).isNone) N

namespace Evaluate

open Decide (Settled changes_true close_step firstOf_none firstOf_some next_some)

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

/-- A set nothing changes settles to itself. -/
theorem close_of_settled {t : Bool} {lower : List Lit → Bool} (h : Settled c t lower M) :
    c.close t lower M = some M := by
  have hno : ∀ left, c.next t lower M ≠ some left := by
    intro left hx
    obtain ⟨src, hs, h1, hch⟩ := next_some hx
    have h2 := h.still src hs
    rw [h1, hch] at h2
    cases h2
  rcases close_step c t lower M with
    ⟨h1, _⟩ | ⟨_, ⟨_, e⟩ | ⟨hx, _⟩ | ⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩⟩
  · rw [h.clash] at h1
    cases h1
  · exact e
  · exact absurd hx (hno _)
  · exact absurd hx (hno _)
  · exact absurd hx (hno _)

/-! ## A level and the ones above it -/

/-- Whether a level makes trials. -/
def trying : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- What the trials of a level ask of the level below. -/
def below (c : Ctx) : Nat → List Lit → Bool
  | 0 => fun _ => false
  | n + 1 => c.refutes n

theorem refutes_at (c : Ctx) (n : Nat) (ls : List Lit) :
    c.refutes n ls = (c.close (trying n) (below c n) ls).isNone := by
  cases n <;> rfl

variable {n m : Nat} {ls : List Lit} {src : Source}

theorem trying_mono (h : n ≤ m) (ht : trying n = true) : trying m = true := by
  cases n with
  | zero => cases ht
  | succ n =>
    cases m with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ m => rfl

theorem below_mono (h : n ≤ m) {a b : List Lit} (hab : ∀ l ∈ a, l ∈ b) (ha : below c n a = true) :
    below c m b = true := by
  cases n with
  | zero => cases ha
  | succ n =>
    cases m with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ m =>
      exact Order.refutes_mono derTheorySetMonotone c n m c.strat c.strat a b (Nat.le_of_succ_le_succ h) hab ha

theorem sources_above (h : n ≤ m) (hls : ∀ l ∈ ls, l ∈ M) (hs : src ∈ c.sources (trying n) ls) :
    src ∈ c.sources (trying m) M :=
  Order.sources_mono (c := c) (s := c.strat) (s' := c.strat) derTheorySetMonotone hls (trying_mono h) src hs

theorem left_above (h : n ≤ m) (hls : ∀ l ∈ ls, l ∈ M) (src : Source) :
    Order.Fewer (c.left (below c m) M src) (c.left (below c n) ls src) :=
  Order.left_fewer (c := c) (d := c) (s := c.strat) (s' := c.strat)
    (Order.Included.self derTheorySetMonotone c) hls (fun _ _ hab ha => below_mono h hab ha) src

/-- No level refutes a set that it leaves settled. -/
theorem refutes_settled (h : Settled c (trying m) (below c m) M) : c.refutes m M = false := by
  rw [refutes_at, close_of_settled h]
  rfl

/-- A set a level does not refute lies in one that it leaves settled. -/
theorem settled_above (h : c.refutes m ls = false) :
    ∃ M, (∀ l ∈ ls, l ∈ M) ∧ Settled c (trying m) (below c m) M := by
  rw [refutes_at] at h
  obtain ⟨M, hM⟩ := Order.isNone_false h
  exact ⟨M, Decide.close_settled _ _ (Nat.lt_succ_self _) M hM⟩

/-- What a source leaves at a level, a settled set of a higher one that has
the literals holds. -/
theorem settled_holds (h : n ≤ m) (hls : ∀ l ∈ ls, l ∈ M) (hM : Settled c (trying m) (below c m) M)
    (hs : src ∈ c.sources (trying n) ls) :
    c.left (below c n) ls src ≠ [] ∧
      ∀ w, c.left (below c n) ls src = [w] → (∀ l ∈ w, l ∈ c.gains) → ∀ l ∈ w, l ∈ M := by
  have hf := left_above (c := c) h hls src
  obtain ⟨h1, h2⟩ := hM.keeps (sources_above h hls hs)
  constructor
  · intro h3
    rw [h3] at hf
    exact h1 (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hf.len))
  · intro w h3 hu
    rw [h3] at hf
    rcases hl : c.left (below c m) M src with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · exact absurd hl h1
    · have hx : x = w := List.mem_singleton.1 (hf.sub x (by rw [hl]; exact List.mem_cons_self))
      rw [hx] at hl
      exact h2 w hl hu
    · have h4 := hf.len
      rw [hl] at h4
      simp at h4

/-- Where a source leaves no case at a level, no higher one leaves the set
open. -/
theorem refutes_of_none (h : n ≤ m) (hs : src ∈ c.sources (trying n) ls)
    (hl : c.left (below c n) ls src = []) : c.refutes m ls = true := by
  cases h1 : c.refutes m ls with
  | true => rfl
  | false =>
    obtain ⟨M, hls, hM⟩ := settled_above h1
    exact absurd hl (settled_holds h hls hM hs).1

/-- The one case a source leaves at a level can be added before a higher one
is asked. -/
theorem refutes_of_one (h : n ≤ m) (hs : src ∈ c.sources (trying n) ls)
    (hl : c.left (below c n) ls src = [w]) (hu : ∀ l ∈ w, l ∈ c.gains)
    (hr : c.refutes m (ls ++ w) = true) : c.refutes m ls = true := by
  cases h1 : c.refutes m ls with
  | true => rfl
  | false =>
    obtain ⟨M, hls, hM⟩ := settled_above h1
    have hw := (settled_holds h hls hM hs).2 w hl hu
    have h2 : c.refutes m M = true := Order.refutes_mono derTheorySetMonotone c m m c.strat c.strat
      (ls ++ w) M (Nat.le_refl _) (Decide.sub_append hls hw) hr
    rw [refutes_settled hM] at h2
    cases h2

/-- A source that changes nothing at a level changes nothing at a lower one,
which leaves it no fewer cases. -/
theorem unchanged_below (h : n ≤ m) (hc : c.changes M (c.left (below c m) M src) = false) :
    c.changes M (c.left (below c n) M src) = false := by
  cases h1 : c.changes M (c.left (below c n) M src) with
  | false => rfl
  | true =>
    have hf := left_above (c := c) (M := M) (ls := M) h (fun _ hl => hl) src
    rcases hl : c.left (below c m) M src with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · rw [hl] at hc
      exact absurd (show true = false from hc) (by decide)
    · have hx := hf.sub x (by rw [hl]; exact List.mem_cons_self)
      rcases changes_true h1 with h2 | ⟨w, h2, _⟩
      · rw [h2] at hx
        cases hx
      · rw [h2] at hx
        rw [hl, List.mem_singleton.1 hx, ← h2, h1] at hc
        cases hc
    · have h3 := hf.len
      rcases changes_true h1 with h2 | ⟨w, h2, _⟩
      · rw [hl, h2] at h3
        simp at h3
      · rw [hl, h2] at h3
        simp at h3

theorem kept_of_held (h : src.heldIn M = true) : c.kept M src = true := by
  cases src with
  | fact i =>
    show (M.contains i.concl || !((i.cond ++ i.prem).all (c.entails M))) = true
    rw [show M.contains i.concl = true from h, Bool.true_or]
  | prem q => exact h
  | concl l => exact h
  | cases cs => exact h
  | trial cs => exact h

/-- A set is settled where every source of which it holds no case changes
nothing. A trial of a held case could change it only by refuting the set at
the level below, which the same holds of. -/
theorem unheld_settled : ∀ (n : Nat) {M : List Lit}, c.clash M = false →
    (∀ src ∈ c.sources (trying n) M, src.heldIn M = false →
      c.changes M (c.left (below c n) M src) = false) → Settled c (trying n) (below c n) M
  | 0, M, hc, h => by
    refine ⟨hc, fun src hs => ?_⟩
    cases hk : src.heldIn M with
    | false => exact h src hs hk
    | true => exact kept_unchanged hc (fun _ _ => rfl) (kept_of_held hk)
  | n + 1, M, hc, h => by
    have h0 : c.refutes n M = false := refutes_settled (unheld_settled n hc fun src hs hk =>
      unchanged_below (Nat.le_succ n) (h src (sources_above (Nat.le_succ n) (fun _ hl => hl) hs) hk))
    refine ⟨hc, fun src hs => ?_⟩
    cases hk : src.heldIn M with
    | false => exact h src hs hk
    | true =>
      refine kept_unchanged hc (fun m hm => ?_) (kept_of_held hk)
      show c.refutes n m = false
      cases h1 : c.refutes n m with
      | false => rfl
      | true =>
        have h2 : c.refutes n M = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat m M
          (Nat.le_refl _) hm h1
        rw [h0] at h2
        cases h2

/-- No level refutes a complete set. -/
theorem complete_open (h : c.complete M = true) (n : Nat) : c.refutes n M = false := by
  unfold Ctx.complete at h
  rw [Bool.and_eq_true] at h
  have hcl : c.clash M = false := by
    cases h1 : c.clash M with
    | false => rfl
    | true =>
      rw [h1] at h
      exact absurd h.1 (by decide)
  have hk : ∀ (n : Nat), ∀ src ∈ c.sources (trying n) M, c.kept M src = true := fun n src hs =>
    List.all_eq_true.1 h.2 src (sources_above (m := n + 1) (Nat.le_succ n) (fun _ hl => hl) hs)
  induction n with
  | zero => exact refutes_settled ⟨hcl, fun src hs => kept_unchanged hcl (fun _ _ => rfl) (hk 0 src hs)⟩
  | succ n ih =>
    refine refutes_settled (m := n + 1) ⟨hcl, fun src hs => kept_unchanged hcl (fun m hm => ?_) (hk (n + 1) src hs)⟩
    show c.refutes n m = false
    cases h1 : c.refutes n m with
    | false => rfl
    | true =>
      have h2 : c.refutes n M = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat m M
        (Nat.le_refl _) hm h1
      rw [ih] at h2
      cases h2

theorem completes_open (h : c.completes ls = true) (n : Nat) : c.refutes n ls = false := by
  unfold Ctx.completes at h
  split at h
  · cases h
  · next N _ =>
    rw [Bool.and_eq_true] at h
    cases h1 : c.refutes n ls with
    | false => rfl
    | true =>
      have h2 : c.refutes n N = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat ls N
        (Nat.le_refl _) (fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 h.1 l hl)) h1
      rw [complete_open h.2 n] at h2
      cases h2

/-! ## Settling by the sources not held, two survivors each -/

theorem surviving_eq {α : Type} (p : α → Bool) (n : Nat) (xs : List α) :
    surviving p n xs = (xs.filter p).take n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => cases h : p x <;> simp [surviving, List.filter, h, ih]

theorem firstTwo_eq (c : Ctx) (lower : List Lit → Bool) (ls : List Lit) (src : Source) :
    c.firstTwo lower ls src = (c.left lower ls src).take 2 := by
  cases src <;> first | rfl | exact surviving_eq _ _ _

/-- Two of the cases left say whether they change a set, and are all of them
where they do. -/
theorem two_enough (c : Ctx) (ls : List Lit) (xs : List (List Lit)) :
    c.changes ls (xs.take 2) = c.changes ls xs ∧ (c.changes ls xs = true → xs.take 2 = xs) :=
  match xs with
  | [] => ⟨rfl, fun _ => rfl⟩
  | [_] => ⟨rfl, fun _ => rfl⟩
  | _ :: _ :: _ => ⟨rfl, fun h => absurd (show false = true from h) (by decide)⟩

theorem pending_some {t : Bool} {lower : List Lit → Bool} {left : List (List Lit)}
    (h : c.pending t lower ls = some left) :
    ∃ src ∈ c.sources t ls, c.left lower ls src = left ∧ c.changes ls left = true := by
  obtain ⟨src, hs, h1, h2⟩ := firstOf_some h
  rw [firstTwo_eq] at h1
  subst h1
  obtain ⟨h3, h4⟩ := two_enough c ls (c.left lower ls src)
  exact ⟨src, (List.mem_filter.1 hs).1, (h4 (h3.symm.trans h2)).symm, h2⟩

theorem pending_none {t : Bool} {lower : List Lit → Bool} (h : c.pending t lower ls = none) :
    ∀ src ∈ c.sources t ls, src.heldIn ls = false → c.changes ls (c.left lower ls src) = false := by
  intro src hs hk
  have h1 : c.changes ls (c.firstTwo lower ls src) = false :=
    firstOf_none h src (List.mem_filter.2 ⟨hs, by
      show (!src.heldIn ls) = true
      rw [hk]
      rfl⟩)
  rw [firstTwo_eq, (two_enough c ls _).1] at h1
  exact h1

theorem settle_eq (c : Ctx) (t : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    c.settle t lower ls =
      if c.clash ls = true then none
      else
        match c.pending t lower ls with
        | none => some ls
        | some [] => none
        | some (w :: _) =>
          if _h : c.room (ls ++ w) < c.room ls then c.settle t lower (ls ++ w) else some ls := by
  rw [Ctx.settle]
  rcases c.clash ls with _ | _
  · rcases c.pending t lower ls with _ | ⟨_ | ⟨w, rest⟩⟩ <;> rfl
  · rfl

/-- What an evaluation of a level says: none only where the level and each
higher one refute the literals, and else a set with the literals that the
level does not refute, and that a higher one refutes only with them. -/
def Says (c : Ctx) (n : Nat) (ls : List Lit) (o : Option (List Lit)) : Prop :=
  (o = none → ∀ m, n ≤ m → c.refutes m ls = true) ∧
    ∀ N, o = some N → (∀ l ∈ ls, l ∈ N) ∧ c.refutes n N = false ∧
      ∀ m, n ≤ m → c.refutes m N = true → c.refutes m ls = true

theorem says_none (h : ∀ m, n ≤ m → c.refutes m ls = true) : Says c n ls none :=
  ⟨fun _ => h, fun _ hN => by cases hN⟩

theorem settle_below : ∀ (k : Nat) (ls : List Lit), c.room ls < k →
    Says c n ls (c.settle (trying n) (below c n) ls)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, ls, hk => by
    have e := settle_eq c (trying n) (below c n) ls
    by_cases hc : c.clash ls = true
    · rw [ite_eq_left hc] at e
      rw [e]
      exact says_none fun m _ => Decide.refutes_of_clash hc m
    · rw [ite_eq_right hc] at e
      rcases hx : c.pending (trying n) (below c n) ls with _ | ⟨_ | ⟨w, rest⟩⟩
      · rw [hx] at e
        have e' : c.settle (trying n) (below c n) ls = some ls := e
        rw [e']
        have st := unheld_settled n (Bool.eq_false_iff.2 hc) (pending_none hx)
        refine ⟨fun h => by cases h, fun N hN => ?_⟩
        cases hN
        exact ⟨fun _ hl => hl, refutes_settled st, fun _ _ h => h⟩
      · rw [hx] at e
        have e' : c.settle (trying n) (below c n) ls = none := e
        rw [e']
        obtain ⟨src, hs, hl, _⟩ := pending_some hx
        exact says_none fun m hm => refutes_of_none hm hs hl
      · rw [hx] at e
        dsimp only at e
        obtain ⟨src, hs, hl, hch⟩ := pending_some hx
        rcases changes_true hch with h1 | ⟨v, h1, hu, hn⟩
        · cases h1
        · cases h1
          have hr := Decide.room_lt hu hn
          rw [dite_eq_left hr] at e
          rw [e]
          obtain ⟨h2, h3⟩ := settle_below k (ls ++ w) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hk))
          refine ⟨fun h m hm => refutes_of_one hm hs hl hu (h2 h m hm), fun N hN => ?_⟩
          obtain ⟨h4, h5, h6⟩ := h3 N hN
          exact ⟨fun l hm => h4 l (List.mem_append_left _ hm), h5,
            fun m hm h => refutes_of_one hm hs hl hu (h6 m hm h)⟩

theorem says_isNone {o : Option (List Lit)} (h : Says c n ls o) : o.isNone = c.refutes n ls := by
  cases o with
  | none => exact (h.1 rfl n (Nat.le_refl _)).symm
  | some N =>
    obtain ⟨h1, h2, _⟩ := h.2 N rfl
    cases h3 : c.refutes n ls with
    | false => rfl
    | true =>
      have h4 : c.refutes n N = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat ls N
        (Nat.le_refl _) h1 h3
      rw [h2] at h4
      cases h4

theorem tries_says (c : Ctx) : ∀ (n : Nat) (ls : List Lit), Says c n ls (c.tries n ls)
  | 0, ls => settle_below (n := 0) _ ls (Nat.lt_succ_self _)
  | n + 1, ls => by
    have hl : (fun w => (c.tries n w).isNone) = c.refutes n := funext fun w => says_isNone (tries_says c n w)
    have e : c.tries (n + 1) ls = match c.tries n ls with
        | none => none
        | some N => if c.completes N = true then some N else c.settle true (c.refutes n) N := by
      rw [← hl]
      rfl
    obtain ⟨h1, h2⟩ := tries_says c n ls
    cases hN : c.tries n ls with
    | none =>
      rw [hN] at e
      have e' : c.tries (n + 1) ls = none := e
      rw [e']
      exact says_none fun m hm => h1 hN m (Nat.le_of_succ_le hm)
    | some N =>
      rw [hN] at e
      have e' : c.tries (n + 1) ls = if c.completes N = true then some N else c.settle true (c.refutes n) N := e
      obtain ⟨h3, _, h4⟩ := h2 N hN
      by_cases hc : c.completes N = true
      · rw [ite_eq_left hc] at e'
        rw [e']
        refine ⟨fun h => by cases h, fun N' hN' => ?_⟩
        cases hN'
        exact ⟨h3, completes_open hc (n + 1), fun m hm => h4 m (Nat.le_of_succ_le hm)⟩
      · rw [ite_eq_right hc] at e'
        rw [e']
        obtain ⟨h5, h6⟩ : Says c (n + 1) N (c.settle true (c.refutes n) N) :=
          settle_below (n := n + 1) _ N (Nat.lt_succ_self _)
        refine ⟨fun h m hm => h4 m (Nat.le_of_succ_le hm) (h5 h m hm), fun N' hN' => ?_⟩
        obtain ⟨h7, h8, h9⟩ := h6 N' hN'
        exact ⟨fun l hm => h7 l (h3 l hm), h8, fun m hm h => h4 m (Nat.le_of_succ_le hm) (h9 m hm h)⟩

/-- The evaluation is the decision. -/
theorem tries_eq (c : Ctx) (n : Nat) (ls : List Lit) : (c.tries n ls).isNone = c.refutes n ls :=
  says_isNone (tries_says c n ls)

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
    ((e.ctx e.sparseOrder).tries trialLevels e.st.lits).isNone = e.refuted Strategy.canon := by
  rw [Evaluate.tries_eq]
  exact Order.bool_eq
    (derTrialMonotone e e.sparseOrder Strategy.canon _ _ _ _ (Nat.le_refl _) (fun _ h => h))
    (derTrialMonotone e Strategy.canon e.sparseOrder _ _ _ _ (Nat.le_refl _) (fun _ h => h))

/-- `provedBy`, evaluated by `Ctx.tries` and without asking whether the
obligation is refuted. -/
def provedFast (p : Problem) : Bool :=
  let e := elaborate p .negated
  e.ceiling.isNone && ((e.ctx e.sparseOrder).tries trialLevels e.st.lits).isNone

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
