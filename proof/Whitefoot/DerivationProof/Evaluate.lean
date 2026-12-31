module

public import Whitefoot.DerivationProof.Compose
public import Whitefoot.DerivationProof.Extend

/-!
# The decision evaluated with fewer trials

`Ctx.refutes` tries every case of every item at each level and each time a
literal is added, so an open problem with forty items costs thousands of
settlings at level two. `Ctx.answer` gives the same answer (`answer_eq`) from
six facts of the decision:

- The set is one the theory step has solved, so a case is asked of it by
  solving only what the case adds (`Extend.lean`).
- A source that leaves two cases adds nothing, so `Ctx.probe` asks for no
  third survivor (`probe_spec`).
- A source of which the set already holds a case adds nothing, unless a trial
  refutes the set itself. Where no other source changes a set, no level up to
  the one asked refutes it (`unheld_settled`), so `Ctx.step` skips such a
  source, trials among them.
- A set the level below leaves open is open with fewer of its literals too,
  so it answers the trial of every other case it holds. `Ctx.probe` keeps
  those sets and asks them first.
- What a source leaves at a level it leaves, or less, at each higher one, so
  a level goes on from the literals the level below settled
  (`refutes_of_one`), and what a level refutes each higher one does.
- A set that already holds one case of everything that could add a literal is
  refuted at no level (`complete_open`). `Ctx.fill` looks for such a set
  above the problem's own, a case of one source after another, and
  `Ctx.complete` checks what it finds, so nothing rests on how it looks.
  Where it finds none, the trials decide.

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

/-- Whether a set already holds a case of a source, read off the literals
alone. -/
def Source.heldIn (M : List Lit) : Source → Bool
  | .prem q => holdsCase M [q] || (M.contains q.neg && (failing q).any (holdsCase M))
  | .fact i => M.contains i.concl
  | .concl l => M.contains l
  | .cases cs => cs.any (holdsCase M)
  | .trial cs => cs.any (holdsCase M)

/-- `Ctx.entails` of a set kept with its solution. -/
def Ctx.follows (c : Ctx) (p : Held) (l : Lit) : Bool := (failing l).all fun w => (c.add p w).isNone

/-- Whether a source could still add a literal: the set holds no case of it,
and the condition of a fact is entailed. -/
def Ctx.vacant (c : Ctx) (p : Held) (src : Source) : Bool :=
  !src.heldIn p.ls && match src with
    | .fact i => (i.cond ++ i.prem).all (c.follows p)
    | _ => true

/-- Looks for a complete set above one of the sets listed, depth first, within
a number of steps. -/
def Ctx.fill (c : Ctx) : Nat → List Held → Option Held
  | 0, _ => none
  | _, [] => none
  | n + 1, p :: todo =>
    match (c.sources true p.ls).find? (c.vacant p) with
    | none => some p
    | some src => c.fill n ((Ctx.offers p.ls src).filterMap (c.add p) ++ todo)

/-- Whether a complete set above a set is found. -/
def Ctx.completes (c : Ctx) (p : Held) : Bool :=
  match c.fill 200 [p] with
  | none => false
  | some q => p.ls.all (fun l => q.ls.contains l) && c.complete q.ls

/-- The first `n` cases that leave a set open once `run` has gone on from it,
each with what `run` gave, and the sets known to be open. A case that one of
those holds is open and is not run. -/
def Ctx.probe (c : Ctx) (run : Held → Option Held) (p : Held) :
    Nat → List (List Lit) → List (List Lit) → List (List Lit × Option Held) × List (List Lit)
  | 0, known, _ => ([], known)
  | _ + 1, known, [] => ([], known)
  | n + 1, known, w :: ws =>
    if known.any (fun S => w.all fun l => S.contains l) = true then
      let r := c.probe run p n known ws
      ((w, none) :: r.1, r.2)
    else
      match (c.add p w).bind run with
      | none => c.probe run p (n + 1) known ws
      | some q =>
        let r := c.probe run p n (q.ls :: known) ws
        ((w, some q) :: r.1, r.2)
termination_by structural _ _ ws => ws

/-- The first two cases a source leaves, each with the set it gives where that
is known, and the sets known to be open. `run` is the level below, which a
trial's cases are asked at. -/
def Ctx.leave (c : Ctx) (run : Held → Option Held) (p : Held) (known : List (List Lit)) :
    Source → List (List Lit × Option Held) × List (List Lit)
  | .prem q => ((c.add p [q]).toList.map (fun x => ([q], some x)) ++
      (if c.follows p q = true then [] else [([q.neg], none)]), known)
  | .fact i => (([i.concl], none) ::
      (if (i.cond ++ i.prem).all (c.follows p) = true then [] else [([], none)]), known)
  | .concl l => ([([l], none)], known)
  | .cases cs => ((c.probe some p 2 [] cs).1, known)
  | .trial cs => c.probe run p 2 known cs

/-- What goes on from a set with a case of the source: the level below for a
trial. -/
def Source.after (run : Held → Option Held) : Source → Held → Option Held
  | .trial _ => run
  | _ => some

/-- The set a case left gives. -/
def Ctx.into (c : Ctx) (run : Held → Option Held) (p : Held) : List Lit × Option Held → Option Held
  | (_, some q) => some q
  | (w, none) => (c.add p w).bind run

/-- A set after one source, with the sets above it known to be open: none
where the source refutes it. -/
def Ctx.step (c : Ctx) (run : Held → Option Held) (s : Held × List (List Lit)) (src : Source) :
    Option (Held × List (List Lit)) :=
  if src.heldIn s.1.ls = true then some s
  else
    let r := c.leave run s.1 s.2 src
    if c.changes s.1.ls (r.1.map (·.1)) = true then
      match r.1 with
      | [] => none
      | x :: _ =>
        match c.into (src.after run) s.1 x with
        | none => none
        | some q => some (q, r.2.filter fun S => q.ls.all fun l => S.contains l)
    else some (s.1, r.2)

/-- A set after each of the sources listed. -/
def Ctx.pass (c : Ctx) (run : Held → Option Held) :
    List Source → Held × List (List Lit) → Option (Held × List (List Lit))
  | [], s => some s
  | src :: rest, s =>
    match c.step run s src with
    | none => none
    | some t => c.pass run rest t

/-- The sources a level adds to those of the level below: at level zero all
but the trials, and above it the trials. -/
def Ctx.asks (c : Ctx) : Nat → List Lit → List Source
  | 0, ls => c.sources false ls
  | _ + 1, ls => (c.items ls).map .trial

/-- A set settled at a level by passes over what the level adds. -/
def Ctx.settle (c : Ctx) (run : Held → Option Held) (n : Nat) (s : Held × List (List Lit)) : Option Held :=
  match c.pass run (c.asks n s.1.ls) s with
  | none => none
  | some t => if _h : c.room t.1.ls < c.room s.1.ls then c.settle run n t else some t.1
termination_by c.room s.1.ls

/-- `Ctx.refutes`, none where the level refutes the set and else the set the
level leaves settled. Each level goes on from the one below. -/
def Ctx.tries (c : Ctx) : Nat → Held → Option Held
  | 0, p => c.settle some 0 (p, [])
  | n + 1, p =>
    match c.tries n p with
    | none => none
    | some q => c.settle (c.tries n) (n + 1) (q, [])

/-- Whether a level refutes the literals. The trials are left out where a
complete set is found above what level zero settles. -/
def Ctx.answer (c : Ctx) (n : Nat) (ls : List Lit) : Bool :=
  match c.start ls with
  | none => true
  | some p =>
    match c.tries 0 p with
    | none => true
    | some q => if c.completes q = true then false else (c.tries n q).isNone

namespace Evaluate

open Decide (Settled changes_true close_step next_some)
open Extend (Good Added add_spec start_spec)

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

theorem completes_open {p : Held} (h : c.completes p = true) (n : Nat) : c.refutes n p.ls = false := by
  unfold Ctx.completes at h
  split at h
  · cases h
  · next q _ =>
    rw [Bool.and_eq_true] at h
    cases h1 : c.refutes n p.ls with
    | false => rfl
    | true =>
      have h2 : c.refutes n q.ls = true := Order.refutes_mono derTheorySetMonotone c n n c.strat c.strat p.ls q.ls
        (Nat.le_refl _) (fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 h.1 l hl)) h1
      rw [complete_open h.2 n] at h2
      cases h2

/-- A level's verdict grows with the literals. -/
theorem more (h : ∀ l ∈ ls, l ∈ M) (hr : c.refutes m ls = true) : c.refutes m M = true :=
  Order.refutes_mono derTheorySetMonotone c m m c.strat c.strat ls M (Nat.le_refl _) h hr

theorem clash_more (h : ∀ l ∈ ls, l ∈ M) (hc : c.clash ls = true) : c.clash M = true :=
  Order.clash_mono (c := c) (s := c.strat) (s' := c.strat) derTheorySetMonotone h hc

/-- Two of the cases left say whether they change a set, and are all of them
where they do. -/
theorem two_enough (c : Ctx) (ls : List Lit) (xs : List (List Lit)) :
    c.changes ls (xs.take 2) = c.changes ls xs ∧ (c.changes ls xs = true → xs.take 2 = xs) :=
  match xs with
  | [] => ⟨rfl, fun _ => rfl⟩
  | [_] => ⟨rfl, fun _ => rfl⟩
  | _ :: _ :: _ => ⟨rfl, fun h => absurd (show false = true from h) (by decide)⟩

/-! ## The cases a source leaves -/

variable {p : Held} {run : Held → Option Held} {known : List (List Lit)}

theorem add_isNone (hp : Good c p) (w : List Lit) : (c.add p w).isNone = c.contra p.ls w := by
  cases h : c.add p w with
  | none => exact ((add_spec hp w).1 h).symm
  | some q =>
    have hq := (add_spec hp w).2 q h
    cases h1 : c.contra p.ls w with
    | false => rfl
    | true =>
      have h2 := clash_more (Decide.sub_append hq.old hq.new) h1
      rw [hq.good.clash] at h2
      cases h2

theorem follows_eq (hp : Good c p) (l : Lit) : c.follows p l = c.entails p.ls l :=
  congrArg (List.all (failing l)) (funext fun w => add_isNone hp w)

/-- A set above another that `lower` does not refute. -/
def Open (p : Held) (lower : List Lit → Bool) (S : List Lit) : Prop :=
  (∀ l ∈ p.ls, l ∈ S) ∧ lower S = false

theorem not_of_false {b : Bool} (h : b = false) : (!b) = true := by
  rw [h]
  rfl

theorem not_of_true {b : Bool} (h : b = true) : (!b) = false := by
  rw [h]
  rfl

theorem filter_take_pos {α : Type} {f : α → Bool} {x : α} {xs : List α} {n : Nat} (h : f x = true) :
    ((x :: xs).filter f).take (n + 1) = x :: (xs.filter f).take n := by
  simp [List.filter, h]

theorem filter_neg {α : Type} {f : α → Bool} {x : α} {xs : List α} (h : f x = false) :
    (x :: xs).filter f = xs.filter f := by
  simp [List.filter, h]

theorem probe_cons (c : Ctx) (run : Held → Option Held) (p : Held) (n : Nat) (known : List (List Lit))
    (w : List Lit) (ws : List (List Lit)) :
    c.probe run p (n + 1) known (w :: ws) =
      if known.any (fun S => w.all fun l => S.contains l) = true then
        ((w, none) :: (c.probe run p n known ws).1, (c.probe run p n known ws).2)
      else
        match (c.add p w).bind run with
        | none => c.probe run p (n + 1) known ws
        | some q => ((w, some q) :: (c.probe run p n (q.ls :: known) ws).1, (c.probe run p n (q.ls :: known) ws).2) :=
  rfl

/-- What a probe says of the cases asked: the first ones left, each with the
set it gives where that was found, and sets that are open. -/
structure Probed (c : Ctx) (run : Held → Option Held) (p : Held) (lower : List Lit → Bool)
    (left : List (List Lit)) (r : List (List Lit × Option Held) × List (List Lit)) : Prop where
  cases : r.1.map (·.1) = left
  gives : ∀ x ∈ r.1, ∀ q, x.2 = some q → (c.add p x.1).bind run = some q
  known : ∀ S ∈ r.2, Open p lower S

/-- `probe` gives the first cases that `lower` does not refute with the set,
where `run` gives none exactly for those it does. -/
theorem probe_spec {lower : List Lit → Bool}
    (mono : ∀ a b : List Lit, (∀ l ∈ a, l ∈ b) → lower a = true → lower b = true)
    (hrun : ∀ w, ((c.add p w).bind run).isNone = lower (p.ls ++ w))
    (hopen : ∀ w q, (c.add p w).bind run = some q → Open p lower q.ls) :
    ∀ (ws : List (List Lit)) (n : Nat) (known : List (List Lit)), (∀ S ∈ known, Open p lower S) →
      Probed c run p lower ((ws.filter (fun w => !lower (p.ls ++ w))).take n) (c.probe run p n known ws)
  | [], 0, _, hk => ⟨rfl, fun _ hx => absurd hx List.not_mem_nil, hk⟩
  | [], _ + 1, _, hk => ⟨rfl, fun _ hx => absurd hx List.not_mem_nil, hk⟩
  | _ :: _, 0, _, hk => ⟨rfl, fun _ hx => absurd hx List.not_mem_nil, hk⟩
  | w :: ws, n + 1, known, hk => by
    have e := probe_cons c run p n known w ws
    have keep : lower (p.ls ++ w) = false → ((w :: ws).filter (fun w => !lower (p.ls ++ w))).take (n + 1) =
        w :: (ws.filter (fun w => !lower (p.ls ++ w))).take n := fun h =>
      filter_take_pos (f := fun w => !lower (p.ls ++ w)) (not_of_false h)
    by_cases hany : known.any (fun S => w.all fun l => S.contains l) = true
    · rw [ite_eq_left hany] at e
      rw [e]
      obtain ⟨S, hS, hw⟩ := List.any_eq_true.1 hany
      have hlow : lower (p.ls ++ w) = false := by
        cases h : lower (p.ls ++ w) with
        | false => rfl
        | true =>
          have h1 := mono _ S (Decide.sub_append (hk S hS).1
            (fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 hw l hl))) h
          rw [(hk S hS).2] at h1
          cases h1
      have ih := probe_spec mono hrun hopen ws n known hk
      rw [keep hlow]
      refine ⟨congrArg (List.cons w) ih.cases, fun x hx q hq => ?_, ih.known⟩
      rcases List.mem_cons.1 hx with h | h
      · rw [h] at hq
        cases (show (none : Option Held) = some q from hq)
      · exact ih.gives x h q hq
    · rw [ite_eq_right hany] at e
      cases hq : (c.add p w).bind run with
      | none =>
        rw [hq] at e
        have e' : c.probe run p (n + 1) known (w :: ws) = c.probe run p (n + 1) known ws := e
        have hlow : lower (p.ls ++ w) = true := (hrun w).symm.trans (congrArg Option.isNone hq)
        rw [e', filter_neg (f := fun w => !lower (p.ls ++ w)) (not_of_true hlow)]
        exact probe_spec mono hrun hopen ws (n + 1) known hk
      | some q =>
        rw [hq] at e
        have e' : c.probe run p (n + 1) known (w :: ws) =
          ((w, some q) :: (c.probe run p n (q.ls :: known) ws).1, (c.probe run p n (q.ls :: known) ws).2) := e
        have hlow : lower (p.ls ++ w) = false := (hrun w).symm.trans (congrArg Option.isNone hq)
        have ih := probe_spec mono hrun hopen ws n (q.ls :: known) (fun S hS => by
          rcases List.mem_cons.1 hS with h | h
          · rw [h]
            exact hopen w q hq
          · exact hk S h)
        rw [e', keep hlow]
        refine ⟨congrArg (List.cons w) ih.cases, fun x hx q' hq' => ?_, ih.known⟩
        rcases List.mem_cons.1 hx with h | h
        · rw [h] at hq' ⊢
          exact hq.trans hq'
        · exact ih.gives x h q' hq'

/-- What an evaluation of a level says: none only where the level and each
higher one refute the literals, and else a set with the literals that the
level leaves settled, and that a higher one refutes only with them. -/
structure Says (c : Ctx) (n : Nat) (ls : List Lit) (o : Option Held) : Prop where
  none : o = .none → ∀ m, n ≤ m → c.refutes m ls = true
  good : ∀ q, o = some q → Good c q
  sub : ∀ q, o = some q → ∀ l ∈ ls, l ∈ q.ls
  settled : ∀ q, o = some q → Settled c (trying n) (below c n) q.ls
  back : ∀ q, o = some q → ∀ m, n ≤ m → c.refutes m q.ls = true → c.refutes m ls = true

theorem Says.isNone {o : Option Held} (h : Says c n ls o) : o.isNone = c.refutes n ls := by
  cases o with
  | none => exact (h.none rfl n (Nat.le_refl _)).symm
  | some q =>
    cases h1 : c.refutes n ls with
    | false => rfl
    | true =>
      have h2 := more (h.sub q rfl) h1
      rw [refutes_settled (h.settled q rfl)] at h2
      cases h2

/-- The sources a level asks: trials above level zero and only there. -/
def Kind (n : Nat) (src : Source) : Prop :=
  (n = 0 ∧ ∀ cs, src ≠ .trial cs) ∨ ∃ k cs, n = k + 1 ∧ src = .trial cs

/-- What a trial goes on with is the level below. -/
def Runs (c : Ctx) (n : Nat) (run : Held → Option Held) : Prop :=
  ∀ k, n = k + 1 → ∀ q, Good c q → Says c k q.ls (run q)

theorem probe_cases (hp : Good c p) (cs : List (List Lit)) :
    Probed c some p c.clash ((cs.filter (fun w => !c.contra p.ls w)).take 2) (c.probe some p 2 [] cs) := by
  refine probe_spec (lower := c.clash) (fun _ _ => clash_more) (fun w => ?_) (fun w q h => ?_) cs 2 []
    (fun _ hS => absurd hS List.not_mem_nil)
  · have h := add_isNone hp w
    cases h1 : c.add p w with
    | none =>
      rw [h1] at h
      exact h
    | some q =>
      rw [h1] at h
      exact h
  · cases h1 : c.add p w with
    | none =>
      rw [h1] at h
      cases (show (none : Option Held) = some q from h)
    | some x =>
      rw [h1] at h
      have hx : x = q := Option.some.inj h
      subst hx
      have hq := (add_spec hp w).2 x h1
      exact ⟨hq.old, hq.good.clash⟩

/-- What a trial's case gives, asked at the level below. -/
theorem trial_run {k : Nat} (hp : Good c p) (hrun : ∀ q, Good c q → Says c k q.ls (run q)) (w : List Lit) :
    ((c.add p w).bind run).isNone = c.refutes k (p.ls ++ w) := by
  cases h1 : c.add p w with
  | none => exact (Decide.refutes_of_clash ((add_spec hp w).1 h1) k).symm
  | some x =>
    have hx := (add_spec hp w).2 x h1
    have h2 : (run x).isNone = c.refutes k x.ls := (hrun x hx.good).isNone
    exact h2.trans (Order.bool_eq (more hx.only) (more (Decide.sub_append hx.old hx.new)))

theorem probe_trials {k : Nat} (hp : Good c p) (hrun : ∀ q, Good c q → Says c k q.ls (run q))
    (hk : ∀ S ∈ known, Open p (c.refutes k) S) (cs : List (List Lit)) :
    Probed c run p (c.refutes k) ((cs.filter (fun w => !c.refutes k (p.ls ++ w))).take 2)
      (c.probe run p 2 known cs) := by
  refine probe_spec (lower := c.refutes k) (fun _ _ => more) (trial_run hp hrun) (fun w q h => ?_) cs 2 known hk
  cases h1 : c.add p w with
  | none =>
    rw [h1] at h
    cases (show (none : Option Held) = some q from h)
  | some x =>
    rw [h1] at h
    have hx := (add_spec hp w).2 x h1
    have hs := hrun x hx.good
    have h2 : run x = some q := h
    exact ⟨fun l hl => hs.sub q h2 l (hx.old l hl), refutes_settled (hs.settled q h2)⟩

/-- `leave` gives the first two cases of `Ctx.left`. -/
theorem leave_spec (hp : Good c p) (hrun : Runs c n run) (hk : ∀ S ∈ known, Open p (below c n) S)
    (hkind : Kind n src) :
    Probed c (src.after run) p (below c n) ((c.left (below c n) p.ls src).take 2) (c.leave run p known src) := by
  have unknown : ∀ {xs : List (List Lit × Option Held)} {f : Held → Option Held}, (∀ x ∈ xs, x.2 = none) →
      ∀ x ∈ xs, ∀ q, x.2 = some q → (c.add p x.1).bind f = some q := by
    intro _ _ h x hx q hq
    rw [h x hx] at hq
    cases hq
  cases src with
  | prem q =>
    have hc := add_isNone hp [q]
    have he := follows_eq hp q
    have e1 : c.leave run p known (.prem q) = ((c.add p [q]).toList.map (fun x => ([q], some x)) ++
      (if c.follows p q = true then [] else [([q.neg], none)]), known) := rfl
    have e2 : c.left (below c n) p.ls (.prem q) = (if c.contra p.ls [q] = true then [] else [[q]]) ++
      (if c.entails p.ls q = true then [] else [[q.neg]]) := rfl
    rw [e1, e2, ← hc, ← he]
    cases h1 : c.add p [q] with
    | none =>
      cases h2 : c.follows p q with
      | true => exact ⟨rfl, unknown (by simp), hk⟩
      | false => exact ⟨rfl, unknown (by simp), hk⟩
    | some x =>
      cases h2 : c.follows p q with
      | true =>
        refine ⟨rfl, fun y hy r hr => ?_, hk⟩
        rw [List.mem_singleton.1 (show y ∈ [([q], some x)] from hy)] at hr ⊢
        exact (congrArg (fun o => Option.bind o some) h1).trans hr
      | false =>
        refine ⟨rfl, fun y hy r hr => ?_, hk⟩
        rcases List.mem_cons.1 (show y ∈ [([q], some x), ([q.neg], none)] from hy) with h3 | h3
        · rw [h3] at hr ⊢
          exact (congrArg (fun o => Option.bind o some) h1).trans hr
        · rw [List.mem_singleton.1 h3] at hr
          cases (show (none : Option Held) = some r from hr)
  | fact i =>
    have he : (i.cond ++ i.prem).all (c.follows p) = (i.cond ++ i.prem).all (c.entails p.ls) :=
      congrArg (List.all (i.cond ++ i.prem)) (funext (follows_eq hp))
    have e1 : c.leave run p known (.fact i) = (([i.concl], none) ::
      (if (i.cond ++ i.prem).all (c.follows p) = true then [] else [([], none)]), known) := rfl
    have e2 : c.left (below c n) p.ls (.fact i) =
      [i.concl] :: (if (i.cond ++ i.prem).all (c.entails p.ls) = true then [] else [[]]) := rfl
    rw [e1, e2, he]
    cases (i.cond ++ i.prem).all (c.entails p.ls) with
    | true => exact ⟨rfl, unknown (by simp), hk⟩
    | false => exact ⟨rfl, unknown (by simp), hk⟩
  | concl l => exact ⟨rfl, unknown (fun x hx =>
      congrArg Prod.snd (List.mem_singleton.1 (show x ∈ [([l], (none : Option Held))] from hx))), hk⟩
  | cases cs =>
    have h := probe_cases hp cs
    exact ⟨h.cases, h.gives, hk⟩
  | trial cs =>
    rcases hkind with ⟨_, h⟩ | ⟨k, _, h, _⟩
    · exact absurd rfl (h cs)
    · subst h
      exact probe_trials hp (hrun k rfl) hk cs

/-! ## One source, a pass and a level -/

/-- A set reached from the literals `ls` in settling a level: every level from
it on refutes it only with them, and above level zero the level below leaves
it settled. -/
structure Fine (c : Ctx) (n : Nat) (ls : List Lit) (s : Held × List (List Lit)) : Prop where
  good : Good c s.1
  known : ∀ S ∈ s.2, Open s.1 (below c n) S
  sub : ∀ l ∈ ls, l ∈ s.1.ls
  settled : ∀ k, n = k + 1 → Settled c (trying k) (below c k) s.1.ls
  back : ∀ m, n ≤ m → c.refutes m s.1.ls = true → c.refutes m ls = true

/-- Whether a source changes nothing at a set, asked only where the set holds
no case of it. -/
def Still (c : Ctx) (n : Nat) (M : List Lit) (src : Source) : Prop :=
  src.heldIn M = false → c.changes M (c.left (below c n) M src) = false

theorem filter_le {α : Type} {f g : α → Bool} (h : ∀ x, g x = true → f x = true) :
    ∀ xs : List α, (xs.filter g).length ≤ (xs.filter f).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := filter_le h xs
    cases hg : g x with
    | true => simpa [List.filter, hg, h x hg] using ih
    | false =>
      cases hf : f x with
      | true =>
        simp only [List.filter, hg, hf]
        exact Nat.le_succ_of_le ih
      | false =>
        simp only [List.filter, hg, hf]
        exact ih

theorem room_le (h : ∀ l ∈ ls, l ∈ M) : c.room M ≤ c.room ls := by
  unfold Ctx.room
  refine filter_le (fun x hx => ?_) c.gains
  have h1 : M.contains x = false := by simpa using hx
  have h2 : ls.contains x = false := by
    cases h3 : ls.contains x with
    | false => rfl
    | true =>
      rw [List.contains_iff_mem.2 (h x (List.contains_iff_mem.1 h3))] at h1
      cases h1
  show (!ls.contains x) = true
  rw [h2]
  rfl

/-- The set the one case left gives. -/
theorem after_spec (hp : Good c p) (hrun : Runs c n run) (hkind : Kind n src) (w : List Lit) :
    ((c.add p w).bind (src.after run) = none → ∀ m, n ≤ m → c.refutes m (p.ls ++ w) = true) ∧
      ∀ q, (c.add p w).bind (src.after run) = some q → Good c q ∧ (∀ l ∈ p.ls ++ w, l ∈ q.ls) ∧
        (∀ k, n = k + 1 → Settled c (trying k) (below c k) q.ls) ∧
        ∀ m, n ≤ m → c.refutes m q.ls = true → c.refutes m (p.ls ++ w) = true := by
  cases h1 : c.add p w with
  | none => exact ⟨fun _ m _ => Decide.refutes_of_clash ((add_spec hp w).1 h1) m, fun _ h => by cases h⟩
  | some x =>
    have hx := (add_spec hp w).2 x h1
    have hall := Decide.sub_append hx.old hx.new
    rcases hkind with ⟨h0, ht⟩ | ⟨k, cs, hn, ht⟩
    · have hs : src.after run = some := by
        cases src with
        | trial cs => exact absurd rfl (ht cs)
        | _ => rfl
      rw [hs]
      refine ⟨fun h => (by cases (show some x = none from h)), fun q h => ?_⟩
      have hq : x = q := Option.some.inj h
      subst hq
      refine ⟨hx.good, hall, fun k hk => ?_, fun m _ h => more hx.only h⟩
      rw [h0] at hk
      cases hk
    · subst ht
      have hs := hrun k hn x hx.good
      refine ⟨fun h m hm => more hx.only (hs.none h m (by omega)), fun q h => ?_⟩
      refine ⟨hs.good q h, fun l hl => hs.sub q h l (hall l hl), fun k' hk' => ?_, fun m hm hr => ?_⟩
      · have : k = k' := Nat.succ.inj (hn.symm.trans hk')
        subst this
        exact hs.settled q h
      · exact more hx.only (hs.back q h m (by omega) hr)

/-- What a source does to a set reached. -/
theorem step_spec {s : Held × List (List Lit)} (hrun : Runs c n run) (hs : Fine c n ls s)
    (hsrc : src ∈ c.sources (trying n) s.1.ls) (hkind : Kind n src) :
    (c.step run s src = none → ∀ m, n ≤ m → c.refutes m ls = true) ∧
      ∀ t, c.step run s src = some t → Fine c n ls t ∧ (∀ l ∈ s.1.ls, l ∈ t.1.ls) ∧
        ((t.1 = s.1 ∧ Still c n s.1.ls src) ∨ c.room t.1.ls < c.room s.1.ls) := by
  by_cases hh : src.heldIn s.1.ls = true
  · have e : c.step run s src = some s := ite_eq_left hh
    rw [e]
    refine ⟨fun h => (by cases h), fun t ht => ?_⟩
    cases ht
    exact ⟨hs, fun _ hl => hl, Or.inl ⟨rfl, fun h => by rw [hh] at h; cases h⟩⟩
  · obtain ⟨h1, h2, h3⟩ := leave_spec hs.good hrun hs.known hkind
    obtain ⟨h4, h5⟩ := two_enough c s.1.ls (c.left (below c n) s.1.ls src)
    have e : c.step run s src =
        if c.changes s.1.ls ((c.leave run s.1 s.2 src).1.map (·.1)) = true then
          match (c.leave run s.1 s.2 src).1 with
          | [] => none
          | x :: _ =>
            match c.into (src.after run) s.1 x with
            | none => none
            | some q => some (q, (c.leave run s.1 s.2 src).2.filter fun S => q.ls.all fun l => S.contains l)
        else some (s.1, (c.leave run s.1 s.2 src).2) := ite_eq_right hh
    generalize c.leave run s.1 s.2 src = r at h1 h2 h3 e
    rw [h1, h4] at e
    by_cases hch : c.changes s.1.ls (c.left (below c n) s.1.ls src) = true
    · rw [ite_eq_left hch] at e
      rw [h5 hch] at h1
      rcases changes_true hch with hl | ⟨w, hl, hu, hn⟩
      · rw [hl] at h1
        rw [List.map_eq_nil_iff.1 h1] at e
        have e' : c.step run s src = none := e
        rw [e']
        exact ⟨fun _ m hm => hs.back m hm (refutes_of_none hm hsrc hl), fun _ h => by cases h⟩
      · rw [hl] at h1
        rcases hr : r.1 with _ | ⟨x, rest⟩
        · rw [hr] at h1
          cases (show ([] : List (List Lit)) = [w] from h1)
        · rw [hr] at h1 h2 e
          have hxw : x.1 = w := (List.cons.inj h1).1
          have hi : c.into (src.after run) s.1 x = (c.add s.1 w).bind (src.after run) := by
            rw [← hxw]
            rcases x with ⟨v, _ | q⟩
            · rfl
            · exact (h2 (v, some q) List.mem_cons_self q rfl).symm
          have e' : c.step run s src = match c.into (src.after run) s.1 x with
            | none => none
            | some q => some (q, r.2.filter fun S => q.ls.all fun l => S.contains l) := e
          rw [hi] at e'
          obtain ⟨h6, h7⟩ := after_spec hs.good hrun hkind w
          have one : ∀ m, n ≤ m → c.refutes m (s.1.ls ++ w) = true → c.refutes m ls = true :=
            fun m hm h => hs.back m hm (refutes_of_one hm hsrc hl hu h)
          cases ho : (c.add s.1 w).bind (src.after run) with
          | none =>
            rw [ho] at e'
            have e2 : c.step run s src = none := e'
            rw [e2]
            exact ⟨fun _ m hm => one m hm (h6 ho m hm), fun _ h => by cases h⟩
          | some q =>
            rw [ho] at e'
            have e2 : c.step run s src = some (q, r.2.filter fun S => q.ls.all fun l => S.contains l) := e'
            rw [e2]
            obtain ⟨g1, g2, g3, g4⟩ := h7 q ho
            have old : ∀ l ∈ s.1.ls, l ∈ q.ls := fun l hl' => g2 l (List.mem_append_left _ hl')
            refine ⟨fun h => (by cases h), fun t ht => ?_⟩
            cases ht
            refine ⟨⟨g1, fun S hS => ?_, fun l hl' => old l (hs.sub l hl'), g3,
              fun m hm h => one m hm (g4 m hm h)⟩, old,
              Or.inr (Nat.lt_of_le_of_lt (room_le g2) (Decide.room_lt hu hn))⟩
            obtain ⟨h8, h9⟩ := List.mem_filter.1 hS
            exact ⟨fun l hl' => List.contains_iff_mem.1 (List.all_eq_true.1 h9 l hl'), (h3 S h8).2⟩
    · rw [ite_eq_right hch] at e
      rw [e]
      refine ⟨fun h => (by cases h), fun t ht => ?_⟩
      cases ht
      exact ⟨⟨hs.good, h3, hs.sub, hs.settled, hs.back⟩, fun _ hl => hl,
        Or.inl ⟨rfl, fun _ => Bool.eq_false_iff.2 hch⟩⟩

/-- What a pass over sources of a set does to one that has its literals. -/
theorem pass_spec (hrun : Runs c n run) :
    ∀ (srcs : List Source) (s : Held × List (List Lit)), Fine c n ls s → (∀ l ∈ M, l ∈ s.1.ls) →
      (∀ src ∈ srcs, src ∈ c.sources (trying n) M ∧ Kind n src) →
      (c.pass run srcs s = none → ∀ m, n ≤ m → c.refutes m ls = true) ∧
        ∀ t, c.pass run srcs s = some t → Fine c n ls t ∧ (∀ l ∈ s.1.ls, l ∈ t.1.ls) ∧
          ((t.1 = s.1 ∧ ∀ src ∈ srcs, Still c n s.1.ls src) ∨ c.room t.1.ls < c.room s.1.ls)
  | [], s, hs, _, _ => by
    refine ⟨fun h => (by cases h), fun t ht => ?_⟩
    cases ht
    exact ⟨hs, fun _ hl => hl, Or.inl ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | src :: rest, s, hs, hM, hall => by
    obtain ⟨hsrc, hkind⟩ := hall src List.mem_cons_self
    obtain ⟨h1, h2⟩ := step_spec hrun hs (sources_above (Nat.le_refl n) hM hsrc) hkind
    have e : c.pass run (src :: rest) s = match c.step run s src with
        | none => none
        | some t => c.pass run rest t := rfl
    cases ho : c.step run s src with
    | none =>
      rw [ho] at e
      have e' : c.pass run (src :: rest) s = none := e
      rw [e']
      exact ⟨fun _ => h1 ho, fun _ h => by cases h⟩
    | some u =>
      rw [ho] at e
      have e' : c.pass run (src :: rest) s = c.pass run rest u := e
      rw [e']
      obtain ⟨h3, h4, h5⟩ := h2 u ho
      obtain ⟨h6, h7⟩ := pass_spec hrun rest u h3 (fun l hl => h4 l (hM l hl))
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨h6, fun t ht => ?_⟩
      obtain ⟨h8, h9, h10⟩ := h7 t ht
      refine ⟨h8, fun l hl => h9 l (h4 l hl), ?_⟩
      rcases h5 with ⟨h5, h11⟩ | h5
      · rw [h5] at h10
        rcases h10 with ⟨h10, h12⟩ | h10
        · refine Or.inl ⟨h10, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with h | h
          · rw [h]
            exact h11
          · exact h12 x h
        · exact Or.inr h10
      · exact Or.inr (Nat.lt_of_le_of_lt (room_le h9) h5)

/-- A source is a trial of an item, or one of those of level zero. -/
theorem trial_or_plain (h : src ∈ c.sources true M) :
    (∃ cs, src = .trial cs ∧ cs ∈ c.items M) ∨ ((∀ cs, src ≠ .trial cs) ∧ src ∈ c.sources false M) := by
  unfold Ctx.sources at h ⊢
  rcases List.mem_append.1 h with h | h
  · refine Or.inr ⟨fun cs e => ?_, List.mem_append_left _ h⟩
    rw [e] at h
    simp at h
  · obtain ⟨cs, hcs, e⟩ := List.mem_map.1 h
    exact Or.inl ⟨cs, e.symm, hcs⟩

theorem asks_sources : ∀ (n : Nat), ∀ src ∈ c.asks n M, src ∈ c.sources (trying n) M ∧ Kind n src
  | 0, src, h => by
    refine ⟨h, Or.inl ⟨rfl, ?_⟩⟩
    have h2 : src ∈ c.sources false M := h
    intro cs e
    rw [e] at h2
    unfold Ctx.sources at h2
    simp at h2
  | n + 1, src, h => by
    obtain ⟨cs, _, e⟩ := List.mem_map.1 h
    exact ⟨List.mem_append_right _ h, Or.inr ⟨n, cs, rfl, e.symm⟩⟩

/-- A set that the level below leaves settled is settled where what the level
adds changes nothing. -/
theorem settled_of_asks : ∀ (n : Nat), c.clash M = false →
    (∀ k, n = k + 1 → Settled c (trying k) (below c k) M) →
    (∀ src ∈ c.asks n M, Still c n M src) → Settled c (trying n) (below c n) M
  | 0, hc, _, h => unheld_settled 0 hc h
  | n + 1, hc, h0, h => by
    refine unheld_settled (n + 1) hc fun src hs hk => ?_
    rcases trial_or_plain hs with ⟨cs, e, hcs⟩ | ⟨ht, hs'⟩
    · subst e
      exact h _ (List.mem_map.2 ⟨cs, hcs, rfl⟩) hk
    · have h1 := (h0 n rfl).still src
        (sources_above (n := 0) (m := n) (Nat.zero_le _) (fun _ hl => hl) hs')
      cases src with
      | trial cs => exact absurd rfl (ht cs)
      | _ => exact h1

theorem settle_eq (c : Ctx) (run : Held → Option Held) (n : Nat) (s : Held × List (List Lit)) :
    c.settle run n s =
      match c.pass run (c.asks n s.1.ls) s with
      | none => none
      | some t => if _h : c.room t.1.ls < c.room s.1.ls then c.settle run n t else some t.1 := by
  rw [Ctx.settle]

theorem settle_says (hrun : Runs c n run) : ∀ (k : Nat) (s : Held × List (List Lit)), c.room s.1.ls < k →
    Fine c n ls s → Says c n ls (c.settle run n s)
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, s, hk, hs => by
    obtain ⟨h1, h2⟩ := pass_spec hrun (c.asks n s.1.ls) s hs (fun _ hl => hl) (asks_sources n)
    have e := settle_eq c run n s
    cases ho : c.pass run (c.asks n s.1.ls) s with
    | none =>
      rw [ho] at e
      have e' : c.settle run n s = none := e
      rw [e']
      exact ⟨fun _ => h1 ho, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by cases h)⟩
    | some t =>
      rw [ho] at e
      have e' : c.settle run n s = if _h : c.room t.1.ls < c.room s.1.ls then c.settle run n t else some t.1 := e
      obtain ⟨h3, _, h4⟩ := h2 t ho
      by_cases hr : c.room t.1.ls < c.room s.1.ls
      · rw [dite_eq_left hr] at e'
        rw [e']
        exact settle_says hrun k t (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hk)) h3
      · rw [dite_eq_right hr] at e'
        rw [e']
        rcases h4 with ⟨h4, h5⟩ | h4
        · rw [← h4] at h5
          have st := settled_of_asks n h3.good.clash h3.settled h5
          refine ⟨fun h => (by cases h), fun q h => ?_, fun q h => ?_, fun q h => ?_, fun q h => ?_⟩
          · cases h
            exact h3.good
          · cases h
            exact h3.sub
          · cases h
            exact st
          · cases h
            exact h3.back
        · exact absurd h4 hr

theorem tries_says (c : Ctx) : ∀ (n : Nat) (p : Held), Good c p → Says c n p.ls (c.tries n p)
  | 0, p, hp => by
    refine settle_says (n := 0) (run := some) (fun _ h => (by cases h)) (c.room p.ls + 1) (p, [])
      (Nat.lt_succ_self _) ?_
    exact ⟨hp, fun _ h => absurd h List.not_mem_nil, fun _ hl => hl, fun _ h => (by cases h), fun _ _ h => h⟩
  | n + 1, p, hp => by
    have ih := tries_says c n p hp
    have e : c.tries (n + 1) p = match c.tries n p with
        | none => none
        | some q => c.settle (c.tries n) (n + 1) (q, []) := rfl
    cases ho : c.tries n p with
    | none =>
      rw [ho] at e
      have e' : c.tries (n + 1) p = none := e
      rw [e']
      exact ⟨fun _ m hm => ih.none ho m (Nat.le_of_succ_le hm), fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | some q =>
      rw [ho] at e
      have e' : c.tries (n + 1) p = c.settle (c.tries n) (n + 1) (q, []) := e
      rw [e']
      refine settle_says (n := n + 1) (run := c.tries n) (fun k h => ?_) (c.room q.ls + 1) (q, [])
        (Nat.lt_succ_self _) ⟨ih.good q ho, fun _ h => absurd h List.not_mem_nil, ih.sub q ho, fun k h => ?_,
          fun m hm => ih.back q ho m (Nat.le_of_succ_le hm)⟩
      · cases h
        exact tries_says c n
      · cases h
        exact ih.settled q ho

/-- The evaluation is the decision. -/
theorem answer_eq (c : Ctx) (n : Nat) (ls : List Lit) : c.answer n ls = c.refutes n ls := by
  have e : c.answer n ls = match c.start ls with
      | none => true
      | some p =>
        match c.tries 0 p with
        | none => true
        | some q => if c.completes q = true then false else (c.tries n q).isNone := rfl
  cases hp : c.start ls with
  | none =>
    rw [hp] at e
    exact e.trans (Decide.refutes_of_clash ((start_spec c ls).1 hp) n).symm
  | some p =>
    obtain ⟨h1, h2⟩ := (start_spec c ls).2 p hp
    have h0 := tries_says c 0 p h1
    rw [h2] at h0
    rw [hp] at e
    have e1 : c.answer n ls = match c.tries 0 p with
        | none => true
        | some q => if c.completes q = true then false else (c.tries n q).isNone := e
    cases hq : c.tries 0 p with
    | none =>
      rw [hq] at e1
      exact e1.trans (h0.none hq n (Nat.zero_le _)).symm
    | some q =>
      rw [hq] at e1
      have e2 : c.answer n ls = if c.completes q = true then false else (c.tries n q).isNone := e1
      have h3 : c.refutes n q.ls = c.refutes n ls :=
        Order.bool_eq (h0.back q hq n (Nat.zero_le _)) (more (h0.sub q hq))
      by_cases hc : c.completes q = true
      · rw [ite_eq_left hc] at e2
        rw [e2, ← h3, completes_open hc n]
      · rw [ite_eq_right hc] at e2
        rw [e2, ← h3]
        exact (tries_says c n q (h0.good q hq)).isNone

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
    (e.ctx e.sparseOrder).answer trialLevels e.st.lits = e.refuted Strategy.canon := by
  rw [Evaluate.answer_eq]
  exact Order.bool_eq
    (derTrialMonotone e e.sparseOrder Strategy.canon _ _ _ _ (Nat.le_refl _) (fun _ h => h))
    (derTrialMonotone e Strategy.canon e.sparseOrder _ _ _ _ (Nat.le_refl _) (fun _ h => h))

/-- `provedBy`, evaluated by `Ctx.answer` and without asking whether the
obligation is refuted. -/
def provedFast (p : Problem) : Bool :=
  let e := elaborate p .negated
  e.ceiling.isNone && (e.ctx e.sparseOrder).answer trialLevels e.st.lits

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
