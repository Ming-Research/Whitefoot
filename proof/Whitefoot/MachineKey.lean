module

public import Whitefoot.WalkClosure

/-!
# Comparing machines after restoring the functions their code supplies

A stored machine may have no execution leading to it. A positive comparison
therefore gives equality after restoring the functions on *both* sides.
The code's separate obligation concerns only machines its executions reach.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

namespace MachineKey

def mode (hdr : P → ActId → Atomic) (fs : List (Frame P)) (x : Mode P) : Mode P :=
  match fs, x with
  | f :: _, .atomic o h seen next => .atomic o { hdr f.point f.act with beside := h.beside } seen next
  | _, _ => x

def pending (W : Owned → List ObjId) : Pending → Pending
  | .release p _ => .release p W
  | other => other

def attempt (hdr : P → ActId → Atomic) (a : GuardAttempt P) : GuardAttempt P :=
  match a.frames with
  | [] => a
  | f :: _ => { a with header := { hdr f.point f.act with beside := a.header.beside } }

def strand (hdr : P → ActId → Atomic) (W : Owned → List ObjId) (x : Strand P) : Strand P :=
  { x with
    mode := mode hdr x.frames x.mode
    attempt := x.attempt.map (attempt hdr)
    pending := x.pending.map (pending W)
    resultRelease := x.resultRelease.map fun _ => W }

/-- An atomic header needs its frame. A nonempty join may contain a combining function. -/
def sameMode [DecidableEq P] (fs : List (Frame P)) (x y : Mode P) : Bool :=
  x.sameB y || match fs, x, y with
    | _ :: _, .atomic o h seen n, .atomic o' h' seen' n' =>
      decide (o = o') && decide (h.beside = h'.beside) && decide (seen = seen') && decide (n = n')
    | _, _, _ => false

def samePending : Pending → Pending → Bool
  | .release p _, .release q _ => decide (p = q)
  | x, y => x.sameB y

/-- Under the common-walk premise only the presence of a walk is data. -/
def sameResultRelease (x y : Option (Owned → List ObjId)) : Bool := x.isSome == y.isSome

end MachineKey

open MachineKey

/-- Supply each atomic header at the point of its running activation, and
each release walk at creation and in a strand's pending steps. -/
def Machine.fixUp (hdr : P → ActId → Atomic) (W : Owned → List ObjId) (m : Machine P) : Machine P :=
  { m with strands := m.strands.map (strand hdr W), walks := m.walks.map fun e => (e.1, W) }

def Machine.sameKeyB [DecidableEq P] : Machine P → Machine P → Bool :=
  Machine.compareWith (Strand.compareWith sameMode samePending sameResultRelease)
    (fun xs ys => decide (xs.map Prod.fst = ys.map Prod.fst))

/-- Reachable machines already carry exactly the functions supplied by the code. -/
def CodeFixed [Code C P] (c : C) (hdr : P → ActId → Atomic) (W : Owned → List ObjId) : Prop :=
  ∀ env m, Reaches c env (Machine.start c) m → m.fixUp hdr W = m

variable (hdr : P → ActId → Atomic) (W : Owned → List ObjId)

theorem fixUp_trace (m : Machine P) : (m.fixUp hdr W).trace = m.trace := rfl

theorem fixUp_withTrace (m : Machine P) (t : Array Event) :
    ({ m with trace := t } : Machine P).fixUp hdr W = { m.fixUp hdr W with trace := t } := rfl

theorem fixUp_forget (m : Machine P) : m.forget.fixUp hdr W = (m.fixUp hdr W).forget := by
  have he : strand hdr W ∘ Strand.unstep = Strand.unstep ∘ strand hdr W := rfl
  simp only [Machine.fixUp, Machine.forget, List.map_map, he]

private theorem map_same {α : Type} {cmp : α → α → Bool} {f : α → α}
    (he : ∀ {x y}, cmp x y = true → f x = f y) {xs ys : List α}
    (h : listSameB cmp xs ys = true) : xs.map f = ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [listSameB]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listSameB] at h
    | cons y ys =>
      simp only [listSameB, Bool.and_eq_true] at h
      rw [List.map_cons, List.map_cons, he h.1, ih h.2]

private theorem pending_same {x y : Pending} (h : samePending x y = true) :
    pending W x = pending W y := by
  cases x <;> cases y <;> simp [samePending, Pending.sameB, pending] at h ⊢ <;> exact h

variable [DecidableEq P]

private theorem mode_same {fs : List (Frame P)} {x y : Mode P} (h : sameMode fs x y = true) :
    mode hdr fs x = mode hdr fs y := by
  simp only [sameMode, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Mode.eq_of_sameB h]
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, beside⟩, rfl⟩, rfl⟩ := h
      simp only [mode, beside]
    · cases h

private theorem resultRelease_same {x y : Option (Owned → List ObjId)} (h : sameResultRelease x y = true) :
    x.map (fun _ => W) = y.map (fun _ => W) := by
  cases x <;> cases y <;> simp_all [sameResultRelease]

private theorem attempt_same {x y : Option (GuardAttempt P)} (h : sameAttempt sameMode x y = true) :
    x.map (attempt hdr) = y.map (attempt hdr) := by
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · cases h
  · cases h
  obtain ⟨o, hd, p, fs, r, name, origin, base⟩ := a
  obtain ⟨o', hd', p', fs', r', name', origin', base'⟩ := b
  simp only [sameAttempt, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hf, rfl, rfl, rfl, rfl, hm⟩ := h
  subst fs'
  cases fs with
  | nil => cases hm
  | cons f rest =>
    simp only [sameMode, Mode.sameB, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨rfl, beside⟩, _⟩, rfl⟩ := hm
    simp only [Option.map_some, attempt, beside]

private theorem strand_same {x y : Strand P}
    (h : Strand.compareWith sameMode samePending sameResultRelease x y = true) :
    strand hdr W x = strand hdr W y := by
  cases x
  cases y
  simp only [Strand.compareWith, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, rfl, hm, hp, rfl, rfl, rfl, rfl, rfl, hr, rfl, rfl, rfl, rfl, hw, rfl, rfl, ha, rfl, rfl⟩ := h
  obtain rfl := redirect_eq_of_sameB hr
  simp only [strand, mode_same hdr hm, map_same (cmp := samePending) (f := pending W) (pending_same W) hp,
    resultRelease_same W hw, attempt_same hdr ha]

theorem fixUp_of_sameKeyB {m n : Machine P} (h : m.sameKeyB n = true) :
    m.fixUp hdr W = n.fixUp hdr W := by
  cases m
  cases n
  simp only [Machine.sameKeyB, Machine.compareWith, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, rfl, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have he := congrArg (List.map fun o : ObjId => (o, W)) hw
  simp only [List.map_map, Function.comp_def] at he
  simp only [Machine.fixUp, map_same (cmp := Strand.compareWith sameMode samePending sameResultRelease)
    (f := strand hdr W) (strand_same hdr W) hs, he]

end Kernel
