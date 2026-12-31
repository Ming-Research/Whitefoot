module

public import Whitefoot.ConcurrencyProof.CellRows
public import Whitefoot.ConcurrencyProof.VariedStep
public import Whitefoot.OwnProofs.ExitOthers

/-! # The steps of an accumulating row and of the release it owes

A row that accumulates a cell ends in a transfer, which may leave a scope, and
owes the release of the value it displaced first. From two machines that differ
in their stores alone, the row's step leaves machines that do
(`transferAlike`), and the release of an integer or a `Bool` empties the
temporary in both, so that they differ at the cells alone again
(`emptiesAlike`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open MoreHandles FrameStep

variable {C P : Type} {V : Root → Bool} {ks ls : List (Root × Held)} {m m' n : Machine P} {s : StrandId}
  {es : List Effect}

/-- What a strand owes after a transfer, each release at the place it reaches. -/
def owes (st : Strand P) : Control P → List Pending
  | .scopeExit _ rel _ => rel.map fun (p, w) => .release (st.reached p) w
  | _ => []

/-- A control that goes on at a point, ending a scope or not. -/
def Transfers (ctl : Control P) : Prop := (∃ q, ctl = .goto q) ∨ ∃ gone rel q, ctl = .scopeExit gone rel q

/-- A step at a row that is defined is that row's control. -/
theorem rowStep_ok [Code C P] {c : C} {env : Env} {m : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {s₁ : Store} {evs : List RowEvent} {ctl : Control P} (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl) :
    rowStep c env m st = applyControl env
      ((({ m with store := s₁ } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs))
      st f fs ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  unfold rowStep
  split
  · rename_i none_
    cases none_.symm.trans frames
  · rename_i g gs some_
    cases some_.symm.trans frames
    rw [row]

/-- A step at a row that is stuck is stuck for the row's reason. -/
theorem rowStep_stuck [Code C P] {c : C} {env : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {why : String} (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) :
    rowStep c env m st = .stop (.stuck why) := by
  unfold rowStep
  split
  · rename_i none_
    cases none_.symm.trans frames
  · rename_i g gs some_
    cases some_.symm.trans frames
    rw [row]

/-- A row that ends in a transfer, run alike from two stores, makes one step
from both machines, whose stores then differ where the row's do. -/
theorem transferAlike [Code C P] {c : C} {env : Env} (h : Vary mask V ks ls m n) {W : Root → Bool}
    (raw : stepStrand c env m s = .next m' es) {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (found : m.strand? s = some st) (run : st.mode = .run) (idle : st.pending = []) (frames : st.frames = f :: fs)
    {s₁ t₁ : Store} {evs : List RowEvent} {ctl : Control P} (goes : Transfers ctl)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl)
    (row' : execRow st.reach (Code.rowAt c f.point f.act) n.store [] = .ok t₁ evs ctl)
    (same : s₁.without W = t₁.without W) (ordered : order mask t₁ = order mask s₁) :
    (∃ q, m'.strand? s = some { st with
      steps := st.steps + 1, frames := { f with point := q } :: fs, pending := owes st ctl }) ∧
    ∃ n', stepStrand c env n s = .next n' es ∧ Vary mask W (goneRoots W s₁) (goneRoots W t₁) m' n' := by
  obtain ⟨running, ⟨st', found', active⟩, room⟩ := stepStrand_next_shape raw
  cases found.symm.trans found'
  have hid : st.id = s := StepWalk.found_id found
  have running' : n.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have room' : n.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  have foundN := (h.strand s).trans found
  have base : Vary mask W (goneRoots W s₁) (goneRoots W t₁)
      ((({ m with store := s₁ } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
        (RowEvent.accesses evs))
      ((({ n with store := t₁ } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
        (RowEvent.accesses evs)) := by
    refine Vary.claims (Vary.emit ?_ _ _) _
    obtain ⟨t, rfl, _⟩ := h.out
    exact .of (t := t₁) rfl (alikeOf same ordered)
  have here : stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
    simp only [stepStrand, running, found, active, room, idle, run, Bool.false_eq_true, ↓reduceIte]
  have next : stepStrand c env n s = rowStep c env n { st with steps := st.steps + 1 } := by
    simp only [stepStrand, running', foundN, active, room', idle, run, Bool.false_eq_true, ↓reduceIte]
  have row₁ : execRow ({ st with steps := st.steps + 1 } : Strand P).reach (Code.rowAt c f.point f.act) m.store [] =
      .ok s₁ evs ctl := row
  have row₂ : execRow ({ st with steps := st.steps + 1 } : Strand P).reach (Code.rowAt c f.point f.act) n.store [] =
      .ok t₁ evs ctl := row'
  rw [here, rowStep_ok (st := { st with steps := st.steps + 1 }) frames row₁] at raw
  rw [rowStep_ok (st := { st with steps := st.steps + 1 }) frames row₂] at next
  rcases goes with ⟨q, rfl⟩ | ⟨gone, rel, q, rfl⟩
  · simp only [applyControl] at raw next
    cases raw
    refine ⟨⟨q, ?_⟩, _, next, base.setStrand _⟩
    refine (strand?_setStrand_self (st := _) (t := s) _ ?_ (y := st) ?_).trans ?_
    · exact hid
    · unfold Machine.strand?
      rw [Machine.noteClaims_strands, Machine.emit_strands]
      exact found
    · simp only [owes, idle]
  · simp only [applyControl] at raw next
    split at raw <;> try contradiction
    rename_i admits
    rw [ite_eq_left admits] at next
    cases raw
    refine ⟨⟨q, ?_⟩, _, next, ?_⟩
    · refine (strand?_setStrand_self (st := _) (t := s) _ ?_ (y := st) ?_).trans ?_
      · exact hid
      · split
        · unfold Machine.strand?
          rw [Machine.noteClaims_strands, Machine.emit_strands]
          exact found
        · unfold Machine.strand?
          rw [Machine.emit_strands, Machine.noteClaims_strands, Machine.emit_strands]
          exact found
      · simp only [owes, idle, List.nil_append, List.map_map]
        rfl
    · refine Vary.setStrand ?_ _
      split
      · exact base
      · exact base.emit _ _

/-! ## The release of the displaced value -/

/-- A value whose release does nothing but take it. -/
def Plain (w : Owned → List ObjId) (v : Owned) : Prop := v.allocations = 0 ∧ w v = []

/-- The release of the temporary that holds each run's own old value: the same
step from both machines, which leaves the temporary empty in both. -/
theorem emptiesAlike [Code C P] {c : C} {env : Env} {own : ActId} {y : String}
    (h : Vary mask (withOld V (.binding own y)) ks ls m n) (apart : V (.binding own y) = false)
    (raw : stepStrand c env m s = .next m' es) {st : Strand P} {w : Owned → List ObjId} {rest : List Pending}
    (found : m.strand? s = some st) (owed : st.pending = .release (.binding own y) w :: rest) {u u' : Owned}
    (here : m.store.root? (.binding own y) = some (.owned u))
    (here' : n.store.root? (.binding own y) = some (.owned u')) (plain : Plain w u) (plain' : Plain w u') :
    m'.strand? s = some { st with steps := st.steps + 1, pending := rest } ∧
    ∃ n', stepStrand c env n s = .next n' es ∧ Vary mask V (goneRoots V m.store) (goneRoots V n.store) m' n' := by
  obtain ⟨running, ⟨st', found', active⟩, room⟩ := stepStrand_next_shape raw
  cases found.symm.trans found'
  have hid : st.id = s := StepWalk.found_id found
  have running' : n.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have room' : n.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  have foundN := (h.strand s).trans found
  have step : ∀ (k : Machine P) (v : Owned), k.store.root? (.binding own y) = some (.owned v) → Plain w v →
      pendingStep k { st with steps := st.steps + 1, pending := rest } (.release (.binding own y) w) =
        .next (((({ k with store := k.store.setRoot (.binding own y) none } : Machine P).emit st.id
          [.access { kind := .consume, place := .binding own y }])).setStrand
            { st with steps := st.steps + 1, pending := rest }) [] := by
    intro k v held flat
    have g : k.store.get? (.binding own y) = some (.owned v) := held
    have p : k.store.put (.binding own y) none = some (k.store.setRoot (.binding own y) none) := rfl
    simp only [pendingStep, release, g, p, flat.1, flat.2, BEq.rfl, ↓reduceIte, endHandles, List.map_nil,
      List.nil_append]
  rw [stepStrand_pending running found active room owed, step m u here plain] at raw
  cases raw
  have next := stepStrand_pending (c := c) (env := env) running' foundN active room' owed
  rw [step n u' here' plain'] at next
  refine ⟨?_, _, next, ?_⟩
  · refine strand?_setStrand_self (st := _) (t := s) _ ?_ (y := st) ?_
    · exact hid
    unfold Machine.strand?
    rw [Machine.emit_strands]
    exact found
  · refine (Vary.emit ?_ _ _).setStrand _
    obtain ⟨t, rfl, al⟩ := h.out
    refine .of (t := t.setRoot (.binding own y) none) rfl ⟨?_, goneRoots_setRoot apart _, goneRoots_setRoot apart _,
      by simp only [order_setRoot, al.ordered]⟩
    have only : ∀ k : Store, (k.setRoot (.binding own y) none).without V = k.without (withOld V (.binding own y)) := by
      intro k
      refine congrArg (fun l => ({ k with roots := l } : Store)) ?_
      show (k.roots.filter (·.1 != _)).filter (fun x => !V x.1) = _
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      simp only [withOld, Bool.not_or, bne]
    rw [only, only]
    exact al.same

end Varied
end Kernel
