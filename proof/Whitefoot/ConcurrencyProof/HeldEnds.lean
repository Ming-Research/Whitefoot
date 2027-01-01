module

public import Whitefoot.ConcurrencyProof.CellSteps

/-! # The end of an activation in which the runs differ

A function a member calls may keep a cell's old value in a temporary of its own.
The return ends its activation while the temporary is bound, and so does the end
of the activation a self-tail transfer replaces. Neither reads what the bindings
hold but to ask whether one has something to release, and both record the roots
that end, whose order agrees because this activation holds no cell. So from two machines
that differ at `V` such a step is one step, after which they differ at the
bindings of `V` in the other activations alone (`leaving`, `endsAlike`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine, for the comparison of runs in part L12 (#2186).
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open MoreHandles FrameStep

variable {C P : Type} {V : Root → Bool} {ks ls : List (Root × Held)} {act : ActId} {s : StrandId}

/-- The root is no binding of the activation. -/
def stays (act : ActId) (r : Root) : Bool :=
  match r with
  | .binding a _ => a != act
  | _ => true

/-- The roots of `V` once the activation has ended. -/
def leaving (V : Root → Bool) (act : ActId) (r : Root) : Bool := V r && stays act r

theorem leaving_free {r : Root} (free : V r = false) : leaving V act r = false := by
  simp only [leaving, free, Bool.false_and]

/-- The end of an activation keeps what a root of another holds. -/
theorem root?_left {r : Root} (there : leaving V act r = true) (t : Store) :
    (t.dropActivation act).root? r = t.root? r := by
  have kept : stays act r = true := ((Bool.and_eq_true _ _).mp there).2
  change ((t.roots.filter fun x => stays act x.1).find? (·.1 == r)).map Prod.snd = _
  rw [own_find?_filter_of_keeps _ _ (fun x hx => by rw [beq_iff_eq.mp hx]; exact kept)]
  rfl

theorem without_left (V : Root → Bool) (act : ActId) (t : Store) :
    (t.dropActivation act).without (leaving V act) = (t.dropActivation act).without V := by
  refine congrArg (fun l => ({ t.dropActivation act with roots := l } : Store)) ?_
  refine List.filter_congr fun x mem => ?_
  have kept : stays act x.1 = true := by
    obtain ⟨r, v⟩ := x
    have kept := (List.mem_filter.mp mem).2
    cases r <;> first | exact kept | rfl
  show (!(V x.1 && stays act x.1)) = !V x.1
  rw [kept, Bool.and_true]

theorem Alike.leave {t u : Store} (h : Alike mask V ks ls t u) (act : ActId) :
    Alike mask (leaving V act) (goneRoots (leaving V act) (t.dropActivation act))
      (goneRoots (leaving V act) (u.dropActivation act)) (t.dropActivation act) (u.dropActivation act) :=
  alikeOf (by rw [without_left, without_left, ← drop_without, ← drop_without, h.same])
    (by rw [order_drop, order_drop, h.ordered])

variable {m m' n : Machine P} {b : Nat} {es : List Effect}

theorem Vary.leave (h : Vary mask V ks ls m n) (act : ActId) :
    Vary mask (leaving V act) (goneRoots (leaving V act) (m.store.dropActivation act))
      (goneRoots (leaving V act) (n.store.dropActivation act)) (m.dropActivation act) (n.dropActivation act) := by
  obtain ⟨t, rfl, al⟩ := h.out
  exact .of (t := t.dropActivation act) rfl (al.leave act)

theorem Quiet.leave (h : Quiet V b m) (act : ActId) : Quiet (leaving V act) b m := by
  intro e he a kind
  exact leaving_free (h e he a kind)

theorem activation_held (t : Store) (act : ActId) : t.activation act = t.held act [] := by
  unfold Store.activation Store.held
  refine congrArg (fun f => t.roots.filterMap f) (funext fun x => ?_)
  obtain ⟨r, v⟩ := x
  cases r <;> simp

/-- The values of an activation's bindings among the entries `xs` have nothing to
release. -/
def Flat (xs : List (Root × Held)) (act : ActId) : Prop :=
  ∀ x v, (Root.binding act x, v) ∈ xs → v.releaseWork = false

theorem Vary.orderedEnd (h : Vary mask V ks ls m n) (away : Away mask act) :
    activationEnd n act = activationEnd m act := by
  obtain ⟨t, rfl, al⟩ := h.out
  unfold activationEnd
  dsimp only
  rw [al.orderedRoots away]

/-- A return to a caller, from machines that differ at `V`. -/
theorem returnAlike {env : Env} {st : Strand P} {f g : Frame P} {rest : List (Frame P)} {results : List Owned}
    {xs : List Access} {es' : List Effect} (h : Vary mask V ks ls m n) (away : Away mask f.act)
    (ok : applyControl env m st f (g :: rest) (.ret results) xs es = .next m' es') (rec : Open b m)
    (quiet : Quiet V b m') (flat : Flat (ks ++ ls) f.act) :
    ∃ n', applyControl env n st f (g :: rest) (.ret results) xs es = .next n' es' ∧
      (∃ ks' ls', Vary mask (leaving V f.act) ks' ls' m' n') ∧
      ∀ r, leaving V f.act r = true → n'.store.root? r = n.store.root? r := by
  simp only [applyControl] at ok ⊢
  by_cases joined : (!f.children.isEmpty) = true
  · rw [ite_eq_left joined] at ok
    cases ok
  rw [ite_eq_right joined] at ok ⊢
  simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok ⊢
  by_cases each : (!f.dests.isEmpty && results.length != f.dests.length) = true
  · rw [ite_eq_left each] at ok
    cases ok
  rw [ite_eq_right each] at ok ⊢
  by_cases kept : (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true
  · rw [ite_eq_left kept] at ok
    cases ok
  rw [ite_eq_right kept] at ok
  by_cases received : (!!f.dests.isEmpty && results.any Owned.releaseWork) = true
  · rw [ite_eq_left received] at ok
    cases ok
  rw [ite_eq_right received] at ok
  split at ok <;> try contradiction
  rename_i m₁ writes
  cases ok
  have quiet₁ : Quiet V b m₁ := quiet
  have rec' : Open b ((m.emit st.id (activationEnd m f.act)).dropActivation f.act) :=
    rec.goes (((Goes.refl _).emit _ _).same rfl rfl)
  have left := (h.emit st.id (activationEnd m f.act)).leave f.act
  obtain ⟨n₁, e₁, h₁⟩ := left.writes writes (Quiet.writes (quiet₁.leave f.act) writes rec')
  rw [h.store.held_work fun x v mem => .inr (flat x v mem), ite_eq_right kept, ite_eq_right received, h.orderedEnd away]
  simp only [e₁]
  refine ⟨_, rfl, ⟨_, _, h₁.setStrand _⟩, fun r hr => ?_⟩
  have at_ : n₁.store.root? r = ((n.emit st.id (activationEnd m f.act)).store.dropActivation f.act).root? r :=
    kept_right left.store h₁.store hr
  exact at_.trans ((root?_left hr _).trans (by rw [emit_store]))

/-- The next step of strand `s` ends the activation: it returns to a caller, or it
is the end of one that a self-tail transfer replaced. -/
inductive Ending [Code C P] (c : C) (m : Machine P) (s : StrandId) (act : ActId) : Prop
  | returns {st : Strand P} {f g : Frame P} {rest : List (Frame P)} {t : Store} {evs : List RowEvent}
      {results : List Owned} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: g :: rest → f.act = act →
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.ret results) → Ending c m s act
  | drops {st : Strand P} {rest : List Pending} :
      m.strand? s = some st → st.pending = .drop act :: rest → Ending c m s act

/-- The step that ends an activation, from machines that differ at `V`, whose
values there have nothing to release. -/
theorem endsAlike [Code C P] [RecordFree C P] {c : C} {env : Env} (h : Vary mask V ks ls m n) (raw : stepStrand c env m s = .next m' es)
    (bare : m.unrecorded = m) (away : Away mask act) (inv : Inv m) (ends : Ending c m s act) (quiet : Quiet V m.trace.size m') (flat : Flat (ks ++ ls) act) :
    ∃ n', stepStrand c env n s = .next n' es ∧ (∃ ks' ls', Vary mask (leaving V act) ks' ls' m' n') ∧
      ∀ r, leaving V act r = true → n'.store.root? r = n.store.root? r := by
  have opened : Open m.trace.size m := ⟨inv.record, Nat.le_refl _⟩
  obtain ⟨running, ⟨st', found', active'⟩, room⟩ := stepStrand_next_shape raw
  have running' : n.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have room' : n.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  cases ends with
  | drops found owed =>
    rename_i st rest
    obtain rfl := Option.some.inj (found.symm.trans found')
    have foundN := (h.strand s).trans found
    rw [stepStrand_pending running found active' room owed] at raw
    rw [stepStrand_pending running' foundN active' room' owed]
    simp only [pendingStep] at raw ⊢
    by_cases kept : (m.store.activation act).any Held.releaseWork = true
    · rw [ite_eq_left kept] at raw
      cases raw
    rw [ite_eq_right kept] at raw
    cases raw
    have same : (n.store.activation act).any Held.releaseWork = (m.store.activation act).any Held.releaseWork := by
      rw [activation_held, activation_held]
      exact h.store.held_work fun x v mem => .inr (flat x v mem)
    rw [same, ite_eq_right kept, h.orderedEnd away]
    have left := (h.emit st.id (activationEnd m act)).leave act
    exact ⟨_, rfl, ⟨_, _, left.setStrand _⟩, fun r hr =>
      (root?_left hr (n.emit st.id (activationEnd m act)).store).trans (by rw [emit_store])⟩
  | returns found run idle frames same row =>
    rename_i st f g rest t evs results
    obtain rfl := Option.some.inj (found.symm.trans found')
    subst same
    have foundN := (h.strand s).trans found
    have here : stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
      simp only [stepStrand, running, found, active', room, idle, run, Bool.false_eq_true, ↓reduceIte]
    have next : stepStrand c env n s = rowStep c env n { st with steps := st.steps + 1 } := by
      simp only [stepStrand, running', foundN, active', room', idle, run, Bool.false_eq_true, ↓reduceIte]
    have noneM := Machine.bare_members bare
    have noneN : n.memberWindows = [] := by
      obtain ⟨_, rfl, _⟩ := h.out
      exact noneM
    have windows := Machine.bare_strand bare found
    rw [here, rowStep_ok noneM (st := { st with steps := st.steps + 1 }) windows frames row] at raw
    obtain ⟨opened', free⟩ := rowFree found active' run idle frames row rfl raw opened quiet
    obtain ⟨u, row', al⟩ := h.store.row _ row free
    rw [next, rowStep_ok noneN (st := { st with steps := st.steps + 1 }) windows frames row']
    have base := ((h.withStore al).emit st.id (evs.map RowEvent.toEvKind)).claims (RowEvent.accesses evs)
    obtain ⟨n', taken, vary, others⟩ := returnAlike base away raw opened' quiet flat
    refine ⟨n', taken, vary, fun r hr => (others r hr).trans ?_⟩
    have at_ : u.root? r = n.store.root? r := kept_right h.store al ((Bool.and_eq_true _ _).mp hr).1
    refine Eq.trans (congrArg (fun z : Store => z.root? r) ?_) at_
    rw [Machine.noteClaims_store, emit_store]

end Varied
end Kernel
