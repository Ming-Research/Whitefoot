module

public import Whitefoot.ConcurrencyProof.SilentPaths

/-! # Replaying a visible turn over a silent extension -/

@[expose] public section


namespace Kernel.AccessComparison

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q r : Machine P}
  {a b : StepSource} {root : Root} {e : Event}

/-- Each edge avoids the activation of the binding, even if the
binding is empty at both cuts. -/
inductive Avoid (c : C) (env : Env) (root : Root) : Machine P → Machine P → Prop where
  | nil (m : Machine P) : Avoid c env root m m
  | cons {m n p : Machine P} {s : StepSource} : stepAt c env.unordered m s = some n →
      unrecorded (stepEvents m n) = [] → (∀ act ∈ m.stepActs n s.concerns, ∀ name, root ≠ .binding act name) →
      Avoid c env root n p → Avoid c env root m p

structure LocalRead (c : C) (env : Env) (root : Root) {α : Type} (read : Machine P → α) : Prop where
  silent : ∀ {m n : Machine P} {s}, Reached c env m → stepAt c env.unordered m s = some n →
    unrecorded (stepEvents m n) = [] → (∀ act ∈ m.stepActs n s.concerns, ∀ name, root ≠ .binding act name) →
    read m = read n
  alike : ∀ {m n}, Reached c env m → Reached c env n → Machine.Alike m n → read m = read n

theorem Avoid.read {α : Type} {f : Machine P → α} (h : Avoid c env root m n)
    (reach : Reached c env m) (law : LocalRead c env root f) : f m = f n := by
  induction h with
  | nil => rfl
  | cons step quiet spare _ ih =>
    exact (law.silent reach step quiet spare).trans (ih (reach.tail step))

theorem rootRead (c : C) (env : Env) (root : Root) :
    LocalRead c env root (fun m : Machine P => m.store.root? root) where
  alike := fun _ _ h => h.store root
  silent := by
    intro m n s reach step quiet spare
    apply Eq.symm
    apply Classical.byContradiction
    intro ne
    have diff : n.store.get? ⟨root, []⟩ ≠ m.store.get? ⟨root, []⟩ := by
      simpa [Store.get?] using ne
    rcases frameWrites C P c env.unordered m n s _ reach step diff with
      ⟨e, he, _, kind, _⟩ | ⟨act, name, eq, change⟩
    · obtain ⟨b, window⟩ := silent_kind quiet he
      cases window.symm.trans kind
    · exact spare act (StepSquare.stepActs_of_changed change) name eq

theorem actRead (c : C) (env : Env) {act : ActId} {name : String} (eq : root = .binding act name) :
    LocalRead c env root (fun m : Machine P => act ∈ m.store.acts) where
  alike := fun _ _ h => propext (h.acts act)
  silent := by
    intro m n s _ _ _ spare
    exact propext (Classical.byContradiction fun change =>
      spare act (StepSquare.stepActs_of_changed change) name eq)

theorem objectRead (c : C) (env : Env) (root : Root) (o : ObjId) :
    LocalRead c env root (fun m : Machine P => m.obj? o) where
  alike := fun _ _ h => h.objects o
  silent := by
    intro m n s reach step quiet _
    apply Eq.symm
    apply Classical.byContradiction
    intro ne
    obtain ⟨e, he, named⟩ := (FrameStep.stepAt_rel
      (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).objects o ne
    obtain ⟨b, window⟩ := silent_kind quiet he
    simp [Event.objects, window, EvKind.objectUse] at named

/-- A window record names no root. -/
theorem records_unnamed {e : Event} {root : Root} (names : e.names root) : e.kind.records = false := by
  cases kind : e.kind with
  | window b => simp [Event.names, kind] at names
  | _ => rfl

/-- Only a continuing turn needs a common extension after replay.
An ending turn still gives its events and all the input observations. -/
theorem Silent.lift (path : Silent c env m n) (I : Inputs c env) (reach : Reached c env m)
    (free : ¬ Race m.trace) (step : stepAt c env.unordered m a = some p)
    (live : a ≠ .terminate) (visible : unrecorded (stepEvents m p) ≠ []) :
    ∃ q, stepAt c env.unordered n a = some q ∧ EventsAlike (stepEvents n q) (stepEvents m p) ∧
      q.ended = p.ended ∧
      (∀ e ∈ stepEvents m p, ∀ root, e.names root → Avoid c env root m n) ∧
      (p.ended = none → ∃ r, Silent c env p r ∧ Machine.Alike r q) := by
  induction path generalizing p with
  | nil => exact ⟨_, step, .refl _, rfl, fun _ _ _ _ => .nil _, fun _ => ⟨_, .nil _, .refl _⟩⟩
  | @cons x y z s next quiet rest ih =>
    have ne : a ≠ s := by
      rintro rfl
      obtain rfl := Option.some.inj (step.symm.trans next)
      exact visible quiet
    have F : Fork c env x p y a s := ⟨I, reach, free, step, next, live, ne, quiet⟩
    obtain ⟨w, side⟩ := F.replay
    have vis : unrecorded (stepEvents y w) ≠ [] := by
      intro empty
      exact visible (by simpa [empty] using side.events.symm.1)
    obtain ⟨v, last, events, ended, avoid, after⟩ := ih (reach.tail next)
      (quiet_free reach next quiet free) side.stepN vis
    refine ⟨v, last, events.trans side.events, ended.trans side.ended, ?_, ?_⟩
    · intro e he root names
      obtain ⟨d, hd, al⟩ := side.events.mem he (records_unnamed names)
      refine .cons next quiet ?_ (avoid d hd root (al.names names))
      intro act mem name eq
      exact F.beside.1.names e he act mem name (eq ▸ names)
    · intro running
      obtain ⟨u, t, left, right, silent, _, alike⟩ := F.diamond running
      obtain rfl := Option.some.inj (side.stepN.symm.trans right)
      obtain ⟨d, suffix, eq⟩ := after (side.ended.trans running)
      obtain ⟨d', more, al⟩ := suffix.copy ((reach.tail next).tail side.stepN)
        ((reach.tail step).tail left) alike.symm
      exact ⟨d', .cons left silent more, al.symm.trans eq⟩

end Kernel.AccessComparison

namespace Kernel.AccessComparison

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q : Machine P} {a : StepSource}

/-- The extensions are available to readers with their own local laws. -/
def Compared (c : C) (env : Env) (root : Root) (m n : Machine P) : Prop :=
  ∃ u v, Avoid c env root m u ∧ Avoid c env root n v ∧
    Reached c env u ∧ Reached c env v ∧ Machine.Alike u v

theorem Compared.read {root : Root} {α : Type} {f : Machine P → α}
    (h : Compared c env root m n) (left : Reached c env m) (right : Reached c env n)
    (law : LocalRead c env root f) : f m = f n := by
  obtain ⟨_, _, x, y, u, v, same⟩ := h
  exact (x.read left law).trans ((law.alike u v same).trans (y.read right law).symm)

/-- At a common extension both replays have the same source.
After dropping window records, the blocks agree event by event, allowing
the roots named by each scope end in any order (`EventsAlike`). -/
theorem Meet.visible (h : Meet c env m n) (I : Inputs c env)
    (left : Reached c env m) (right : Reached c env n) (free : ¬ Race m.trace)
    (free' : ¬ Race n.trace) (x : stepAt c env.unordered m a = some p)
    (y : stepAt c env.unordered n a = some q) (live : a ≠ .terminate)
    (vx : unrecorded (stepEvents m p) ≠ []) (vy : unrecorded (stepEvents n q) ≠ []) :
    EventsAlike (stepEvents m p) (stepEvents n q) ∧ p.ended = q.ended ∧
    (∀ e ∈ stepEvents m p, ∀ root, e.names root → Compared c env root m n) ∧
    (p.ended = none → Meet c env p q) := by
  obtain ⟨u, v, l, r, same⟩ := h
  have ru := l.reached left
  have rv := r.reached right
  obtain ⟨w, sw, ew, endw, aw, postw⟩ := l.lift I left free x live vx
  obtain ⟨d, sd, ed, endd, ad, postd⟩ := r.lift I right free' y live vy
  obtain ⟨j, sj, label, al⟩ := alikeRespectsSteps C P c env u v w a ru rv same sw
  obtain rfl := Option.some.inj (sd.symm.trans sj)
  have blocks := (ew.symm.trans label.2.1.symm).trans ed
  have ends := endw.symm.trans (al.ended.trans endd)
  refine ⟨blocks, ends, ?_, ?_⟩
  · intro e he root names
    obtain ⟨e', he', like⟩ := blocks.symm.mem he (records_unnamed names)
    exact ⟨u, v, aw e he root names, ad e' he' root (like.names names), ru, rv, same⟩
  · intro run
    obtain ⟨_, l', x'⟩ := postw run
    obtain ⟨_, r', y'⟩ := postd (ends.symm.trans run)
    exact ⟨_, _, l', r', x'.trans (al.trans y'.symm)⟩

end Kernel.AccessComparison
