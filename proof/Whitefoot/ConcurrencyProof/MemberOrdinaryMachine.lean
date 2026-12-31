module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.OwnProofs.Overlap

/-! # Ordinary storage along the actual execution

Use the contexts of the endpoint to compare identifiers selected at
different points on a path. A member, including an in-order frame, stays
on its starter's side of each context boundary.
-/

@[expose] public section


namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : CellDomain}

theorem appendPath {u v t : Machine P} (p : Reaches c env u v) (q : Reaches c env v t) :
    Reaches c env u t := by
  induction p with
  | refl => exact q
  | step _ _ _ _ step _ ih => exact .step _ _ _ _ step (ih q)

/-- No step leaves an ended machine, so every machine on a path to an
unended endpoint is unended. This excludes the host's termination. -/
theorem openBefore {u v : Machine P} (path : Reaches c env u v) (running : v.ended = none) :
    u.ended = none := by
  cases h : u.ended with
  | none => rfl
  | some _ =>
    rw [reaches_from_ended path (by simp [h]), h] at running
    cases running

def Same (m : Machine P) (y z : StrandId) : Prop :=
  ∀ x, IsContext m x → (x <+: y ↔ x <+: z)

theorem Same.refl {m : Machine P} {y : StrandId} : Same m y y := fun _ _ => Iff.rfl

theorem Same.symm {m : Machine P} {y z : StrandId} (p : Same m y z) :
    Same m z y := fun x h => (p x h).symm

theorem Same.trans {m : Machine P} {y z w : StrandId} (p : Same m y z) (q : Same m z w) :
    Same m y w := fun x h => (p x h).trans (q x h)

def Local (m : Machine P) (y : StrandId) (p : Place) : Prop :=
  ∀ act name, p.root = .binding act name → Same m y act.1

def CopyNames (r : StrandReach) : Prop :=
  ∀ e ∈ r.redirect, e.2.outsideCopies = false

structure AtPoint (m u : Machine P) : Prop where
  frames : ∀ t ∈ u.strands, ∀ f ∈ t.frames, f.act.1 = f.origin ∧ t.id <+: f.origin
  names : ∀ t ∈ u.strands, CopyNames t.reach
  selected : ∀ t ∈ u.strands, ∀ f ∈ t.frames, ∀ p, LocalTo [u.store] f.act t.reach.redirect p →
    Local m t.id p
  redirect : ∀ t ∈ u.strands, ∀ p, Local m t.id p → Local m t.id (t.reached p)
  contexts : ∀ x, IsContext u x → IsContext m x
  live : ∀ t ∈ u.strands, t.completed = false → ∀ o ∈ t.reach.holding,
    ∃ ob, u.obj? o = some ob ∧ ob.live = true
  /-- An object an unfinished strand reaches through a statement is held by
  a strand of the machine: its own statement's, or the one its starter's
  statement holds [SHARE-3]. -/
  holders : ∀ t ∈ u.strands, t.completed = false → ∀ o ∈ t.reach.holding,
    ∃ r ∈ u.strands, o ∈ r.holding

/-- Facts about a single actual step of a source concerning strand `s`,
with its events still present at the endpoint. A context may start or join
a child whose own context differs, but no unfinished strand of that child is
then running. A host production writes only places its waiting strand
selected, at that strand's origin. -/
structure During (m u v : Machine P) (s : StrandId) : Prop where
  recorded : ∀ e ∈ stepEvents u v, e.origin = u.originOf s ∧ ∃ i : Nat, m.trace[i]? = some e
  acts : ∀ act, ¬ (act ∈ u.store.acts ↔ act ∈ v.store.acts) →
    u.originOf s <+: act.1 ∧ ∀ t ∈ u.strands, t.completed = false →
      Same m t.id act.1 → Same m t.id s
  writes : ∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a → a.writes = true →
    ∀ t ∈ u.strands, t.completed = false → OrdinaryRoot a.place.root → Local m t.id a.place →
      (∀ o, a.place.root = .state o → o ∈ t.reach.holding) → Same m t.id s

structure OnPath (c : C) (env : Env) (m : Machine P) : Prop where
  point : ∀ u, PassesThrough c env m u → AtPoint m u
  step : ∀ u v src, Reaches c env (Machine.start c) u → stepAt c env u src = some v →
    Reaches c env v m → During m u v src.concerns
  members : ∀ u v, Reaches c env (Machine.start c) u → Reaches c env u v → Reaches c env v m →
    ∀ x ∈ u.members, x ∈ v.members

end Kernel.Ordinary
