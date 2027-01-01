module

public import Whitefoot.OwnProofs.ExitFacts
public import Whitefoot.OwnProofs.Joins

/-!
# The roots a reference selects

What it is for the analysis to track the roots a held reference selects or depends
on. `ExitRoots.lean` proves that it does.
-/

@[expose] public section

namespace Kernel.ExitHistory

open ExitFacts

variable {C P Ty : Type} {act : ActId} {a o : AState Ty} {u v : Store}

/-- A range selects its base even if there are no elements to select. -/
def Selects (ts : List Place) (base : Option RunBase) (r : Root) : Prop :=
  (∃ q ∈ ts, q.root = r) ∨ ∃ q, base = some q ∧ q.root = r

/-- The reference held at `name` selects a place of binding `x`, or
depends on a key set there [PRE-1]. -/
def Points (store : Store) (act : ActId) (name x : String) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    (Selects ts held.base (.binding act x) ∨ ∃ q ∈ held.selectors, q.root = .binding act x)

/-- Every local root a valid reference actually selects or depends on is
among the possible targets or key sets the analysis retains for that holder. -/
def Tracks (store : Store) (act : ActId) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ x, Points store act h.name x →
    Joins.Has (fun l => l.root = .binding x) h.targets ∨
      Joins.HasSet (fun l => l.root = .binding x) h.dependencies

def Aligned [DecidableEq Ty] (R : SeqRun C P Ty) (store : Store) (f : Frame P) : Prop :=
  atFrame R f fun _ a => Tracks store f.act a

theorem Tracks.away (h : Tracks u act a) {g : Holder Ty} (hg : g ∈ a.holders)
    (valid : g.invalid = none) {x : String} (miss : ∀ l ∈ g.targets, l.root ≠ .binding x)
    (missKeys : ∀ d ∈ g.dependencies, d.selector.root ≠ .binding x)
    {held : Held} {ts : List Place} (hv : u.root? (.binding act g.name) = some held)
    (ht : held.targets = some ts) : rootsOf ts held.support (· ≠ .binding act x) := by
  have no : ¬ (Selects ts held.base (.binding act x) ∨
      ∃ q ∈ held.selectors, q.root = .binding act x) := by
    intro sel
    rcases h g hg valid x ⟨held, ts, hv, ht, sel⟩ with ⟨l, hl, eq⟩ | ⟨d, hd, eq⟩
    · exact miss l hl eq
    · exact missKeys d hd eq
  refine ⟨fun q hq eq => no (Or.inl (Or.inl ⟨q, hq, eq⟩)), fun q hq eq => ?_⟩
  have hq' : q ∈ held.base.toList.map (·.toPlace) ++ held.selectors := hq
  rcases List.mem_append.mp hq' with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact no (Or.inl (Or.inr ⟨b, Option.mem_toList.mp hm, eq⟩))
  · exact no (Or.inr ⟨q, hk, eq⟩)

end Kernel.ExitHistory
