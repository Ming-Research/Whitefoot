import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowEstablished

/-!
# Local roots of references

For a scope end or a release of a binding, only the name of the local
root matters. The analysis can shorten paths at a join and change target
identities at a loop head. Both operations retain this name.
-/

namespace Kernel.ExitHistory

open ExitFacts

variable {C P Ty : Type} {act : ActId} {a o : AState Ty} {u v : Store}

/-- A range selects its base even if there are no elements to select. -/
def Selects (ts : List Place) (base : Option Place) (r : Root) : Prop :=
  (∃ q ∈ ts, q.root = r) ∨ ∃ q, base = some q ∧ q.root = r

def Points (store : Store) (act : ActId) (name x : String) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    Selects ts held.base (.binding act x)

/-- Every local root a valid reference actually selects is among the
possible targets the analysis retains for that holder. -/
def Tracks (store : Store) (act : ActId) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ x, Points store act h.name x →
    Joins.Has (fun l => l.root = .binding x) h.targets

def Aligned [DecidableEq Ty] (R : Realized C P Ty) (store : Store) (f : Frame P) : Prop :=
  atFrame R f fun _ a => Tracks store f.act a

theorem Tracks.keep (h : Tracks u act a)
    (preserved : ∀ name x, Points v act name x → Points u act name x) :
    Tracks v act a := fun g hg valid x p => h g hg valid x (preserved _ _ p)

theorem Tracks.away (h : Tracks u act a) {g : Holder Ty} (hg : g ∈ a.holders)
    (valid : g.invalid = none) {x : String} (miss : ∀ l ∈ g.targets, l.root ≠ .binding x)
    {held : Held} {ts : List Place} (hv : u.root? (.binding act g.name) = some held)
    (ht : held.targets = some ts) : rootsOf ts held.base (· ≠ .binding act x) := by
  have no : ¬ Selects ts held.base (.binding act x) := by
    intro sel
    obtain ⟨l, hl, eq⟩ := h g hg valid x ⟨held, ts, hv, ht, sel⟩
    exact miss l hl eq
  exact ⟨fun q hq eq => no (.inl ⟨q, hq, eq⟩), fun q hq eq => no (.inr ⟨q, hq, eq⟩)⟩

variable [DecidableEq Ty]

theorem Tracks.transfer {k : Nat} {rb : List String} (h : Tracks u act o)
    (tr : Joins.Transfer k (o.atHeader k rb) a) : Tracks u act a := by
  intro g hg valid x p
  obtain ⟨y, hy, eq, good, keeps⟩ := tr.refs g hg valid
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_name] at eq
  rw [Holder.atHeader_invalid] at good
  obtain ⟨l, hl, root⟩ := h z hz good x (eq.symm ▸ p)
  apply keeps
  · intro loc path same prefixRoot _
    exact prefixRoot.trans ((Joins.known_root loc).trans same)
  · unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
        (Joins.root_atHeader _ _ l).trans root⟩
    · exact ⟨l, hl, root⟩

private theorem misses_scope (c : Ctx Ty) (a : AState Ty) (scopes : List (List String))
    {x : String} (hx : x ∈ scopes.flatten) {g : Holder Ty}
    (hg : g ∈ (evStep c a (.scopeExit scopes)).1.holders) (valid : g.invalid = none) :
    g.name ≠ x ∧ ∀ l ∈ g.targets, l.root ≠ .binding x := by
  simp only [evStep, AState.exit, List.mem_filter] at hg
  obtain ⟨_, no⟩ := LiveTargets.mem_invalidate hg.1 valid
  constructor
  · intro eq
    have miss := hg.2
    simp [eq, hx] at miss
  · intro l hl eq
    have miss := List.any_eq_false.mp (no l hl) x hx
    simp [staticRel, eq] at miss

variable [Code C P]

/-- Resolve the names in the scope-end event against the output, before
the machine emits the event or takes the edge. -/
theorem scope_names (d : RowRun C P Ty) {ends : List Root}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exit : d.ctl = .scopeExit ends rs n) {g : Holder Ty} (hg : g ∈ d.output.holders)
    (valid : g.invalid = none) {r : Root} (hr : r ∈ ends) :
    ∃ x, r = .binding d.f.act x ∧ g.name ≠ x ∧ ∀ l ∈ g.targets, l.root ≠ .binding x := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true, exit] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize pair : nodeReleases d.context d.input d.node.evs = rels at control
  obtain ⟨rels, names⟩ := rels
  simp only [Bool.and_eq_true, beq_iff_eq] at control
  rw [control.1.1] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have listed : x ∈ (nodeReleases d.context d.input d.node.evs).2 := by rw [pair]; exact hx
  obtain ⟨pre, scopes, last, gone⟩ :=
    ReleaseOwners.exit_last d.context 0 d.input d.node.evs x listed
  rw [d.output_after, last, List.foldl_append, List.foldl_cons, List.foldl_nil] at hg
  exact ⟨x, rfl, misses_scope _ _ scopes gone hg valid⟩

end Kernel.ExitHistory
