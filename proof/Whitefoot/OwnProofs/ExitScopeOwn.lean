module

public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.ExitWholeNames

/-!
# What a scope exit and a self-tail transfer release (#1584)

A scope exit or a self-tail transfer of a running frame releases places that are bindings of the
frame's activation named by an own-mode variable of its body or by a machine
name (`scope_places_own`). The bindings of atomic statements are reference
variables and no machine names (`Guards.binder_ref`, `Guards.binder_not_machine`),
so no release is of one.
-/

@[expose] public section


namespace Kernel
namespace ScopeOwn

open ReleaseOwners

variable {C P Ty : Type} [DecidableEq Ty]

/-- Every release of a node's events, and of its edge, is of an own-mode
binding or a machine name. -/
theorem ordered_node (c : Ctx Ty) (k : Nat) (a : AState Ty) (es : List (Ev Ty)) :
    Ordered (fun x => c.body.isOwn x = true ∨ machineName x = true) (nodeReleasesFrom c k a es).1 := by
  induction es generalizing k a with
  | nil => exact Ordered.empty
  | cons e es ih =>
    have here : Ordered (fun x => c.body.isOwn x = true ∨ machineName x = true)
        (evTempReleases c a k e) := by
      refine ordered_event c a k e ?_ (Or.inr (WholeNames.machineName_tempName "old" k))
        (fun i => Or.inr (WholeNames.machineName_coverName k i))
      intro p _ x root _
      unfold ownRoot at root
      split at root <;> try contradiction
      split at root <;> try contradiction
      rename_i h
      cases root
      exact Or.inl (Bool.and_eq_true_iff.mp h).1
    have both := here.append (ih (k + 1) (evStep c a e).1)
    cases es with
    | cons f es => cases e <;> simp only [nodeReleasesFrom] <;> exact both
    | nil =>
      cases e <;> simp only [nodeReleasesFrom] <;> try exact both
      exact ordered_edge c.body a _ (fun x _ h => Or.inl h)

variable [Code C P] {R : SeqRun C P Ty} {m : Machine P}

/-- A scope exit or self-tail transfer of a frame at a node releases only places that are bindings of the
frame's activation, which no atomic statement binds. -/
theorem scope_places_own {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {ctl : Control P} {rs : List (Place × (Owned → List ObjId))}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store events ctl) (releases : ctl.exitReleases = some rs) {fn j : Nat}
    (point : R.nodeOf f.point = some (fn, j)) :
    ∃ b, R.prog[fn]? = some b ∧ ∀ pw ∈ rs, ∃ x, pw.1.root = .binding f.act x ∧ x ∉ b.atomicBinders := by
  have hz := realizes_at_node reach.1 run point
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, atNode, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some atNode
  refine ⟨b, hb, ?_⟩
  let ctx := ctxAt R.tc (R.pr fn) b j
  have groups := ordered_node ctx 0 input node.evs
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  change Ordered (fun x => b.isOwn x = true ∨ machineName x = true) (nodeReleases ctx input node.evs).1
    at groups
  have matched := controlMatches_releases control releases
  intro pw hpw
  obtain ⟨x, ok, root, _⟩ := groups.concrete matched 0 pw.1
    (by rw [List.drop_zero]; exact List.mem_map.mpr ⟨pw, hpw, rfl⟩)
  refine ⟨x, root, fun hx => ?_⟩
  rcases ok with hown | hmach
  · obtain ⟨t, hd⟩ := Guards.binder_ref reach.1.2.2.2.1 hb hx
    have := Guards.not_own_of_ref hd
    rw [this] at hown
    cases hown
  · rw [Guards.binder_not_machine reach.1.2.2.2.2.2.2.2.2.1 hb hx] at hmach
    cases hmach

/-- Each release a scope exit or a self-tail transfer queues is of a binding of
the activation it leaves: none is of an object's state or value. -/
theorem exit_places {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {ctl : Control P} {rs : List (Place × (Owned → List ObjId))}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store events ctl) (releases : ctl.exitReleases = some rs) :
    ∀ pw ∈ rs, ∃ x, pw.1.root = .binding f.act x := by
  rcases running_cases reach.1 run with ⟨_, _, point, _⟩ | library
  · obtain ⟨_, _, own⟩ := scope_places_own reach run res releases point
    exact fun pw mem => (own pw mem).imp fun _ both => both.1
  · exact fun pw mem => (library.exits res releases pw mem).imp fun _ eq => by rw [eq]; rfl

end ScopeOwn
end Kernel
