module

public import Whitefoot.ConcurrencyProof.BorrowCleanup
public import Whitefoot.ConcurrencyProof.MemberOrdinaryMachine
public import Whitefoot.ConcurrencyProof.MemberScopes

/-! # Context and join of a borrowed binding [EXEC-4]

A binding may be absent from the row's accesses. Its physical holder
and the actor are already reserved at the source. A later start cannot
insert a context between them. The write side still has a real event.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open HandleOrder

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n u v : Machine P} {src s : StepSource}
  {l : Link} {i j : Nat} {e d : Event} {act : ActId} {name : String}

private theorem sameLater {x y : StrandId} (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) (left : Lineage.Reserved m x) (right : Lineage.Reserved m y)
    (same : Ordinary.Same m x y) : Ordinary.Same n x y := by
  rintro z ⟨t, lookup, context⟩
  have old (used : Lineage.Reserved m z) : IsContext m z := by
    obtain ⟨w, hw⟩ := (StrandTrace.growth reach path).old z used ⟨t, lookup⟩
    obtain ⟨r, hr, kept⟩ := member_kept reach path z w hw
    cases Option.some.inj (lookup.symm.trans hr)
    exact ⟨w, hw, kept.symm.trans context⟩
  exact ⟨fun h => (same z (old (left.above h))).mp h,
    fun h => (same z (old (right.above h))).mpr h⟩

/-- A binding on the actor's side of each context boundary stays there. -/
theorem BindingOrigin.later {y : StrandId} (basis : BindingOrigin m y l.place)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m v) (current : Lineage.Reserved m y)
    (held : l.atStore m.store) (root : l.place.root = .binding act name) : Ordinary.Same v y act.1 := by
  unfold Link.atStore at held
  have handle : m.heldAt l.obj (.place l.place) = true := decide_eq_true held
  have live := HandleSteps.held_act reach handle root
  exact sameLater reach path current ((FrameStep.inv_reaches reach (FrameStep.inv_start c)).acts act live).2
    (basis.localRoot act name root)

theorem BindingOrigin.atEvent (basis : BindingOrigin m src.concerns l.place)
    (reach : Reaches c env (Machine.start c) m) (move : stepAt c env m src = some n)
    (path : Reaches c env n v) (held : l.atStore m.store)
    (root : l.place.root = .binding act name)
    (low : m.trace.size ≤ i) (hi : n.trace[i]? = some e) (use : e.kind.isUse = true) :
    Ordinary.Same v e.strand act.1 ∧ ∃ q : Nat, act.1 <+: e.origin ++ [q] := by
  obtain ⟨actor, origin⟩ := own_use move low hi use
  rw [actor, origin]
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have current : Lineage.Reserved m src.concerns := by
    by_cases stop : src = .terminate
    · subst src
      exact FrameStep.reservedNil m
    obtain ⟨st, lookup⟩ := MemberSpares.stepsThere reach move stop
    have used := inv.ids st (List.mem_of_find?_eq_some lookup)
    rw [StepWalk.found_id lookup] at used
    exact used
  exact ⟨basis.later reach (.step _ _ _ _ move path) current held root, ⟨0, (basis.near act name root).trans (List.prefix_append _ _)⟩⟩

/-- Only the writer needs isolation, on the already completed cut. -/
theorem writerContext (g : HolderOrder.Good c env J V den v)
    (same : Ordinary.Same v e.strand act.1) {w : Access}
    (hd : v.trace[j]? = some d) (kind : d.kind = .access w)
    (root : w.place.root = .binding act name) :
    ∀ x, x ≠ [] → IsContext v x → (x <+: e.strand ↔ x <+: d.strand) := by
  intro x ne ctx
  exact (same x ctx).trans (startedStrandIsolated C P c env v g.values g.reach
    g.faithful.stayLocal x d w act.1 act.2 name ne ctx (mem_trace hd) kind root).symm

theorem bindingHome {z : StrandId} (t : Turn c env J V den u v s)
    (joins : HolderOrder.Joins u v s.concerns z j)
    (he : v.trace[i]? = some e) (use : e.kind.isUse = true)
    (same : Ordinary.Same v e.strand z) (near : ∃ q : Nat, z <+: e.origin ++ [q]) :
    HolderOrder.Home v s.concerns z e.strand := by
  have log := StrandTrace.logged t.next
  have own := log.homes i e he fun value eq => by rw [eq] at use; cases use
  obtain ⟨q, pre⟩ := near
  rcases Lineage.lastChild pre with sub | eq
  · obtain ⟨child, lookup, _⟩ := joins.done
    exact .inr ⟨own.longest z ⟨child, lookup⟩ sub, fun x _ ctx => (same x ctx).mp⟩
  · exact .inl (HolderOrder.starter_of t joins own (log.known i e he) eq)

end Kernel.FrozenBorrow
