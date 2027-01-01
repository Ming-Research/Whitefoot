module

public import Whitefoot.ConcurrencyProof.CopyLifetime
public import Whitefoot.ConcurrencyProof.SourceStops
public import Whitefoot.ConcurrencyProof.StepCounts

/-! # From a member's writes to the inputs of reduction [WAIT-2]

The induction follows the actual group, irrespective of the starter's
own membership. Only a step within the active subtree needs to be
classified. Outside that subtree the step does not touch the copy at all.
-/

@[expose] public section


namespace Kernel.JoinCopies
open FrameStep

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P}
  {b : MemberSite P} {z : StrandId} {k : MemberKey} {src : StepSource}
  {J : Judges Q} {V : Views Q} {den : Denotes Q}

/-- The form of a program write. At a whole binding, retain the actual
edits because a write event alone does not distinguish a reference. -/
structure Writes (m n : Machine P) (q : Place) : Prop where
  exactPart : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
    a.place.overlaps q = true → a.place = q ∧ a.kind ≠ .consume
  root : q.path = [] → FrameStep.Written (stepEvents m n) q →
    (∀ act name, q.root = .binding act name → act ∈ n.store.acts) →
    Edits (fun p w => FrameStep.WrittenAt (stepEvents m n) p w ∧
      (p = q → ∃ v, w = some (.owned v))) q.root m.store n.store

/-- A key no step has written still has its initial value. An operation
has a value even after writes. -/
def Contents (b : MemberSite P) (z : StrandId) (m : Machine P) : Prop :=
  (z, 0) ∈ m.store.acts ∧ ∀ x : CellPart, x.In b.cells →
    Full m.store [(z, 0)] x ∧
    (¬ FrameStep.Written (stepEvents b.start m) (x.copy (z, 0)) →
      m.store.get? (x.copy (z, 0)) = x.family.initialCopy)

theorem contentsStart (occ : b.Occurs c env last) (starts : b.Starts z k)
    (initial : ∀ x : CellPart, x.In b.cells → b.start.store.get? (x.copy (z, 0)) = x.family.initialCopy) :
    Contents b z b.start := by
  refine ⟨launchAct occ starts, fun x hx => ⟨?_, fun _ => initial x hx⟩⟩
  intro e f op a ha
  obtain rfl := List.mem_singleton.mp ha
  rw [initial x hx, op]
  exact ⟨e, rfl⟩

theorem IntervalStep.contents (h : IntervalStep c env last b z k m n src)
    (faith : StepsFaithful c env J V den last) (choice : PermittedChoice J V env)
    (live : last.ended = none) (old : Contents b z m)
    (classify : Lineage.Active m z → z <+: src.concerns →
      ∀ x : CellPart, x.In b.cells → ∀ e f, x.family = .op e f → Writes m n (x.copy (z, 0))) :
    Contents b z n := by
  have first := h.activation faith choice live old.1
  have rel := stepAt_rel (inv_reaches h.before (inv_start c)) h.step
  refine ⟨first, ?_⟩
  intro x hx
  obtain ⟨full, initial⟩ := old.2 x hx
  constructor
  · intro e f op a ha
    obtain rfl := List.mem_singleton.mp ha
    have had := full e f op (z, 0) List.mem_cons_self
    rcases h.protectedOrRunning with safe | ⟨active, under⟩
    · rw [protectedCopy rel safe old.1 x]
      exact had
    have writes := classify active under x hx e f op
    by_cases whole : x.sub = []
    · by_cases written : FrameStep.Written (stepEvents m n) (x.copy (z, 0))
      · have present : ∀ act name, (x.copy (z, 0)).root = .binding act name → act ∈ n.store.acts := by
          intro act name eq
          change Root.binding (z, 0) (copyName x.index) = .binding act name at eq
          cases eq
          exact first
        apply staysOwned (writes.root whole written present) had
        rintro _ w ⟨⟨event, mem, a, kind, write, rfl, clear⟩, value⟩ hit
        obtain ⟨eq, keep⟩ := writes.exactPart event mem a kind write hit
        exact ⟨eq, fun empty => keep (clear empty), fun _ => value eq⟩
      have same : n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0)) := by
        apply unchanged (copyEdits rel old.1 first)
        rintro _ _ ⟨event, mem, a, kind, write, rfl, _⟩
        exact Bool.eq_false_iff.mpr fun hit => written ⟨event, mem, a, kind, write, hit⟩
      rwa [same]
    · exact indexedCopy rel old.1 first whole had writes.exactPart
  · intro no
    have start := Lineage.append h.launch.1
      (.step _ _ _ (.strand b.starter.id) h.launch.2.2.2.2.2.2.2.1 (.refl _))
    obtain ⟨events, ext⟩ := rel.trace
    rw [stepEvents_extend (prefix_of_reaches start h.path) ext.symm,
      ← StepCounts.stepEvents_append ext.symm] at no
    have kept : n.store.get? (x.copy (z, 0)) = m.store.get? (x.copy (z, 0)) := by
      apply unchanged (copyEdits rel old.1 first)
      rintro _ _ ⟨event, mem, a, kind, write, rfl, _⟩
      exact Bool.eq_false_iff.mpr fun hit =>
        no ⟨event, List.mem_append_right _ mem, a, kind, write, hit⟩
    rw [kept]
    apply initial
    rintro ⟨event, mem, rest⟩
    exact no ⟨event, List.mem_append_left _ mem, rest⟩

/-- Neither the outer nor a nested reduction can fail for a missing
copy. The target and all subsequent writes can still fail. -/
theorem progress (reach : Reaches c env (Machine.start c) last) (live : last.ended = none)
    (faith : StepsFaithful c env J V den last) (choice : PermittedChoice J V env)
    (initial : ∀ b : MemberSite P, b.Occurs c env last → ∀ z k, b.Starts z k →
      ∀ x : CellPart, x.In b.cells → b.start.store.get? (x.copy (z, 0)) = x.family.initialCopy)
    (classify : ∀ b z k m n src, IntervalStep c env last b z k m n src →
      Lineage.Active m z → z <+: src.concerns → ∀ x : CellPart, x.In b.cells →
      ∀ e f, x.family = .op e f → Writes m n (x.copy (z, 0)))
    {G : P → Prop} (rows : RowsSettle c G) {s : StrandId} :
    stepStrand c env last s ≠ .stop (.stuck "a member's copy holds no value") := by
  intro stuck
  obtain ⟨st, ids, cells, next, get, mode, _, ready, failed⟩ :=
    SourceStops.missingCopy rows reach stuck
  by_cases empty : cells = []
  · rw [empty, reduceCells_nil] at failed
    cases failed
  have steps := Lineage.ofPrefix faith.stayLocal faith.sites choice live
  have sound := (steps.state ⟨reach, .refl _⟩).get get
  obtain ⟨site, _, _, eq, _, _, _, children⟩ :=
    history reach live steps (fun b z _ => Contents b z)
      (fun b occ z k starts => contentsStart occ starts (initial b occ z k starts))
      (fun b z k m n src h old => h.contents faith choice live old (classify b z k m n src h))
      (Lineage.lookupSelf get) mode empty
  rw [← Lineage.foundId get] at failed
  apply noMissingCopy sound mode ready _ failed
  intro y hy _ _ _ x hx
  obtain ⟨_, _, contents⟩ := children y hy
  exact (contents.2 x (eq.symm ▸ hx)).1

end Kernel.JoinCopies
