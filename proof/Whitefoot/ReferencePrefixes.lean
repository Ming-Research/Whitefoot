import Whitefoot.ReferenceHistory
import Whitefoot.ReferenceLedgerProof
import Whitefoot.ValidityDigestProof
import Whitefoot.ConcurrencyProof.StateAccesses

/-! # Reference evidence at every prefix

A history may end while some bindings are waiting to be returned. The
requests at that prefix specify the physical copies still needed, with the
paths of their recorded formations. They need not be the bindings a later
resumed frame will use. Only a request used for selection needs readable
descriptors. Neither requests nor descriptor addresses specify the places
that a reference variable holds.
-/

namespace Kernel.ReferenceSelection

abbrev M := Machine SourcePt

structure Needs where
  binding : Request → Prop
  descriptor : Place → Prop

/-- A write may change a descriptor, preserve it, or make it unavailable.
A newly required descriptor needs all three words in the resulting store. -/
inductive Words (st next : Store) (before : Needs) (p : Place) : Prop
  | kept (used : before.descriptor p) (same : descriptor next p = descriptor st p)
  | supplied (n h c : Nat) (len : wordAt next p Layout.len = some n)
      (head : wordAt next p Layout.head = some h) (cap : wordAt next p Layout.cap = some c)

structure Edge (st next : Store) (before after : Needs) : Prop where
  binding : ∀ d, after.binding d → Change st next before.binding d
  words : ∀ p, after.descriptor p → Words st next before p

structure Initial (st : Store) (needs : Needs) : Prop where
  args : ∀ d, needs.binding d → Argument st d
  words : ∀ p, needs.descriptor p → ∃ v, descriptor st p = some v

structure Available (st : Store) (needs : Needs) : Prop where
  binding : ∀ d, needs.binding d → Backed st d
  words : ∀ p, needs.descriptor p → ∃ v, descriptor st p = some v

variable {st next : Store} {before after : Needs}

theorem Initial.available (a : Initial st before) : Available st before :=
  ⟨fun d used => (a.args d used).backed, a.words⟩

theorem Available.step (a : Available st before) (edge : Edge st next before after) : Available next after := by
  refine ⟨fun d used => (edge.binding d used).backed a.binding, ?_⟩
  intro p used
  cases edge.words p used with
  | kept was same => rw [same]; exact a.words p was
  | supplied n h c len head cap => exact ⟨(n, h, c), by simp [descriptor, len, head, cap]⟩

variable {c : Started SiteCode} {env : Env} {m n : M} {L : Ledger}

/-- Update validity from the events of just this step, including a write
or a scope end on another strand. A copy's own binding event and the
original holder's event have distinct roots. -/
theorem validityStep {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m s = some n) (r : Root) :
    ((stepEvents m n).foldl ValidityDigest.step (ValidityDigest.ofTrace m.trace)).valid r =
      refValid n.trace r := by
  obtain ⟨es, eq⟩ := StateOrder.step_pre reach step
  rw [StepCounts.stepEvents_append eq.symm, ← (ValidityDigest.answers n.trace r).1]
  simp only [ValidityDigest.ofTrace, ← eq, List.foldl_append]

/-- No facts of a future machine enter a step. The dependency on the
ledger keeps distinct histories of the same machine separate. -/
structure Inputs (c : Started SiteCode) (env : Env) (needs : M → Ledger → Needs) : Prop where
  start : Initial (Machine.start c).store (needs (Machine.start c) {})
  step : ∀ {m n L s}, Followed c env m L → stepAt c env m s = some n →
    Edge m.store n.store (needs m L) (needs n (L.step c.code.base.params c.code.base.source m s n))

theorem along {needs : M → Ledger → Needs} (inputs : Inputs c env needs) (history : Followed c env m L) :
    Available m.store (needs m L) := by
  induction history with
  | start => exact inputs.start.available
  | step earlier step ih => exact ih.step (inputs.step earlier step)

/-- The launch uses the candidate of the actual binding, with the offsets
of this history. A descriptor may be absent if a selected place is gone.
A reference which has ended but whose places still exist must still match. -/
structure Required (m : M) (L : Ledger) (f : Frame SourcePt) (r : String) (q : TargetPlace)
    (needs : Needs) : Prop where
  input : ∃ p ds, capture L f.act q = some p ∧
    needs.binding ⟨.binding (owner f r) r, owner f, p, ds⟩ ∧ ∀ d ∈ ds, needs.descriptor d

theorem Available.select {f : Frame SourcePt} {r : String} {q : ResolvedPlace}
    (a : Available m.store before) (use : Required m L f r q.toTargetPlace before) :
    ∃ h ps, Selected L (launchStore m f) f.act r q h ps := by
  obtain ⟨p, ds, got, used, words⟩ := use.input
  obtain ⟨h, x, y, read, held, root, walk⟩ := a.binding _ used
  exact ⟨_, _, selected read held got root walk (fun d hd => a.words d (words d hd))⟩

/-- The listing result is parameterized by the history, so the same
statement also applies to sites supplied explicitly. -/
def Listed (c : Started SiteCode) (env : Env) : Prop :=
  ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
      ∃ w, flowOf c.code.base.params c.code.base.source f.point = some w ∧
        (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
          ((L.atLaunch c.code.base.params c.code.base.source f).now w.reads f.act x.1).target.place)

/-- Projection of the requests to a frame's input names. The weak cases
still need the name to hold a reference. The strong case asks for the
record's path, without comparing any selected slot with a stored one. -/
structure Uses (c : Started SiteCode) (env : Env) (needs : M → Ledger → Needs) : Prop where
  reference : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s,
      ∃ h y, m.store.root? (.binding (owner f x.1) x.1) = some h ∧ Holds h y
  known : ∀ {m L}, Followed c env m L → ∀ {f}, LaunchingAt c env m f →
    ∀ {s}, c.code.siteAt f.point = some s → ∀ x ∈ c.code.outerReferences s, none ∉ x.2 →
    ∀ {h ps}, (launchStore m f).root? (.binding f.act x.1) = some h →
    h.targets = some ps → Present (launchStore m f) ps →
    ∀ {w}, flowOf c.code.base.params c.code.base.source f.point = some w →
    ∀ {q}, ((L.atLaunch c.code.base.params c.code.base.source f).now w.reads f.act x.1).target.place = some q →
    Required m (L.atLaunch c.code.base.params c.code.base.source f) f x.1 q (needs m L)

theorem launchSelection {needs : M → Ledger → Needs} (inputs : Inputs c env needs)
    (listed : Listed c env) (uses : Uses c env needs) (history : Followed c env m L)
    {f : Frame SourcePt} (launch : LaunchingAt c env m f) {s : SourceSite}
    (site : c.code.siteAt f.point = some s) {x : String × List (Option ResolvedPlace)}
    (mem : x ∈ c.code.outerReferences s) (known : none ∉ x.2)
    {h : Held} {ps : List Place} (read : (launchStore m f).root? (.binding f.act x.1) = some h)
    (targets : h.targets = some ps) (present : Present (launchStore m f) ps) :
    ∃ w q, flowOf c.code.base.params c.code.base.source f.point = some w ∧ some q ∈ x.2 ∧
      ((L.atLaunch c.code.base.params c.code.base.source f).now w.reads f.act x.1).target.place =
        some q.toTargetPlace ∧
      Selected (L.atLaunch c.code.base.params c.code.base.source f) (launchStore m f) f.act x.1 q h ps := by
  obtain ⟨w, flow, choices⟩ := listed history launch site x mem
  obtain ⟨q, member, actual⟩ := choices.resolve_left known
  have use := uses.known history launch site x mem known read targets present flow actual.symm
  obtain ⟨value, slots, evidence⟩ := (along inputs history).select (q := q) use
  have eq := Option.some.inj (read.symm.trans evidence.binding)
  subst value
  have same := Option.some.inj (targets.symm.trans evidence.targets)
  subst slots
  exact ⟨w, q, flow, member, actual.symm, evidence⟩

theorem siteReferencesFormed {needs : M → Ledger → Needs} (inputs : Inputs c env needs)
    (listed : Listed c env) (uses : Uses c env needs) : SiteReferencesFormed c env := by
  intro m f launch s site x mem
  have history := ledgerAt_followed launch.reached
  obtain ⟨h, y, read, held⟩ := uses.reference history launch site x mem
  have binding := launchLookup (m := m) (f := f) read
  have targets := (held.renamed (names f)).targets
  refine formed binding targets ?_
  intro known present
  obtain ⟨_, q, _, member, _, evidence⟩ :=
    launchSelection inputs listed uses history launch site mem known binding targets present
  exact ⟨q, member, evidence⟩

#print axioms siteReferencesFormed
#print axioms launchSelection

end Kernel.ReferenceSelection
