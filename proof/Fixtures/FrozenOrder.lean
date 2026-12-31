import Whitefoot.SafetyPremises.Common
import Fixtures.FrozenBorrow
import Fixtures.Examples
import Whitefoot.Determinism
import Whitefoot.ConcurrencyProof.BorrowBinding
import Whitefoot.ConcurrencyProof.BorrowHome
import Whitefoot.ConcurrencyProof.BorrowEntry
import Whitefoot.ConcurrencyProof.ReleasePrefix
import Whitefoot.SafetyProof.RowDeliveries
import Whitefoot.OwnProofs.Overlap

/-! # A retained path and a real writer [EXEC-4, PAR-1]

The path in a view need not have a read event in the borrowed step.
The writer has an event and supplies the exclusion of accumulation cells.
-/

namespace Kernel.FrozenBorrow.Order

open HandleOrder

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n : Machine P} {i j : Nat} {e d : Event}
  {w : Access} {p : Place}

/-- The prefix in each enclosing view can differ. In particular it need
not be the binding the reader uses to look up the reference. -/
def Listed (V : Views Q) (den : Denotes Q) (m : Machine P) (origin : StrandId) (p : Place) : Prop :=
  ∀ z k, (z, k) ∈ m.members → k.taken = true → z <+: origin →
    ∃ a, AccessCovered V den m z k a ∧ a.place.covers p = true

variable {bounds : MemberSite P → Frame P → List Place → Prop}

/-- Choose the protection separately at each actual launch. The
opposing branch is identified before choosing a caller boundary. -/
def Layers (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (bounds : MemberSite P → Frame P → List Place → Prop)
    (m : Machine P) (origin : StrandId) (p : Place) : Prop :=
  ∀ (b : MemberSite P) y z k l, b.Occurs c env m → b.Starts y k → b.Starts z l →
    k.index ≠ l.index → (y, k) ∈ m.members → (z, l) ∈ m.members → y <+: origin →
    (∃ a, AccessCovered V den m y k a ∧ a.place.covers p = true) ∨
      OwnRoot y p.root ∨ Ordinary.CallerLayer bounds m b z p

theorem Listed.layers {origin : StrandId} (h : Listed V den m origin p) :
    Layers c env V den bounds m origin p :=
  fun _ y _ k _ _ left _ _ mem _ pre => .inl (h y k mem left.2.2.1 pre)

/-- Restrict the same launch, frame, physical paths and interpretation.
An earlier writer keeps its original release classification. -/
theorem Layers.back {origin : StrandId} (h : Layers c env V den bounds n origin p)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    Layers c env V den bounds m origin p := by
  intro b y z k l site left right ne hy hz pre
  have sub := members_of_reaches reach path
  have later : b.Occurs c env n := by
    obtain ⟨r, look, mode, pending, frame, row, taken, step, tail⟩ := site
    exact ⟨r, look, mode, pending, frame, row, taken, step, Ordinary.appendPath tail path⟩
  rcases h b y z k l later left right ne (sub hy) (sub hz) pre with
    ⟨a, cov, over⟩ | own | caller
  · refine .inl ⟨a, ?_, over⟩
    rcases cov with privateRoot | ⟨outside, view⟩
    · exact .inl privateRoot
    · exact .inr ⟨fun x key mem => outside x key (sub mem), view⟩
  · exact .inr (.inl own)
  · obtain ⟨f, frame, writes, bound, away, contains⟩ := caller.boundary
    refine .inr (.inr ⟨caller.externalRoot, f, frame, writes, bound, away, ?_⟩)
    intro j e a he kind write program ancestor root
    have flag := ChildEvents.releaseAt_reaches reach path (StrandTrace.inside he)
    exact contains j e a (at_longer (prefix_of_reaches reach path) he) kind write
      (flag.symm.trans program) ancestor root

/-- At one missing layer, even a covered immutable use cannot
supply an external caller binding. No substituted paths are available
in this comparison. -/
theorem missingActualLayer {b : MemberSite P} {y z : StrandId} {k l : MemberKey}
    (site : b.Occurs c env m) (left : b.Starts y k) (right : b.Starts z l)
    (ne : k.index ≠ l.index) (hy : (y, k) ∈ m.members) (hz : (z, l) ∈ m.members)
    (external : ¬ OwnRoot y p.root) (mutableRoot : p.root.immutableB = false)
    (empty : ((V k.origin k.site).member k.index).accesses = []) :
    ¬ Layers c env V den (fun _ _ _ => False) m y p := by
  intro layers
  rcases layers b y z k l site left right ne hy hz (List.prefix_refl _) with
    ⟨a, cov, cover⟩ | own | caller
  · have root := (ov_covers_iff.mp cover).1
    have outside : ¬ OwnRoot y a.place.root := by rw [← root]; exact external
    have view := (cov.resolve_left outside).2
    rw [← root] at view
    simp [mutableRoot, empty] at view
  · exact external own
  · obtain ⟨_, _, _, impossible, _⟩ := caller.boundary
    exact impossible

structure Facts (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop where
  reach : Reaches c env (Machine.start c) m
  sound : SeparationSound J V den
  positions : PositionReadsApart J V den
  sites : SitesFaithfulIn c J V den env m
  permitted : PermittedChoice J V env
  names : CopiesUnnamedIn c env m

/-- Compare a real write with a path in a sibling's view. Only the writer
needs coverage as a trace event. -/
theorem sibling (f : Facts c env J V den m) {origin : StrandId}
    (listed : Layers c env V den bounds m origin p) (hd : m.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : m.objectReleaseAt j = false)
    (actual : EnclosingCover V den m d.origin w) (apart : Apart m origin d.origin) :
    w.place.covers p = false := by
  obtain ⟨k, l, ⟨y, pre, mem⟩, ⟨z, sub, other⟩, tk, tl, org, site, ne⟩ := apart
  obtain ⟨b, launch, left, right⟩ :=
    LaunchAccesses.sharedLaunch f.reach other mem tl tk org.symm site.symm
  cases h : w.place.covers p with
  | false => rfl
  | true =>
    have root := (ov_covers_iff.mp h).1
    have writer := actual z l other tl sub
    rcases listed b y z k l launch right left ne mem other pre with
      ⟨a, cov, over⟩ | own | caller
    · have far := LaunchAccesses.accessFar f.sites f.permitted f.names launch left hd kind sub program
      have sep := JoinSiblingsApart.viewsApart f.sound f.positions f.sites f.permitted launch
        left right ne.symm mem other writer cov (.inl write)
        (fun outside cl hc both => far.resolve_left outside cl hc both.1)
      have bad := ov_apart_of_covers sep over h
      simp [Place.overlaps, ov_covers_refl] at bad
    · exact (Ordinary.notOtherRoot left right ne.symm writer mem (root ▸ own)).elim
    · obtain ⟨_, _, _, _, away, contains⟩ := caller.boundary
      obtain ⟨q, memQ, cover⟩ := contains j d w hd kind write program sub root.symm
      have bad := away q memQ
      simp [Place.overlaps, ov_covers_trans cover h] at bad

/-- Either order of a placement write and a use is decided by their
indices once the holder and writer are in the same context and the
retaining path is covered. -/
theorem ordered (f : Facts c env J V den m)
    (he : m.trace[i]? = some e) (use : e.kind.isUse = true)
    (listed : Layers c env V den bounds m e.origin p) (hd : m.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : m.objectReleaseAt j = false)
    (actual : EnclosingCover V den m d.origin w) (covers : w.place.covers p = true)
    (home : ∀ x, x ≠ [] → IsContext m x → (x <+: e.strand ↔ x <+: d.strand)) :
    (i < j → HappensBefore m.trace i j) ∧ (j < i → HappensBefore m.trace j i) := by
  have no : ¬ Apart m e.origin d.origin := fun apart =>
    Bool.noConfusion (covers.symm.trans (sibling f listed hd kind write program actual apart))
  constructor
  · intro lt
    rcases strandsOrdered C P c env m f.reach i j e d lt he hd use (use_of_access kind) with
      h | ⟨x, ne, ctx, cut⟩ | apart
    · exact h
    · exact absurd (home x ne ctx) cut
    · exact absurd apart no
  · intro lt
    rcases strandsOrdered C P c env m f.reach j i d e lt hd he (use_of_access kind) use with
      h | ⟨x, ne, ctx, cut⟩ | ⟨k, l, left, right, tk, tl, org, site, ne⟩
    · exact h
    · exact absurd (home x ne ctx).symm cut
    · exact (no ⟨l, k, right, left, tl, tk, org.symm, site.symm, ne.symm⟩).elim

/-- The write case of the first take reaches the existing transfer
judgment, even when the endpoint is not known to be race free. -/
theorem firstWrite {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (f : Facts c env J V den n)
    (he : m.trace[i]? = some e) (use : e.kind.isUse = true)
    (listed : Layers c env V den bounds n e.origin p) (low : m.trace.size ≤ j) (hd : n.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : n.objectReleaseAt j = false)
    (actual : EnclosingCover V den n d.origin w) (covers : w.place.covers p = true)
    (home : ∀ x, x ≠ [] → IsContext n x → (x <+: e.strand ↔ x <+: d.strand)) :
    HolderOrder.Comes m n i := by
  have pre := prefix_of_reaches reach (Reaches.step _ _ _ _ step (.refl _))
  have old := StrandTrace.inside he
  have before := (ordered f (at_longer pre he) use listed hd kind write program actual covers home).1
    (Nat.lt_of_lt_of_le old low)
  obtain ⟨k, lead, hb⟩ := HolderOrder.lead_before reach step old low hd (use_of_access kind)
    (fun _ eq => by rw [kind] at eq; cases eq) before
  exact .inl ⟨k, lead, .inr hb⟩

/-- Exercise the layered binding comparison at the actual first take.
Only the writer supplies a trace access. A join supplies ancestry instead. -/
theorem layeredBinding {ms : Nat → Machine P} {a n : Nat} {s : StepSource}
    {o : ObjId} {act : ActId} {name : String}
    (run : RunTo c env ms n) (g : HolderOrder.Good c env J V den (ms n))
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (lt : j < n) (take : HolderOrder.LaterTake c env ms a j o p s)
    (root : p.root = .binding act name)
    (listed : ∀ e, (ms j).trace[i]? = some e → Layers c env V den bounds (ms (j+1)) e.origin p)
    (context : ∀ e, (ms j).trace[i]? = some e → ∀ l d w,
      (ms j).trace.size ≤ l → (ms (j+1)).trace[l]? = some d → d.kind = .access w →
      w.writes = true → w.place.root = .binding act name →
      ∀ x, x ≠ [] → IsContext (ms (j+1)) x → (x <+: e.strand ↔ x <+: d.strand))
    (home : ∀ e, (ms j).trace[i]? = some e → ∀ z l, act = (z, 0) →
      HolderOrder.Joins (ms j) (ms (j+1)) s.concerns z l →
      HolderOrder.Home (ms (j+1)) s.concerns z e.strand) :
    HolderOrder.Comes (ms j) (ms (j+1)) i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨e, hi, use, ⟨l, d, w, low, hd, kind, write, covers, unordered⟩ |
    ⟨z, x, l, bind, joins, away⟩⟩ := take.classify run g lt lead bad
  · have reached := run.started (Nat.le_of_lt lt)
    have after := g.back (run.started lt) (run.reaches lt (Nat.le_refl _))
    have f : Facts c env J V den (ms (j+1)) :=
      ⟨after.reach, g.sound, after.faithful.positions, after.faithful.sites, g.permitted, after.faithful.names⟩
    have binding := (covers_root covers).symm.trans root
    have program := binding_program l d w hd kind binding
    have actual : EnclosingCover V den (ms (j+1)) d.origin w :=
      fun y k mem tk sub => after.faithful.covered l d w y k hd kind program mem tk sub
    have pre := prefix_of_reaches reached (run.reaches (Nat.le_succ j) lt)
    exact unordered ((ordered f (at_longer pre hi) use (listed e hi) hd kind write program actual covers
      (context e hi l d w low hd kind write binding)).1 (Nat.lt_of_lt_of_le (StrandTrace.inside hi) low))
  · have same := root.symm.trans bind
    cases same
    exact away (home e hi z l rfl joins)

/-- Restriction uses the same interpretation of the launch. A sibling
already present in the prefix is present at the later cut. -/
theorem Listed.back {origin : StrandId} (listed : Listed V den n origin p)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    Listed V den m origin p := by
  intro y k mem tk pre
  have sub := members_of_reaches reach path
  obtain ⟨a, own | ⟨outside, cover⟩, over⟩ := listed y k (sub mem) tk pre
  · exact ⟨a, .inl own, over⟩
  · exact ⟨a, .inr ⟨fun z l h => outside z l (sub h), cover⟩, over⟩

/-- The same retained chain supports both kinds of outside holder.
Only the ordinary root needs layer evidence, with the actual
interpretation fixed through the strict predecessor of the end. -/
theorem layeredLife {ms : Nat → Machine P} {a n : Nat} {ls : List Link}
    {o : ObjId} {src last : StepSource} {v : Machine P} {q : Nat} {b : Bool}
    (run : RunTo c env ms n) (before : a < n)
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (held : Anchored (ms a) ls o)
    (listed : ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      ∀ e, (ms n).trace[i]? = some e → Layers c env V den bounds (ms n) e.origin l.place)
    (holding : ∀ l ∈ ls, ∀ u, l.place.root = .state u →
      ∃ x, (ms a).strand? src.concerns = some x ∧ x.completed = false ∧ u ∈ x.reach.holding)
    (context : ∀ l ∈ ls, ∀ act name, l.place.root = .binding act name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e → ∀ r d w,
        (ms j).trace.size ≤ r → (ms (j+1)).trace[r]? = some d → d.kind = .access w →
        w.writes = true → w.place.root = .binding act name →
        ∀ x, x ≠ [] → IsContext (ms (j+1)) x → (x <+: e.strand ↔ x <+: d.strand))
    (home : ∀ l ∈ ls, ∀ z name, l.place.root = .binding (z, 0) name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e → ∀ s r,
        stepAt c env (ms j) s = some (ms (j+1)) →
        HolderOrder.Joins (ms j) (ms (j+1)) s.concerns z r →
        HolderOrder.Home (ms (j+1)) s.concerns z e.strand)
    (t : Turn c env J V den (ms n) v last)
    (low : (ms n).trace.size ≤ q) (seen : v.trace[q]? = some d)
    (ends : d.kind = .endOfLife o b) : HappensBefore v.trace i q := by
  rcases held.life run lead before t low seen ends with done | ⟨l, mem, base, j, lt, s, take, bad⟩
  · exact done
  have g : HolderOrder.Good c env J V den (ms n) :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  have reach := run.started lt
  have path := run.reaches lt (Nat.le_refl _)
  have cover := listed l mem base
  rcases base with ⟨act, name, root⟩ | ⟨u, root⟩
  · exfalso
    apply bad
    refine layeredBinding (bounds := bounds) run g lead lt take root ?_ (context l mem act name root j lt take.later) ?_
    · intro e he
      have pre := prefix_of_reaches (run.started (Nat.le_of_lt lt))
        (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _))
      exact (cover e (at_longer pre he)).back reach path
    · intro e he z r eq join
      exact home l mem z name (root.trans (by rw [eq])) j lt take.later e he s r take.step join
  · obtain ⟨x, look, active, holds⟩ := holding l mem u root
    obtain ⟨_, _, e, r, y, w, _, one, two, _, kind, write, over, program, apart⟩ :=
      take.state_sibling run g lt lead move look active holds root bad
    have after := g.back reach path
    have facts : Facts c env J V den (ms (j+1)) :=
      ⟨reach, g.sound, after.faithful.positions, after.faithful.sites, g.permitted, after.faithful.names⟩
    have access : EnclosingCover V den (ms (j+1)) y.origin w :=
      fun z k h tk pre => after.faithful.covered r y w z k two.here kind program h tk pre
    have view := (cover e (at_longer (prefix_of_reaches reach path) one.here)).back reach path
    exact Bool.noConfusion (over.symm.trans (sibling facts view two.here kind write program access apart))

/-- At a binding the source gives context and ancestry once.
No comparison with a future writer or join is an input. -/
theorem originLife {ms : Nat → Machine P} {a n : Nat} {ls : List Link}
    {o : ObjId} {src last : StepSource} {v : Machine P} {q : Nat} {b : Bool}
    (run : RunTo c env ms n) (before : a < n)
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (held : Anchored (ms a) ls o)
    (listed : ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      ∀ e, (ms n).trace[i]? = some e → Layers c env V den bounds (ms n) e.origin l.place)
    (holding : ∀ l ∈ ls, ∀ u, l.place.root = .state u →
      ∃ x, (ms a).strand? src.concerns = some x ∧ x.completed = false ∧ u ∈ x.reach.holding)
    (origin : ∀ l ∈ ls, BindingOrigin (ms a) src.concerns l.place)
    (t : Turn c env J V den (ms n) v last)
    (low : (ms n).trace.size ≤ q) (seen : v.trace[q]? = some d)
    (ends : d.kind = .endOfLife o b) : HappensBefore v.trace i q := by
  have g : HolderOrder.Good c env J V den (ms n) :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  have atCut : ∀ l ∈ ls, ∀ act name, l.place.root = .binding act name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e →
        (ms (j+1)).trace[i]? = some e ∧ e.kind.isUse = true ∧
        Ordinary.Same (ms (j+1)) e.strand act.1 ∧ ∃ q : Nat, act.1 <+: e.origin ++ [q] := by
    intro l mem act name root j lt later e he
    obtain ⟨lo, first, hi, use, _⟩ := lead
    have pre := prefix_of_reaches (run.started before) (run.reaches later (Nat.le_of_lt lt))
    cases Option.some.inj (he.symm.trans (at_longer pre hi))
    exact ⟨at_longer (prefix_of_reaches (run.started before)
      (run.reaches (Nat.le_trans later (Nat.le_succ j)) lt)) hi, use,
      (origin l mem).atEvent (run.started (Nat.le_of_lt before)) move
        (run.reaches (Nat.le_trans later (Nat.le_succ j)) lt)
        (held.links l mem).1 root lo hi use⟩
  refine layeredLife run before lead move held listed holding ?_ ?_ t low seen ends
  · intro l mem act name root j lt later e he r d w _ hd kind _ bind
    have same := (atCut l mem act name root j lt later e he).2.2.1
    exact writerContext (e := e) (g.back (run.started lt) (run.reaches lt (Nat.le_refl _)))
      same hd kind bind
  · intro l mem z name root j lt later e he s r step joins
    obtain ⟨hi, use, same, near⟩ := atCut l mem (z, 0) name root j lt later e he
    have after := g.back (run.started lt) (run.reaches lt (Nat.le_refl _))
    exact bindingHome (after.turn (run.started (Nat.le_of_lt lt)) step) joins hi use same near

/-- The original all-listed application needs no call boundary. -/
theorem listedLife {ms : Nat → Machine P} {a n : Nat} {ls : List Link}
    {o : ObjId} {src last : StepSource} {v : Machine P} {q : Nat} {b : Bool}
    (run : RunTo c env ms n) (before : a < n)
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (held : Anchored (ms a) ls o)
    (listed : ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      ∀ e, (ms n).trace[i]? = some e → Listed V den (ms n) e.origin l.place)
    (holding : ∀ l ∈ ls, ∀ u, l.place.root = .state u →
      ∃ x, (ms a).strand? src.concerns = some x ∧ x.completed = false ∧ u ∈ x.reach.holding)
    (context : ∀ l ∈ ls, ∀ act name, l.place.root = .binding act name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e → ∀ r d w,
        (ms j).trace.size ≤ r → (ms (j+1)).trace[r]? = some d → d.kind = .access w →
        w.writes = true → w.place.root = .binding act name →
        ∀ x, x ≠ [] → IsContext (ms (j+1)) x → (x <+: e.strand ↔ x <+: d.strand))
    (home : ∀ l ∈ ls, ∀ z name, l.place.root = .binding (z, 0) name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e → ∀ s r,
        stepAt c env (ms j) s = some (ms (j+1)) →
        HolderOrder.Joins (ms j) (ms (j+1)) s.concerns z r →
        HolderOrder.Home (ms (j+1)) s.concerns z e.strand)
    (t : Turn c env J V den (ms n) v last)
    (low : (ms n).trace.size ≤ q) (seen : v.trace[q]? = some d)
    (ends : d.kind = .endOfLife o b) : HappensBefore v.trace i q :=
  layeredLife (bounds := fun _ _ _ => False) run before lead move held
    (fun l mem base e he => (listed l mem base e he).layers)
    holding context home t low seen ends

end Kernel.FrozenBorrow.Order

namespace RowPlaces.Frozen

open Kernel

open Kernel.FrozenBorrow

/-- A new crossing changes the selected object. The original holder
still has to survive up to the final access, past the intermediate read. -/
theorem throughInner :
    Retained (passedLoan frozenValue [callerLink "k"]) lastRead.store
      (history container lastRead.prior) ∧
    Protected container.machine lastRead.store (history container lastRead.prior)
      (passedLoan frozenValue [callerLink "k"]) :=
  (newCrossing.source.inherited (loan := passedLoan frozenValue [callerLink "k"])
    (u := zero) (bound := 2) rfl).2.2

/-- Event projections only. No permission or execution is asserted for
the sibling that consumes the retaining handle. -/
private def forkEvents : Array Event :=
  #[event param, ⟨[], .start [0], [], false⟩, ⟨[], .start [1], [], false⟩,
    ⟨[0], .access incoming, [0], false⟩, ⟨[0], .access value, [0], false⟩]

private def siblingTake := forkEvents.push { take "k" with strand := [1], origin := [1] }
private def joinedTake := (forkEvents.push ⟨[], .join [0], [], false⟩).push (take "k")

/-- The lookup alone cannot distinguish a covering write from a write
beside the holder. These are event projections, not execution claims. -/
private def written (x : String) : Machine Nat :=
  { pairStart with trace := pairStart.trace.push (replace x) }

theorem restoredTake :
    pairStart.heldAt zero (.place (callerLink "f").place) = true ∧
    (written "f").heldAt zero (.place (callerLink "f").place) = true ∧
    pairStart.takes (written "f") (.strand []) zero (.place (callerLink "f").place) = true ∧
    pairStart.takes (written "g") (.strand []) zero (.place (callerLink "f").place) = false := by
  decide +kernel

/-- Both paths start at the same pair. The actual write to g
preserves f's path and invalidates g's path even with both lookups
restored. -/
theorem restoredPaths :
    Intact (viaCaller "f").links [replace "g"] ∧
    ¬ Intact (viaCaller "g").links [replace "g"] := by
  constructor
  · apply twoEntries.1.path.intact
    · intro l hl e he a kind _ same
      obtain rfl := List.mem_singleton.mp hl
      obtain rfl := List.mem_singleton.mp he
      cases kind
      exact absurd same (by decide +kernel)
    · intro _ _ e he rs kind
      obtain rfl := List.mem_singleton.mp he
      cases kind
  · exact fun h => Bool.noConfusion
      (show false = true from h (callerLink "g") List.mem_cons_self (replace "g") List.mem_cons_self)

theorem delayed :
    HappensBefore siblingTake 0 4 ∧ HappensBefore siblingTake 0 5 ∧
    ¬ HappensBefore siblingTake 4 5 ∧ ¬ HappensBefore siblingTake 5 4 ∧
    HappensBefore joinedTake 4 6 := by
  unfold HappensBefore
  decide +kernel

end RowPlaces.Frozen

namespace RowPlaces.Frozen.Review

open Kernel Kernel.FrozenBorrow

/-- Both projections start with the same intact loan. The only take is
of its selector's holder, after the use. No accepted launch is assumed. -/
private def sharedPrefix : Machine Nat :=
  { keptKeys.machine with trace := keptKeys.machine.trace ++
      #[⟨[], .start [0], [], false⟩, ⟨[], .start [1], [], false⟩,
        ⟨[0], .access incoming, [0], false⟩, ⟨[0], .access value, [0], false⟩] }

private def beside : Machine Nat :=
  { sharedPrefix with trace := sharedPrefix.trace.push { eraseKey with strand := [1], origin := [1] } }

private def afterJoin : Machine Nat :=
  { sharedPrefix with trace := (sharedPrefix.trace.push ⟨[], .join [0], [], false⟩).push eraseKey }

theorem delayedSelector :
    Checked keptKeys (trial keptKeys (sampleLoan (callerLink "k") keyed)) zero ∧
    sharedPrefix.takes beside (.strand [1]) zero (.place (callerLink "k").place) = false ∧
    sharedPrefix.takes afterJoin (.strand []) zero (.place (callerLink "k").place) = false ∧
    sharedPrefix.takes beside (.strand [1]) innerId (.place keyLink.place) = true ∧
    sharedPrefix.takes afterJoin (.strand []) innerId (.place keyLink.place) = true ∧
    ¬ HappensBefore beside.trace 6 7 ∧ HappensBefore afterJoin.trace 6 8 := by
  refine ⟨keptSupport, ?_⟩
  unfold HappensBefore
  decide +kernel

end RowPlaces.Frozen.Review

/-! ## Opening orders can expose a new delivery

This tests the implication between two machine predicates alone. The
script and host are not an instance of Reader.Accepts and TrustedBase.
-/

namespace Probe.OpenDelivery

open Kernel

def code : Script := ⟨[[
  fun _ => .finish (.goto (0, 1)),
  fun a => .finish (.host "read" [] false (v a "r") [] (0, 2)),
  fun _ => .finish (.ret []) ]]⟩

def closed : Env :=
  { exhaust := fun _ _ => true
    inputs := { hostOutcome := fun _ _ => .ref (v ([], 0) "x") } }

def initial : Machine Pt := Machine.start code

private theorem closedImpossible {m n : Machine Pt} {s : StepSource}
    (reach : Reaches code closed initial m) (step : stepAt code closed m s = some n) : False := by
  have stopped {m : Machine Pt} {s : StepSource} (h : stepAt code closed initial s = some m) :
      False := by
    have no := stepAt_unexhausted h
    have yes : initial.exhausted closed = true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
  cases reach with
  | refl => exact (stopped step).elim
  | step _ _ _ _ first _ => exact (stopped first).elim

theorem original : RowsNameTheirPlaces (P := Pt) code closed :=
  fun _ _ _ reach _ step => (closedImpossible reach step).elim

private def g : Frame Pt := { point := (0, 1), act := ([], 0), origin := [] }
private def st : Strand Pt := { id := [], frames := [g], steps := 1 }
private def ready : Machine Pt := { initial with strands := [st] }

theorem openedDelivery :
    ¬ AfterRaceFree code closed.unordered (CopiesUnnamed.Deliveries (P := Pt) code closed.unordered) := by
  intro deliveries
  have first : stepAt code closed.unordered initial (.strand []) = some ready := by rfl
  have path : Reaches code closed.unordered initial ready := .step _ _ _ _ first (.refl _)
  have enabled : (stepBy code closed.unordered ready []).isSome = true := by decide +kernel
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  have free : ¬ Race ready.trace := by unfold Race; decide +kernel
  have rows := deliveries ready n (.strand []) path free step
  have taken : StepTaken code closed.unordered n ready st.id := ⟨path, n, step, .refl _⟩
  have row := rows.immediate ready st g [] ready.store []
    (.host "read" [] false (v g.act "r") [] (0, 2)) taken List.mem_cons_self rfl rfl rfl rfl
  have bad : false = true := row
  cases bad

theorem opened : ¬ RowsNameTheirPlaces (P := Pt) code closed.unordered := by
  intro localRows
  exact openedDelivery fun m n s reach free step =>
    CopiesUnnamed.deliveries_of_local (localRows m n s reach free step)

end Probe.OpenDelivery

/-! ## Which closed assumptions constrain a later host outcome?

This reduction keeps the Reader and its entry fixed. Instantiating it
still requires an accepted source with the indicated open execution.
-/

namespace Probe.OpenDelivery

open Kernel

variable {R : Reader} {src : SourceProgram} {start : EntryStart}
  {env : Env} {permits : HostPermits}

/-- Only change the outcome stream and the exhaustion schedule. -/
def stopped (env : Env) (p : Place) : Env :=
  { env with exhaust := fun _ _ => true
             inputs := { env.inputs with hostOutcome := fun _ _ => .ref p } }

private theorem onlyStart {p : Place} {m : Machine SourcePt}
    (path : Reaches (R.code src) (stopped env p) (R.startOf src start) m) :
    m = R.startOf src start := by
  cases path with
  | refl => rfl
  | step _ _ _ _ first _ =>
    have full : (R.startOf src start).exhausted (stopped env p) = true := rfl
    exact Bool.noConfusion (full.symm.trans (stepAt_unexhausted first))

private theorem firstFrame {p : Place} {m : Machine SourcePt}
    {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrom (R.code src) (stopped env p) (R.startOf src start) m s x f) :
    f.point = Code.entry (R.code src) := by
  obtain ⟨path, _, look, _, _, rest, frames⟩ := run
  rw [onlyStart path] at look
  rw [List.mem_singleton.mp (List.mem_of_find?_eq_some look)] at frames
  exact congrArg Frame.point (List.cons.inj frames).1.symm

private theorem stoppedWith (base : R.TrustedBase permits src env start)
    (other : Env) (inputs : other.inputs.inputValue = env.inputs.inputValue)
    (choice : other.overlap = env.overlap)
    (status : ∀ k h, other.inputs.termination = some (k, h) → ∃ v, h = .owned v)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next)) (p : Place) :
    R.TrustedBase permits src (stopped other p) start := by
  refine ⟨base.entry, ?_, base.supplied, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, status⟩
    · intro m path
      rw [onlyStart path]
      exact base.host.histories _ (.refl _)
    · intro m s x f store es fn args waits dest writes next sig ty written run row
      rw [firstFrame run] at row
      exact (first _ _ _ _ _ _ _ _ _ _ _ row).elim
    · intro m s x f store es dest next ty run row declared
      have path : Reaches (R.code src) env (R.startOf src start) m := by
        rw [onlyStart run.1]
        exact .refl _
      have before := base.host.inputs m s x f store es dest next ty ⟨path, run.2⟩ row declared
      change (∃ w, other.inputs.inputValue f.origin (m.counts f.origin).inputs = .owned w) ∧
        typedHeld (R.setting src) (other.inputs.inputValue f.origin (m.counts f.origin).inputs) ty = true
      rw [inputs]
      exact before
  · intro m₀ m s₀ s x₀ x f₀ f fn sig ty written run _ supplied
    rw [firstFrame run, source] at supplied
    cases supplied
  · intro m x f members cells next path site picked
    have old : Reaches (R.code src) env (R.startOf src start) m := by
      rw [onlyStart path]
      exact .refl _
    exact base.choice m x f members cells next old site (by rw [← choice]; exact picked)

/-- A source entry which does not immediately invoke the host leaves
the later outcome stream unconstrained when exhausted at entry. -/
theorem stoppedBase (base : R.TrustedBase permits src env start)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next)) (p : Place) :
    R.TrustedBase permits src (stopped env p) start :=
  stoppedWith base env rfl rfl base.host.status source first p

/-- The remaining execution obligation for an accepted example is a
successful immediate call with a race-free predecessor. No later
execution, use of the result or violation of SAFE is required. -/
theorem openHost {p : Place} {received : start.Formed}
    {m n : Machine SourcePt} {x : Strand SourcePt} {f : Frame SourcePt}
    {rest : List (Frame SourcePt)} {store : Store} {es : List RowEvent}
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    (path : Reaches (R.started src start received) (stopped env p).unordered
      (Machine.start (R.started src start received)) m)
    (free : ¬ Race m.trace)
    (step : stepBy (R.started src start received) (stopped env p).unordered m x.id = some n)
    (mem : x ∈ m.strands) (mode : x.mode = .run) (pending : x.pending = [])
    (frames : x.frames = f :: rest)
    (row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store es (.host fn args false dest writes next)) :
    ¬ RowsNameTheirPlaces (P := SourcePt) (R.started src start received) (stopped env p).unordered := by
  intro places
  have rows := places m n (.strand x.id) path free step
  have values := (CopiesUnnamed.deliveries_of_local rows).immediate
    m x f rest store es (.host fn args false dest writes next)
    ⟨path, n, step, .refl _⟩ mem mode pending frames row
  have bad : false = true := values
  cases bad

end Probe.OpenDelivery

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow

variable {C P Q : Type} [Code C P] {c : C} {env : Env}
  {V : Views Q} {den : Denotes Q} {start m n : Machine P}
  {z w y : StrandId} {k l : MemberKey} {st : Strand P} {b : MemberSite P}

private theorem externalCaller (ne : z ≠ []) :
    ¬ OwnRoot z (callerLink "k").place.root := by
  intro own
  change z.isPrefixOf [] = true at own
  obtain ⟨tail, eq⟩ := List.isPrefixOf_iff_prefix.mp own
  exact ne (List.append_eq_nil_iff.mp eq).1

private theorem noCallerCover (ne : z ≠ [])
    (empty : ((V k.origin k.site).member k.index).accesses = [])
    {a : Access} (cov : AccessCovered V den m z k a)
    (over : a.place.covers (callerLink "k").place = true) : False := by
  have root := (ov_covers_iff.mp over).1
  have ext : ¬ OwnRoot z a.place.root := by rw [← root]; exact externalCaller ne
  have visible := (cov.resolve_left ext).2
  have modifiable : a.place.root.immutableB = false := by rw [← root]; rfl
  simp [modifiable, empty] at visible

/-- One missing enclosing view suffices, even when all other layers
are available. The immutable access is still covered. The holder is
external and this comparison has no substituted caller bound. -/
theorem missingLayer (site : b.Occurs c env m) (earlier : Reaches c env b.start start)
    (left : b.Starts z k) (right : b.Starts w l) (different : k.index ≠ l.index)
    (hz : (z, k) ∈ start.members) (hw : (w, l) ∈ start.members) (above : z <+: y)
    (actual : (z, k) ∈ m.members)
    (members : ∀ s key, (s, key) ∈ m.members → s ≠ [])
    (empty : ((V k.origin k.site).member k.index).accesses = []) :
    AccessCovered V den m z k value ∧
    ¬ Order.Listed V den m y (callerLink "k").place ∧
    ¬ Ordinary.HolderLayers c env V den (fun _ _ _ => False)
      start m n y st (callerLink "k").place := by
  have ne := members z k actual
  refine ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s key mem _ _
    exact externalCaller (members s key mem)
  · rw [ite_eq_left (show value.place.root.immutableB = true from rfl)]
    rfl
  · intro listed
    obtain ⟨_, cov, over⟩ := listed z k actual left.2.2.1 above
    exact noCallerCover ne empty cov over
  · intro layers
    rcases layers.layer b z w k l site earlier left right different hz hw above with
      ⟨_, over, _, cov, _⟩ | own | caller
    · exact noCallerCover ne empty cov over
    · exact externalCaller ne own
    · obtain ⟨_, _, _, impossible, _⟩ := caller.boundary
      exact impossible

end RowPlaces.Frozen

namespace RowPlaces.Frozen.Review

open Kernel Kernel.FrozenBorrow

/-- Insert an outside event before the same read. A matching end
closes the inherited opening even when the storage did not change. -/
theorem insertedEnd :
    inScope [stateLink] (some ⟨[], 0⟩) 1 (#[begin] ++ (#[finish [1]] ++ #[event value])) = true ∧
    inScope [stateLink] (some ⟨[], 0⟩) 1 (#[begin] ++ (#[finish []] ++ #[event value])) = false := by
  decide +kernel

/-- A write to the selector alone breaks the replay of the dependency. -/
theorem insertedSelector :
    Intact [(callerLink "k")] [eraseKey] ∧ ¬ Intact keyDep.links [eraseKey] := by
  constructor
  · intro l hl e he
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp he
    decide +kernel
  · intro ok
    have bad := ok keyLink List.mem_cons_self eraseKey List.mem_cons_self
    have lost : keyLink.survives eraseKey = false := by decide +kernel
    rw [lost] at bad
    cases bad

end RowPlaces.Frozen.Review

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

private def sameBind : Event :=
  ⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩

private def besideBind : Event :=
  ⟨[1], .refBind (.binding ([1], 0) "r") [frozenValue] lent.value.support, [1], false⟩

/-- Inserting another root's binding leaves the earlier ordinal alone
and moves the later one. Inserting the very same binding at this root
replaces the earlier ordinal despite identical targets and support. -/
theorem bindingOrdinals :
    lastBind (#[sameBind] ++ (#[besideBind] ++ #[event param])) param.place.root =
      some (0, [frozenValue], lent.value.support) ∧
    lastBind (#[sameBind] ++ (#[besideBind] ++ #[sameBind])) param.place.root =
      some (2, [frozenValue], lent.value.support) ∧
    lastBind (#[sameBind] ++ (#[sameBind] ++ #[event param])) param.place.root =
      some (1, [frozenValue], lent.value.support) := by
  have away : ∀ e ∈ #[besideBind].toList, ∀ ts b, e.kind ≠ .refBind param.place.root ts b := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    intro ts b h
    cases h
  refine ⟨?_, ?_, rfl⟩
  · exact lastInsert (pre := #[sameBind]) (extra := #[besideBind]) (tail := #[event param])
      (i := 0) (ts := [frozenValue]) (base := lent.value.support) rfl away
  · exact lastInsert (pre := #[sameBind]) (extra := #[besideBind]) (tail := #[sameBind])
      (i := 1) (ts := [frozenValue]) (base := lent.value.support) rfl away

end RowPlaces.Frozen

namespace Probe.OpenDelivery

open Kernel

/-- The production alone suffices, even with no resumption or
subsequent reads. Retain the termination restriction on host turns. -/
theorem waitingDelivery {C P : Type} [Code C P] {c : C} {env : Env}
    {m : Machine P} {x : Strand P} {k : Nat} {dest : Place} {next : P} {writes : List Place}
    (path : Reaches c env.unordered (Machine.start c) m) (free : ¬ Race m.trace)
    (running : m.ended = none) (lookup : m.strand? x.id = some x)
    (active : x.completed = false) (mode : x.mode = .host k dest writes next none)
    (empty : (writes.map x.reached).zip (env.unordered.inputs.hostWrites x.origin k) = [])
    (turn : terminatesBy env.unordered m.hostDone = false)
    (bad : env.unordered.inputs.hostValues x.origin k writes = false) :
    ¬ RowsNameTheirPlaces c env.unordered := by
  have host : m.hostMay env.unordered = true := by
    simp [Machine.hostMay, running, exhausted_unordered]
  have allowed : stepInTurn env.unordered m x.id [.host] = true := by
    change (inTurn env.unordered m x.id 0 .host && true) = true
    simp [inTurn, unordered_hostOrder, namesNext, turn]
  have enabled : (stepAt c env.unordered m (.host x.id)).isSome = true := by
    rw [stepAt, ite_eq_left host]
    unfold produceStep
    rw [lookup]
    simp only [mode, active, allowed, Bool.not_false, Bool.true_and, ↓reduceIte, empty]
    rfl
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  intro places
  have rows := places m n (.host x.id) path free step
  have ok := (CopiesUnnamed.deliveries_of_local rows).waiting m n x k dest writes next
    path step (.refl _) lookup mode
  exact Bool.noConfusion (bad.symm.trans ok)

private def waits : Script := ⟨[[
  fun _ => .finish (.goto (0, 1)),
  fun a => .finish (.host "read" [] true (v a "r") [] (0, 2)),
  fun _ => .finish (.ret []) ]]⟩

private def suspended : Machine Pt :=
  (stepBy waits closed.unordered ready []).getD ready

private def caller : Strand Pt :=
  (suspended.strand? []).getD st

theorem openedWaiting : ¬ RowsNameTheirPlaces (P := Pt) waits closed.unordered := by
  have first : stepAt waits closed.unordered (Machine.start waits) (.strand []) = some ready := rfl
  have second : stepAt waits closed.unordered ready (.strand []) = some suspended := rfl
  have path : Reaches waits closed.unordered (Machine.start waits) suspended :=
    .step _ _ _ _ first (.step _ _ _ _ second (.refl _))
  have free : ¬ Race suspended.trace := by unfold Race; decide +kernel
  exact waitingDelivery (x := caller) (k := 0) (dest := v g.act "r") (next := (0, 2)) (writes := [])
    path free rfl rfl rfl rfl rfl rfl rfl

end Probe.OpenDelivery

namespace Probe.OpenDelivery

open Kernel

def waitingEnv (env : Env) (p : Place) : Env :=
  stopped { env with inputs := { env.inputs with
    hostWrites := fun _ _ => [], termination := none } } p

/-- The same selected program and entry suffice. It remains to exhibit
the reachable waiting caller in the open environment. The closed
environment is checked against the original trusted-base definition. -/
theorem waitingBase {R : Reader} {src : SourceProgram} {start : EntryStart}
    {env : Env} {permits : HostPermits} {p : Place}
    (base : R.TrustedBase permits src env start)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next))
    {m : Machine SourcePt} {x : Strand SourcePt} {k : Nat} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (path : Reaches (R.started src start base.entry.2.formed) (waitingEnv env p).unordered
      (R.startOf src start) m)
    (free : ¬ Race m.trace) (running : m.ended = none) (lookup : m.strand? x.id = some x)
    (active : x.completed = false) (mode : x.mode = .host k dest writes next none) :
    R.TrustedBase permits src (waitingEnv env p) start ∧
      ¬ RowsNameTheirPlaces (P := SourcePt) (R.started src start base.entry.2.formed)
        (waitingEnv env p).unordered := by
  constructor
  · exact stoppedWith base { env with inputs := { env.inputs with
      hostWrites := fun _ _ => [], termination := none } } rfl rfl
      (fun _ _ h => by cases h) source first p
  · refine waitingDelivery (c := R.started src start base.entry.2.formed)
      (env := waitingEnv env p) path free running lookup active mode ?_ rfl rfl
    change (writes.map x.reached).zip ([] : List Held) = []
    simp

end Probe.OpenDelivery

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow

/-- The actual entry loan has the required ancestry without a handle
read in the entry frame. A synthetic descendant is not an existing
write path even though it passes the non-covering test. -/
theorem entryHolder :
    (∀ l ∈ lent.links, BindingOrigin initial [] l.place) ∧
    (callerLink "k").atStore initial.store ∧
    ((callerLink "k").place.below [0]).covers (callerLink "k").place = false := by
  exact ⟨fun l mem => entryLoan.path.origin mem Ordinary.Same.refl, rfl, by decide +kernel⟩

theorem noHandleChild :
    initial.store.placeExists ((callerLink "k").place.below [0]) = false := by
  apply Bool.eq_false_iff.mpr
  intro child
  have apart := Link.apart (l := callerLink "k") entryHolder.2.1 child entryHolder.2.2
  have overlaps : ((callerLink "k").place.below [0]).overlaps (callerLink "k").place = true := by
    decide +kernel
  exact Bool.noConfusion (overlaps.symm.trans apart)

/-- The entry reads the parameter and then its frozen value. The
caller did not pass the handle and there is no handle read. -/
theorem creationBeforeLoan :
    ∃ n, stepBy program {} initial [] = some n ∧
      n.trace[4]? = some ⟨[], .access value, [], false⟩ ∧
      HappensBefore n.trace 0 4 := by
  have enabled : (stepBy program {} initial []).isSome = true := by decide +kernel
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  have events : ((stepBy program {} initial []).getD initial).trace[4]? =
      some ⟨[], .access value, [], false⟩ := by decide +kernel
  rw [step, Option.getD_some] at events
  have reach : Reaches program {} initial n := .step _ _ _ (.strand []) step (.refl _)
  have made : initial.trace[0]? = some ⟨[], .create zero, [], false⟩ := rfl
  have res : Resources initial :=
    ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
      handlesCounted_of_handlesCountedAt (by decide +kernel)⟩
  have held : Anchored initial lent.links zero := entryChecked.source.anchored res
  refine ⟨n, step, events, ?_⟩
  exact held.createdBefore (l := callerLink "k") List.mem_cons_self reach
    (HandleOrder.at_longer (prefix_of_reaches (.refl _) reach) made) rfl
    (by decide +kernel) events

end RowPlaces.Frozen
