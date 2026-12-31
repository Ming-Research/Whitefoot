module

public import Whitefoot.ConcurrencyProof.BorrowEntry
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.ReleasePrefix
public import Whitefoot.OwnProofs.Overlap

/-! # A retained path and a real writer [EXEC-4, PAR-1]

The path in a view need not have a read event in the borrowed step.
The writer has an event and supplies the exclusion of accumulation cells.
-/

@[expose] public section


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

/-- The layers of every ordinary holder of a route, for the use `i`. A frozen
link has its order from the end of its container instead. -/
def Covers (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (bounds : MemberSite P → Frame P → List Place → Prop) (m : Machine P) (i : Nat)
    (ls : List Link) : Prop :=
  ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
    ∀ e, m.trace[i]? = some e → Layers c env V den bounds m e.origin l.place

/-- An earlier prefix that has the use needs no new layer. -/
theorem Covers.back {ls : List Link} (covers : Covers c env V den bounds n i ls)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    Covers c env V den bounds m i ls :=
  fun l mem base e he =>
    (covers l mem base e (at_longer (prefix_of_reaches reach path) he)).back reach path

/-- What the turn of the use supplies for a route: its actual holders, the
states the actor reaches, and the ancestry of the bindings. None of these
speaks of a later event. -/
structure Retaining (m : Machine P) (actor : StrandId) (ls : List Link) (o : ObjId) : Prop where
  path : Anchored m ls o
  holding : ∀ l ∈ ls, ∀ u, l.place.root = .state u →
    ∃ x, m.strand? actor = some x ∧ x.completed = false ∧ u ∈ x.reach.holding
  origin : ∀ l ∈ ls, BindingOrigin m actor l.place

/-- The layers of the ordinary holders exclude every first take that would not
follow the use. The same chain supports both kinds of outside holder. -/
theorem layeredClear {ms : Nat → Machine P} {a n : Nat} {ls : List Link} {src : StepSource}
    (run : RunTo c env ms n) (g : HolderOrder.Good c env J V den (ms n))
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (listed : Covers c env V den bounds (ms n) i ls)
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
        HolderOrder.Home (ms (j+1)) s.concerns z e.strand) :
    ¬ BaseTake c env ms a n i ls := by
  rintro ⟨l, mem, base, j, lt, s, take, bad⟩
  have reach := run.started lt
  have path := run.reaches lt (Nat.le_refl _)
  have cover := listed l mem base
  rcases base with ⟨act, name, root⟩ | ⟨u, root⟩
  · apply bad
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
theorem Retaining.clear {ms : Nat → Machine P} {a n : Nat} {ls : List Link} {o : ObjId} {src : StepSource}
    (held : Retaining (ms a) src.concerns ls o) (run : RunTo c env ms n)
    (g : HolderOrder.Good c env J V den (ms n)) (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (covers : Covers c env V den bounds (ms n) i ls) : ¬ BaseTake c env ms a n i ls := by
  have atCut : ∀ l ∈ ls, ∀ act name, l.place.root = .binding act name →
      ∀ j < n, a < j → ∀ e, (ms j).trace[i]? = some e →
        (ms (j+1)).trace[i]? = some e ∧ e.kind.isUse = true ∧
        Ordinary.Same (ms (j+1)) e.strand act.1 ∧ ∃ q : Nat, act.1 <+: e.origin ++ [q] := by
    intro l mem act name root j lt later e he
    have before : a < n := Nat.lt_trans later lt
    obtain ⟨lo, first, hi, use, _⟩ := lead
    have pre := prefix_of_reaches (run.started before) (run.reaches later (Nat.le_of_lt lt))
    cases Option.some.inj (he.symm.trans (at_longer pre hi))
    exact ⟨at_longer (prefix_of_reaches (run.started before)
      (run.reaches (Nat.le_trans later (Nat.le_succ j)) lt)) hi, use,
      (held.origin l mem).atEvent (run.started (Nat.le_of_lt before)) move
        (run.reaches (Nat.le_trans later (Nat.le_succ j)) lt)
        (held.path.links l mem).1 root lo hi use⟩
  refine layeredClear run g lead move covers held.holding ?_ ?_
  · intro l mem act name root j lt later e he r d w _ hd kind _ bind
    have same := (atCut l mem act name root j lt later e he).2.2.1
    exact writerContext (e := e) (g.back (run.started lt) (run.reaches lt (Nat.le_refl _)))
      same hd kind bind
  · intro l mem z name root j lt later e he s r step joins
    obtain ⟨hi, use, same, near⟩ := atCut l mem (z, 0) name root j lt later e he
    have after := g.back (run.started lt) (run.reaches lt (Nat.le_refl _))
    exact bindingHome (after.turn (run.started (Nat.le_of_lt lt)) step) joins hi use same near

/-- A leading use through a retained route happens before the end of the
object it reaches. -/
theorem Retaining.life {ms : Nat → Machine P} {a n : Nat} {ls : List Link}
    {o : ObjId} {src last : StepSource} {v : Machine P} {q : Nat} {b : Bool}
    (held : Retaining (ms a) src.concerns ls o) (run : RunTo c env ms n) (before : a < n)
    (shorter : HolderOrder.Shorter (P := P) c env J V den (ms n).trace.size)
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (covers : Covers c env V den bounds (ms n) i ls)
    (t : Turn c env J V den (ms n) v last)
    (low : (ms n).trace.size ≤ q) (seen : v.trace[q]? = some d)
    (ends : d.kind = .endOfLife o b) : HappensBefore v.trace i q :=
  (held.path.life run shorter lead before t low seen ends).resolve_right
    (held.clear run ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩ lead move covers)

/-- At every running prefix after the use turn, each holder of the route whose
object lives is untaken since the use and still holds its handle, or its first
take has established the ordinary witness. -/
theorem Retaining.cut {ms : Nat → Machine P} {a n k : Nat} {ls : List Link} {o : ObjId} {src : StepSource}
    (held : Retaining (ms a) src.concerns ls o) (run : RunTo c env ms n)
    (g : HolderOrder.Good c env J V den (ms n))
    (shorter : HolderOrder.Shorter (P := P) c env J V den (ms n).trace.size) (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (covers : Covers c env V den bounds (ms n) i ls) (after : a ≤ k) (le : k ≤ n)
    (running : (ms k).ended = none) :
    ∀ l ∈ ls, (ms k).liveAt l.obj = true →
      (HolderOrder.Untaken ms a k l.obj l.place ∧ (ms k).heldAt l.obj (.place l.place) = true) ∨
        (a < k ∧ HolderOrder.Kept c env (ms k) l.obj i) := by
  have reach := run.started le
  have path := run.reaches le (Nat.le_refl _)
  have short := g.back reach path
  exact (held.path.chain.cut (run.before le) short (shorter.mono (HolderOrder.size_le reach path)) lead after held.path.links running).resolve_left
    (held.clear (run.before le) short lead move (covers.back reach path))

end Kernel.FrozenBorrow.Order
