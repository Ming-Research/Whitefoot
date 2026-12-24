import Whitefoot.ConcurrencyProof.SerialLaunchSite
import Whitefoot.ConcurrencyProof.SerialLower

/-!
# Launches between two adjacent levels

`SerialLaunch` says that the step that reaches an overlap site matches one a
level down. At a site the two levels treat alike both take it or neither does.
At a differing one the level below pushes the members' frames, and the first
member's run from what the cells hold begins (`LevelSite.varied`).

The strand that reaches the site is outside every open site, or is the member
that runs in one. `serialLaunch_outside` proves the first case. A launch the
two levels treat alike is `outsideStepLowers`. One they treat differently is
compared in two steps: the launch in order from the machine above, `q`, is the
step below by the same row (`Mover.rowBelow`), and the new site put back on its
starter's stack gives `q` (`newSite_lower`). So the new site joins the open
ones (`Began.related`). The second case needs the member's row on its starter's
stack and is open (`research/investigations/spec-redesign/LEAN-L12-PROOF.md`,
section 7).
-/

namespace Kernel

/-- The step that reaches an overlap site matches the step that reaches it at
the level below, whether or not the two treat the site alike. -/
def SerialLaunch : Prop :=
  SerialStepsMatch .launch

/-- Of a choice that takes only sites of origins shorter than `L`, a larger
bound leaves the same. -/
theorem Env.below_below {env : Env} {L M : Nat} (le : L ≤ M) : (env.below L).below M = env.below L := by
  have same : (fun o n => env.overlap o n && decide (o.length < L) && decide (o.length < M)) =
      fun o n => env.overlap o n && decide (o.length < L) := by
    funext o n
    by_cases lt : o.length < L
    · simp [lt, Nat.lt_of_lt_of_le lt le]
    · simp [lt]
  exact congrArg (fun g => ({ env with overlap := g } : Env)) same

/-- The inputs give a step its turn whatever sites the choice takes. -/
theorem stepInTurn_below {P : Type} (env : Env) (L M : Nat) (m : Machine P) (s : StrandId) (e : List Effect) :
    stepInTurn (env.below L) m s e = stepInTurn (env.below M) m s e := by
  have one : ∀ k x, inTurn (env.below L) m s k x = inTurn (env.below M) m s k x := by
    intro k x
    cases x <;> rfl
  simp only [stepInTurn, one]

namespace LaunchSite

/-! ## What a launch leaves as it was -/

section
variable {P : Type} {m n u : Machine P} {y o : StrandId} {site : Nat}

/-- `m` and `n` share the objects, the history, the end and the ordered effects
taken. -/
structure Settled (m n : Machine P) : Prop where
  objects : m.objects = n.objects
  walks : m.walks = n.walks
  history : Kernel.history m.trace = Kernel.history n.trace
  ended : m.ended = n.ended ∧ m.endedByHost = n.endedByHost
  taken : m.shared = n.shared ∧ m.hostDone = n.hostDone ∧ m.ends = n.ends
  record : m.record = n.record

theorem Settled.trans (a : Settled m n) (b : Settled n u) : Settled m u :=
  ⟨a.objects.trans b.objects, a.walks.trans b.walks, a.history.trans b.history,
    ⟨a.ended.1.trans b.ended.1, a.ended.2.trans b.ended.2⟩,
    ⟨a.taken.1.trans b.taken.1, a.taken.2.1.trans b.taken.2.1, a.taken.2.2.trans b.taken.2.2⟩,
    a.record.trans b.record⟩

theorem Settled.symm (a : Settled m n) : Settled n m :=
  ⟨a.objects.symm, a.walks.symm, a.history.symm, ⟨a.ended.1.symm, a.ended.2.symm⟩,
    ⟨a.taken.1.symm, a.taken.2.1.symm, a.taken.2.2.symm⟩, a.record.symm⟩

theorem Settled.commit (a : Settled m n) (e : List Effect) : Settled (Kernel.commit m e) (Kernel.commit n e) :=
  ⟨a.objects, a.walks, a.history, a.ended, ⟨congrArg (· + e.count .shared) a.taken.1,
    congrArg (· + e.count .host) a.taken.2.1, congrArg (· + e.count .ending) a.taken.2.2⟩, a.record⟩

theorem Settled.setStrand (m : Machine P) (st : Strand P) : Settled (m.setStrand st) m :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- Events that are not the host's. -/
theorem Settled.emit (m : Machine P) (y : StrandId) {ks : List EvKind}
    (quiet : ∀ k ∈ ks, SerialJoins.hostKind k = false) : Settled (m.emit y ks) m := by
  have c := SerialJoins.changed_emit (fun _ => False) m y quiet
  have r := c.rest
  exact ⟨(congrArg Machine.objects r :), (congrArg Machine.walks r :), c.history,
    ⟨(congrArg Machine.ended r :), (congrArg Machine.endedByHost r :)⟩,
    ⟨(congrArg Machine.shared r :), (congrArg Machine.hostDone r :), (congrArg Machine.ends r :)⟩,
    (congrArg Machine.record r :)⟩

theorem settled_start {cells : List Cell} {r : StrandReach} :
    ∀ (es : List (P × List (String × Held))) (k : Nat) (m : Machine P),
      Settled (startMembers m y o site cells r k es).1 m
  | [], _, _ => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  | (entry, args) :: es, k, m => by
    simp only [startMembers]
    exact (settled_start es (k + 1) _).trans
      ((Settled.emit _ y (SerialLike.quiet_start _ _ _)).trans
        ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩)

theorem settled_order :
    ∀ (es : List (P × List (String × Held))) (k : Nat) (m : Machine P),
      Settled (inOrderMembers m o site k es).1 m
  | [], _, _ => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  | (entry, args) :: es, k, m => by
    simp only [inOrderMembers]
    exact (settled_order es (k + 1) _).trans ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The launch in order and the taken one share what `Settled` names. -/
theorem settled_launch (m : Machine P) {es : List (P × List (String × Held))} {ks : List EvKind}
    (quiet : ∀ k ∈ ks, SerialJoins.hostKind k = false) {o' : StrandId} {site' : Nat} {cells : List Cell}
    {r : StrandReach} {st st' : Strand P} :
    Settled (((inOrderMembers m o site 0 es).1.emit y ks).setStrand st)
      ((startMembers m y o' site' cells r 0 es).1.setStrand st') :=
  ((Settled.setStrand _ _).trans ((Settled.emit _ y quiet).trans (settled_order es 0 m))).trans
    ((Settled.setStrand _ _).trans (settled_start es 0 m)).symm

theorem quiet_bindings (fs : List (Frame P)) (es : List (P × List (String × Held))) :
    ∀ k ∈ FrameSites.bindings fs es, SerialJoins.hostKind k = false := by
  intro k hk
  obtain ⟨⟨_, _, _⟩, _, hk⟩ := List.mem_flatMap.mp hk
  exact SerialLike.quiet_bind _ _ k hk

end

/-! ## The new site beside the open ones -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m m' n n' q : Machine P} {os : List (LevelSite P)} {b : MemberSite P} {x : Strand P} {fs : List (Frame P)}
  {evs : List RowEvent}

open SerialSites SerialLike SerialLower

/-- A serial execution goes on by a step that is not late. -/
theorem serial_next {a u v : Machine P} {s : StepSource} (path : SerialReaches c env a u)
    (early : ¬ AfterIncomplete u (u.originOf s.concerns)) (step : stepAt c env u s = some v) :
    SerialReaches c env a v := by
  induction path with
  | refl => exact .step _ _ _ s early step (.refl _)
  | step a d u src late one _ ih => exact .step a d _ src late one (ih early step)

/-- The relation from the sites that show it. -/
theorem related_of (above : LevelAbove c env J T L n) (shared : m.LevelShared n)
    (sites : n.LevelSites c env T L os) (holds : m.LevelAt L n os) : LevelRelated c env T L m n := by
  obtain ⟨defined, together⟩ := (relatedByRegion C P Q c env J T L m n os above sites).mpr holds
  exact ⟨shared, os, sites.distinct, fun o ho => ⟨(sites.sites o ho).level, (sites.sites o ho).isOpen⟩,
    sites.covers, defined, together⟩

/-- A live strand under a member of an open site is that member: the choice
takes no site inside one, and a member starts no context. -/
theorem under_member (b : Between c env J T L m n n os) {o : LevelSite P} (ho : o ∈ os) {y : StrandId}
    (listed : y ∈ o.ids) (look : n.strand? x.id = some x) (pre : y <+: x.id) : n.levelMember L x.id = true := by
  have site := b.sites.sites o ho
  obtain ⟨k, starts⟩ := (site.isOpen.children y).mp listed
  have occ := site.isOpen.launch
  have taken : Lineage.Taken n y k := ⟨members_kept (occ.1.tail (s := .strand o.site.starter.id)
    occ.2.2.2.2.2.2.2.1) occ.2.2.2.2.2.2.2.2 _ starts.2.2.2.2.2.2, starts.2.2.1⟩
  have level : k.origin.length = L := by rw [starts.1]; exact site.level
  obtain ⟨t, ht, member⟩ := b.state.taken y k taken
  cases free : x.member with
  | false =>
    obtain ⟨t', ht', none⟩ := b.state.contexts x look free y ⟨t, ht⟩ pre
    rw [ht] at ht'
    rw [Option.some.inj ht', none] at member
    cases member
  | true =>
    obtain ⟨l, own⟩ := b.state.marked x look free
    obtain ⟨b₀, occ₀, starts₀⟩ := launched b.all b.path.reaches b.live x.id l own
    have choice : (env.overlap b₀.frame.origin (b₀.before.counts b₀.frame.origin).sites &&
      decide (b₀.frame.origin.length < L + 1)) = true := occ₀.2.2.2.2.2.2.1
    have short := of_decide_eq_true (Bool.and_eq_true_iff.mp choice).2
    rw [← starts₀.1] at short
    have lengths : x.id.length ≤ y.length := by
      rw [starts₀.2.2.2.2.1, starts.2.2.2.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil, level]
      omega
    rw [← Lineage.equal pre lengths]
    exact level_member.mpr ⟨k, taken, level⟩

/-- The members of the level after the launch: those before it and the new
ones. -/
theorem Began.levelMember (w : Began c env b fs evs) (level : b.frame.origin.length = L) {z : StrandId} :
    b.start.levelMember L z = true ↔ b.before.levelMember L z = true ∨ z ∈ born b := by
  constructor
  · intro h
    obtain ⟨k, ⟨mem, taken⟩, at_⟩ := level_member.mp h
    rcases w.members.mp mem with old | ⟨j, lt, eq, _⟩
    · exact .inl (level_member.mpr ⟨k, ⟨old, taken⟩, at_⟩)
    · exact .inr (bornMem.mpr ⟨j, lt, eq⟩)
  · rintro (old | new)
    · obtain ⟨k, ⟨mem, taken⟩, at_⟩ := level_member.mp old
      exact level_member.mpr ⟨k, ⟨w.members.mpr (.inl mem), taken⟩, at_⟩
    · obtain ⟨j, lt, eq⟩ := bornMem.mp new
      exact level_member.mpr ⟨_, ⟨w.members.mpr (.inr ⟨j, lt, eq, rfl⟩), rfl⟩, level⟩

/-- After a launch the two levels treat differently, by a strand outside every
open site, the machines are related with the new site beside the open ones.
`q` is the launch in order from the machine above, and `m'` holds what `q`
holds outside the open sites. -/
theorem Began.related (h : Mover c env J T L m b.before os b.starter)
    (w : Began c (env.below (L + 1)) b fs evs) (level : b.frame.origin.length = L)
    (stepQ : stepBy c (env.below L) b.before b.starter.id = some q)
    (earlyM : ¬ AfterIncomplete m (m.originOf b.starter.id))
    (stepM : stepAt c (env.below L) m (.strand b.starter.id) = some m')
    (like : Like (Off os) (Kept L b.before os) (b.before.levelMember L) L b.starter.id m' q)
    (settled : Settled q b.start) : LevelRelated c env T L m' b.start := by
  have b' := h.between
  have early : ¬ AfterIncomplete b.before (b.before.originOf (StepSource.strand b.starter.id).concerns) := by
    show ¬ AfterIncomplete b.before (b.before.originOf b.starter.id)
    rw [Machine.originOf, h.look]
    exact h.early
  have step : stepAt c (env.below (L + 1)) b.before (.strand b.starter.id) = some b.start :=
    w.occurs.2.2.2.2.2.2.2.1
  have host : StepSource.strand b.starter.id ≠ .terminate := by
    intro eq
    cases eq
  have reach := b'.reach.tail step
  have above : LevelAbove c env J T L b.start :=
    ⟨h.faithful, serial_next h.pair.outside early step⟩
  obtain ⟨V, den, facts⟩ := b'.all b.start reach
  have noQ : (env.below L).overlap b.frame.origin (b.before.counts b.frame.origin).sites = false := by
    simp [Env.below, level]
  have site : (newSite b).OpenAt c env T L b.start := ⟨level, newSite_open facts w⟩
  obtain ⟨r, low, left⟩ := newSite_lower facts w noQ stepQ
  have near := lowerLocal C P Q c env J T L b.start (newSite b) above site r low
  have keeps := fun o ho => outsideKeepsOpen C P Q c env J T L b.before b.start o _
    ⟨h.faithful, h.pair.outside⟩ (h.sites.sites o ho) host (h.out o ho) early step
  have stay := outsideKeepsBelow C P Q c env J T L m b.before m' os _ h.faithful h.pair h.sites h.holds host h.out
    earlyM stepM
  have apart := fun p hp => (sitesApart C P Q c env J T L b.start (newSite b) p above site (keeps p hp).1
    (h.out p hp).1).2
  have acts : ∀ a, (∀ o ∈ os, ¬ o.actRegion a) → (a ∈ m'.store.acts ↔ a ∈ q.store.acts) := by
    intro a away
    have same : m'.store.acts.contains a = q.store.acts.contains a := like.live (.binding a "") away
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem] at same
    exact same
  have sites : b.start.LevelSites c env T L (newSite b :: os) := by
    refine ⟨?_, fun o ho => ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun mem => ?_, h.sites.distinct⟩
      obtain ⟨o, ho, eq⟩ := List.mem_map.mp mem
      exact (h.out o ho).1 eq.symm
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact site
      · exact (keeps o ho).1
    · intro st mem z member waits
      rcases w.strandOf mem with rfl | old | new
      · exact ⟨newSite b, List.mem_cons_self, rfl⟩
      · rcases (w.levelMember level).mp member with was | here
        · obtain ⟨o, ho, id⟩ := h.sites.covers st old z was waits
          exact ⟨o, List.mem_cons_of_mem _ ho, id⟩
        · exfalso
          have sound := b'.state.get (b'.ordinary.index.lookup st old)
          cases mode : st.mode with
          | joining ids cells next =>
            rw [mode] at waits
            obtain ⟨⟨t, ht⟩, _⟩ := (sound.joining ids cells next mode).1 z (List.contains_iff_mem.mp waits)
            obtain ⟨j, _, rfl⟩ := bornMem.mp here
            rw [w.absent j] at ht
            cases ht
          | _ =>
            rw [mode] at waits
            cases waits
      · obtain ⟨_, _, _, rfl⟩ := Launch.columnMem new
        cases waits
  have at_ : m'.LevelAt L b.start (newSite b :: os) := by
    refine ⟨fun o ho => ?_, fun y off => ?_, fun a off => ?_, fun z hz => ?_, fun s hs other => ?_, ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · refine ⟨r, low, fun y hy => ?_, fun a ha => ?_, ?_⟩
        · exact (like.roots y fun p hp inside => (apart p hp).1 y hy inside).trans (left.store y).symm
        · exact (acts a fun p hp => (apart p hp).2 a ha).trans (left.acts a).symm
        · show (m'.strand? b.starter.id).map Strand.bare = (r.strand? b.starter.id).map Strand.bare
          rw [left.starter]
          exact like.strands _ h.kept
      · obtain ⟨r₀, low₀, roots, acts, starter⟩ := h.holds.sites o ho
        obtain ⟨r', low', same⟩ := (keeps o ho).2.2 r₀ low₀
        have own := stay o ho
        refine ⟨r', low', fun y hy => (own.roots y hy).trans ((roots y hy).trans (same.roots y hy).symm),
          fun a ha => (own.acts a ha).trans ((acts a ha).trans (same.acts a ha).symm), ?_⟩
        rw [own.starter, same.starter]
        exact starter
    · exact (like.roots y fun p hp => off p (List.mem_cons_of_mem _ hp)).trans
        ((left.store y).symm.trans (near.1 y (off _ List.mem_cons_self)))
    · exact (acts a fun p hp => off p (List.mem_cons_of_mem _ hp)).trans
        ((left.acts a).symm.trans (near.2.1 a (off _ List.mem_cons_self)))
    · rcases (w.levelMember level).mp hz with old | new
      · exact like.gone z old
      · obtain ⟨j, _, rfl⟩ := bornMem.mp new
        have absent := w.absent j
        have ne : b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] ≠ b.starter.id := by
          intro eq
          rw [eq, h.look] at absent
          cases absent
        have kept : Kept L b.before os (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) := by
          refine ⟨h.fresh _ _ (Nat.le_add_right _ j), fun o ho eq => ?_⟩
          obtain ⟨st, wait, _⟩ := b'.waiter ho
          have look := wait.look
          rw [wait.id, eq, absent] at look
          cases look
        have same := like.strands _ kept
        rw [left.below _ ne, absent] at same
        cases found : m'.strand? (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) with
        | none => rfl
        | some _ =>
          rw [found] at same
          cases same
    · have old : b.before.levelMember L s = false := by
        cases l : b.before.levelMember L s with
        | false => rfl
        | true =>
          rw [(w.levelMember level).mpr (.inl l)] at hs
          cases hs
      have new : ∀ z ∈ born b, s ≠ z := by
        rintro z hz rfl
        rw [(w.levelMember level).mpr (.inr hz)] at hs
        cases hs
      have ne : s ≠ b.starter.id := Ne.symm (other _ List.mem_cons_self)
      rw [w.other ne new, ← left.below s ne]
      exact like.strands s ⟨old, fun o ho => other o (List.mem_cons_of_mem _ ho)⟩
    · rintro ⟨z, k⟩
      rw [like.members]
      constructor
      · intro mem
        obtain ⟨⟨y, l⟩, hl, eq⟩ := List.mem_map.mp mem
        rcases (left.members y l).mp hl with old | ⟨l', starts, rfl⟩
        · exact List.mem_map.mpr ⟨(y, l), w.members.mpr (.inl old), eq⟩
        · refine List.mem_map.mpr ⟨(y, l'), starts.2.2.2.2.2.2, Eq.trans ?_ eq⟩
          simp [starts.1, level]
      · intro mem
        obtain ⟨⟨y, l⟩, hl, eq⟩ := List.mem_map.mp mem
        rcases w.members.mp hl with old | ⟨j, lt, e₁, e₂⟩
        · exact List.mem_map.mpr ⟨(y, l), (left.members y l).mpr (.inl old), eq⟩
        · have starts : b.Starts y l := w.starts.mpr ⟨j, lt, e₁, e₂⟩
          refine List.mem_map.mpr ⟨(y, { l with taken := false }),
            (left.members y _).mpr (.inr ⟨l, starts, rfl⟩), Eq.trans ?_ eq⟩
          simp [starts.1, level]
  have counts : ∀ o, q.counts o = b.start.counts o := by
    intro o
    rw [← left.counts]
    simp only [Machine.counts, near.2.2.2.1.2.1]
  have shared : m'.LevelShared b.start :=
    ⟨fun o => (like.objects o).trans (by simp only [Machine.obj?, settled.objects]),
      fun o => (like.walks o).trans (by simp only [Machine.walk?, settled.walks]),
      fun o => (like.counts o).trans (counts o),
      like.history.trans (congrArg (·.map Event.proj) settled.history),
      ⟨like.ended.1.trans settled.ended.1, like.ended.2.trans settled.ended.2⟩,
      ⟨like.taken.1.trans settled.taken.1, like.taken.2.1.trans settled.taken.2.1,
        like.taken.2.2.trans settled.taken.2.2⟩,
      like.recordL.trans (like.recordR.symm.trans settled.record)⟩
  exact related_of above shared sites at_

/-- A launch the two levels treat differently, by a strand outside every open
site. -/
theorem launch_differs (h : Mover c env J T L m n os x) {f : Frame P} {store : Store}
    {es : List (P × List (String × Held))} {cells : List Cell} {next : P} (owed : x.pending = [])
    (mode : x.mode = .run) (frames : x.frames = f :: fs)
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs (.overlap es cells next))
    (level : f.origin.length = L) (taken : env.overlap f.origin (n.counts f.origin).sites = true)
    (room : n.exhausted (env.below (L + 1)) = false ∧ m.exhausted (env.below L) = false)
    (earlyM : ¬ AfterIncomplete m (m.originOf x.id))
    (turnM : ∀ e, stepInTurn (env.below L) m x.id e = stepInTurn (env.below (L + 1)) n x.id e)
    (step : stepAt c (env.below (L + 1)) n (.strand x.id) = some n') :
    ∃ m', stepAt c (env.below L) m (.strand x.id) = some m' ∧ LevelRelated c env T L m' n' := by
  have b := h.between
  have yes : (env.below (L + 1)).overlap f.origin (n.counts f.origin).sites = true := by
    simp [Env.below, taken, level]
  have no : (env.below L).overlap f.origin (n.counts f.origin).sites = false := by
    simp [Env.below, level]
  have raw : ∀ {g : Env}, n.exhausted g = false → stepStrand c g n x.id =
      applyControl g (FrameSample.afterRow n x.id store evs) { x with steps := x.steps + 1 } f fs
        (.overlap es cells next) (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := fun room =>
    (stepStrand_row h.live h.look h.active room owed mode).trans
      (rowStep_of (st := { x with steps := x.steps + 1 }) frames row)
  have took := FrameSites.taken_shape (m := FrameSample.afterRow n x.id store evs)
    (st := { x with steps := x.steps + 1 }) (f := f) (callers := fs) (members := es) (cells := cells) (next := next)
    (accs := RowEvent.accesses evs)
    (eff := ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
    (by rw [FrameSample.afterRow_counts]; exact yes)
  have ordered := FrameSites.inOrder_shape (env := env.below L) (m := FrameSample.afterRow n x.id store evs)
    (st := { x with steps := x.steps + 1 }) (f := f) (callers := fs) (members := es) (cells := cells) (next := next)
    (accs := RowEvent.accesses evs)
    (eff := ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
    (by rw [FrameSample.afterRow_counts, no]; exact Bool.false_ne_true)
  obtain ⟨n₁, e, ok, turn, done⟩ := FrameSample.stepAt_next step
  obtain ⟨rfl, rfl⟩ := StrandStep.next.inj (((raw room.1).trans took).symm.trans ok)
  have stepQ := FrameSample.stepAt_of ((raw (g := env.below L) room.1).trans ordered)
    ((stepInTurn_below env L (L + 1) n x.id _).trans turn)
  obtain ⟨m₁, run, like⟩ := h.rowBelow (g := env.below L) owed mode frames row step
    (by rw [Env.below_below (Nat.le_refl L)]; exact room.2) (fun _ => .inr no)
    (by rw [Env.below_below (Nat.le_succ L)]; exact ordered)
  rw [Env.below_below (Nat.le_refl L)] at run
  have stepM := FrameSample.stepAt_of run ((turnM _).trans turn)
  have occurs : MemberSite.Occurs (⟨n, x, f, es, cells, next, store, n'⟩ : MemberSite P) c (env.below (L + 1)) n' :=
    ⟨b.reach, h.look, mode, owed, ⟨fs, frames⟩, ⟨evs, row⟩, yes, step, .refl _⟩
  obtain ⟨_, _, w⟩ := began (h.faithful.within (env.below_within (L + 1))) occurs
  subst done
  exact ⟨_, stepM, Began.related (b := ⟨n, x, f, es, cells, next, store, _⟩) h w level stepQ earlyM stepM
    (like.commit _) ((settled_launch _ (quiet_bindings _ _)).commit _)⟩

/-- The launch of a strand that is no member of a site that differs, as
`SerialLaunch` asks for it. -/
theorem serialLaunch_outside (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    {z : StrandId} (free : n.levelMember L z = false) (early : ¬ AfterIncomplete n (n.originOf z))
    (kind : serialKind c n (.strand z) = .launch)
    (step : stepAt c (env.below (L + 1)) n (.strand z) = some n') :
    ¬ AfterIncomplete m (m.originOf ((StepSource.strand z).under L n).concerns) ∧
      ∃ m', stepAt c (env.below L) m ((StepSource.strand z).under L n) = some m' ∧ LevelRelated c env T L m' n' := by
  obtain ⟨_, os, distinct, opens, cover, defined, together⟩ := pair.related
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  have holds : m.LevelAt L n os :=
    (relatedByRegion C P Q c env J T L m n os ⟨faithful, pair.outside⟩ sites).mp ⟨defined, together⟩
  have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  obtain ⟨_, _, raw⟩ := stepBy_next step
  have live := (stepStrand_next_shape raw).1
  have host : StepSource.strand z ≠ .terminate := by
    intro eq
    cases eq
  obtain ⟨x, look, active, idle⟩ := stepping all pair.outside.reaches step host
  obtain rfl : x.id = z := Lineage.foundId look
  replace look : n.strand? x.id = some x := look
  have origin : n.originOf x.id = x.origin := by rw [Machine.originOf, look]
  have b : Between c env J T L m n n os := ⟨all, pair.outside, live, .refl n, pair.outside.reaches, sites, holds⟩
  -- The row that reaches the site.
  obtain ⟨owed, mode, f, fs, store, evs, es, cells, next, frames, row⟩ : x.pending = [] ∧ x.mode = .run ∧
      ∃ f fs store evs es cells next, x.frames = f :: fs ∧
        execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs (.overlap es cells next) := by
    have shape := kind
    simp only [serialKind, look] at shape
    split at shape
    · cases shape
    rename_i empty
    have owed : x.pending = [] := by simpa using empty
    split at shape
    · rename_i f fs mode frames
      refine ⟨owed, mode, f, fs, ?_⟩
      split at shape
      · rename_i store evs ctl row
        cases ctl with
        | overlap es cells next => exact ⟨store, evs, es, cells, next, frames, row⟩
        | _ => cases shape
      · cases shape
    all_goals cases shape
  have out : ∀ o ∈ os, o.Outside (.strand x.id) := by
    intro o ho
    obtain ⟨st, wait, _⟩ := b.waiter ho
    refine ⟨fun eq => ?_, fun y hy pre => ?_⟩
    · have here := wait.look
      rw [wait.id, ← show x.id = o.site.starter.id from eq, look] at here
      have joins := wait.mode
      rw [← Option.some.inj here, mode] at joins
      cases joins
    · rw [under_member b ho hy look pre] at free
      cases free
  have h : Mover c env J T L m n os x :=
    ⟨faithful, pair, sites, holds, live, look, active, out, idle, by rw [← origin]; exact early⟩
  have stays : (StepSource.strand x.id).under L n = .strand x.id := by simp [StepSource.under, free]
  obtain ⟨_, earlyM, room, turn⟩ := serialTurnKept C P Q c env J T L m n (.strand x.id) faithful pair
    (fun _ eq => by cases eq)
    ⟨x, look, active, fun ids cells next mode pending => waiting_of_clear (idle ids cells next mode pending)⟩ early
  rw [stays] at earlyM turn ⊢
  refine ⟨earlyM, ?_⟩
  have top : x.origin = f.origin := by simp only [Strand.origin, frames]
  by_cases differs : f.origin.length = L ∧ env.overlap f.origin (n.counts f.origin).sites = true
  · exact launch_differs h owed mode frames row differs.1 differs.2 room earlyM turn step
  · obtain ⟨m', stepM, shared, sites', holds'⟩ := outsideStepLowers C P Q c env J T L m n n' os (.strand x.id)
      faithful pair sites holds host out early (fun _ => by
        show (n.originOf x.id).length ≠ L ∨ env.overlap (n.originOf x.id) (n.counts (n.originOf x.id)).sites = false
        rw [origin, top]
        by_cases level : f.origin.length = L
        · exact .inr (Bool.eq_false_iff.mpr fun yes => differs ⟨level, yes⟩)
        · exact .inl level) step
    exact ⟨m', stepM, related_of ⟨faithful, serial_next (s := .strand x.id) pair.outside early step⟩ shared sites' holds'⟩

end

end LaunchSite
end Kernel
