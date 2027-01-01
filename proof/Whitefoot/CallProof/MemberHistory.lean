module

public import Whitefoot.CallProof.MemberPairs
public import Whitefoot.CallProof.RowCovered
public import Whitefoot.CallProof.RowOutside
public import Whitefoot.CallProof.LaunchReadings
public import Whitefoot.SourceSiblings
public import Whitefoot.CalleeCover

/-! # Earlier writes in the member induction [PAR-1, EFF-5] -/

@[expose] public section


namespace Kernel.CallProof

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}

omit [Code C P] in
theorem turn_of_made (made : MadeAt ms t n s x a) :
    ∃ i e, AtTurn ms t i e ∧ e.kind = .access a ∧ e.strand = s := by
  obtain ⟨e, mem, kind, strand⟩ := made_event made
  obtain ⟨i, seen⟩ := List.getElem?_of_mem mem
  rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
  exact ⟨_, e, ⟨Nat.le_add_right _ i, seen⟩, kind, strand⟩

/-- Strand `s` makes an access or another use at turn `t`. -/
def ActsAt (ms : Nat → Machine P) (t : Nat) (s : StrandId) : Prop :=
  ∃ i e, AtTurn ms t i e ∧ e.strand = s ∧ e.kind.isUse = true

omit [Code C P] in
theorem acts_of_made (made : MadeAt ms t n s x a) : ActsAt ms t s := by
  obtain ⟨i, e, turn, kind, strand⟩ := turn_of_made made
  exact ⟨i, e, turn, strand, HandleOrder.use_of_access kind⟩

/-- A single descendant access locates the launch before any race.
The two accesses ending a race before the launch cannot include the
new strand or any of its descendants. -/
theorem MemberLaunch.free_of_descendant {j : Nat} {st : Strand P} {g : Frame P}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {y : StrandId} {k : MemberKey} (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (under : y <+: s) :
    ¬ Race (ms j).trace := by
  intro race
  obtain ⟨i, b, ib, bj, clash, unordered⟩ := races_elim race
  have jp := Nat.le_of_lt L.begins.lt
  have reach := run.started jp
  have pre := prefix_of_reaches reach (run.reaches jp (Nat.le_refl _))
  have inside : b < before.size := by
    obtain ⟨_, e, now, kind, rfl⟩ := turn_of_made made
    have jt : j < t := by
      apply Nat.lt_of_not_ge
      intro le
      obtain ⟨actor, look, _⟩ := made.actor
      have early := run.started (Nat.le_of_lt lt)
      have reserved := (FrameReach.struct_reaches early).inv.ids actor (List.mem_of_find?_eq_some look)
      rw [Lineage.foundId look] at reserved
      have used := (StrandTrace.growth early (run.reaches le jp)).reserved reserved
      rw [L.id] at under
      have := used _ _ under
      omega
    have sizes : (ms j).trace.size ≤ (ms t).trace.size := by
      simpa using (prefix_of_reaches reach (run.reaches (Nat.le_of_lt jt) (Nat.le_of_lt lt))).length_le
    have accesses := clash
    unfold conflict at accesses
    split at accesses
    · rename_i _ seen
      have distinct : ∀ d : Event, (ms j).trace[b]? = some d → d.strand ≠ e.strand := by
        intro d found eq
        obtain ⟨actor, look⟩ := (StrandTrace.logged reach).known b d found
        have reserved := (FrameReach.struct_reaches reach).inv.ids actor (List.mem_of_find?_eq_some look)
        rw [Lineage.foundId look, eq] at reserved
        rw [L.id] at under
        have := reserved _ _ under
        omega
      exact StrandTrace.inside (cut.earlier ((getElem?_of_prefix pre bj).trans seen)
        (now.endpoint run lt) rfl (HandleOrder.use_of_access kind) (Nat.lt_of_lt_of_le bj (Nat.le_trans sizes now.fresh)) (distinct _ seen))
    · cases accesses
  have eq : conflict before i b = conflict (ms j).trace i b :=
    conflict_congr ((getElem?_of_prefix cut.initial (Nat.lt_trans ib inside)).symm.trans
      (getElem?_of_prefix pre (Nat.lt_trans ib bj)))
      ((getElem?_of_prefix cut.initial inside).symm.trans (getElem?_of_prefix pre bj))
  exact cut.free (races_intro ib inside (eq.trans clash) fun chain =>
    unordered (transGen_of_prefix pre (transGen_of_extension cut.initial chain) bj))

#print axioms MemberLaunch.free_of_descendant

/-- A different strand acts later, so this step began within the original
race-free prefix, even on the path chosen by the launch reading. -/
theorem TraceCut.before_other {before : Array Event} {last : StrandId}
    (cut : TraceCut (ms p) before last) (run : RunTo c env ms p)
    {t' n' : Nat} {s' : StrandId} {x' : ActId} {d : Access}
    (lt : t < p) (less : t' < t) (acts : ActsAt ms t s)
    (prior : MadeAt ms t' n' s' x' d) (ne : s' ≠ s) {j : Nat} (le : j ≤ t') :
    ¬ Race (ms j).trace := by
  obtain ⟨i, e, old, one, rfl⟩ := turn_of_made prior
  obtain ⟨k, f, now, rfl, two⟩ := acts
  have sizes : ∀ u v, u ≤ v → v ≤ p → (ms u).trace.size ≤ (ms v).trace.size := by
    intro u v h bound
    simpa using (prefix_of_reaches (run.started (Nat.le_trans h bound)) (run.reaches h bound)).length_le
  have h := sizes _ _ less (Nat.le_of_lt lt)
  have inside := StrandTrace.inside old.seen
  have atLeast := now.fresh
  have early := cut.earlier (old.endpoint run (Nat.lt_trans less lt)) (now.endpoint run lt)
    (HandleOrder.use_of_access one) two
    (Nat.lt_of_lt_of_le inside (Nat.le_trans h atLeast)) ne
  have limit := StrandTrace.inside early
  have pre := prefix_of_reaches (run.started (show j ≤ p by omega))
    (run.reaches (show j ≤ p by omega) (Nat.le_refl _))
  have h' := sizes _ _ le (by omega)
  have low := old.fresh
  have small : (ms j).trace.toList <+: before.toList := by
    apply List.prefix_iff_eq_take.mpr
    rw [List.prefix_iff_eq_take.mp cut.initial, List.take_take, Nat.min_eq_left
      (by simp only [Array.length_toList]; omega)]
    exact List.prefix_iff_eq_take.mp pre
  exact fun race => cut.free (race_of_prefix race small)
end

variable {Q T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}

/-- Every execution reaching this machine must supply the entry for
its own current statement. A private original needs no statement. -/
def OriginalAt (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (start now : Machine SourcePt) (g : Frame SourcePt) (y s : StrandId) (k : MemberKey) (a : Access) : Prop :=
  OwnRoot y (now.standsFor a.place).root ∨
    (∀ v l, (v, l) ∈ now.members → l.origin = k.origin → l.site = k.site →
      ¬ OwnRoot v (now.standsFor a.place).root) ∧
    ∀ current : ExecutingStatements,
      ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) now current →
      ∃ ctx pt, c.code.ctxOf? now y = some ctx ∧ current.next y now s = some pt ∧
      ∃ u ∈ c.code.tells ctx pt,
        (u.use.cell? = none ∨ u.use.byCall = true ∨ now.atStatement y s = true ∧ c.code.touches ctx.f pt = true) ∧
        u.Covers (launchDenotes (siteReading c env) start g) k.index (now.asCell a) ∧
        ∃ v ∈ ((view.views g.point).member k.index).accesses, v.use = u.use ∧
          v.Covers (launchDenotes view start g) k.index (now.asCell a)

/-- The same occurrence at every enclosing callee, including
activation-local storage and result destinations. -/
def CalleesAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt)
    (y s : StrandId) (a : Access) : Prop :=
  ∀ f, m.CalledBy y s f → ∀ now,
    FollowedRuns c env (Machine.beginning? y f.act) (fun _ => True) (Machine.start c)
      (fun _ => none) m now →
    CalleeAccessCovered c.code m y f ((m.beginning? y f.act s).or (now s)) a ∧
      CalleeOperandCovers c.code m y s f

structure CopyStatement (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (start now : Machine SourcePt) (g : Frame SourcePt) (y s : StrandId) (k : MemberKey)
    (a : Access) : Prop where
  member : OriginalAt c env view start now g y s k a
  operands : OperandCovers c.code (fun _ _ => launchDenotes (siteReading c env) start g) now y s k
  callees : CalleesAt c env now y s a

/-- The actor either used its first matching redirect or read the
numbered copy of a child directly during its join. -/
def CopyOrigin (m : Machine SourcePt) (y s : StrandId) (a : Access) : Prop :=
  ∃ z, m.strand? s = some z ∧
    ((∃ q : Place, ∃ cl dest, q.outsideCopies = true ∧ a.place = q.redirectBy z.redirect ∧
      z.redirect.find? (fun e => e.1.covers q) = some (cl, dest) ∧
      a.place.root = dest.root ∧ m.standsFor a.place = q) ∨
    (OwnRoot y a.place.root ∧ ∃ ids cells next, z.mode = .joining ids cells next ∧
      ∃ act i path, act ∈ ids.map (fun w => (w, 0)) ∧
        JoinedCopy m.store (ids.map fun w => (w, 0)) cells i path ∧
        a = { kind := .read, place := ⟨(copyPlace act i).root, path⟩ } ∧
        ∃ cl, cells[i]? = some cl ∧ m.standsFor a.place = cl.places.above path))

/-- Sibling comparisons use the physical place. Ordinary accesses
also retain the original selection for the range-base proof. -/
structure LayerRecord (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (end_ start now : Machine SourcePt) (g : Frame SourcePt) (y s : StrandId) (k : MemberKey)
    (a : Access) : Prop where
  actual : ListedAt view.views (physical c view.views (launchDenotes view)) end_ start g y k a
  ordinary : ¬ CopyRoot a.place.root → ListedAt view.views (launchDenotes view) end_ start g y k a
  origin : CopyRoot a.place.root → CopyOrigin now y s a
  original : CopyRoot a.place.root → CopyStatement c env view start now g y s k a

/-- What the induction retains at each layer. The launch must precede the
access. It need only be race-free up to that launch. -/
def Layers (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p t _n : Nat) (s : StrandId) (_x : ActId) (a : Access) : Prop :=
  ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
    j < t → ¬ Race (ms j).trace → y <+: s →
    LayerRecord c env view (ms p) (ms j) (ms t) g y s k a

/-- At a non-call layer, the separate member proof supplies this access
only. An inner call still has to establish its own layer. -/
def OtherLayers (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ∀ j st g members cells next y k, ∀ L : MemberLaunch c env ms p j st g members cells next y k,
    j < t → ¬ Race (ms j).trace → y <+: s →
    SourceMember c.code g members k.index L.index false →
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a

/-- To exclude an earlier sibling write, a read suffices. A previous
write of an ancestor by this member is also a witness. -/
def ReadLayer (view : LaunchReading SourcePt Q T) (end_ start : Machine SourcePt)
    (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (a : Access) : Prop :=
  ∃ b : Access, b.place.covers a.place = true ∧ ListedAt view.views (launchDenotes view) end_ start g y k b

/-- Only the strict outer layers of this same access are available when
checking an inner launch. -/
def OuterReads (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p t : Nat) (y : StrandId) (a : Access) : Prop :=
  ∀ j st g members cells next v k, MemberLaunch c env ms p j st g members cells next v k →
    j < t → ¬ Race (ms j).trace → v <+: y → v ≠ y → ReadLayer view (ms p) (ms j) g v k a

structure MemberInputs (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (J : Judges Q) (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  values : StartArgsAreValues (P := SourcePt) c
  rows : RowsStayLocalIn c env (ms p)
  states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q
  counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m
  redirects : RedirectInputs c env J view
  grounds : ∀ m g, LaunchingAt c env m g → LaunchGroundsAt J view m g
  spared : WritesSpareWords c env view
  joint : ∀ j st g xs cs next y k, MemberLaunch c env ms p j st g xs cs next y k →
    ¬ Race (ms j).trace → Physical.PlainJoint (launchDenotes view (ms j) g) k.index
  borrowed : RoutesOnPath c env view.views (physical c view.views (launchDenotes view)) ms p

omit [TypeSys T] [ContractReads K] in
theorem MemberInputs.unchanged (I : MemberInputs c env r J view ms p)
    {j st g xs cs next y k} (L : MemberLaunch c env ms p j st g xs cs next y k)
    (free : ¬ Race (ms j).trace) (plain : ¬ CopyRoot a.place.root)
    (listed : ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a) :
    ListedAt view.views (physical c view.views (launchDenotes view)) (ms p) (ms j) g y k a := by
  rcases listed with own | ⟨ext, uses⟩
  · exact .inl own
  refine .inr ⟨ext, ?_⟩
  by_cases imm : a.place.root.immutableB = true
  · rw [ite_eq_left imm] at uses ⊢
    exact uses
  rw [ite_eq_right imm] at uses ⊢
  obtain ⟨u, mem, cover⟩ := uses
  exact ⟨u, mem, Physical.unchanged (I.joint _ _ _ _ _ _ _ _ L free) plain cover⟩

/-- Locate the sibling pair even if the writer is a loop iteration or
an assignment. A covering write rules out every prospective read of this
place at the common launch. -/
theorem MemberInputs.common_write (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (plain : ¬ CopyRoot a.place.root) {u m z w d v y} (less : u < t) (prior : MadeAt ms u m z w d)
    (writes : d.writes = true) (program : ¬ OwnRelease (ms u) z d) (cov : d.place.covers a.place = true)
    (diff : v ≠ y) (siblings : HeldLive.Siblings (ms u) v y) (vz : v <+: z) (ys : y <+: s) :
    ∃ j st g members cells next k l, MemberLaunch c env ms p j st g members cells next y k ∧
      MemberLaunch c env ms p j st g members cells next v l ∧ k.index ≠ l.index ∧ j < u ∧
      ¬ Race (ms j).trace ∧ ListedAt view.views (launchDenotes view) (ms p) (ms j) g v l d ∧
      WriterFacts J view (ms j) g members.length cells v l d ∧
      ¬ ReadLayer view (ms p) (ms j) g y k a := by
  obtain ⟨l, k, mv, my, tl, tk, origin, site, ne⟩ := siblings
  have bound := Nat.lt_trans less lt
  have path := run.before (Nat.le_of_lt bound)
  obtain ⟨j, st, g, members, cells, next, R, L⟩ := common_launch path mv my tl tk origin site
  have distinct : z ≠ s := by
    intro same
    rw [same] at vz
    have len : v.length = y.length := by rw [L.id, R.id]; simp
    exact diff (Lineage.equal (Lineage.shorter vz ys (Nat.le_of_eq len)) (Nat.le_of_eq len.symm))
  have beforeWrite := cut.before_other run lt less (acts_of_made made) prior distinct (Nat.le_refl u)
  have free := (R.within (Nat.lt_trans R.begins.lt bound)).free_of_descendant run cut bound prior vz
  have early := Nat.lt_trans L.begins.lt less
  have left := L.within (Nat.lt_trans early lt)
  have right := R.within (Nat.lt_trans early lt)
  have actual := (history u m (.inl less) z w d prior writes program).2 j st g members cells next v l right
    R.begins.lt free vz
  obtain ⟨_, _, event, kind, strand⟩ := turn_of_made prior
  have W := I.redirects.writer run right R.begins.lt bound beforeWrite event kind (by rw [strand]; exact vz)
  refine ⟨j, st, g, members, cells, next, k, l, left, right, ne.symm, L.begins.lt, free,
    actual.ordinary (by rw [← (ov_covers_iff.mp cov).1]; exact plain), W, ?_⟩
  intro read
  obtain ⟨b, covers, listed⟩ := read
  have launch : LaunchingAt c env (ms j) g :=
    ⟨run.started (Nat.le_of_lt left.begins.lt), free, _, _, _, _, L.site⟩
  have apart := listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch)
    left right ne.symm (I.unchanged left free (by rw [← (ov_covers_iff.mp covers).1]; exact plain) listed)
      actual.actual writes
  have impossible := ov_apart_of_covers apart covers cov
  simp [Place.overlaps, ov_covers_refl] at impossible

/-- The exclusion also holds for supplied activations. Only the row
proof needs to distinguish functions with bodies. -/
def AllOutsideAt (c : Started SiteCode) (env : Env) (r : Realization T SourcePt) (ms : Nat → Machine SourcePt) (p t n : Nat)
    (x : ActId) (a : Access) : Prop :=
  ∀ j s₀ st₀ g A, BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A →
    ∀ e t' n' s' x' a', FirstRuns c env ms j A e → BegunFrom c env ms p A x →
      PassedTo c env r ms p A t a.place → RefersTo (ms e).store A a.place.root → e ≤ t' →
      Precedes t' n' t n → MadeAt ms t' n' s' x' a' → a'.writes = true → a'.place.covers a.place = true →
      BegunFrom c env ms p A x' ∧ ¬ OwnRelease (ms t') s' a'

theorem MemberInputs.outside (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (prospect : ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
      j < t → ¬ Race (ms j).trace → y <+: s →
      ReadLayer view (ms p) (ms j) g y k a) :
    AllOutsideAt c env r ms p t n x a := by
  intro i s₀ st₀ f A begins e u m z w d first from_ passed refers after pre prior writes cov
  obtain ⟨program, mine | ⟨less, v, y, diff, siblings, vz, ys, _⟩⟩ :=
    touch_source run I.values I.rows I.states I.counted begins first lt made from_ passed refers named
      after pre prior writes cov
  · exact ⟨mine, program⟩
  obtain ⟨j, st, g, members, cells, next, k, _, left, _, _, before_, free, _, _, excluded⟩ :=
    I.common_write run cut lt made history passed.1 less prior writes program cov diff siblings vz ys
  have early := Nat.lt_trans before_ less
  exfalso
  apply excluded
  exact prospect _ _ _ _ _ _ _ _ left early free ys

/-- An earlier write already accounts for every later access below it,
including a consumption. A position-word read cannot witness that write. -/
theorem _root_.Kernel.AccessCovered.below_write {P : Type} {V : Views Q} {den : Denotes Q}
    {m : Machine P} {y : StrandId} {k : MemberKey} {d : Access}
    (listed : AccessCovered V den m y k d) (writing : d.writes = true) (covers : d.place.covers a.place = true) :
    AccessCovered V den m y k a := by
  have root := (ov_covers_iff.mp covers).1
  by_cases own : OwnRoot y d.place.root
  · exact .inl (root.symm ▸ own)
  have writable := listed.notImmutable own writing
  obtain ⟨others, u, mem, external, mode, hit⟩ := (listed.ofWrite writing).resolve_left own
  refine .inr ⟨by rw [root]; exact others, ?_⟩
  rw [root, writable]
  refine ⟨u, mem, external, fun _ => mode writing, ?_⟩
  rcases hit with unknown | ⟨q, x, place, selected, over⟩
  · exact .inl unknown
  · exact .inr (.inl ⟨q, x, place, selected, ov_covers_trans over covers⟩)

/-- No program write by this member has already accounted for the place. -/
def FreshIn (ms : Nat → Machine SourcePt) (j t n : Nat) (y : StrandId) (a : Access) : Prop :=
  ¬ ∃ u m z w d, j < u ∧ Precedes u m t n ∧ MadeAt ms u m z w d ∧ d.writes = true ∧
    ¬ OwnRelease (ms u) z d ∧ y <+: z ∧ d.place.covers a.place = true

theorem EarlierWrites.fresh_or_listed
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    {j st g members cells next y k} (L : MemberLaunch c env ms p j st g members cells next y k)
    (free : ¬ Race (ms j).trace) (plain : ¬ CopyRoot a.place.root) :
    FreshIn ms j t n y a ∨ ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  by_cases old : FreshIn ms j t n y a
  · exact .inl old
  right
  unfold FreshIn at old
  obtain ⟨u, m, z, w, d, after, pre, made, write, named, under, covers⟩ := Classical.byContradiction old
  exact ((history u m pre z w d made write named).2 _ _ _ _ _ _ _ _ L after free under).ordinary
    (by rw [← (ov_covers_iff.mp covers).1]; exact plain) |>.below_write write covers

/-- Both source cases first supply a read witness. The actual mode
can wait until the common exclusion proof has produced a Reading. -/
def LayerStepAt (call : Bool) (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p t n : Nat)
    (s : StrandId) (x : ActId) (a : Access) : Prop :=
      ∀ j st g members cells next y k, ∀ L : MemberLaunch c env ms p j st g members cells next y k,
        j < t → ¬ Race (ms j).trace → y <+: s → SourceMember c.code g members k.index L.index call →
        ¬ CopyRoot a.place.root → FreshIn ms j t n y a → OuterReads c env view ms p t y a →
        ReadLayer view (ms p) (ms j) g y k a ∧
          (Reading prog c r env ms p t n s x a → ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a)

abbrev CallStepAt (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p t n : Nat)
    (s : StrandId) (x : ActId) (a : Access) : Prop :=
  LayerStepAt true prog c env r view ms p t n s x a

def LayerStep (call : Bool) (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
      EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
      LayerStepAt call prog c env r view ms p t n s x a

abbrev CallStep (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  LayerStep true prog c env r view ms p

/-- A previously proved non-call cover also suffices for the local step. -/
theorem OtherLayers.step (all : OtherLayers c env view ms p) :
    LayerStep false prog c env r view ms p := by
  intro t n s x a lt made named _ j st g xs cs next y k L early free under form _ _ _
  have listed := all t n s x a lt made named j st g xs cs next y k L early free under form
  exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩

/-- The step for a copy gets the actual reading and only the records
of shallower launches for this same occurrence. -/
def CopyStepAt (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p t n : Nat)
    (s : StrandId) (x : ActId) (a : Access) : Prop :=
  CopyRoot a.place.root → Reading prog c r env ms p t n s x a →
  ∀ j st g xs cs next y k, MemberLaunch c env ms p j st g xs cs next y k →
    j < t → ¬ Race (ms j).trace → y <+: s →
    (∀ i z f entries cells pc v l, MemberLaunch c env ms p i z f entries cells pc v l →
      i < t → ¬ Race (ms i).trace → v <+: y → v ≠ y →
      LayerRecord c env view (ms p) (ms i) (ms t) f v s l a) →
    LayerRecord c env view (ms p) (ms j) (ms t) g y s k a

def CopyStep (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
    CopyStepAt prog c env r view ms p t n s x a

/-- One step available to the statement proofs. The outer induction
provides only strictly earlier program writes. -/
theorem MemberInputs.stepAtAccess (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (step : CallStepAt prog c env r view ms p t n s x a)
    (copies : CopyStepAt prog c env r view ms p t n s x a)
    (other : LayerStepAt false prog c env r view ms p t n s x a)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p)) :
    AllOutsideAt c env r ms p t n x a ∧
      (Reading prog c r env ms p t n s x a → Layers c env view ms p t n s x a) := by
  by_cases copy : CopyRoot a.place.root
  · constructor
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ passed
      exact (passed.1 copy).elim
    intro reading
    suffices all : ∀ depth, ∀ j st g xs cs next (y : StrandId) k, y.length = depth →
        MemberLaunch c env ms p j st g xs cs next y k → j < t → ¬ Race (ms j).trace → y <+: s →
        LayerRecord c env view (ms p) (ms j) (ms t) g y s k a from
      fun j st g xs cs next y k => all y.length j st g xs cs next y k rfl
    intro depth
    induction depth using Nat.strongRecOn with
    | _ depth ih =>
      intro j st g xs cs next y k len L early free under
      apply copies copy reading _ _ _ _ _ _ _ _ L early free under
      intro i z f entries cells pc v l V before clear above diff
      have less : v.length < depth := by
        rw [← len]
        exact Nat.lt_of_not_ge (fun ge => diff (Lineage.equal above ge))
      exact ih _ less _ _ _ _ _ _ _ _ rfl V before clear (ov_prefix_trans above under)
  have layers : ∀ depth, ∀ j st g members cells next (y : StrandId) k, y.length = depth →
      MemberLaunch c env ms p j st g members cells next y k →
      j < t → ¬ Race (ms j).trace → y <+: s →
      ReadLayer view (ms p) (ms j) g y k a ∧
        (Reading prog c r env ms p t n s x a → ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a) := by
    intro depth
    induction depth using Nat.strongRecOn with
    | _ depth earlier =>
      intro j st g members cells next y k length L early free under
      rcases history.fresh_or_listed (a := a) L free copy with fresh | listed
      · obtain ⟨call, form⟩ := sourceMemberAt L.site L.index
        have outer : OuterReads c env view ms p t y a := by
          intro j' st' g' entries cells' next' v k' V before clear above diff
          have less : v.length < depth := by
            rw [← length]
            exact Nat.lt_of_not_ge (fun le => diff (Lineage.equal above le))
          exact (earlier v.length less _ _ _ _ _ _ _ _ rfl V before clear (ov_prefix_trans above under)).1
        cases call with
        | false => exact other _ _ _ _ _ _ _ _ L early free under form copy fresh outer
        | true => exact step _ _ _ _ _ _ _ _ L early free under form copy fresh outer
      · exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  constructor
  · apply I.outside R.run cut lt made named history
    intro j st g members cells next y k L early free under
    exact (layers _ _ _ _ _ _ _ _ _ rfl L early free under).1
  · intro F j st g members cells next y k L early free under
    have listed := (layers _ _ _ _ _ _ _ _ _ rfl L early free under).2 F
    exact ⟨I.unchanged L free copy listed, fun _ => listed, fun h => (copy h).elim, fun h => (copy h).elim⟩

/-- One step available to the statement proofs. The outer induction
provides only strictly earlier program writes. -/
theorem MemberInputs.step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (copies : CopyStep prog c env r view ms p)
    (callStep : CallStep prog c env r view ms p)
    (other : LayerStep false prog c env r view ms p)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p)) :
    AllOutsideAt c env r ms p t n x a ∧
      (Reading prog c r env ms p t n s x a → Layers c env view ms p t n s x a) := by
  exact I.stepAtAccess R cut (callStep t n s x a lt made named history)
    (copies t n s x a lt made named history) (other t n s x a lt made named history) lt made named history

/-- Reconstruct a source read from the writes strictly preceding it.
The induction hypothesis never needs to store the read itself. -/
theorem MemberInputs.read_before (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    {u m : Nat} (pre : Precedes u m t n)
    (made : MadeAt ms u m s x a) (named : ¬ OwnRelease (ms u) s a)
    (localStep : EarlierWrites prog c r env ms p u m (Layers c env view ms p) →
      CallStepAt prog c env r view ms p u m s x a ∧ CopyStepAt prog c env r view ms p u m s x a ∧
      LayerStepAt false prog c env r view ms p u m s x a) :
    Layers c env view ms p u m s x a := by
  have bound : u < p := by unfold Precedes at pre; omega
  have earlier : EarlierWrites prog c r env ms p u m (Layers c env view ms p) := by
    intro v i old
    exact history v i (by unfold Precedes at pre old ⊢; omega)
  obtain ⟨call, copies, other⟩ := localStep earlier
  obtain ⟨outside, finish⟩ := I.stepAtAccess R cut call copies other bound made named earlier
  exact finish ⟨R, bound, made, named, fun j z st g A begins _ _ => outside j z st g A begins,
    fun v i h z b d prior write program => (earlier v i h z b d prior write program).1⟩

/-- What the induction gives at every access, including the first
conflicting step if there is one. -/
structure MemberResult (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  accesses : ∀ t, t < p → ∀ n s x a, MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    Reading prog c r env ms p t n s x a ∧ Layers c env view ms p t n s x a
  outside : ∀ j s st g A, BeginsAt c env (ms j) s st g (ms (j + 1)) A →
    RowUntouchedFromOutside c env r ms p j A

theorem MemberInputs.induct (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (copies : CopyStep prog c env r view ms p)
    (callStep : CallStep prog c env r view ms p)
    (other : LayerStep false prog c env r view ms p) :
    MemberResult prog c env r view ms p := by
  have all := R.induct (Layers c env view ms p) (by
    intro t n s x a lt made named history
    obtain ⟨outside, finish⟩ := I.step R cut copies callStep other lt made named history
    exact ⟨fun j s st g A begins _ _ => outside j s st g A begins, finish⟩)
  refine ⟨all, ?_⟩
  intro j s st g A begins e t n z x a u m z' w d first lt made from_ passed refers named
  have history : EarlierWrites prog c r env ms p t n (Layers c env view ms p) := by
    intro i h pre v b acc prior _ program
    have bound : i < p := by rcases pre with less | ⟨rfl, _⟩ <;> omega
    obtain ⟨reading, layers⟩ := all i bound h v b acc prior program
    exact ⟨reading.row, layers⟩
  have outside := I.outside R.run cut lt made named history (by
    intro i starter frame entries copies pc y key L early free below
    exact ⟨a, ov_covers_refl _, (all t lt n z x a made named).2 _ _ _ _ _ _ _ _ L early free below |>.ordinary passed.1⟩)
  exact outside j s st g A begins e u m z' w d first from_ passed refers

end Kernel.CallProof
