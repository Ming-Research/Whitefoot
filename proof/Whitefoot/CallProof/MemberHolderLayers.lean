module

public import Whitefoot.CallProof.MemberBesideCall
public import Whitefoot.CallProof.MemberHandleReads
public import Whitefoot.CallProof.MemberReleases

/-! # Following a stored handle across enclosing launches [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {v s : StrandId} {l : MemberKey} {a : Access} {x : ActId} {q : Place}
  {b w d : StrandId}

/-- An enclosing member was already allocated by the time the inner
member was started. Otherwise its fresh id would already be in use. -/
theorem MemberLaunch.outer_le (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) {i z f entries copies pc key}
    (B : MemberLaunch c env ms p i z f entries copies pc b key) (bv : b <+: v) : i ≤ j := by
  apply Nat.le_of_not_gt
  intro ji
  have ip := Nat.le_of_lt B.begins.lt
  obtain ⟨_, look⟩ := (StrandTrace.growth (run.started V.begins.lt) (run.reaches ji ip)).present v V.child
  have owner := MemberBeside.ownerOf (run.started ip) look
  rw [B.id] at bv
  have := owner.used _ _ (ov_prefix_trans bv owner.under)
  omega

theorem StoredBy.outer (stored : StoredBy ms j t v q) {i : Nat} (ij : i ≤ j) (bv : b <+: v) :
    StoredBy ms i t b q := by
  rcases stored with own | ⟨u, m, z, x, a, ju, ut, vz, rest⟩
  · left
    generalize q.root = root at *
    cases root <;> simp only [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix] at * <;>
      first | exact ov_prefix_trans bv own | contradiction
  exact .inr ⟨u, m, z, x, a, Nat.lt_of_le_of_lt ij ju, ut, ov_prefix_trans bv vz, rest⟩

/-- Use the separating pair's launch, which can be earlier than the
call's launch. The stored place retains its original write event. -/
theorem StoredBy.fork (stored : StoredBy ms j t v q) (run : RunTo c env ms p) (lt : t < p)
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (pair : HeldLive.Siblings (ms t) b w) (bv : b <+: v) :
    ∃ i z f entries copies pc kb kw, MemberLaunch c env ms p i z f entries copies pc b kb ∧
      MemberLaunch c env ms p i z f entries copies pc w kw ∧ b ≠ w ∧
      i < t ∧ ¬ Race (ms i).trace ∧ StoredBy ms i t b q := by
  obtain ⟨kb, kw, mb, mw, tb, _, origin, site, ne⟩ := pair
  have path := run.before (Nat.le_of_lt lt)
  obtain ⟨i, z, f, entries, copies, pc, B⟩ := member_launched path mb tb
  have W := B.group path mw origin.symm site.symm
  have diff : b ≠ w := by
    intro eq
    rw [eq] at B
    exact ne (congrArg MemberKey.index (W.same path B).2.2.2.2.2.2)
  have ip := Nat.lt_trans B.begins.lt lt
  have ij := V.outer_le run (B.within ip) bv
  exact ⟨i, z, f, entries, copies, pc, kb, kw, B.within ip, W.within ip, diff, B.begins.lt,
    fun race => free (race_of_prefix race (prefix_of_reaches B.begins.begins.running.1
      (run.reaches ij (Nat.le_of_lt V.begins.lt)))), stored.outer ij bv⟩

theorem MemberInputs.stored_away (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (listed : Layers c env view ms p t n s x a)
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (pair : HeldLive.Siblings (ms t) b w) (bv : b <+: v) (ws : w <+: s)
    (over : a.place.covers q = true) (stored : StoredBy ms j t v q) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, B, W, diff, it, clear, old⟩ := stored.fork run lt V free pair bv
  exact I.holder_apart run cut lt (acts_of_made made) history W B diff ws clear
    (listed _ _ _ _ _ _ _ _ W it clear ws).actual over old

/-- A retired binding owned by the other side cannot hold this handle,
even though retirement itself is a join, without a program access. -/
theorem StoredBy.not_own (stored : StoredBy ms j t v q)
    (run : RunTo c env ms p) (lt : t < p)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (pair : HeldLive.Siblings (ms t) b w) (bv : b <+: v) : ¬ OwnRoot w q.root := by
  obtain ⟨_, _, _, _, _, _, kb, kw, B, W, diff, _, clear, old⟩ := stored.fork run lt V free pair bv
  have ne : kb.index ≠ kw.index := fun eq => diff (by rw [B.id, W.id, eq])
  have mem := members_of_reaches (run.started B.begins.lt)
    (run.reaches B.begins.lt (Nat.le_refl _)) B.begins.listed
  have mem' := members_of_reaches (run.started W.begins.lt)
    (run.reaches W.begins.lt (Nat.le_refl _)) W.begins.listed
  obtain ⟨_, _, left, right⟩ := LaunchAccesses.sharedLaunch (run.started (Nat.le_refl _))
    mem mem' B.begins.taken W.begins.taken (B.origin.trans W.origin.symm) (B.count.trans W.count.symm)
  rcases old with own | ⟨u, m, z, h, e, iu, ut, bz, made, kind, cov⟩
  · exact Ordinary.differentRoots left right ne _ own
  have write : e.writes = true := by simp [Access.writes, kind]
  have named : ¬ OwnRelease (ms u) z e := fun h => by cases kind.symm.trans h.1
  have actual := (history u m (.inl ut) z h e made write named).2 _ _ _ _ _ _ _ _ B iu clear bz
  rw [(ov_covers_iff.mp cov).1]
  exact Ordinary.notOtherRoot left right ne actual.actual mem'

omit [TypeSys T] in
theorem StoredBy.context_binding (stored : StoredBy ms j t v q)
    (I : MemberInputs c env r J view ms p) (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (ctx : IsContext (ms t) d) {act name} (root : q.root = .binding act name) :
    d <+: v ↔ d <+: act.1 := by
  have same : ∀ z, v <+: z → (d <+: v ↔ d <+: z) := by
    intro z vz
    refine ⟨fun dv => ov_prefix_trans dv vz, fun dz => ?_⟩
    rcases List.prefix_or_prefix_of_prefix dz vz with dv | vd
    · exact dv
    obtain ⟨site, occurs, starts, first, _⟩ := V.occurs run V.begins.lt (Nat.le_refl _)
    have path : Reaches c env site.start (ms t) := by rw [first]; exact run.reaches jt (Nat.le_of_lt lt)
    have kept := LaunchAccesses.keptThrough end_.1 end_.2.2 end_.2.1 occurs starts path
      (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _))
    obtain ⟨st', look, no⟩ := ctx
    cases (kept.records d st' look vd).good.member.symm.trans no
  rcases stored with own | ⟨u, m, z, h, e, _, ut, vz, made, _, cov⟩
  · rw [root] at own
    exact same _ (List.isPrefixOf_iff_prefix.mp own)
  obtain ⟨_, step⟩ := run.2 t lt
  have le := Nat.le_of_lt lt
  exact (same z vz).trans (made_local (run.before le) I.values
    (MemberRestriction.localRows (run.reaches le (Nat.le_refl _)) I.rows) ut (LateSteps.goingBefore step)
    made ((ov_covers_iff.mp cov).1.symm.trans root) ctx)

omit [TypeSys T] in
/-- A binding read or taken before the next turn has the same
context as its holder, including when the holder was written by
a descendant that has already returned. -/
theorem StoredBy.binding_side (stored : StoredBy ms j t v q)
    (I : MemberInputs c env r J view ms p) (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (jt : j < t) (later : t + 1 < p)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (made : MadeAt ms t n s x a) (over : a.place.covers q = true)
    (ctx : IsContext (ms t) d) {act name} (root : a.place.root = .binding act name) :
    d <+: v ↔ d <+: s := by
  have holder := stored.context_binding I end_ run jt (by omega) V ctx
    ((ov_covers_iff.mp over).1.trans root)
  obtain ⟨z, look, no⟩ := ctx
  obtain ⟨z', here, same, _⟩ := (keeps_to_turn run (Nat.le_succ t) later).records _ _ look
  have nextCtx : IsContext (ms (t + 1)) d := ⟨z', here, same.member.trans no⟩
  obtain ⟨_, step⟩ := run.2 (t + 1) later
  have le := Nat.le_of_lt later
  exact holder.trans (made_local (run.before le) I.values
    (MemberRestriction.localRows (run.reaches le (Nat.le_refl _)) I.rows) (Nat.lt_succ_self t)
    (LateSteps.goingBefore step) made root nextCtx).symm

/-- Joining a retired binding cannot move the handle out of the
sibling. If the joined strand is itself the separating context, its
completion would already have completed the live call. -/
theorem StoredBy.join_inside (stored : StoredBy ms j t v q)
    (I : MemberInputs c env r J view ms p) (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) {u y k src e name} (jt : j < t) (tu : t < u) (up : u < p)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (busy : ∃ z, (ms u).strand? y = some z ∧ z.completed = false)
    (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (mem : e ∈ stepEvents (ms t) (ms (t + 1))) (kind : e.kind = .join w)
    (root : q.root = .binding (w, 0) name) : v <+: src.concerns := by
  apply Classical.byContradiction
  intro out
  have lt := Nat.lt_trans tu up
  obtain ⟨⟨actor, found, pending, joins⟩, o, i, edge, owner⟩ := join_owner run lt step mem kind
  have sw : src.concerns <+: w := by rw [edge]; exact ov_prefix_trans owner.under ⟨[i], rfl⟩
  rcases L.beside_call V run jt tu up busy step out with ⟨d, _, ctx, apart⟩ | ⟨a, b, pair, av, bs⟩
  · have sides : ∀ h, IsContext (ms t) h → (h <+: v ↔ h <+: w) :=
      fun _ context => stored.context_binding I end_ run jt lt V context root
    apply apart
    refine ⟨fun dv => ?_, fun ds => (sides d ctx).mpr (ov_prefix_trans ds sw)⟩
    have dw := (sides d ctx).mp dv
    rw [edge] at dw
    rcases Lineage.lastChild dw with sub | eq
    · obtain ⟨z, look, _⟩ := ctx
      exact owner.longest d ⟨z, look⟩ sub
    have whole : d = w := eq.trans edge.symm
    have reach := run.started (Nat.le_of_lt lt)
    have log := StrandTrace.logged reach
    obtain ⟨z, look, _⟩ := L.record_at run jt lt
    obtain ⟨h, context, below⟩ := StrandOrder.top log _ y (Nat.le_refl _) ⟨z, look⟩
    have group : ∀ a, IsContext (ms t) a → (a <+: v ↔ a <+: y) :=
      fun _ c' => (V.context_at run jt lt c').trans (L.context_at run jt lt c').symm
    have high := below.above log ctx ((group d ctx).mp dv)
    rw [whole] at high
    have low := (sides h context).mp ((group h context).mpr (below.pre log))
    have same := Lineage.equal low (Lineage.lengthLe high)
    obtain ⟨z', here, _⟩ := context
    obtain ⟨_, after⟩ := run.2 (t + 1) (by omega)
    have live := MemberSharedHandles.not_terminate reach step (LateSteps.goingBefore after)
    have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
    have done := (StrandTrace.joinsFirst record step live found pending joins).1 z' (by rw [← same]; exact here)
    obtain ⟨_, later, _, back⟩ := (keeps_to_turn run (Nat.le_of_lt tu) up).records _ _ look
    obtain ⟨_, now, active⟩ := busy
    cases Option.some.inj (later.symm.trans now)
    cases (MemberBeside.doneBelow log below here done z look).symm.trans (back active)
  · apply stored.not_own run lt history V free pair av
    rw [root]
    exact List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans bs sw)

#print axioms StoredBy.join_inside
#print axioms MemberInputs.stored_away
#print axioms StoredBy.context_binding

end Kernel.CallProof
