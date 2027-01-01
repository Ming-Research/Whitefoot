module

public import Whitefoot.CallProof.MemberBesideCall
public import Whitefoot.CallProof.MemberHandleMoves
public import Whitefoot.CallProof.MemberReleases

/-! # The state enclosing a handle written by a member [WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {s v y : StrandId} {x : ActId} {a : Access} {o : ObjId}
  {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {k l : MemberKey}

theorem MemberLaunch.inherited (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    {z} (look : (ms t).strand? v = some z) : z.within = st.reach.holding := by
  obtain ⟨_, _, _, ready⟩ := V.running
  have ok := Launch.reachedValid V.begins.begins.running.1
  have left := Launch.takenExact ready V.choice V.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem V.index)
  rw [← V.id] at child
  obtain ⟨_, here, same, _⟩ := (keeps_to_turn run jt lt).records _ _ child
  cases Option.some.inj (here.symm.trans look)
  exact same.within

/-- The only pending operation that writes is delivery to a close
destination. A taken member has no such destination. -/
private theorem no_pending_write {m : Machine SourcePt} {z : Strand SourcePt}
    {site : MemberSite SourcePt} (record : LaunchAccesses.Record site v m z)
    (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some z)
    (why : Cause c m z n a) (kind : a.kind = .write) : z.pending = [] := by
  cases why with
  | row ran _ | control ran _ _ => exact ran.owes
  | late late =>
    cases late with
    | release | emptied | copied | word => cases kind
    | @given i dest _ owes =>
      have head := record.head (.endOfLife i (some dest)) (by simp [owes])
      rcases head with ⟨due, _⟩ | ⟨_, _, _, eq, _⟩
      · exact nomatch (due : some dest = none)
      · cases eq
    | reduced owes _ _ _ _ | joined owes _ _ _ _ _ | test owes _ _ _ _ | resumed owes _ _ => exact owes
    | produced mode _ _ =>
      apply Classical.byContradiction
      intro ne
      cases mode.symm.trans (StepKeeps.owesRuns reach look ne)

/-- Each state write either creates its object below the member or
uses the holding inherited at launch. -/
theorem MemberEndpoint.written_state (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (V : MemberLaunch c env ms p j st g members cells next v l)
    (jt : j < t) (lt : t < p) (below : v <+: s) (made : MadeAt ms t n s x a)
    (write : a.kind = .write) (root : a.place.root = .state o) :
    v <+: o.1 ∨ o ∈ st.reach.holding := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨b, occurs, starts, first, _⟩ := V.occurs run V.begins.lt (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt le
  have kept := LaunchAccesses.keptThrough end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches le (Nat.le_refl _))
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, actor, look, why⟩ := cause reach step made.listed
  have empty := no_pending_write (kept.records s actor look below) reach look why write
  obtain ⟨e, mem, kind, _⟩ := made_event made
  cases MemberObjects.stateUse reach step (OwedReceivers.receives_reached reach) mem kind root with
  | made absent there =>
    rw [MemberHolders.born reach step absent there, same]
    exact .inl (ov_prefix_trans below (MemberBeside.ownerOf reach look).under)
  | test _ _ _ reads _ => cases write.symm.trans reads
  | over owes _ =>
    obtain ⟨w, z, eq, found, over⟩ := owes
    have ws : w = s := by rw [← same, eq]; rfl
    rw [ws] at found
    cases Option.some.inj (found.symm.trans look)
    cases over with
    | life pending _ _ | release pending _ _ => cases empty.symm.trans pending
  | held found holds =>
    rw [same] at found
    cases Option.some.inj (found.symm.trans look)
    have present := (StrandTrace.growth (run.started V.begins.lt) (run.reaches jt le)).present v V.child
    have log := StrandTrace.logged reach
    have under := MemberHolders.underBelow log present
      (fun w z pre hz => (kept.records w z hz pre).good.member) _ s _ (Nat.lt_succ_self _) look below
    obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
    obtain ⟨z, hz, eq⟩ := MemberHolders.withinUnder log (Invariants.Tree.reached reach)
      (fun w h pre hh => (kept.records w h hh pre).good.holding) under _ look
      (move.adds.active _ _ same.symm look)
    rw [eq, V.inherited run jt lt hz] at holds
    exact .inr holds

/-- A live sibling still reaches all inherited holdings after the
writer has completed. -/
theorem StoredBy.state {q : Place} (stored : StoredBy ms j t v q)
    (end_ : MemberEndpoint c env J view (ms p)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (jt : j < t) (lt : t < p) {z} (look : (ms t).strand? y = some z)
    (root : q.root = .state o) : v <+: o.1 ∨ o ∈ z.reach.holding := by
  rcases stored with own | ⟨u, m, w, h, e, ju, ut, below, made, kind, cov⟩
  · rw [root] at own
    exact .inl (List.isPrefixOf_iff_prefix.mp own)
  rcases end_.written_state run V ju (Nat.lt_trans ut lt) below made kind
      ((ov_covers_iff.mp cov).1.symm.trans root) with own | held
  · exact .inl own
  rw [← L.inherited run jt lt look] at held
  right
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt (Nat.le_of_lt lt)
  have kept := LaunchAccesses.keptThrough end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _))
  have empty : z.holding = [] := (kept.records y z look (List.prefix_refl _)).good.holding
  simpa [Strand.reach, empty] using held

/-- A state reached outside the member can only be an inherited
holding. Its accessor must be on the same side of every context. -/
theorem MemberInputs.state_side {r : Realization T SourcePt} (I : MemberInputs c env r J view ms p)
    (end_ : MemberEndpoint c env J view (ms p)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (jt : j < t) (lt : t < p) {z} (look : (ms t).strand? y = some z) (busy : z.completed = false)
    (holders : HoldersUnder ms j t v) (owed : OwedUnder (ms t) v)
    (made : MadeAt ms t n s x a) (root : a.place.root = .state o)
    {q} (over : a.place.covers q = true) (stored : StoredBy ms j t v q)
    (out : ¬ v <+: s) : ¬ OwnRelease (ms t) s a ∧
      ∀ d, IsContext (ms t) d → (d <+: v ↔ d <+: s) := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have pass : PassesThrough c env (ms p) (ms t) := ⟨reach, run.reaches le (Nat.le_refl _)⟩
  have good : MemberStands.Good c env (ms t) :=
    ⟨reach, I.counted _ pass, HeldLive.All.passed I.counted pass⟩
  have log := StrandTrace.logged reach
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, actor, here, _⟩ := cause reach step made.listed
  obtain ⟨e, mem, kind, _⟩ := made_event made
  have use := MemberObjects.stateUse reach step (OwedReceivers.receives_reached reach) mem kind root
  have my := List.mem_of_find?_eq_some look
  rcases stored.state end_ run L V jt lt look ((ov_covers_iff.mp over).1.trans root) with own | held
  · exfalso
    apply out
    have via : ∀ w h, (ms t).strand? w = some h → HeldLive.Holds h o → v <+: w := by
      intro w h found holds
      obtain ⟨_, has, alive⟩ := good.all h (List.mem_of_find?_eq_some found) o holds
      exact holders o own (HandleOrder.live_of_there has alive) (.statement w)
        (HandleSteps.statement_iff.mpr ⟨h, found, holds⟩)
    cases use with
    | made absent there =>
      rw [MemberHolders.born reach step absent there, same] at own
      have present := (StrandTrace.growth (run.started V.begins.lt) (run.reaches jt le)).present v V.child
      exact (MemberBeside.ownerOf reach here).longest v present own
    | held found holds =>
      obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
      obtain ⟨h, hh, has, under⟩ := MemberStands.holderUnder reach _ _ (Nat.lt_succ_self _)
        (List.mem_of_find?_eq_some found) (move.adds.active _ _ rfl found) o holds
      have pre := under.pre log
      rw [Lineage.foundId found, same] at pre
      exact ov_prefix_trans (via _ h (strand?_of_nodup (FrameReach.struct_reaches reach).nd hh) (.inl has)) pre
    | test found mode named _ _ =>
      rw [← same]
      exact via _ _ found (MemberStands.begun_holds mode named)
    | over owes _ =>
      obtain ⟨w, h, eq, found, due⟩ := owes
      have pre := owed h (List.mem_of_find?_eq_some found) o own (.inl (MemberSharedHandles.over_owes due))
      rw [Lineage.foundId found] at pre
      rw [← same, eq]
      exact pre
  have count := good.reached look busy held
  constructor
  · rintro ⟨_, ⟨k, i, eq, zero⟩, _⟩
    rw [eq] at root
    have same : i = o := by cases k <;> simp [ObjKind.root] at root; exact root
    subst i
    exact MemberObjects.not_zero count zero
  intro d ctx
  have group := (V.context_at run jt lt ctx).trans (L.context_at run jt lt ctx).symm
  cases use with
  | made absent _ => exact absurd absent (MemberStands.counted_there count)
  | held found holds =>
    obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
    have side := holders_beside reach my (List.mem_of_find?_eq_some found) busy
      (move.adds.active _ _ rfl found) held holds ctx
    rw [Lineage.foundId look, Lineage.foundId found, same] at side
    exact group.trans side
  | test _ _ _ _ alone =>
    obtain ⟨h, hh, has, under⟩ := MemberStands.holderUnder reach _ z (Nat.lt_succ_self _) my busy o held
    have eq : h.id = src.concerns := Classical.byContradiction fun ne => alone h hh ne has
    rw [Lineage.foundId look, eq, same] at under
    exact group.trans ⟨under.above log ctx, fun ds => ov_prefix_trans ds (under.pre log)⟩
  | over owes _ =>
    obtain ⟨_, _, _, found, due⟩ := owes
    exact absurd (due.zero reach (List.mem_of_find?_eq_some found)) (MemberObjects.not_zero count)

#print axioms StoredBy.state
#print axioms MemberInputs.state_side

end Kernel.CallProof
