module

public import Whitefoot.CallProof.MemberHolderStates
public import Whitefoot.CallProof.WriteConflicts
public import Whitefoot.CallProof.WriteTransport
public import Whitefoot.ConcurrencyProof.SerialMember

/-! # Every covering write after a launch is the member's own [PAR-1, WAIT-3]

The member may name a state that its starter opened, and it may run in a
wrapper. Neither the reference that passed the place nor the row of the
running frame is asked for here. A state is compared by the strands that
hold it, a binding by the context it belongs to, and a sibling by the
places listed at the common launch. -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p j t n u h : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s z : StrandId} {k : MemberKey} {a d : Access} {x w : ActId} {o : ObjId}

/-- A strand whose next operation ends an object changes that object's
state only by the release itself. -/
private theorem over_release {m : Machine SourcePt} {actor : Strand SourcePt} {i : Nat}
    (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some actor)
    (over : MemberObjects.Over m actor o) (why : Cause c m actor i a)
    (other : a.kind ≠ .write) : OwnRelease m s a := by
  obtain ⟨ob, found, zero⟩ := over.zero reach (List.mem_of_find?_eq_some look)
  have owed : actor.pending ≠ [] := by
    cases over with
    | life owes _ _ | release owes _ _ => rw [owes]; exact List.cons_ne_nil _ _
  cases why with
  | row ran _ => exact (owed ran.owes).elim
  | control ran _ _ => exact (owed ran.owes).elim
  | late late =>
    cases late with
    | release owes =>
      cases over with
      | life due _ _ => cases owes.symm.trans due
      | release due _ _ =>
        cases owes.symm.trans due
        exact ⟨rfl, ⟨.shared, o, rfl, ob, found, zero⟩, actor, look, owed⟩
    | emptied owes _ =>
      cases over with
      | life due _ _ =>
        cases owes.symm.trans due
        exact ⟨rfl, ⟨_, _, rfl, ob, found, zero⟩, actor, look, owed⟩
      | release due _ _ => cases owes.symm.trans due
    | given | joined | resumed | produced => exact (other rfl).elim
    | copied _ _ _ owes _ _ _ => exact (owed owes).elim
    | reduced owes _ _ _ _ => exact (owed owes).elim
    | word owes _ _ => exact (owed owes).elim
    | test owes _ _ _ _ => exact (owed owes).elim

/-- A program write of a state, a consumption included, either follows the
creation of the object below the member or uses what the starter held. -/
theorem MemberRows.changed_state (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a)
    (write : a.writes = true) (named : ¬ OwnRelease (ms t) s a) (root : a.place.root = .state o) :
    y <+: o.1 ∨ o ∈ st.reach.holding := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt le
  have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches le (Nat.le_refl _))
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, actor, look, why⟩ := cause reach step made.listed
  obtain ⟨e, mem, kind, _⟩ := made_event made
  cases MemberObjects.stateUse reach step (OwedReceivers.receives_reached reach) mem kind root with
  | made absent there =>
    rw [MemberHolders.born reach step absent there, same]
    exact .inl (ov_prefix_trans below (MemberBeside.ownerOf reach look).under)
  | test _ _ _ reads _ => simp [Access.writes, reads] at write
  | over owes _ =>
    obtain ⟨w, z, eq, found, over⟩ := owes
    have ws : w = s := by rw [← same, eq]; rfl
    rw [ws] at found
    cases Option.some.inj (found.symm.trans look)
    by_cases plain : a.kind = .write
    · have empty := no_pending_write (kept.records s actor look below) reach look why plain
      cases over with
      | life pending _ _ | release pending _ _ => cases empty.symm.trans pending
    · exact (named (over_release reach look over why plain)).elim
  | held found holds =>
    rw [same] at found
    cases Option.some.inj (found.symm.trans look)
    have present := (StrandTrace.growth (run.started L.begins.lt) (run.reaches jt le)).present y L.child
    have log := StrandTrace.logged reach
    have under := MemberHolders.underBelow log present
      (fun w z pre hz => (kept.records w z hz pre).good.member) _ s _ (Nat.lt_succ_self _) look below
    obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
    obtain ⟨z, hz, eq⟩ := MemberHolders.withinUnder log (Invariants.Tree.reached reach)
      (fun w h pre hh => (kept.records w h hh pre).good.holding) under _ look
      (move.adds.active _ _ same.symm look)
    rw [eq, L.inherited run jt lt hz] at holds
    exact .inr holds

/-- The member holds an outside state it writes at every turn since its
launch, although only the starter began the statement that opened it. -/
theorem MemberRows.state_held (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (ju : j < u) (ut : u ≤ t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a)
    (write : a.writes = true) (named : ¬ OwnRelease (ms t) s a) (root : a.place.root = .state o)
    (out : ¬ OwnRoot y a.place.root) :
    ∃ actor, (ms u).strand? y = some actor ∧ actor.completed = false ∧ o ∈ actor.reach.holding := by
  have jt := Nat.lt_of_lt_of_le ju ut
  have up := Nat.lt_of_le_of_lt ut lt
  have held : o ∈ st.reach.holding :=
    (end_.changed_state run L jt lt below made write named root).resolve_left fun own => out (by
      rw [root]
      exact List.isPrefixOf_iff_prefix.mpr own)
  obtain ⟨_, _, lookT, active⟩ := end_.actor_active run L jt lt below made
  obtain ⟨actor, look, _⟩ := L.record_at run ju up
  obtain ⟨_, later, _, back⟩ := (keeps_to_turn run ut lt).records _ _ look
  cases Option.some.inj (later.symm.trans lookT)
  refine ⟨actor, look, back active, ?_⟩
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have path : Reaches c env b.start (ms u) := by rw [first]; exact run.reaches ju (Nat.le_of_lt up)
  have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches (Nat.le_of_lt up) (Nat.le_refl _))
  have empty : actor.holding = [] := (kept.records y actor look (List.prefix_refl _)).good.holding
  rw [← L.inherited run ju up look] at held
  simpa [Strand.reach, empty] using held

/-- The outside state a member writes is alive at the launch, where the
starter holds it. -/
theorem MemberInputs.state_at_launch (I : MemberInputs c env r J view ms p)
    (end_ : MemberRows c env J view (ms p)) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a)
    (write : a.writes = true) (named : ¬ OwnRelease (ms t) s a) (root : a.place.root = .state o)
    (out : ¬ OwnRoot y a.place.root) : a.place.root.inLifetime (ms j) := by
  have held : o ∈ st.reach.holding :=
    (end_.changed_state run L jt lt below made write named root).resolve_left fun own => out (by
      rw [root]
      exact List.isPrefixOf_iff_prefix.mpr own)
  have le := Nat.le_of_lt L.begins.lt
  have pass : PassesThrough c env (ms p) (ms j) := ⟨run.started le, run.reaches le (Nat.le_refl _)⟩
  have good : MemberStands.Good c env (ms j) :=
    ⟨pass.1, I.counted _ pass, HeldLive.All.passed I.counted pass⟩
  obtain ⟨_, _, _, ready⟩ := L.running
  obtain ⟨ob, found, count⟩ := good.reached ready.lookup ready.active held
  rw [root]
  change ∃ ob, (ms j).obj? o = some ob ∧ ob.live = true
  refine ⟨ob, found, ?_⟩
  cases live : ob.live with
  | true => rfl
  | false =>
    exact (count ((OtherStep.Inv.path pass.1 (OtherStep.Inv.start c)).dead o ob found live)).elim

/-- A step of a member leaves the execution running. -/
private theorem still_going {m m' : Machine SourcePt} {src : StepSource} {actor : Strand SourcePt}
    (step : stepAt c env m src = some m') (live : src ≠ .terminate)
    (look : m.strand? src.concerns = some actor) (member : actor.member = true)
    (ne : src.concerns ≠ []) : m'.ended = none := by
  cases src with
  | strand _ => exact SerialMember.member_unended step look member ne
  | terminate => exact (live rfl).elim
  | host _ =>
    refine Classical.byContradiction fun ended => ?_
    rcases endsOnlyByItsSource _ SourcePt c env m m' _ step (LateSteps.goingBefore step) ended with
      eq | ⟨_, _, _, eq, _⟩ <;> cases eq

/-- The projection of the common induction that a write's type walk takes. -/
theorem MemberInputs.cover_writers (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberRows c env J view (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (made : MadeAt ms t n s x a) (write : a.writes = true)
    (named : ¬ OwnRelease (ms t) s a) (ys : y <+: s) (out : ¬ OwnRoot y a.place.root)
    (storage : (∃ act name, a.place.root = .binding act name) ∨ ∃ o, a.place.root = .state o)
    (layers : ∀ u, u ≤ t → ∀ h z w d, MadeAt ms u h z w d → d.writes = true →
      ¬ OwnRelease (ms u) z d → Layers c env view ms p u h z w d) :
    CoverWriters ms j t n y a := by
  intro u h z w d ju pre prior writes cover
  have ut : u ≤ t := by unfold Precedes at pre; omega
  have up := Nat.lt_of_le_of_lt ut lt
  have reach := run.started (Nat.le_of_lt up)
  have root : d.place.root = a.place.root := (ov_covers_iff.mp cover).1.symm
  have pass : PassesThrough c env (ms p) (ms u) := ⟨reach, run.reaches (Nat.le_of_lt up) (Nat.le_refl _)⟩
  have good : MemberStands.Good c env (ms u) :=
    ⟨reach, I.counted _ pass, HeldLive.All.passed I.counted pass⟩
  have count : ∀ o, a.place.root = .state o → HeldLive.Counted (ms u) o := by
    intro o state
    obtain ⟨_, look, active, holds⟩ := end_.state_held run L ju ut lt ys made write named state out
    exact good.reached look active holds
  have program : ¬ OwnRelease (ms u) z d := by
    rintro ⟨_, ⟨kind, o, eq, ob, found, zero⟩, _⟩
    have own : a.place.root = kind.root o := by rw [← root, eq]
    rcases storage with ⟨_, _, binding⟩ | ⟨i, state⟩
    · rw [binding] at own
      cases kind <;> cases own
    · have same := state.symm.trans own
      cases kind <;> cases same
      exact MemberObjects.not_zero (count _ state) ⟨ob, found, zero⟩
  refine ⟨program, ?_⟩
  obtain ⟨src, step⟩ := run.2 u up
  obtain ⟨who, live, _⟩ := cause reach step prior.listed
  rcases Nat.lt_or_eq_of_le ut with less | rfl
  rotate_left
  · obtain ⟨who', _⟩ := cause reach step made.listed
    rw [← who, who']
    exact ys
  refine Classical.byContradiction fun outside => ?_
  have busy := (end_.actor_active run L jt lt ys made).2
  have sep := L.beside_call L run ju less lt busy step (by rw [who]; exact outside)
  rw [who] at sep
  rcases sep with ⟨b, _, ctx, apart⟩ | ⟨v, b, pair, vy, bz⟩
  · rcases storage with ⟨act, name, binding⟩ | ⟨o, state⟩
    · have le := Nat.le_of_lt lt
      have reachT := run.started le
      obtain ⟨site, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
      have path : Reaches c env site.start (ms t) := by rw [first]; exact run.reaches jt le
      have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
        (run.reaches le (Nat.le_refl _))
      obtain ⟨from_, turn⟩ := run.2 t lt
      obtain ⟨sameT, liveT, actor, actorLook, _⟩ := cause reachT turn made.listed
      have ne : s ≠ [] := by
        rintro rfl
        have empty : y = [] := List.prefix_nil.mp ys
        rw [L.id] at empty
        simp at empty
      have going := still_going (actor := actor) turn liveT (by rw [sameT]; exact actorLook)
        (kept.records s actor actorLook ys).good.member (by rw [sameT]; exact ne)
      have rows := MemberRestriction.localRows (run.reaches lt (Nat.le_refl _)) I.rows
      have here := context_on run (Nat.le_succ_of_le ut) lt ctx
      have localZ := made_local (run.before lt) I.values rows (Nat.lt_succ_of_lt less) going prior
        (root.trans binding) here
      have localS := made_local (run.before lt) I.values rows (Nat.lt_succ_self _) going made binding here
      apply apart
      refine Iff.trans ?_ (localS.trans localZ.symm)
      refine ⟨fun by_ => ov_prefix_trans by_ ys, fun bs => ?_⟩
      rcases List.prefix_or_prefix_of_prefix bs ys with by_ | yb
      · exact by_
      obtain ⟨other, get, no⟩ := context_on run ut le ctx
      cases (kept.records b other get yb).good.member.symm.trans no
    · obtain ⟨mine, look, active, holds⟩ := end_.state_held run L ju ut lt ys made write named state out
      obtain ⟨e, mem, kind, _⟩ := made_event prior
      cases MemberObjects.stateUse reach step (OwedReceivers.receives_reached reach) mem kind
          (root.trans state) with
      | made absent _ => exact MemberStands.counted_there (count o state) absent
      | test _ _ _ reads _ => simp [Access.writes, reads] at writes
      | over owes _ =>
        obtain ⟨_, _, _, found, over⟩ := owes
        exact MemberObjects.not_zero (count o state) (over.zero reach (List.mem_of_find?_eq_some found))
      | held found holds' =>
        obtain ⟨_, _, moved⟩ := StrandTrace.moves reach step live
        have beside := holders_beside reach (List.mem_of_find?_eq_some look) (List.mem_of_find?_eq_some found)
          active (moved.adds.active _ _ rfl found) holds holds' ctx
        rw [Lineage.foundId look, Lineage.foundId found, who] at beside
        exact apart beside
  · have different : z ≠ s := fun eq => outside (eq.symm ▸ ys)
    have disjoint := I.writes_apart run cut lt made less prior writes
      (layers t (Nat.le_refl _) _ _ _ _ made write named) (layers u ut _ _ _ _ prior writes program)
      pair (ov_prefix_trans vy ys) bz different
    exact Bool.eq_false_iff.mp disjoint (Bool.or_eq_true_iff.mpr (.inr cover))

#print axioms MemberRows.changed_state
#print axioms MemberInputs.cover_writers

end Kernel.CallProof
