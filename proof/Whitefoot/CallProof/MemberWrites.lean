module

public import Whitefoot.CallProof.MemberContributions
public import Whitefoot.CallProof.MemberOrigins

/-! # Recovering the actual mode through a child call [EFF-2, PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open Joins RowComparison StrandLocal

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p t n j q : Nat} {st z : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s s' : StrandId} {k : MemberKey} {a : Access} {x child : ActId}

/-- After the read comparison, the actual row supplies a reference.
An earlier touch would then be a program write of this very member,
including when both accesses were issued in one turn. -/
theorem Reading.member_clean (F : Reading prog c r env ms p t n s x a)
    (ordinary : (¬ PassedHandBack c r env ms t n s x a) ∧
      ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (from_ : BegunFrom c env ms p (y, 0) x)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (fresh : FreshIn ms j t n y a) (jt : j < t) :
    RefersTo (ms (j + 1)).store (y, 0) a.place.root ∧ ¬ Touched ms (j + 1) t n a.place := by
  have R := F.all
  obtain ⟨q, _, _, fr, _, _, _, _, qt, run, _, at_, en, he, _, cov⟩ :=
    ((F.member ordinary.1 L from_ passed).resolve_left ordinary.2).1
  obtain ⟨_, _, E⟩ := R.entry (Nat.le_trans qt (Nat.le_of_lt F.lt)) run at_ he
  obtain ⟨u, hu, roots⟩ := entry_root E passed.unfrozen cov
  have refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root :=
    ⟨en.root, u, hu, roots⟩
  refine ⟨refers, ?_⟩
  rintro ⟨i, m, v, w, d, after, pre, prior, writes, covers⟩
  have tp := F.lt
  have bound : i ≤ p := by unfold Precedes at pre; omega
  obtain ⟨mine, program⟩ := F.outside j st.id st g (y, 0) L.begins.begins L.begins.lt
    (R.member_body L) _ _ _ _ _ _ (L.first R.run (Nat.lt_of_le_of_lt jt tp))
    from_ passed refers after pre prior writes covers
  obtain ⟨writer, lookup, actor⟩ := prior.actor
  have ran := ran_actor R.run bound (List.mem_of_find?_eq_some lookup) actor
  rw [Lineage.foundId lookup] at ran
  have owner := ran.owner (R.run.before bound) ⟨writer, lookup⟩
  have here := (StrandTrace.growth (R.run.started L.begins.lt) (R.run.reaches after bound)).present y L.child
  exact fresh ⟨i, m, v, w, d, after, pre, prior, writes, program,
    owner.longest y here (begun_prefix mine), covers⟩

/-- Either schedule installs members from a node that makes no call. -/
theorem installer (laid : Laid prog c r) (paths : PathsResolveByStep prog r) (run : RunTo c env ms p)
    (site : AtSite c (ms j) st g members cells next) (lt : j < p) {e : SourcePt × List (String × Held)}
    (mem : e ∈ members) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r g.point fn i f b) : (b.node i).callSite? = none := by
  obtain ⟨look, _, _, ⟨_, frames⟩, store, evs, ran⟩ := site
  obtain ⟨fn', known, _⟩ := (laid.frames_known paths.selfTail run j (Nat.le_of_lt lt) st
    (List.mem_of_find?_eq_some look)).1 g (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨_, _, _, there, _, quiet, _⟩ := laid.overlaps known ⟨_, _, _, _, ran⟩
    (List.mem_map.mpr ⟨e, mem, rfl⟩)
  obtain ⟨_, rfl, _, rfl⟩ := at_.same there
  exact quiet

/-- Preserve the full substituted path, including any suffix after a
captured target. A returned value belongs to the destination branch. -/
theorem Reading.child_call (F : Reading prog c r env ms p t n s x a)
    (ordinary : (¬ PassedHandBack c r env ms t n s x a) ∧
      ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (fresh : FreshIn ms j t n y a)
    (first : fr.act = (y, 0))
    (begins : BeginsAt c env (ms q) s' z fr (ms (q + 1)) child) (lt : q < p)
    (below : BegunFrom c env ms p child x)
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite}
    (at_ : AtNode prog r fr.point fn i f b) (node : (b.node i).callSite? = some site) :
    InResult (ms (q + 1)) child a.place ∨
      ∃ gn h gf gb, AtNode prog r fr.point gn h gf gb ∧
        FullNode prog r (ms q) fr (ms (j + 1)).store gn h gb a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have le := Nat.le_of_lt tp
  obtain ⟨_, look, act⟩ := F.made.actor
  have less : q < t := begun_later R.run begins lt below le
    (actor_allocated (R.run.started le) (List.mem_of_find?_eq_some look) act)
  have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self (Nat.le_of_lt lt)
    (first ▸ running_allocated begins.running)
  have above : BegunFrom c env ms p (y, 0) child := first ▸ BegunFrom.step .self begins lt
  have from_ := above.trans below
  have clean := (F.member_clean ordinary L from_ passed fresh (Nat.lt_trans jq less)).2
  have untouched : ∀ u v, j < u → v ≤ t → ¬ Touched ms u v 0 a.place := by
    rintro u v ju vt ⟨i, m, w, A, d, ui, pre, made, wr, cov⟩
    exact clean ⟨i, m, w, A, d, Nat.le_trans ju ui, .inl (by unfold Precedes at pre; omega), made, wr, cov⟩
  have parent : PassedTo c env r ms p fr.act t a.place := first.symm ▸ passed
  have path : InResult (ms (q + 1)) child a.place ∨
      ∃ gn h gf gb X, AtNode prog r fr.point gn h gf gb ∧ h < gb.nodes.length ∧
        X ∈ nodeContributes prog gb h ∧ (a.writes = true → X.write = true) ∧
        (∃ arg, X.path.root = .refParam arg) ∧
        (r.states gn h).CoversDuring (r.val (ms q) fr)
          (rootStore (ms q).store (ms (q + 1)).store fr.act X.path) fr.act
          (r.targets (ms q) fr) a.writes X.path a.place := by
    rcases F.climb ordinary.1 below .self (passed.under above) (F.over_base ordinary.1 (passed.under from_))
        q s' z fr begins lt with ⟨_, ⟨res, _⟩ | ⟨e, et, runs, row⟩, _⟩ |
        ⟨_, res⟩ | ⟨_, path⟩ | ⟨layer, _⟩
    · exact .inl res
    · have after := runs.after
      have early := R.earlier after (Nat.lt_of_le_of_lt et tp) le begins.begun runs.has row passed.unfrozen
        (untouched _ _ (by omega) et)
      obtain ⟨X, mem, mode, root, cov⟩ := R.call_over lt less le begins at_ node parent early
      exact .inr ⟨fn, i, f, b, X, at_, call_bound node, mem, mode, root, cov⟩
    · exact .inl res
    · refine .inr (path ?_ parent)
      rw [first]
      exact Classical.byContradiction fun wrapper =>
        ordinary.2 (R.wrappers t n s x a j st.id st g (y, 0) tp F.made F.named ordinary.1
          L.begins.begins L.begins.lt from_ passed wrapper).1
    · obtain ⟨_, _, _, _, _, _, installs, _, _, _, _, entry, _⟩ := layer
      exact nomatch node.symm.trans (installer R.laid R.paths R.run installs lt (List.mem_of_getElem? entry) at_)
  rcases path with res | ⟨gn, h, gf, gb, X, at', bound, mem, mode, ⟨arg, root⟩, cov⟩
  · exact .inl res
  have live : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have back := R.node_covers (e := j + 1) (t := q + 1) (n := 0) (d := a.place)
    (N := X.path.steps.length) (Nat.succ_le_succ (Nat.le_of_lt jq))
    (Nat.le_of_lt lt) (Nat.lt_of_le_of_lt less tp) live (.inl ⟨rfl, rfl⟩) begins.running at'
    mem root passed.unfrozen (w := a.writes) true (fun m lem => cov m lem) (untouched _ _ (Nat.lt_succ_self _) less)
  rw [show X.path.upTo X.path.steps.length = X.path by simp [CodePath.upTo]] at back
  exact .inr ⟨gn, h, gf, gb, at', FullNode.of_covers bound mem ⟨arg, root⟩ mode back⟩

/-- A child can write a result after leaving its frame. Its caller's
control already named the destination. The initial member has no
inherited destinations, so a tail transfer cannot add one here. -/
theorem Reading.child_node (F : Reading prog c r env ms p t n s x a)
    (ordinary : (¬ PassedHandBack c r env ms t n s x a) ∧
      ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (fresh : FreshIn ms j t n y a)
    (first : fr.act = (y, 0))
    (begins : BeginsAt c env (ms q) s' z fr (ms (q + 1)) child) (lt : q < p)
    (below : BegunFrom c env ms p child x)
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite}
    (at_ : AtNode prog r fr.point fn i f b) (node : (b.node i).callSite? = some site) :
    ∃ gn h gf gb, AtNode prog r fr.point gn h gf gb ∧
      FullNode prog r (ms q) fr (ms (j + 1)).store gn h gb a.writes a.place := by
  rcases F.child_call ordinary L passed fresh first begins lt below at_ node with ⟨_, res, cov⟩ | done_
  · have R := F.all
    have qp := Nat.le_of_lt lt
    have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self qp
      (first ▸ running_allocated begins.running)
    rcases result_named R.run lt begins res with ⟨ctl, row, d, mem, rfl⟩ | ⟨_, d, mem, rfl⟩
    · obtain ⟨_, look, act⟩ := F.made.actor
      have qt : q < t := begun_later R.run begins lt below (Nat.le_of_lt F.lt)
        (actor_allocated (R.run.started (Nat.le_of_lt F.lt)) (List.mem_of_find?_eq_some look) act)
      have above : BegunFrom c env ms p (y, 0) child := first ▸ BegunFrom.step .self begins lt
      have clean := (F.member_clean ordinary L (above.trans below) passed fresh (Nat.lt_trans jq qt)).2
      have live : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
      refine ⟨fn, i, f, b, at_, R.node_written_at lt (Nat.le_of_lt qt) row at_ mem cov
        (first.symm ▸ passed) a.writes jq live ?_⟩
      rintro ⟨u, m, v, w, D, ju, pre, rest⟩
      exact clean ⟨u, m, v, w, D, ju, .inl (by unfold Precedes at pre; omega), rest⟩
    · obtain ⟨hy, hh⟩ := running_mem begins.running
      have start : BeginsAt c env (ms j) st.id st g (ms (j + 1)) fr.act :=
        first.symm ▸ L.begins.begins
      have dest := (kept R.run q qp z hy).dests fr hh d mem j st.id st g jq start
      rw [first] at dest
      exact (L.noResult R.run ⟨_, dest, cov⟩).elim
  · exact done_

variable {Q : Type} {J : Judges Q} {view : LaunchReading SourcePt Q T}

/-- Only a route selected at member entry for the present access can
request a contribution. A position read must belong to this path. -/
def InitialReadings (prog : Prog T K) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (j q : Nat)
    (g fr : Frame SourcePt) (index : Nat) (fn : String) (i : Nat) (b : BodyView T)
    (a : Access) : Prop :=
  ∀ X ∈ nodeContributes prog b i, ∀ arg, X.path.root = .refParam arg →
    (a.writes = true → X.write = true) →
    ∀ whole l, (r.states fn i).resolve X.path = some whole →
      (l = whole ∨ a.writes = false ∧ l ∈ whole.positionReads (r.states fn i).tc) →
      Hit (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act (r.targets (ms q) fr)
        a.writes a.place l.duringCall →
      ContributionAt prog r view ms j q g fr index fn i b X arg whole

/-- At entry the read comparison has already excluded outside writes.
Only the reading of the resolved contribution is needed here, with no
further premises about intermediate selections or length changes. -/
theorem MemberInputs.listed_initial (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (qp : q ≤ p) (run : RunningFrame c env (ms q) s' z fr) (first : fr.act = (y, 0))
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b)
    (full : FullNode prog r (ms q) fr (ms (j + 1)).store fn i b a.writes a.place)
    (readings : InitialReadings prog r view ms j q g fr k.index fn i b a) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨X, mem, ⟨arg, root⟩, mode, whole, l, res, route, sel, selected, hit⟩ := full.route
  have C := readings X mem arg root mode whole l res route ⟨sel, selected, hit⟩
  obtain ⟨_, _, _, _, _, listed, ordinary, writes, together⟩ := C.reading
  have before := R.initial_walk I.rows L qp run first at_ (C.named f) root res
    (l := l) (route.imp_right And.right) C.held C.target selected
  refine listed.of_hit together (I.external R L passed refers) ordinary ?_
    (fun w => writes (mode w)) route ⟨sel, before, hit⟩
  rcases passed.kind with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> rfl

end Kernel.CallProof
