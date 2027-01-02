module

public import Whitefoot.DescribeProof.MemberRoles
public import Whitefoot.DescribeProof.MemberRunBetween
public import Whitefoot.DescribeProof.MemberRunWaiting

/-!
# The first arrival in an activation is its first row

An activation that has no record yet took no row at a statement. So at its
first arrival it runs outside every member, and none of its parameters
refers to a binding of its own.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach ReadyArrivalsProof ViewedArrivals Others

variable {c : SiteCode} {m z : Machine SourcePt} {s : StrandId} {f k : Frame SourcePt}

/-- The frame of the activation that a member reads is of no member. -/
theorem rootFrame {fs : Frames} {g : Frame SourcePt} (stack : Stacked (Linked c) (g :: fs)) :
    ∃ h ∈ g :: fs, h.act = g.readAct ∧ h.point.memberOf = none := by
  induction fs generalizing g with
  | nil =>
    cases role : g.point.memberOf with
    | none => exact ⟨g, List.mem_cons_self, (readAct_of_none role).symm, role⟩
    | some data =>
      obtain ⟨fn, p, act⟩ := data
      obtain ⟨_, _, eq, _⟩ := stack.1 fn p act role
      cases eq
  | cons f rest ih =>
    cases role : g.point.memberOf with
    | none => exact ⟨g, List.mem_cons_self, (readAct_of_none role).symm, role⟩
    | some data =>
      obtain ⟨fn, p, act⟩ := data
      obtain ⟨k, tail, eq, follows⟩ := stack.1 fn p act role
      cases eq
      obtain ⟨h, mem, same, plain⟩ := ih stack.2
      exact ⟨h, List.mem_cons_of_mem _ mem,
        same.trans ((nextReads follows).trans (readAct_of_some role).symm), plain⟩

private theorem dropHead {A : Type} {a b : A} {xs ys : List A} (sub : a :: b :: xs <:+ ys) :
    b :: xs <:+ ys.tail := by
  cases ys with
  | nil => cases List.suffix_nil.mp sub
  | cons y ys =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [(List.cons.inj eq).2]
      exact List.suffix_refl _
    · exact (List.suffix_cons _ _).trans shorter

/-- A machine before a running one runs. -/
private theorem live_before {C P : Type} [Code C P] {b : C} {env : Env} {t u : Machine P}
    (path : Reaches b env t u) (live : u.ended = none) : t.ended = none := by
  cases path with
  | refl => exact live
  | step _ _ _ _ next => exact running_of_stepAt next

/-- What is given of an execution up to a strand's first arrival in `act`. -/
structure FirstArrival (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (z : Machine SourcePt) (prior : ReadOrigins.History) (s : StrandId) (act : ActId) : Prop where
  accepted : ∃ ty : SourceTyping,
    sourceRejections (R.code src).base.params (R.code src).base.source ty = [] ∧
      ReaderTexts (R.code src).base.params (R.code src).base.source ∧
      ty.SettlesAsRows (R.code src).base.params (R.code src).base.source
  formed : SitesFormed (R.code src)
  path : Execution (R.started src start received) env (z :: prior)
  rows : RowsStayLocalIn (R.started src start received) env z
  ordered : NoneTaken z
  live : z.ended = none
  unseenAt : ∀ {t rest g}, t :: rest <:+ prior → Ready t s g →
    (R.code src).between g.point = false → g.readAct ≠ act

section Arrival

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {prior : ReadOrigins.History} {act : ActId}

namespace FirstArrival

private theorem settle (h : FirstArrival R src start received env z prior s act) :
    RowsSettle (R.started src start received) (R.code src).Good := by
  obtain ⟨ty, accepts, texts, once⟩ := h.accepted
  exact siteCode_rowsSettle (c := R.started src start received) accepts h.formed
    (sitesFollow_of_formed h.formed) texts once

private theorem plainRows (h : FirstArrival R src start received env z prior s act) :
    Loop.PlainRows (R.code src) := h.accepted

private theorem keeps (h : FirstArrival R src start received env z prior s act) :
    MemberRoles.RowsKeep (R.started src start received) SourcePt.memberOf (· ≠ none) :=
  MemberRoles.rowFollows h.settle h.plainRows

/-- A machine of the prefix, with what the arrival's machine has. -/
private theorem before (h : FirstArrival R src start received env z prior s act)
    {t : Machine SourcePt} {rest : ReadOrigins.History} (sub : t :: rest <:+ z :: prior) :
    Reaches (R.started src start received) env (Machine.start (R.started src start received)) t ∧
      Reaches (R.started src start received) env t z ∧ t.ended = none ∧ NoneTaken t ∧
      Located (R.code src) t := by
  obtain ⟨ty, accepts, texts, once⟩ := h.accepted
  have reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) t :=
    newest_reached (execution_suffix _ _ _ h.path sub)
  have path : Reaches (R.started src start received) env t z :=
    JoinStarts.suffix_reaches _ _ _ _ h.path sub
  have none_ : NoneTaken t := h.ordered.before reach path
  exact ⟨reach, path, live_before path h.live, none_,
    located (b := R.started src start received) accepts h.formed texts once reach none_⟩

/-- A row that the activation took before its first arrival stands between
two statements. -/
private theorem onlyBetween (h : FirstArrival R src start received env z prior s act)
    {y : Strand SourcePt} (hy : y ∈ z.strands) (root : (act, none) ∈ MemberRoles.roles y.mode y.frames)
    {t : Machine SourcePt} {rest : ReadOrigins.History} (sub : t :: rest <:+ prior)
    (ready : Ready t s k) (same : k.act = act) :
    k.point.caller = none ∧ (R.code src).between k.point = true := by
  obtain ⟨reach, path, _, _, there⟩ := h.before (sub.trans (List.suffix_cons _ _))
  obtain ⟨x, hx, _, mine⟩ := MemberRoles.readyRole SourcePt.memberOf ready
  have inv := struct_reaches reach
  have old : FrameStep.Allocated t act := by
    refine inv.allocated hx (List.mem_append_left _ ?_)
    have mem := List.mem_map_of_mem (f := Prod.fst) mine
    rw [MemberRoles.roleActs] at mem
    exact same ▸ mem
  obtain ⟨w, hw, _, prev⟩ := MemberRoles.earlierRole h.settle h.keeps reach path h.live hy root old
  have role : k.point.memberOf = none := by
    refine MemberRoles.oneRole inv hx hw (d := act) ?_ prev
    rw [← same]
    exact mine
  have on : (R.code src).between k.point = true := by
    cases off : (R.code src).between k.point with
    | true => rfl
    | false =>
      exact absurd ((readAct_of_none role).trans same) (h.unseenAt sub ready off)
  refine ⟨?_, on⟩
  cases caller : k.point.caller with
  | none => rfl
  | some who =>
    cases who with
    | call a => simp [SourcePt.memberOf, SourcePt.callAct?, caller] at role
    | member w => simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, caller] at role
    | launch => simp [SiteCode.between, caller] at on

/-- Before its first arrival the activation never waits on the stack. -/
private theorem noWait (h : FirstArrival R src start received env z prior s act)
    {y : Strand SourcePt} (hy : y ∈ z.strands) (root : (act, none) ∈ MemberRoles.roles y.mode y.frames)
    {t : Machine SourcePt} {rest : ReadOrigins.History} (sub : t :: rest <:+ z :: prior)
    {x : Strand SourcePt} (hx : x ∈ t.strands) (id : x.id = s) : act ∉ (stackActs x).tail := by
  intro low
  obtain ⟨u, v, more, from_, k, inner, step, own, ready, origin, w, hw, _, waits⟩ :=
    waitsFrom (execution_suffix _ _ _ h.path sub) x hx act low
  rw [id] at own ready
  have here := inner.trans sub
  obtain ⟨_, _, _, _, located_⟩ := h.before ((List.suffix_cons _ _).trans here)
  obtain ⟨ru, pu, lu, _, _⟩ := h.before here
  obtain ⟨rv, _, _, _, _⟩ := h.before ((List.suffix_cons _ _).trans here)
  have inv := struct_reaches ru
  rcases origin with same | fresh
  · obtain ⟨plain, on⟩ := h.onlyBetween hy root (dropHead here) ready same
    obtain ⟨_, x', y', look, found, stack⟩ :=
      betweenTurn (b := R.started src start received) h.formed located_ ready plain on step own lu
    obtain ⟨_, x'', look', _, _, _, fs, head⟩ := ready
    cases look.symm.trans look'
    have hy' := List.mem_of_find?_eq_some found
    have shape : stackActs x' = act :: fs.map Frame.act := by
      rw [stackActs, FrameReach.keys, List.map_map]
      change x'.frames.map Frame.act = _
      rw [head, List.map_cons, same]
    have wy : w = y' := by
      have left : act ∈ owned w := List.mem_append_left _ (List.mem_of_mem_tail waits)
      have right : act ∈ owned y' := by
        refine List.mem_append_left _ ?_
        change act ∈ stackActs y'
        rw [stack, shape]
        exact List.mem_cons_self
      exact SerialSites.nodup_inj inv.nd w hw y' hy' ((inv.apart w hw y' hy' act left).1 _ right rfl)
    subst w
    have nd : (stackActs y').Nodup := (List.nodup_append.mp (inv.once y' hy')).1
    rw [stack, shape] at nd waits
    exact (List.nodup_cons.mp nd).1 waits
  · rw [← MemberRoles.roleActs SourcePt.memberOf, ← List.map_tail] at waits
    obtain ⟨⟨d, r⟩, mem, eq⟩ := List.mem_map.mp waits
    change d = act at eq
    subst d
    have some_ := MemberRoles.waitingMember h.settle h.plainRows rv step lu hw mem fresh
    have bound : FrameStep.Allocated u act := by
      refine inv.allocated hw (List.mem_append_left _ ?_)
      change act ∈ stackActs w
      rw [← MemberRoles.roleActs SourcePt.memberOf]
      exact List.mem_map_of_mem (f := Prod.fst) (List.mem_of_mem_tail mem)
    obtain ⟨q, hq, _, prev⟩ := MemberRoles.earlierRole h.settle h.keeps ru pu h.live hy root bound
    exact some_ (MemberRoles.oneRole inv hw hq (List.mem_of_mem_tail mem) prev)

private theorem rooted (h : FirstArrival R src start received env z prior s act) (ready : Ready z s f)
    (key : f.readAct = act) :
    ∃ y ∈ z.strands, y.id = s ∧ (∃ fs, y.frames = f :: fs) ∧
      ∃ g ∈ y.frames, g.act = act ∧ g.point.memberOf = none ∧
        (act, none) ∈ MemberRoles.roles y.mode y.frames := by
  obtain ⟨_, _, _, _, there⟩ := h.before (List.suffix_refl _)
  obtain ⟨_, y, look, _, _, mode, fs, head⟩ := ready
  have hy := List.mem_of_find?_eq_some look
  have stack := Tracked.links (there.stack y hy)
  rw [head] at stack
  obtain ⟨g, mem, same, plain⟩ := rootFrame stack
  rw [← head] at mem
  refine ⟨y, hy, Lineage.foundId look, ⟨fs, head⟩, g, mem, same.trans key, plain, ?_⟩
  rw [mode]
  refine List.mem_map.mpr ⟨g, mem, ?_⟩
  change (g.act, g.point.memberOf) = _
  rw [same.trans key, plain]

/-- The frame of a first arrival is of no member. -/
theorem plainFrame (h : FirstArrival R src start received env z prior s act) (ready : Ready z s f)
    (key : f.readAct = act) : f.point.memberOf = none := by
  obtain ⟨y, hy, id, ⟨fs, head⟩, g, mem, same, plain, root⟩ := h.rooted ready key
  rw [head] at mem
  rcases List.mem_cons.mp mem with rfl | lower
  · exact plain
  refine absurd ?_ (h.noWait hy root (List.suffix_refl _) hy id)
  rw [stackActs, FrameReach.keys, List.map_map]
  change act ∈ (y.frames.map Frame.act).tail
  rw [head, List.map_cons, List.tail_cons, ← same]
  exact List.mem_map_of_mem lower

/-- No parameter of a first arrival refers to a binding of the activation. -/
theorem noSelfSupport (h : FirstArrival R src start received env z prior s act) (ready : Ready z s f)
    (key : f.readAct = act) {name n : String} {q : Place}
    (points : ∃ v ts, z.store.root? (.binding f.act name) = some v ∧ v.targets = some ts ∧
      (q ∈ ts ∨ q ∈ v.support.places)) : q.root ≠ .binding f.act n := by
  intro root
  have own : f.act = act := (readAct_of_none (h.plainFrame ready key)).symm.trans key
  obtain ⟨y, hy, id, _, _, _, _, _, base⟩ := h.rooted ready key
  obtain ⟨u, t, rest, from_, x, k, sub, step, mine, turn, look, mem, v, has, now, diff⟩ :=
    selfRowOfSupport (q := q) (name := name) h.path h.rows h.ordered ready points root
  obtain ⟨_, _, lu, _, _⟩ := h.before sub
  have earlier := (List.suffix_cons u (t :: rest)).trans sub
  obtain ⟨_, _, _, _, there⟩ := h.before earlier
  have hx := List.mem_of_find?_eq_some look
  have top := turn
  obtain ⟨_, x', look', _, _, _, fs, head⟩ := top
  cases look.symm.trans look'
  rw [head, List.map_cons] at mem
  rcases List.mem_cons.mp mem with same | lower
  · obtain ⟨plain, on⟩ := h.onlyBetween hy base (dropHead sub) turn (same.symm.trans own)
    exact diff ((betweenTurn (b := R.started src start received) h.formed there turn plain on step mine lu).1
      _ v now has)
  · refine h.noWait hy base earlier hx (Lineage.foundId look) ?_
    rw [stackActs, FrameReach.keys, List.map_map]
    change act ∈ (x.frames.map Frame.act).tail
    rw [head, List.map_cons, List.tail_cons, ← own]
    exact lower

theorem noSelf (h : FirstArrival R src start received env z prior s act) (ready : Ready z s f)
    (key : f.readAct = act) {name n : String} {q : Place}
    (points : Parameters.PointsTo z.store f.act name q) : q.root ≠ .binding f.act n := by
  obtain ⟨v, ts, get, ref, selected⟩ := points
  exact h.noSelfSupport (name := name) (q := q) ready key ⟨v, ts, get, ref, Parameters.points_place selected⟩

end FirstArrival

/-- A place that a parameter's entry store selects is in scope at every later
run of the activation. -/
theorem parameterScope {g : Frame SourcePt} {r : ArrivalRecord SourcePt} {x n : String}
    {a : ActId} {q : Place}
    (accepted : ∃ ty : SourceTyping,
      sourceRejections (R.code src).base.params (R.code src).base.source ty = [] ∧
        ReaderTexts (R.code src).base.params (R.code src).base.source ∧
        ty.SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (formed : SitesFormed (R.code src)) (sites : (R.code src).sites.isEmpty = false)
    (path : Execution (R.started src start received) env (m :: prior))
    (rows : RowsStayLocalIn (R.started src start received) env m) (ordered : NoneTaken m)
    (ready : Ready m s g) (ordinary : g.point.callAct? = none)
    (record : recordOf R src ((m :: prior).map (Machine.asStatements (R.code src))) s g.readAct = some r)
    (points : Parameters.PointsTo r.entry g.readAct x q) (root : q.root = .binding a n)
    (fn : SourceFn) (p : SPos) (pi : PosInfo) : InScope m g fn p pi a n := by
  obtain ⟨ty, accepts, texts, once⟩ := accepted
  have reach := newest_reached path
  have here := located (b := R.started src start received) accepts formed texts once reach ordered
  rcases entrySource sites path record points with initial |
      ⟨z, w, older, from_, f, sub, step, arrives, key, on, missing, _, _, selected⟩
  · exact InScope.caller reach rows here (initialCaller initial root) g fn p pi n
  have ex := execution_suffix _ _ _ path sub
  have later := JoinStarts.suffix_reaches _ _ _ _ path sub
  have order := ordered.before (newest_reached ex) later
  have there := located (b := R.started src start received) accepts formed texts once (newest_reached ex) order
  have first : FirstArrival R src start received env z (w :: older) s g.readAct :=
    ⟨⟨ty, accepts, texts, once⟩, formed, ex, MemberRestriction.localRows later rows, order,
      arrives.1, fun {_ _ _} sub ready off => unseen sites (execution_tail ex).2 missing sub ready off⟩
  have role := first.plainFrame arrives key
  have own : f.act = g.readAct := (readAct_of_none role).symm.trans key
  have plain : f.point.inside = none := by
    cases caller : f.point.caller with
    | none => simp only [SourcePt.inside, caller]
    | some who =>
      cases who with
      | call => simp [SourcePt.memberOf, SourcePt.callAct?, caller] at role
      | member => simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, caller] at role
      | launch _ _ inside =>
        have none_ : f.point.callAct? = none := by simp only [SourcePt.callAct?, caller]
        rw [memberOf_uncalled none_] at role
        exact Option.map_eq_none_iff.mp role
  rw [← own] at selected
  rcases ordinaryEntry ex later here there rows ordered ready arrives own ordinary plain selected root fn p pi with
    done | ⟨t, supplied, target⟩
  · exact done
  · exact absurd target (first.noSelf arrives key supplied)

end Arrival

#print axioms FirstArrival.plainFrame
#print axioms FirstArrival.noSelf
#print axioms parameterScope

end Kernel.DescribeProof.MemberStacks
