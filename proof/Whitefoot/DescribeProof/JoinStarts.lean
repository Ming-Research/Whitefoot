module

public import Whitefoot.CallProof.ActivationPoints
public import Whitefoot.CallProof.Children
public import Whitefoot.ConcurrencyProof.SourceJoins
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.JoinEdges
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.ExitActs
public import Whitefoot.OwnProofs.ExitFrames

/-!
# A join is in the reach of its start (part L8, #2187)

`joinsReachTheirStarts` proves `JoinsReachTheirStarts`. The context a row joins
is one its activation has, so one row of the activation started it, in an
earlier machine, and the activation has had the context ever since
(`CallProof.started_at`, `CallProof.kids_back`). The place the context's result
goes to has the name of the binding and the position of its statement, so the
start is of the statement the join belongs to (`JoinEdges.binder_position`), and
the code gives both one callee and the same names of the arguments
(`JoinEdges.join_start`).

At each row between the two the activation has the context, so what the point
owes a join has that statement (`Owing.all`). A point that owes the join of a
start stands in a later statement of the start's block or below one, or at a
join of the block, which is what `Reader.startReach` says (`owed_reach`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace JoinStarts

open OwedJoins OwedRows CallProof JoinEdges SourceJoins

/-! ## Machines of one execution -/

section Execution

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- A machine of an execution comes to the newest one. -/
theorem suffix_reaches : ∀ (ms : List (Machine P)) (m n : Machine P) (later : List (Machine P)),
    Execution c env (m :: ms) → (n :: later) <:+ (m :: ms) → Reaches c env n m
  | [], m, n, later, _, sub => by
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · injection eq with same _
      rw [same]
      exact .refl _
    · exact absurd (List.suffix_nil.1 shorter) (List.cons_ne_nil _ _)
  | m0 :: rest, m, n, later, ex, sub => by
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · injection eq with same _
      rw [same]
      exact .refl _
    · obtain ⟨⟨from_, step⟩, earlier⟩ : (∃ from_, stepAt c env m0 from_ = some m) ∧ Execution c env (m0 :: rest) := ex
      exact (suffix_reaches rest m0 n later earlier shorter).tail step

end Execution

/-! ## A point that owes a start's join -/

/-- A point that owes the join of the start at a statement is in the start's
reach. -/
theorem owed_reach {body : List Tree} {p q : SourcePt} (plain0 : p.caller = none) (plain : q.caller = none)
    (fn : q.fn = p.fn) (joins : q.phase = 5 ∨ q.phase = 6 → q.pos ≠ []) (owed : Owed body q.pos q.phase p.pos) :
    Reader.startReach (SPt.of p) (SPt.of q) = true := by
  rw [SPt.of_plain plain0, SPt.of_plain plain]
  unfold Reader.startReach
  rcases owed with ⟨a, i, c, j, k, around, _, _, before, _, at_⟩ | ⟨j, at_, level⟩
  · have ne : q.pos ≠ [] := by
      intro none_
      rw [none_] at around
      cases a <;> cases around
    have cut : q.pos = a ++ i :: (c ++ [q.pos.getLast?.getD 0]) := by
      have whole := Formed.last_split ne
      rw [around, List.append_assoc] at whole
      exact whole
    dsimp only
    rw [at_, List.dropLast_concat, List.getLast?_concat, cut, List.drop_left]
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 fn,
      List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)⟩, Bool.or_eq_true_iff.2 (.inl (decide_eq_true before))⟩
  · have pos : q.pos ≠ [] := by
      by_cases join : q.phase = 5 ∨ q.phase = 6
      · exact joins join
      · intro none_
        rw [none_, atLevel_plain (fun e => join (.inl e)) (fun e => join (.inr e))] at level
        obtain ⟨_, _, lt, _⟩ := level
        exact Nat.not_lt_zero _ lt
    have cut := Formed.last_split pos
    obtain ⟨i, last⟩ : ∃ i, q.pos.getLast?.getD 0 = i := ⟨_, rfl⟩
    obtain ⟨b, block⟩ : ∃ b, q.pos.dropLast = b := ⟨_, rfl⟩
    rw [last, block] at cut level
    rw [block] at at_
    dsimp only
    rw [at_, List.dropLast_concat, List.getLast?_concat, cut, List.drop_left]
    refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 fn,
      List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)⟩, ?_⟩
    show (decide (j < i) || (([] : List Nat).isEmpty && (q.phase == 5 || q.phase == 6))) = true
    by_cases join : q.phase = 5 ∨ q.phase = 6
    · rcases join with e | e <;> simp [e]
    · rw [atLevel_plain (fun e => join (.inl e)) (fun e => join (.inr e))] at level
      obtain ⟨_, _, lt, _⟩ := level
      simp [lt]

/-! ## The rows between a start and its join -/

section Rows

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}

/-- The child did not exist before this step. Any machine in the
execution in which it runs therefore follows the step. -/
theorem created_suffix {prior later later0 : List (Machine SourcePt)} {n n0 next : Machine SourcePt}
    {t : StrandId} {under : Strand SourcePt}
    (ex : Execution (R.started src start received) env (m :: prior))
    (created : (next :: n0 :: later0) <:+ prior) (absent : n0.strand? t = none)
    (before : (n :: later) <:+ prior) (running : n.strand? t = some under) :
    (next :: n0 :: later0) <:+ (n :: later) := by
  by_cases short : (n :: later).length ≤ (n0 :: later0).length
  · have prev := (List.suffix_cons _ _).trans created
    have sub := List.suffix_of_suffix_length_le before prev short
    have ex0 := execution_suffix _ n0 later0 ex (prev.trans (List.suffix_cons _ _))
    have exN := execution_suffix _ n later ex (before.trans (List.suffix_cons _ _))
    obtain ⟨_, there, _⟩ := Owing.strand_along (newest_reached exN) (suffix_reaches later0 n0 n later ex0 sub) running
    rw [absent] at there
    cases there
  exact List.suffix_of_suffix_length_le created before (by simp only [List.length_cons] at short ⊢; omega)

/-- The step that first produced the child is the very step at which
the caller changed, so the row in `startRow.row` supplies its arguments. -/
theorem created_step {prior earlier later0 : List (Machine SourcePt)} {made n0 next : Machine SourcePt}
    {act : ActId} {args : List (String × Held)} {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (before : (made :: earlier) <:+ prior)
    (startRow : R.StartRow src (made :: earlier) s act n0 later0 f args acts info)
    (created : (next :: n0 :: later0) <:+ (made :: earlier)) :
    (∃ from_, stepAt (R.started src start received) env n0 from_ = some next) ∧ next.strand? s ≠ n0.strand? s := by
  obtain ⟨other, sub, changed⟩ := startRow.before
  have eq := (List.suffix_of_suffix_length_le sub created (by simp)).eq_of_length (by simp)
  have same := (List.cons.inj eq).1
  subst other
  have step := execution_suffix _ next (n0 :: later0) ex ((created.trans before).trans (List.suffix_cons _ _))
  exact ⟨(execution_tail step).1, changed⟩

/-- What the points of a source's code owe is kept by its rows, which settle. -/
theorem code_kept (h : DescribePremises w permits src env start received) :
    (siteOwing (R.source src)).Kept (R.started src start received) (R.code src).Good ∧
      RowsSettle (R.started src start received) (R.code src).Good :=
  ⟨kept (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
      (sitesFollow_of_formed h.contexts.sites) h.rows.texts,
    siteCode_rowsSettle (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
      (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once⟩

/-- The frame a strand executes a row of next is an activation of the strand. -/
theorem ready_strand (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) : f.act.1 = s := by
  obtain ⟨live, st, found, _, _, _, rest, frames⟩ := ready
  refine (ExitHistory.frame_ids (h.runsAt free reach).source live (List.mem_of_find?_eq_some found) f ?_).trans
    (ExitOthers.strand_id found)
  rw [frames]
  exact List.mem_cons_self

/-- The frame a strand executes a row of next is the only one of its
activation. -/
theorem ready_only (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) {y : Strand SourcePt} (mem : y ∈ m.strands) {g : Frame SourcePt} (frame : g ∈ y.frames)
    (same : g.act = f.act) : g = f ∧ y.mode = .run ∧ m.strand? s = some y := by
  obtain ⟨_, st, found, _, _, mode, rest, frames⟩ := ready
  obtain ⟨eq, eq'⟩ := ExitActs.frames_unique (h.runsAt free reach).source mem (List.mem_of_find?_eq_some found)
    frame (by rw [frames]; exact List.mem_cons_self) same
  subst eq
  exact ⟨eq', mode, found⟩

/-- The key of a start, by the place its result goes to. -/
theorem same_position {act act' : ActId} {k k' : SPos × String} (ne : k.1 ≠ []) (ne' : k'.1 ≠ [])
    (same : (sourceOwing (R.source src)).place act k = (sourceOwing (R.source src)).place act' k') : k.1 = k'.1 := by
  have root : Root.binding act (binderName k.2 k.1) = Root.binding act' (binderName k'.2 k'.1) :=
    congrArg Place.root same
  exact binder_position ne ne' (Root.binding.inj root).2

theorem bound_position {body : List Tree} {k : SPos × String} (binds : BindsStart body k) : k.1 ≠ [] := by
  obtain ⟨t, _, at_, _⟩ := binds
  intro none_
  rw [none_] at at_
  simp [stmtAt] at at_

end Rows

end JoinStarts
end DescribeProof

open DescribeProof DescribeProof.JoinStarts OwedRows OwedJoins CallProof in
/-- #2187. `JoinsReachTheirStarts` holds. -/
theorem joinsReachTheirStarts : JoinsReachTheirStarts := by
  intro _ _ _ _ _ _ _ _ R w permits src env start received h free m prior so s f _ _ made earlier g strand store events
    dest next row onward before info after into t under n later k rs atEnd child returns _ to_
  obtain ⟨keptRows, settle⟩ := code_kept h
  have exMade : Execution (R.started src start received) env (made :: earlier) :=
    execution_suffix _ made earlier so.execution (row.before.trans (List.suffix_cons _ _))
  have reachMade := newest_reached exMade
  -- The row that started the context.
  have started : CallProof.Started made g.act t := by
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := row.ready
    exact ⟨st, List.mem_of_find?_eq_some found, g, by rw [frames]; exact List.mem_cons_self, rfl, child⟩
  obtain ⟨n', n0, later0, from_, sub, step, fresh, since⟩ := started_at earlier made exMade started
  have sub0 : (n0 :: later0) <:+ (made :: earlier) := (List.suffix_cons _ _).trans sub
  have ex0 := execution_suffix _ n0 later0 exMade sub0
  have reach0 := newest_reached ex0
  have reach1 : Reaches (R.started src start received) env (Machine.start (R.started src start received)) n' :=
    reach0.tail step
  obtain ⟨s0, st0, g0, store0, events0, entry, args, dest0, next0, walk, _, rfl, ready0, found0, own0, run0, absent,
    found1, goes, changed⟩ := kids_back reach0 step (since n' _ sub (Nat.lt_succ_self _)) fresh
  obtain rfl : s = s0 := by
    rw [← ready_strand h free reachMade row.ready, ← ready_strand h free reach0 ready0, own0]
  have mem0 := List.mem_of_find?_eq_some found0
  have frame0 : g0 ∈ st0.frames := by
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready0
    rw [Option.some.inj (found0.symm.trans found), frames]
    exact List.mem_cons_self
  -- Its result goes to the place the join waits for.
  obtain ⟨z, found1, to1⟩ : ∃ z, n'.strand? t = some z ∧ z.resultTo = dest0 := ⟨_, found1, goes⟩
  obtain rfl : dest0 = some dest := by
    have subPrior : (n' :: n0 :: later0) <:+ prior := sub.trans row.before
    have exN := execution_suffix _ n later so.execution (returns.before.trans (List.suffix_cons _ _))
    have within := created_suffix so.execution subPrior absent returns.before returns.running
    obtain ⟨z', there, kept⟩ := Owing.strand_along reach1 (suffix_reaches later n n' _ exN within) found1
    rw [returns.running] at there
    cases there
    rw [← to1, ← kept, to_]
  -- The keys of the start and of the join.
  have good0 := (SourceStops.settled settle reach0 st0 mem0).1 g0 frame0
  obtain ⟨_, _, k0, place0, _, _, _, starts0, _⟩ := own_execRow_finishes st0.reach (keptRows.rows _ g0.act good0) run0
  obtain ⟨at0, begins, f0, fn0, binds0, next0', unmoved0⟩ := starts0
  have goodMade : (R.code src).Good g.point := by
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := row.ready
    exact (SourceStops.settled settle reachMade st (List.mem_of_find?_eq_some found)).1 g
      (by rw [frames]; exact List.mem_cons_self)
  have joins := own_execRow_finishes strand.reach (keptRows.rows _ g.act goodMade) row.row
  obtain ⟨_, k1, place1, owes1, _, _, _, at1, five⟩ := joins
  rw [SourceJoins.owes_plain (Others.ready_plain (h.runsAt free reachMade) row.ready)] at owes1
  obtain ⟨plain1, _, f1, fn1, _, binds1⟩ := owes1
  have position : k0.1 = k1.1 :=
    same_position (R := R) (src := src) (bound_position binds0) (bound_position binds1) (place0.symm.trans place1)
  -- The points of the activation since are of one function.
  have plain0 := Others.ready_plain (h.runsAt free reach0) ready0
  have fn0 : (R.source src).fn? g0.point.fn = some f0 := fn0
  have name0 : f0.name = g0.point.fn := by simpa using List.find?_some fn0
  have faced : ∀ y ∈ n0.strands, Facing (fun p : SourcePt => p.fn = g0.point.fn) g.act y.facing := by
    intro y mem k hk own
    obtain ⟨k', frame, same⟩ := facing_frame hk
    obtain ⟨_, mode, _⟩ := ready_only h free reach0 ready0 mem frame (same.trans (own.trans own0.symm))
    rw [Owing.facing_run mode] at hk
    show k.point.fn = g0.point.fn
    rw [(ready_only h free reach0 ready0 mem hk (own.trans own0.symm)).1]
  have since_fn : ∀ x later', (x :: later') <:+ (made :: earlier) → later0.length < later'.length →
      ∀ k, Ready x s k → k.act = g.act → k.point.fn = g0.point.fn := by
    intro x later' within size k ready own
    have exX := execution_suffix _ x later' exMade within
    have inside := List.suffix_of_suffix_length_le sub0 within
      (by simp only [List.length_cons]; omega)
    have all := path_facing (T := fun p : SourcePt => p.fn = g0.point.fn) (act := g.act) keptRows settle
      (fun p q same at_ => by
        have found : (R.source src).fn? q.fn = some f0 := by
          change (R.source src).fn? q.fn = (R.source src).fn? p.fn at same
          rw [same, at_, fn0]
        have name : f0.name = q.fn := by simpa using List.find?_some found
        exact name.symm.trans name0) reach0 (suffix_reaches later' x n0 later0 exX inside)
      (frame_allocated reach0 mem0 (mem_framed.2 ⟨g0, frame0, own0⟩)) faced
    obtain ⟨_, st, found, _, _, mode, rest, frames⟩ := ready
    refine all st (List.mem_of_find?_eq_some found) k ?_ own
    rw [Owing.facing_run mode, frames]
    exact List.mem_cons_self
  have size : later0.length < earlier.length := by
    have := sub.length_le
    simp only [List.length_cons] at this
    omega
  have sameFn : g0.point.fn = g.point.fn := (since_fn made earlier (List.suffix_refl _) size g row.ready rfl).symm
  -- What the code has of the start.
  have fn1 : (R.source src).fn? g.point.fn = some f1 := fn1
  obtain rfl : f0 = f1 := by
    rw [sameFn, fn1] at fn0
    exact (Option.some.inj fn0).symm
  have samePos : g0.point.pos = g.point.pos := at0.symm.trans (position.trans at1)
  obtain ⟨tree, ck, at_, binds⟩ := binds1
  rw [at1] at at_
  rw [samePos] at next0' unmoved0
  obtain ⟨_, traced, _⟩ := (so.before _ (sub0.trans row.before)).1 s g0 ready0
    (SiteCode.has_of_ran h.contexts.sites plain0 run0)
  obtain ⟨_, state⟩ := SiteSteps.run_stated h.accepts h.reads (traced_run traced.traced)
  obtain ⟨acts, info0, listed, callee, values, refs⟩ := JoinEdges.join_start h.accepts h.reads h.laws fn1 plain1 five
    at_ binds plain0 sameFn samePos begins next0' (fun zero => unmoved0 zero tree at_) state into
  have ownG : g.readAct = g.act := Others.read_ready (h.runsAt free reachMade).toLandsAt row.ready
  refine ⟨n0, later0, g0, args, acts, info0, ⟨⟨n', sub, changed⟩, ready0, ?_, ⟨st0, store0, events0, entry, dest, next0,
    walk, found0, run0⟩, listed⟩, ⟨n', sub, absent, by rw [found1]; rfl⟩, ?_, callee, values, refs⟩
  · rw [Others.read_ready (h.runsAt free reach0).toLandsAt ready0, own0, ownG]
  -- The rows between.
  intro x later' within size k ready own
  have exX := execution_suffix _ x later' exMade within
  have reachX := newest_reached exX
  have own : k.act = g.act := (Others.read_ready (h.runsAt free reachX).toLandsAt ready).symm.trans (own.trans ownG)
  obtain ⟨y, mem, k', frame, own', kid⟩ := since x later' within size
  obtain ⟨rfl, mode, _⟩ := ready_only h free reachX ready mem frame (own'.trans own.symm)
  have there : Owing.dest x t = some dest := by
    have inside := List.suffix_of_suffix_length_le sub within (by simp only [List.length_cons]; omega)
    obtain ⟨z', found, kept⟩ := Owing.strand_along reach1 (suffix_reaches later' x n' _ exX inside) found1
    rw [Owing.dest_of found, kept, to1]
  have faces := (Owing.all keptRows settle reachX y mem).frames k' (by rw [Owing.facing_run mode]; exact frame)
  obtain ⟨k2, place2, owes2⟩ := faces.owed kid there
  rw [SourceJoins.owes_plain (Others.ready_plain (h.runsAt free reachX) ready)] at owes2
  obtain ⟨plain2, _, f2, fn2, owed, binds2⟩ := owes2
  have position2 : k0.1 = k2.1 :=
    same_position (R := R) (src := src) (bound_position binds0) (bound_position binds2) (place0.symm.trans place2)
  refine owed_reach (body := f2.body) plain0 plain2 (since_fn x later' within size k' ready own) (fun join => ?_)
    (by rw [← at0, position2]; exact owed)
  have good := (SourceStops.settled settle reachX y mem).1 k' frame
  have steady := SourceJoins.good_steady (c := R.code src) good plain2
  obtain ⟨tree', _, at', _⟩ := (steady.2.2 f2 fn2).joins join
  intro none_
  rw [none_] at at'
  simp [stmtAt] at at'

end Kernel
