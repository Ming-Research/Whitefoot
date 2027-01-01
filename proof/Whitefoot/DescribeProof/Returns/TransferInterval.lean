module

public import Whitefoot.CallProof.TransferWritten
public import Whitefoot.DescribeProof.ClauseReads.FirstReplacement
public import Whitefoot.DescribeProof.Returns.EntryNode
public import Whitefoot.DescribeProof.Returns.Source
public import Whitefoot.DescribeProof.Returns.TransferSlots
public import Whitefoot.DescribeProof.Returns.TransferWindows
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.WordPlaces

/-!
# Writes of a replacing activation up to the end of the call [CALL-6, EFF-2]

One self transfer of the recorded execution, the releases it owes, the first
row of the activation it begins and the last row of the interval, which returns
or transfers again. The edits start at the store the arguments were read in and
are bounded by the new activation's own row. No postcondition is used.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- One transfer of `W` in the execution `whole`, with the row that made it and
the first row of the activation it begins. -/
structure Replacement (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (W : Ongoing (w.realized src env start received).run) (whole : List (Machine SourcePt))
    (m v : Machine SourcePt) (earlier : List (Machine SourcePt)) (a : Machine SourcePt)
    (prior : List (Machine SourcePt)) (st : Strand SourcePt) (old : Frame SourcePt) (z : Strand SourcePt)
    (g : Frame SourcePt) (k : Nat) (store : Store) (events : List RowEvent) (args : List (String × Held))
    (rel : List (Place × (Owned → List ObjId))) : Prop where
  later : W.call.act.2 < k
  starts : (v :: m :: earlier) <:+ (a :: prior)
  within : (a :: prior) <:+ whole
  made : (w.realized src env start received).run.StepFrom m W.call.strand st v
  transfer : W.Transfer m W.call.strand st k
  row : RanRow (R.started src start received) m W.call.strand st old W.below store events (.tail g.point args rel)
  outgoing : old.act = W.call.act
  dests : g.dests = old.dests
  now : (W.atNumber k (Nat.le_of_lt later)).At v
  clearing : Clearing (R.started src start received) env g a prior z
  first : RunningFrame (R.started src start received) env a W.call.strand z g
  top : z.frames = g :: W.below
  act : g.act = (W.call.act.1, k)
  node : (w.realized src env start received).nodeOf g.point = some (W.call.fn, 0)
  kept : ∀ r, EntryRecords.Survives z.id z.holding old.act r → (∀ x, r ≠ .binding g.act x) →
    a.store.root? r = store.root? r
  current : ∃ n, ∃ le, ((W.atNumber k (Nat.le_of_lt later)).atNumber n le).At a
  ready : ReadyArgs (CallWrites.replacing (w.realized src env start received) a W.call.strand z g W.below
    W.call.fn W.body) a store args
  checked : Checked (CallWrites.replacing (w.realized src env start received) a W.call.strand z g W.below
    W.call.fn W.body) store args ((w.realized src env start received).run.rootTy st.frames store)
  received : EntryRows.Received a store g.act args

theorem only_top {C P T : Type} [Code C P] {A : Realized C P T} {W : Ongoing A.run} {m : Machine P}
    {st : Strand P} {f : Frame P} (now : W.At m) (found : m.strand? W.call.strand = some st)
    (stack : st.frames = f :: W.below) :
    f.act = W.call.act ∧ ∃ j, A.nodeOf f.point = some (W.call.fn, j) := by
  obtain ⟨above, g, shape, act, point, _⟩ := now.parts found
  have size := congrArg List.length (stack.symm.trans shape)
  simp only [List.length_cons, List.length_append] at size
  have nil : above = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil, List.nil_append, stack] at shape
  obtain rfl := (List.cons.inj shape).1
  exact ⟨act, point⟩

/-- A transfer that a later row of the strand follows at the same depth has a
first row of its new activation in between. -/
theorem replacement_of {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (runs : RunsAt w permits src env start received n)
    (ex : Execution (R.started src start received) env (n :: later))
    {W : Ongoing (w.realized src env start received).run} {m v : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {st last : Strand SourcePt} {f : Frame SourcePt} {k : Nat}
    (under : W.At m) (lt : W.call.act.2 < k)
    (made : (w.realized src env start received).run.StepFrom m W.call.strand st v)
    (transfer : W.Transfer m W.call.strand st k) (atV : (W.atNumber k (Nat.le_of_lt lt)).At v)
    (segment : AboveIn W.call.strand W.call.depth v m earlier (n :: later))
    (run : RunningFrame (R.started src start received) env n W.call.strand last f) :
    ∃ a b prior old z g store events args rel,
      Replacement w src env start received W (n :: later) m v earlier a (b :: prior) st old z g k store events args rel ∧
      AboveIn W.call.strand W.call.depth a b prior (n :: later) := by
  let A := w.realized src env start received
  obtain ⟨a, b, prior, z, g, rest, since, frame, clearing, sid, top, ready, act⟩ :=
    ClauseReads.first_replacement made transfer segment ex run
  have fresh : ¬ FrameStep.Allocated m g.act := by
    rw [act, transfer.1]
    exact BegunFrames.call_unnumbered _
  have atA := runs.suffix ex rest.starts
  have exA := execution_suffix _ _ _ ex rest.starts
  obtain ⟨strand, fr, below, store, events, args, rel, row, dests, receivedAt, keeps⟩ :=
    ClauseReads.received_at atA exA clearing ready since frame fresh
  rw [sid] at row
  obtain rfl : strand = st := Option.some.inj (row.found.symm.trans made.2.2.1)
  obtain ⟨_, _, old, _, _, _, _, _, shape, oldAct, running, _⟩ := id transfer
  obtain ⟨rfl, rfl⟩ := List.cons.inj (row.frames.symm.trans shape)
  have found := strand?_of_nodup (strandIds_nodup (newest_reached exA)) (EntryRecords.clearing_top clearing).1
  obtain ⟨live, z', there, _, pending, mode, _⟩ := id ready
  obtain rfl : z' = z := Option.some.inj (there.symm.trans found)
  rw [sid] at found
  have first : RunningFrame A.code A.env a W.call.strand z' g :=
    ⟨newest_reached exA, live, found, pending, mode, _, top⟩
  obtain ⟨fn, body, decl, point, next, check⟩ :=
    ClauseReads.replacement_checked (A := A) made.1 made.2.2.2.2.2.1 row atA.source first top receivedAt
  have through : AboveIn W.call.strand W.call.depth v m earlier (a :: b :: prior) :=
    ⟨since, fun x l sub => segment.deep x l (sub.trans rest.starts)⟩
  have kept := atV.along
    (runs.suffix ex segment.starts).source.2.2.1
    (Realized.run_passesAbove.mpr (through.path exA)) atA.source
  obtain ⟨j, le, now⟩ := id kept
  obtain ⟨_, node⟩ := (only_top now found top).2
  obtain rfl : fn = W.call.fn := (Prod.mk.inj (Option.some.inj (point.symm.trans node))).1
  obtain rfl := Option.some.inj (decl.symm.trans under.body)
  exact ⟨a, b, prior, fr, z', g, store, events, args, rel,
    { later := lt, starts := since, within := rest.starts, made, transfer, row, outgoing := oldAct, dests, now := atV,
      clearing, first, top, act, node := point, received := receivedAt, kept := keeps, current := kept, ready := next, checked := check }, rest⟩

/-- The transfer's row evaluated the arguments in `store`, and its step bound
them to the new activation there. -/
theorem Replacement.stored {W : Ongoing (w.realized src env start received).run} {whole : List (Machine SourcePt)}
    {m v a : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {st z : Strand SourcePt}
    {old g : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel) :
    v.store = bindArgs store (W.call.act.1, k) args := by
  obtain ⟨_, y, found, _, pending, mode, _⟩ := P.row.ready
  obtain rfl := Option.some.inj (P.row.found.symm.trans found)
  have ran : (w.realized src env start received).run.result m st old = .ok store events (.tail g.point args rel) :=
    P.row.ran
  obtain ⟨stored, _⟩ := P.made.tailControl pending mode P.row.frames ran
  have origin : old.act.1 = old.origin :=
    (FrameReach.struct_reaches (Realized.run_at.mp P.made.1.2.2.1)).org st (List.mem_of_find?_eq_some P.row.found) old
      (by rw [P.row.frames]; exact List.mem_cons_self)
  rw [stored, Machine.afterRow_counts, ← origin, P.outgoing, ← P.transfer.1]

/-- The releases a transfer owes leave the roots older than the replaced
activation as the arguments were read over. -/
theorem Replacement.old_kept {W : Ongoing (w.realized src env start received).run} {whole : List (Machine SourcePt)}
    {m v a : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {st z : Strand SourcePt}
    {old g : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (reach : (w.realized src env start received).run.Reached a) {r : Root} (older : W.Old r) :
    a.store.root? r = store.root? r := by
  obtain ⟨_, _, now⟩ := P.current
  obtain ⟨_, _, _, _, _, _, holding⟩ := now.parts P.first.2.2.1
  have actor := ExitHistory.frame_ids reach P.first.2.1 (List.mem_of_find?_eq_some P.first.2.2.1)
    g (by rw [P.top]; exact List.mem_cons_self)
  refine P.kept r ⟨?_, ?_⟩ ?_
  · cases r with
    | binding b x =>
      simp only [Ongoing.Old] at older
      exact older.1.trans ((congrArg Prod.fst P.act).symm.trans actor)
    | state o =>
      simp only [Ongoing.Old] at older
      have same : z.holding = W.held := holding older.2
      rw [same]
      exact older.1
    | constant => trivial
    | frozen | word => cases older
  · rintro x rfl
    rw [P.outgoing] at older
    exact Ongoing.young (w := W) (a := W.call.act) (x := x) (Nat.le_refl _) older
  · rintro x rfl
    rw [P.act] at older
    exact Ongoing.young (w := W) (a := (W.call.act.1, k)) (x := x) (Nat.le_of_lt P.later) older

/-- The replacement as an interval of the recorded execution: the turn of the
transfer, the turn of the first row and the turn of the last. -/
theorem replacement_turns {W : Ongoing (w.realized src env start received).run}
    {last n : Machine SourcePt} {history later : List (Machine SourcePt)}
    {m v a : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {st z : Strand SourcePt}
    {old g : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (last :: history)) (none_ : NoneTaken last)
    (within : (n :: later) <:+ history)
    (P : Replacement w src env start received W (n :: later) m v earlier a prior st old z g k store events args rel)
    (segment : AboveIn W.call.strand W.call.depth v m earlier (n :: later)) :
    letI := R.bodyTypes src
    CallTurns (W.transferred k (Nat.le_of_lt P.later) v.store) (R.functions src) (w.realization src)
      (turn last history) history.length earlier.length prior.length later.length := by
  letI := R.bodyTypes src
  let A := w.realized src env start received
  have run : RunTo (R.started src start received) env (turn last history) history.length := turn_run ex
  have top : turn last history history.length = last := turn_eq (List.suffix_refl _)
  have sub : (n :: later) <:+ (last :: history) := within.trans (List.suffix_cons _ _)
  have atV : turn last history (earlier.length + 1) = v := turn_eq (segment.starts.trans sub)
  have atM : turn last history earlier.length = m := turn_eq (((List.suffix_cons _ _).trans segment.starts).trans sub)
  have atA : turn last history prior.length = a := turn_eq (P.within.trans sub)
  have none' : NoneTaken (turn last history history.length) := by rw [top]; exact none_
  have premises := row_facts h free run none'
  have reaches : ∀ t, t ≤ history.length →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) (turn last history t) := by
    intro t le
    have walk := run.reaches (Nat.zero_le t) le
    rw [run.1] at walk
    exact walk
  have l₁ := segment.starts.length_le
  have l₂ := within.length_le
  have l₃ := P.starts.length_le
  have l₄ := P.within.length_le
  simp only [List.length_cons] at l₁ l₂ l₃ l₄
  obtain ⟨_, y, found, _, pending, mode, _⟩ := id P.row.ready
  obtain rfl := Option.some.inj (P.row.found.symm.trans found)
  have ran : A.run.result m st old = .ok store events (.tail g.point args rel) := P.row.ran
  obtain ⟨_, _, X, strands, sid, going, _, stack⟩ := P.made.tailControl pending mode P.row.frames ran
  have seen : v.strand? W.call.strand = some X := by
    obtain ⟨y', _, _, look, _⟩ := P.now.stack
    have mem := List.mem_of_find?_eq_some look
    have same := ExitOthers.strand_id look
    rw [strands] at mem
    rcases set_cases mem with eq | ⟨_, other⟩
    · rw [← eq]
      exact look
    · exact (other (same.trans sid.symm)).elim
  have firstSite : (w.realization src).site g.point = some (w.views.name W.call.fn, w.views.node W.call.fn 0) :=
    h.runs.1 g.point W.call.fn 0 P.node
  obtain ⟨_, entryAt, _⟩ := chained_all (premises.laid.chained P.first.1 z (List.mem_of_find?_eq_some P.first.2.2.1)) g
    (by rw [P.top]; exact List.mem_cons_self)
  obtain ⟨_, entryFn, entryBody, declared, sourceBody, _⟩ := premises.laid.at_site entryAt firstSite
  have node : AtNode (R.functions src) (w.realization src) g.point (w.views.name W.call.fn)
      (w.views.node W.call.fn 0) entryFn entryBody := ⟨firstSite, declared, sourceBody⟩
  have exA := execution_suffix _ _ _ ex (P.within.trans sub)
  have first : FirstRuns (R.started src start received) env (turn last history) earlier.length (W.call.act.1, k) prior.length := by
    refine ⟨by omega, ⟨W.call.strand, z, g, by rw [atA]; exact P.first, P.act⟩, ?_⟩
    intro i s' y' fr gt lt going' same
    obtain ⟨l, there, len⟩ := turn_suffix last history (i := i) (by omega)
    have before : (turn last history i :: l) <:+ prior := List.suffix_of_suffix_length_le there
      ((List.suffix_cons _ _).trans (P.within.trans sub)) (by simp only [List.length_cons]; omega)
    have atI := (h.runsAt free going'.1).source
    have atA' := (h.runsAt free P.first.1).source
    obtain ⟨_, frames'⟩ := id going'.2.2.2.2.2
    have home₁ := ExitHistory.frame_ids atI going'.2.1 (List.mem_of_find?_eq_some going'.2.2.1) fr
      (by rw [frames']; exact List.mem_cons_self)
    have home₂ := ExitHistory.frame_ids atA' P.first.2.1 (List.mem_of_find?_eq_some P.first.2.2.1) g
      (by rw [P.top]; exact List.mem_cons_self)
    have eq : fr.act = g.act := same.trans P.act.symm
    rw [eq] at home₁
    have owner : s' = z.id :=
      ((ExitOthers.strand_id going'.2.2.1).symm.trans home₁.symm).trans home₂
    have ready := ClauseReads.ready_of_running going'
    rw [owner] at ready
    exact ClauseReads.clearing_first P.clearing exA (turn last history i) l before fr ready eq
  have result : CallTurns (W.transferred k (Nat.le_of_lt P.later) (turn last history (earlier.length + 1)).store)
      (R.functions src) (w.realization src) (turn last history) history.length earlier.length prior.length
      later.length := CallTurns.of_transfer (R := A) (w := W) (s := W.call.strand) (st := st) premises (calls_untouched h free run none')
    (h.callRuns free (turn last history) _ run none').standing (h.runsAt free (reaches _ (Nat.le_refl _))).source
    (SiteSteps.rows_local h.contexts.places free _) (fun t le => good_at h free (reaches t le)) (by omega)
    (by rw [atM, atV]; exact P.made) (by rw [atM]; exact P.transfer) (by rw [atV]; exact P.now)
    (by rw [atV]; exact seen) stack going
    (FormsProof.machine_plain h.static
      (fun _ _ _ _ => SiteSteps.rows_local h.contexts.places free _) (reaches _ (by omega))).store
    (by omega) (by omega)
    (by
      intro i gt le
      obtain ⟨l, there, len⟩ := turn_suffix last history (i := i) (by omega)
      exact segment.deep _ l (List.suffix_of_suffix_length_le there sub
        (by simp only [List.length_cons]; omega)) (by omega))
    h.runs h.callPaths.waiting h.callPaths.opens first (by omega) (by rw [atA]; exact P.first) P.act P.top P.node node
  rw [atV] at result
  exact result

private theorem prefix_keeps_root {P : Type} {r : StrandReach} {initial now : Store}
    {start row : Row P} {events : List RowEvent} {q : Root} (path : RowPrefix r start initial row now events)
    (quiet : ∀ a ∈ RowEvent.accesses events, a.place.root = q → a.kind = .read) :
    now.root? q = initial.root? q := by
  induction path with
  | entry => rfl
  | @step row s acc a added next t _ move ih =>
    rw [RowEvent.accesses_append, move.one_access] at quiet
    refine Eq.trans ?_ (ih fun b hb => quiet b (List.mem_append_left _ hb))
    rcases move.storeEffect with ⟨same, _⟩ | ⟨_, put, writes, _⟩
    · rw [same]
    obtain ⟨v, eq, _⟩ := FrameStep.put_root put
    rw [eq]
    exact Store.root?_setRoot_other s v (fun hit => writes (quiet a (by simp) hit.symm))

private theorem prefix_keeps_head {P : Type} {r : StrandReach} {initial now : Store}
    {start row : Row P} {events : List RowEvent} {q : Place} (path : RowPrefix r start initial row now events)
    (quiet : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.covers q ≠ true) :
    RowKept.SameHead (initial.get? q) (now.get? q) := by
  induction path with
  | entry => exact .same _
  | @step row s acc a added next t _ move ih =>
    rw [RowEvent.accesses_append, move.one_access] at quiet
    have prev := ih fun b hb => quiet b (List.mem_append_left _ hb)
    rcases move.storeEffect with ⟨same, _⟩ | ⟨_, put, writes, _⟩
    · rw [same]
      exact prev
    exact prev.trans (RowKept.Edit.head (.inr ⟨_, put⟩) (quiet a (by simp) (by simp [Access.writes, writes])))

/-- At a first write on a path the ancestors retain their heads,
even when a sibling has already changed. -/
private theorem before_first_write {P : Type} {r : StrandReach} {point : P} {row : Row P}
    {s out now : Store} {evs : List RowEvent} {ctl : Control P} {i : Nat} {d : Place}
    {ms : Nat → Machine P} {start finish : Nat}
    (ran : execRow r row s [] = .ok out evs ctl) (lt : i < (RowEvent.accesses evs).length)
    (before : row.storeBefore r point s i = some now)
    (first : FirstRowWrite ms start finish evs i d) :
    ((∀ a ∈ (RowEvent.accesses evs).take i, a.place.root = d.root → a.kind = .read) →
      now.root? d.root = s.root? d.root) ∧
    (∀ q : Place, q.covers d = true → RowKept.SameHead (s.get? q) (now.get? q)) ∧
    ∀ q : Place, q.covers d = true → ∀ n, wordAt s q n ≠ wordAt now q n →
      EarlierWrite evs i (q.below [n]) := by
  obtain ⟨_, path⟩ := execRow_induction r row s out evs ctl ran
    (fun t acc => ∃ next, RowPrefix r row s next t acc)
    ⟨_, .entry⟩ (fun pre move _ _ => ⟨_, .step pre move⟩)
  obtain ⟨_, _, acc, _, _, _, _, _, pre, _, len, split⟩ := CutRow.cut_at path lt
  have cut : (RowEvent.accesses evs).take i = RowEvent.accesses acc := by
    rw [← len, split, List.append_assoc, RowEvent.accesses_append, List.take_left]
  rw [← len] at before
  rw [Option.some.inj (before.symm.trans pre.storeBefore), cut]
  have prior (a : Access) (mem : a ∈ RowEvent.accesses acc) (writes : a.writes = true) :
      EarlierWrite evs i a.place := by
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp mem
    have earlier : k < i := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at_).1
    rw [← cut, List.getElem?_take_of_lt earlier] at at_
    exact ⟨k, earlier, a, at_, writes, rfl⟩
  have off (q : Place) (above : q.covers d = true) (a : Access) (mem : a ∈ RowEvent.accesses acc)
      (writes : a.writes = true) (over : a.place.covers q = true) : False := by
    obtain ⟨k, lt, b, at_, wr, eq⟩ := prior a mem writes
    exact first.2 ⟨k, lt, b, at_, wr, eq.symm ▸ ov_covers_trans over above⟩
  refine ⟨prefix_keeps_root pre, fun q above => prefix_keeps_head pre (off q above), ?_⟩
  intro q above n changed
  apply Classical.byContradiction
  intro absent
  refine changed (same_word (prefix_keeps_head pre ?_))
  intro a mem writes cover
  rcases cover_one cover with parent | word
  · exact off q above a mem writes parent
  · exact absent (word ▸ prior a mem writes)

/-- Only an earlier descriptor write needs an explanation for a
changed layout. A crossed slot must have its own earlier edit. -/
structure PrefixLayout {T : Type} (tc : TypeCells T) (s now : Store) (evs : List RowEvent)
    (i : Nat) (target q : Place) (step : StepR T) : Prop where
  words : ∀ t, step.baseTy? = some t →
    ∀ n ∈ [Layout.len, Layout.head, Layout.cap], wordAt s q n ≠ wordAt now q n → EarlierWrite evs i (q.below [n]) →
      ∀ len head cap, descriptor now q = some (len, head, cap) →
        ∃ old, descriptor s q = some (old, head, cap) ∧ ∀ o, min len old ≤ o → o < max len old →
          (q.below (Layout.slotPath ((tc.subscript t).slot head cap o))).covers target = false
  segments : ∀ t j v, step = .segment t j → now.get? q = some (.owned v) →
    ∃ u, s.get? q = some (.owned u) ∧ ∀ n, tc.segmentExtent t u n = tc.segmentExtent t v n

/-- Check the row input's physical storage only for a changed descriptor
that is still readable at the cut. The two types only need to agree
on crossed slots covering the first write. -/
structure PrefixStorage {T : Type} (tc : TypeCells T) (rt : Root → Option T)
    (s now : Store) (evs : List RowEvent) (i : Nat) (target q : Place) (step : StepR T) : Prop where
  typed : ∀ t, step.baseTy? = some t →
    ∀ n ∈ [Layout.len, Layout.head, Layout.cap], wordAt s q n ≠ wordAt now q n →
    EarlierWrite evs i (q.below [n]) → ∀ len head cap, descriptor now q = some (len, head, cap) →
      ∃ u, RowEdit.storageAt tc s rt q = some u ∧
        ∀ old, descriptor s q = some (old, head, cap) → ∀ o, min len old ≤ o → o < max len old →
          (q.below (Layout.slotPath ((tc.subscript t).slot head cap o))).covers target = true →
          (q.below (Layout.slotPath ((tc.subscript u).slot head cap o))).covers target = true
  segments : ∀ t j, step = .segment t j → ¬ SegmentExtents (tc.segmentExtent t) q s now →
    ∃ u, RowEdit.storageAt tc s rt q = some u ∧ tc.segmented u = true ∧
      tc.segmentExtent t = tc.segmentExtent u

/-- Use the actual prefix edits for the physical type. Only the resulting
slot addresses and segment extents are transported to the named path. -/
theorem PrefixLayout.of_row {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {q target : Place} {step : StepR Ty} {now : Store}
    {idx start finish : Nat} {ms : Nat → Machine P} (d : RowInput C P Ty)
    (first : FirstRowWrite ms start finish d.events idx target) (above : q.covers target = true)
    (noBegin : d.node.beginsAtomic = false)
    (bound : idx ≤ (RowEvent.accesses d.events).length) (atEnd : d.snapshot idx = some now)
    (storage : PrefixStorage d.R.tc (d.R.rootTy d.st.frames d.m.store) d.m.store now d.events idx target q step) :
    PrefixLayout d.R.tc d.m.store now d.events idx target q step := by
  have quiet : ∀ p, EarlierWrite d.events idx p → p.covers q ≠ true := by
    rintro p ⟨k, lt, a, at_, wr, rfl⟩ over
    exact first.2 ⟨k, lt, a, at_, wr, ov_covers_trans over above⟩
  constructor
  · intro t base n mem changed earlier len head cap desc
    obtain ⟨u, typed, slots⟩ := storage.typed t base n mem changed earlier len head cap desc
    obtain ⟨old, startAt, crossed⟩ := (CrossedSlots.prefix d noBegin typed quiet bound atEnd).1 len head cap desc
    refine ⟨old, startAt, fun o lo hi => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨p, ⟨k, earlier, a, at_, writes, rfl⟩, over⟩ := crossed o lo hi
    exact first.2 ⟨k, earlier, a, at_, writes, ov_covers_trans over (slots old startAt o lo hi hit)⟩
  · intro t j v eq get
    by_cases kept : SegmentExtents (d.R.tc.segmentExtent t) q d.m.store now
    · exact kept v get
    obtain ⟨u, typed, seg, extent⟩ := storage.segments t j eq kept
    rw [extent]
    exact (CrossedSlots.prefix d noBegin typed quiet bound atEnd).2 seg v get

private theorem cuts_of_heads {T K P : Type} [DecidableEq T]
    {prog : Prog T K} {r : Realization T P} {M : Machine P} {fr : Frame P} {now : Store}
    {fn : String} {i : Nat} {b : BodyView T} {d : Place} {evs : List RowEvent} {idx : Nat}
    (heads : ∀ q : Place, q.covers d = true → RowKept.SameHead (M.store.get? q) (now.get? q))
    (changed : ∀ q : Place, q.covers d = true → ∀ n, wordAt M.store q n ≠ wordAt now q n →
      EarlierWrite evs idx (q.below [n]))
    (layouts : AtCutStorage prog r M fr now fn i b d (PrefixLayout (r.states fn i).tc M.store now evs idx d)) :
    AtCutStorage prog r M fr now fn i b d
      (StorageAlike (r.states fn i).tc M.store now (fun z => z.covers d = false)) := by
  intro X mem rooted m small l res pre step tail inside q above atBase
  have layout := layouts X mem rooted m small l res pre step tail inside q above atBase
  refine ⟨?_, ?_, layout.segments⟩
  · intro t base len head cap desc
    by_cases same : ∀ n ∈ [Layout.len, Layout.head, Layout.cap], wordAt M.store q n = wordAt now q n
    · refine ⟨len, ?_, fun o lo hi => by omega⟩
      unfold descriptor at desc ⊢
      rw [same _ List.mem_cons_self, same _ (List.mem_cons_of_mem _ List.mem_cons_self),
        same _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact desc
    obtain ⟨n, bad⟩ := Classical.not_forall.mp same
    obtain ⟨member, diff⟩ := Classical.not_imp.mp bad
    exact layout.words t base n member diff (changed q above n diff) len head cap desc
  · intro k t ps agg
    have same := heads q above
    rw [agg] at same
    generalize M.store.get? q = v at same ⊢
    cases same <;> exact ⟨_, _, _, rfl⟩

/-- Locate the first check that prevents a concrete walk from standing.
The prefix before it is usable, including all its variant tags. -/
def FailedStep {T : Type} [DecidableEq T] (tc : TypeCells T) (v : Valuation) (st : Store)
    (x : Sel) (ss : List (StepR T)) : Prop :=
  ∃ pre step post z, ss = pre ++ step :: post ∧ VariantsHeld tc v st x pre ∧
    StandsFrom tc v st x pre z ∧
    (¬ tagHeld st z step ∨ z.stepBound tc v st step = false ∨ z.stepShaped tc v st step = false)

theorem checked_or_failed {T : Type} [DecidableEq T] (tc : TypeCells T) (v : Valuation)
    (st : Store) (x : Sel) (ss : List (StepR T)) :
    (VariantsHeld tc v st x ss ∧ stepsHeld tc v st x ss = true) ∨ FailedStep tc v st x ss := by
  induction ss generalizing x with
  | nil => exact .inl ⟨trivial, rfl⟩
  | cons a ss ih =>
    have here : (¬ tagHeld st x a ∨ x.stepBound tc v st a = false ∨ x.stepShaped tc v st a = false) →
        FailedStep tc v st x (a :: ss) :=
      fun bad => ⟨[], a, ss, x, rfl, trivial, ⟨rfl, rfl⟩, bad⟩
    by_cases tag : tagHeld st x a
    · cases bound : x.stepBound tc v st a with
      | false => exact .inr (here (.inr (.inl bound)))
      | true =>
        cases shape : x.stepShaped tc v st a with
        | false => exact .inr (here (.inr (.inr shape)))
        | true =>
          cases next : selStep tc v st x a with
          | none => left; simp [VariantsHeld, tag, next, stepsHeld, bound, shape]
          | some y =>
            rcases ih y with ⟨tags, held⟩ | ⟨pre, step, post, z, eq, tags, ⟨held, walk⟩, bad⟩
            · left; simp [VariantsHeld, tag, next, tags, stepsHeld, bound, shape, held]
            · right
              refine ⟨a :: pre, step, post, z, congrArg (List.cons a) eq, ?_, ⟨?_, ?_⟩, bad⟩
              · simp [VariantsHeld, tag, next, tags]
              · simp [stepsHeld, bound, shape, next, held]
              · change walkFrom tc v st (selStep tc v st x a) pre = some z
                rw [next]
                exact walk
    · exact .inr (here (.inl tag))

private theorem variants_last_range {T : Type} {tc : TypeCells T} {v : Valuation} {st : Store}
    {x : Sel} {pre : List (StepR T)} (tags : VariantsHeld tc v st x pre) (t : T) (lo hi : Sym) :
    VariantsHeld tc v st x (pre ++ [.range t lo hi]) := by
  induction pre generalizing x with
  | nil =>
    refine ⟨?_, fun _ _ => trivial⟩
    cases x <;> trivial
  | cons a pre ih =>
    rw [VariantsHeld] at tags
    exact ⟨tags.1, fun y next => ih (tags.2 y next)⟩

private theorem fits_at_step {T : Type} {tc : TypeCells T} {v : Valuation}
    {st : Store} {x : Sel} {q : Place} {pre post : List (StepR T)} {step : StepR T}
    (fits : FitsAlong tc v st (RegionReads.Shaped tc) x (pre ++ step :: post))
    (tags : VariantsHeld tc v st x pre) (walk : walkFrom tc v st (some x) pre = some (.one q)) :
    ∀ t a, step.baseTy? = some t → ownedAt st q = some a → RegionReads.Shaped tc t a := by
  induction pre generalizing x with
  | nil =>
    obtain rfl := Option.some.inj (show some x = some (.one q) from walk)
    rw [List.nil_append, FitsAlong] at fits
    exact fun t a => fits.1 q t a rfl
  | cons a pre ih =>
    rw [List.cons_append, FitsAlong] at fits
    rw [VariantsHeld] at tags
    change pre.foldl (ovStep tc v st) (selStep tc v st x a) = some (.one q) at walk
    cases next : selStep tc v st x a with
    | none => rw [next, walk_sees.foldl_none] at walk; contradiction
    | some y =>
      rw [next] at walk
      exact ih (fits.2 tags.1 y next) (tags.2 y next) walk

private theorem filled_bound {T : Type} {tc : TypeCells T} {t : T} {a : Owned}
    {st : Store} {q : Place} {n h c : Nat}
    (shape : RegionReads.Shaped tc t a) (get : st.get? q = some (.owned a))
    (desc : descriptor st q = some (n, h, c)) : filledEnd tc t n c ≤ c := by
  unfold descriptor wordAt at desc
  simp only [ov_get_below get] at desc
  unfold RegionReads.Shaped windowShapedExcept at shape
  split at shape
  · simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at desc
    obtain ⟨rfl, rfl, rfl⟩ := desc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    exact shape.1.1.2
  · cases shape

private theorem over_slots {sub : Subscript} {q d : Place} {h c start lo hi : Nat}
    (over : Over d (.elems (q.run.advance start) (slotPlaces sub q h c (offsets lo hi)))) :
    ∃ j, lo ≤ j ∧ j < hi ∧ (q.below (Layout.slotPath (sub.slot h c j))).covers d = true := by
  obtain ⟨p, mem, cover⟩ := over
  change p ∈ slotPlaces sub q h c (offsets lo hi) at mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  obtain ⟨low, high⟩ := StateProof.PlacesSeen.mem_offsets.mp hj
  exact ⟨j, low, high, cover⟩

/-- On a single place, failure is a wrong payload tag at the selected
child, or a storage step whose descriptor could actually be read. -/
def FailedBase {T : Type} (tc : TypeCells T) (v : Valuation) (st : Store) (q d : Place) (step : StepR T) : Prop :=
  (∃ variant i, step = .payload variant i ∧ ¬ tagHeld st (.one q) step ∧
    (q.below [i]).covers d = true) ∨
  (∃ t n h c, step.baseTy? = some t ∧ descriptor st q = some (n, h, c) ∧
    filledEnd tc t n c ≤ c ∧ (tc.segmented t = false →
      (∀ i, step ≠ .part t i) ∧ (∀ i, step ≠ .page t i) ∧
      (∀ i, step = .index t i → n ≤ v i ∧
        (q.below (Layout.slotPath ((tc.subscript t).slot h c (v i)))).covers d = true) ∧
      ∀ lo hi, step = .range t lo hi →
        ∃ j, v lo ≤ j ∧ j < v hi ∧ n ≤ j ∧
          (q.below (Layout.slotPath ((tc.subscript t).slot h c j))).covers d = true ∧
          ∀ i, i < n → (tc.subscript t).slot h c i = (tc.subscript t).slot h c j → i < v lo))

private theorem failed_base {T : Type} [DecidableEq T] {tc : TypeCells T} {v : Valuation}
    {st : Store} {q d : Place} {step : StepR T} {u : Sel}
    (fits : ∀ t a, step.baseTy? = some t → ownedAt st q = some a → RegionReads.Shaped tc t a)
    (clipped : ∀ t lo hi, step = .range t lo hi → ∀ y,
      (Sel.one q).rangeBelow tc st t (v lo) (v hi) = some y → ¬ ∃ p ∈ y.places, p.covers d = true)
    (atStep : selStep tc v st (.one q) step = some u) (above : Over d u)
    (bad : ¬ tagHeld st (.one q) step ∨ Sel.stepBound tc v st (.one q) step = false ∨
      Sel.stepShaped tc v st (.one q) step = false) : FailedBase tc v st q d step := by
  have window (t n h c) (base : step.baseTy? = some t) (desc : descriptor st q = some (n, h, c)) :
      FailedBase tc v st q d step := by
    obtain ⟨a, get⟩ := desc_owned desc
    have bound := filled_bound (fits t a base (by simp [ownedAt, get])) get desc
    refine .inr ⟨t, n, h, c, base, desc, bound, ?_⟩
    intro plain
    simp only [filledEnd, plain, Bool.false_eq_true, ↓reduceIte] at bound
    have good : Sel.lenShaped tc st t (.one q) = true := by simp [Sel.lenShaped, plain, desc, bound]
    have len := (ov_desc_words desc).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i rfl
      simp [tagHeld, Sel.stepBound, Sel.stepShaped, good] at bad
    · rintro i rfl
      simp only [selStep, desc, Option.map_some, Option.some.injEq] at atStep
      subst u
      obtain ⟨j, low, high, _⟩ := over_slots above
      have size : 0 < tc.pageSize t := by
        apply Nat.pos_of_ne_zero
        intro zero
        rw [zero, Nat.mul_zero, Nat.min_eq_left (Nat.zero_le _)] at high
        omega
      have counted := StateProof.PlacesSeen.page_counted (z := v i) (n := n) size (by omega)
      simp [tagHeld, Sel.stepBound, Sel.pageBound, Sel.stepShaped, good, size, len, counted] at bad
    · rintro i rfl
      simp [tagHeld, Sel.stepBound, Sel.stepShaped, good, Sel.len?, len] at bad
      simp [selStep, desc, slotPlaces] at atStep
      subst u
      simp [Over, Sel.reach] at above
      exact ⟨bad, above⟩
    · rintro lo hi rfl
      simp only [selStep, desc, Option.map_some, Option.some.injEq] at atStep
      subst u
      obtain ⟨j, low, high, cover⟩ := over_slots above
      let ps := slotPlaces (tc.subscript t) q h c (offsets (v lo) (min (v hi) n))
      have selected : (Sel.one q).rangeBelow tc st t (v lo) (v hi) =
          some (.elems (q.run.advance (v lo)) ps) := by
        simp [Sel.rangeBelow, desc, plain, bound, ps]
      have excluded (i : Nat) (inside : i < n) (same : (tc.subscript t).slot h c i =
          (tc.subscript t).slot h c j) (before : i < v hi) : i < v lo := by
        apply Nat.lt_of_not_ge
        intro lower
        refine clipped t lo hi rfl _ selected ⟨_, ?_, cover⟩
        refine List.mem_map.mpr ⟨i, StateProof.PlacesSeen.mem_offsets.mpr ⟨lower, by omega⟩, ?_⟩
        exact congrArg (fun k => q.below (Layout.slotPath k)) same
      have past : n ≤ j := Nat.le_of_not_lt fun inside =>
        Nat.not_lt_of_ge low (excluded j inside rfl high)
      exact ⟨j, low, high, past, cover, fun i inside same =>
        excluded i inside same (Nat.lt_trans inside (Nat.lt_of_le_of_lt past high))⟩
  cases step with
  | payload variant i =>
    change some (Sel.one (q.below [i])) = some u at atStep
    cases atStep
    simp [Over, Sel.reach] at above
    simp only [Sel.stepBound, Sel.stepShaped, Bool.true_eq_false, or_false] at bad
    exact .inl ⟨variant, i, rfl, bad, above⟩
  | deref | field | key | keys | measure =>
    simp [tagHeld, Sel.stepBound, Sel.stepShaped] at bad
  | segment t i =>
    simp only [selStep] at atStep
    split at atStep
    · rename_i a n h c get desc
      exact window t n h c rfl desc
    · cases atStep
  | index | range | part | page | segAll =>
    cases desc : descriptor st q with
    | none => simp [selStep, desc] at atStep
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      exact window _ n h c rfl desc

/-- The resolved steps of a written entry can only slice at the end.
This is a property of the entry signature, independent of the bounds. -/
def RangeEnds {T : Type} (ts : List (StepR T)) : Prop :=
  ∀ pre t lo hi post, ts = pre ++ StepR.range t lo hi :: post → post = []

private theorem rangeEnds_path {T : Type} {tc : TypeCells T} {t : T} {ts : List (StepR T)}
    (typed : RegionReads.PathTyped tc t ts) : RangeEnds ts := by
  induction typed with
  | nil => intro pre t lo hi post eq; simp at eq
  | field _ _ _ _ _ ih | payload _ _ _ _ _ ih | index _ _ _ _ ih =>
    intro pre t lo hi post eq
    cases pre with
    | nil => cases eq
    | cons a pre => exact ih pre t lo hi post (List.cons.inj eq).2
  | many | measure =>
    intro pre t lo hi post eq
    have len := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at len
    exact List.length_eq_zero_iff.mp (by omega)

private theorem rangeEnds_run {T : Type} {tc : TypeCells T} {t : T} {ts : List (StepR T)}
    (typed : RegionReads.RunTyped tc t ts) : RangeEnds ts := by
  cases typed with
  | nil => intro pre t lo hi post eq; simp at eq
  | index path =>
    intro pre t lo hi post eq
    cases pre with
    | nil => cases eq
    | cons a pre => exact rangeEnds_path path pre t lo hi post (List.cons.inj eq).2
  | range | measure =>
    intro pre t lo hi post eq
    have len := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at len
    exact List.length_eq_zero_iff.mp (by omega)

def EntryWritePaths {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    (prog : Prog T K) (r : Realization T SourcePt) (a : Machine SourcePt) (g : Frame SourcePt) (fn : String) (i : Nat) : Prop :=
  ∀ f, prog.fn? fn = some f → ∀ en ∈ f.boundary.row, en.cat = .writes →
    ∀ ts, (r.states fn i).resolve ⟨.refParam en.root, en.steps⟩ =
      some (.path ⟨.refParam en.root, ts⟩) → RangeEnds (stepsDuringCall ts) ∧
        ∀ x, rootSel a.store g.act (.refParam en.root) = some x →
          FitsAlong (r.states fn i).tc (r.val a g) a.store (RegionReads.Shaped (r.states fn i).tc) x (stepsDuringCall ts) ∧
          EntryVacancies (r.states fn i).tc (r.val a g) a.store x (stepsDuringCall ts)

/-- The first failed check is at a single place above the write.
A captured index has to exist for the walk to succeed, and a
terminal slice of a capture already gives a clipped selection. -/
def FailedCut {T : Type} [DecidableEq T] (tc : TypeCells T) (v : Valuation) (st : Store)
    (x : Sel) (ss : List (StepR T)) (d : Place) : Prop :=
  ∃ pre step post q, ss = pre ++ step :: post ∧ VariantsHeld tc v st x pre ∧
    StandsFrom tc v st x pre (.one q) ∧ q.covers d = true ∧ SlotsVacant tc st q step ∧
    (¬ tagHeld st (.one q) step ∨ Sel.stepBound tc v st (.one q) step = false ∨
      Sel.stepShaped tc v st (.one q) step = false) ∧ FailedBase tc v st q d step

/-- Compare every standing selection, including a slice clipped to the
entry length, with the same physical write. -/
def NoStandingCover {T : Type} [DecidableEq T] (tc : TypeCells T) (v : Valuation) (st : Store)
    (x : Sel) (ss : List (StepR T)) (d : Place) : Prop :=
  VariantsHeld tc v st x ss → ∀ y, StateProof.PlacesSeen.SelectsNow tc v st x ss y →
    ¬ ∃ p ∈ y.places, p.covers d = true

theorem FailedStep.locate {T : Type} [DecidableEq T] {tc : TypeCells T} {v : Valuation} {st : Store}
    {x y : Sel} {ss : List (StepR T)} {d : Place}
    (ends : RangeEnds ss) (fits : FitsAlong tc v st (RegionReads.Shaped tc) x ss)
    (vacant : EntryVacancies tc v st x ss) (bad : FailedStep tc v st x ss) (plain : .deref ∉ ss)
    (walk : walkFrom tc v st (some x) ss = some y) (hit : ∃ p ∈ y.places, p.covers d = true)
    (cut : NoStandingCover tc v st x ss d) :
    FailedCut tc v st x ss d := by
  obtain ⟨pre, step, post, z, rfl, tags, stood, failed⟩ := bad
  have tail : walkFrom tc v st (some z) (step :: post) = some y := by
    have path := stood.2
    unfold walkFrom at path walk ⊢
    rw [List.foldl_append, path] at walk
    exact walk
  have nd : .deref ∉ step :: post := fun mem => plain (List.mem_append_right _ mem)
  obtain ⟨p, mem, cov⟩ := hit
  have above := over_start (tc := tc) (val := v) (S := st) (x := z) (y := y) nd tail
    (d := d) ⟨p, Sel.places_reach mem, cov⟩
  have next : ∃ u, selStep tc v st z step = some u ∧ Over d u := by
    change post.foldl (ovStep tc v st) (selStep tc v st z step) = some y at tail
    cases eq : selStep tc v st z step with
    | some u =>
      rw [eq] at tail
      have rest : .deref ∉ post := fun mem => nd (List.mem_cons_of_mem _ mem)
      exact ⟨u, rfl, over_start rest tail ⟨p, Sel.places_reach mem, cov⟩⟩
    | none => rw [eq, walk_sees.foldl_none] at tail; contradiction
  obtain ⟨u, atStep, after⟩ := next
  cases z with
  | one q =>
    simp only [Over, Sel.reach, List.mem_singleton, exists_eq_left] at above
    have slots := vacant pre step post q rfl (fun mem => plain (List.mem_append_left _ mem)) tags stood
    refine ⟨pre, step, post, q, rfl, tags, stood, above, slots, failed,
      failed_base (fits_at_step fits tags stood.2) ?_ atStep after failed⟩
    rintro t lo hi rfl other clipped
    obtain rfl := ends pre t lo hi post rfl
    exact cut (variants_last_range tags t lo hi) other (.inr ⟨pre, t, lo, hi, _, rfl, stood, clipped⟩)
  | elems b es =>
    cases step with
    | range t lo hi =>
      obtain rfl := ends pre t lo hi post rfl
      exact (cut (variants_last_range tags t lo hi) y (.inr ⟨pre, t, lo, hi, _, rfl, stood, tail⟩)
        ⟨p, mem, cov⟩).elim
    | index t i =>
      change es[v i]?.map Sel.one = some u at atStep
      obtain ⟨a, found, _⟩ := Option.map_eq_some_iff.mp atStep
      have lt := (List.getElem?_eq_some_iff.mp found).1
      simp [tagHeld, Sel.stepBound, Sel.len?, Sel.stepShaped, Sel.lenShaped, lt] at failed
    | deref | field | payload | key | keys | measure =>
      simp [tagHeld, Sel.stepBound, Sel.stepShaped] at failed
    | segment | segAll | page | part => simp [selStep] at atStep

/-- Even cutting a final range at the current length does not give a
standing cover for this entry. -/
def FailedSelection {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    (r : Realization T SourcePt) (m : Machine SourcePt) (g : Frame SourcePt)
    (fn : String) (i : Nat) (f : Fn T K) (d : Place) : Prop :=
  ∃ en ∈ f.boundary.row, en.cat = .writes ∧ ∃ ts k, EntryAt (r.states fn i) en ts k ∧
    ∃ x, rootSel m.store g.act (.refParam en.root) = some x ∧
      let tc := (r.states fn i).tc
      let v := r.val m g
      let ss := stepsDuringCall ts
      (∃ y, walkFrom tc v m.store (some x) ss = some y ∧ ∃ z ∈ y.places, z.covers d = true) ∧
        FailedCut tc v m.store x ss d ∧
        NoStandingCover tc v m.store x ss d

/-- A write under a vacant entry slot must fill the slot itself.
In particular, a claim and a consumption already require a value. -/
def FillsVacancy (initial now : Store) (x : Access) : Prop :=
  ∀ q, q.covers x.place = true → initial.get? q = none →
    x.place = q ∧ x.kind = .write ∧ x.claim = false ∧ now.get? q = none ∧
      ∃ v t, now.put q (some v) = some t

/-- A failed index or slice in unsegmented storage either fills the
vacant slot directly or names a physical slot also selected by a live
offset. In the latter case the offending offset is outside capacity. -/
theorem FailedBase.offset {T : Type} {tc : TypeCells T} {v : Valuation} {initial now : Store}
    {q : Place} {x : Access} {step : StepR T} {t : T}
    (failed : FailedBase tc v initial q x.place step)
    (slots : SlotsVacant tc initial q step) (fills : FillsVacancy initial now x)
    (plain : tc.segmented t = false)
    (kind : (∃ i, step = .index t i) ∨ ∃ lo hi, step = .range t lo hi) :
    ∃ n h c j, descriptor initial q = some (n, h, c) ∧ n ≤ j ∧
      ((∃ i, step = .index t i ∧ j = v i) ∨ ∃ lo hi, step = .range t lo hi ∧ v lo ≤ j ∧ j < v hi) ∧
      let p := q.below (Layout.slotPath ((tc.subscript t).slot h c j))
      p.covers x.place = true ∧
        ((x.place = p ∧ x.kind = .write ∧ x.claim = false ∧ initial.get? p = none ∧
          now.get? p = none ∧ ∃ w s, now.put p (some w) = some s) ∨
        (c ≤ j ∧ ∃ i, i < n ∧ (tc.subscript t).slot h c i = (tc.subscript t).slot h c j ∧
          ∀ lo hi, step = .range t lo hi → i < v lo)) := by
  have base : step.baseTy? = some t := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  rcases failed with ⟨_, _, rfl, _⟩ | ⟨b, n, h, c, bt, desc, _, bounds⟩
  · cases base
  have sameType := Option.some.inj (bt.symm.trans base)
  subst t
  obtain ⟨_, _, index, range⟩ := bounds plain
  obtain ⟨j, low, selected, cover, earlier⟩ : ∃ j, n ≤ j ∧
      ((∃ i, step = .index b i ∧ j = v i) ∨ ∃ lo hi, step = .range b lo hi ∧ v lo ≤ j ∧ j < v hi) ∧
      (q.below (Layout.slotPath ((tc.subscript b).slot h c j))).covers x.place = true ∧
      ∀ i, i < n → (tc.subscript b).slot h c i = (tc.subscript b).slot h c j →
        ∀ lo hi, step = .range b lo hi → i < v lo := by
    rcases kind with ⟨i, eq⟩ | ⟨lo, hi, eq⟩
    · obtain ⟨low, hit⟩ := index i eq
      refine ⟨v i, low, .inl ⟨i, eq, rfl⟩, hit, ?_⟩
      intro _ _ _ _ _ other
      cases eq.symm.trans other
    · obtain ⟨j, left, right, low, hit, before⟩ := range lo hi eq
      refine ⟨j, low, .inr ⟨lo, hi, eq, left, right⟩, hit, ?_⟩
      intro i live same lo' hi' other
      cases eq.symm.trans other
      exact before i live same
  refine ⟨n, h, c, j, desc, low, selected, cover, ?_⟩
  rcases slots b base plain n h c desc j low with empty | aliasing
  · obtain ⟨same, write, claim, missing, put⟩ := fills _ cover empty
    exact .inl ⟨same, write, claim, empty, missing, put⟩
  · obtain ⟨past, i, live, same⟩ := aliasing
    exact .inr ⟨past, i, live, same, earlier i live same⟩

/-- A slice from zero includes every live offset below its upper end.
A write outside the clipped slice can only fill a vacant slot directly. -/
theorem FailedBase.zero_range {T : Type} {tc : TypeCells T} {v : Valuation} {initial now : Store}
    {q : Place} {x : Access} {lo hi : Sym} {t : T}
    (failed : FailedBase tc v initial q x.place (.range t lo hi))
    (slots : SlotsVacant tc initial q (.range t lo hi)) (fills : FillsVacancy initial now x)
    (plain : tc.segmented t = false) (zero : v lo = 0) :
    x.kind = .write ∧ x.claim = false ∧ initial.get? x.place = none ∧ now.get? x.place = none ∧
      ∃ w s, now.put x.place (some w) = some s := by
  obtain ⟨_, _, _, _, _, _, _, _, result⟩ := failed.offset slots fills plain (.inr ⟨lo, hi, rfl⟩)
  rcases result with ⟨eq, kind, claim, empty, missing, put⟩ | ⟨_, i, _, _, earlier⟩
  · rw [eq]
    exact ⟨kind, claim, empty, missing, put⟩
  · have lt := earlier lo hi rfl
    omega

private theorem below_of_coverage {q p : Place} (over : q.covers p = true) :
    ∃ l, p = q.below l := by
  obtain ⟨root, l, path⟩ := ov_covers_iff.mp over
  refine ⟨l, ?_⟩
  cases p
  cases q
  simpa only [Place.below, Place.mk.injEq] using And.intro root path.symm

private theorem vacant_below {s : Store} {q p : Place}
    (empty : s.get? q = none) (over : q.covers p = true) : s.get? p = none := by
  obtain ⟨l, rfl⟩ := below_of_coverage over
  cases l with
  | nil => simpa [Place.below] using empty
  | cons i rest =>
    cases get : s.get? (q.below (i :: rest)) with
    | none => rfl
    | some h =>
      obtain ⟨v, rfl⟩ := ov_get_deep (ov_below_ne_nil q i rest) get
      obtain ⟨_, held⟩ := EntriesTyped.get_owned_of_below (by simp) get
      rw [empty] at held
      cases held

private theorem vacant_advance {P : Type} {r : StrandReach} {row next : Row P}
    {s t : Store} {x : Access} {added : List RowEvent} {q : Place}
    (move : RowAdvance r row s x added next t) (empty : s.get? q = none) (over : q.covers x.place = true) :
    x.place = q ∧ x.kind = .write ∧ x.claim = false ∧ ∃ v u, s.put q (some v) = some u := by
  have missing := vacant_below empty over
  cases move with
  | read _ _ get | consume _ _ get _ | claim _ _ get _ _ => rw [missing] at get; cases get
  | write eq _ put =>
    have same : x.place = q := by
      obtain ⟨l, atPath⟩ := below_of_coverage over
      rw [atPath] at put ⊢
      cases l with
      | nil => simp [Place.below]
      | cons i rest =>
        obtain ⟨_, _, _, held, _⟩ := FitEdit.put_below (by simp) put
        rw [empty] at held
        cases held
    rw [same] at put
    exact ⟨same, by subst x; rfl, by subst x; rfl, _, _, put⟩

private theorem fills_vacancy {C P T : Type} [Code C P] [DecidableEq T] (d : RowRun C P T)
    {i : Nat} {x : Access} {initial now : Store} (at_ : (RowEvent.accesses d.events)[i]? = some x)
    (before : d.snapshot i = some now)
    (heads : ∀ q : Place, q.covers x.place = true → RowKept.SameHead (initial.get? q) (now.get? q)) :
    FillsVacancy initial now x := by
  obtain ⟨a, idx⟩ := d.access_at i (List.getElem?_eq_some_iff.mp at_).1
  have access := a.traceAccess
  have snap : d.snapshot (RowEvent.accesses a.prior).length = some a.before := a.path.storeBefore (point := d.f.point)
  rw [idx] at access snap
  obtain rfl := Option.some.inj (at_.symm.trans access)
  obtain rfl := Option.some.inj (before.symm.trans snap)
  intro q over empty
  have same := heads q over
  rw [empty] at same
  have missing : a.before.get? q = none := by
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp same.present.symm)
  obtain ⟨eq, kind, claim, put⟩ := vacant_advance a.advance missing over
  exact ⟨eq, kind, claim, missing, put⟩

/-- The actual returning node and the access in its own prefix store.
Follow the node path while the returning activation is present and
the declared row across handoffs to the first replacement. -/
def FinalSelection (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (last : Machine SourcePt) (history : List (Machine SourcePt))
    (first e : Nat) (A : ActId) (fn : Nat) (st : Strand SourcePt) (fr : Frame SourcePt)
    (evs : List RowEvent) (i : Nat) (x : Access) : Prop :=
  letI := R.bodyTypes src
  let ms := turn last history
  let c := R.started src start received
  let r := w.realization src
  let model := (w.realized src env start received).run
  let name := w.views.name fn
  BegunFrom c env ms history.length A fr.act ∧ PassedTo c env r ms history.length A e x.place ∧
    ∃ j f b now, AtNode (R.functions src) r fr.point name j f b ∧
      rowStoreBefore c (ms e) st fr i = some now ∧
      NodeReaches (R.functions src) r (ms e) fr now name j b true x.place ∧
      ((∀ a ∈ (RowEvent.accesses evs).take i, a.place.root = x.place.root → a.kind = .read) →
        now.root? x.place.root = (ms e).store.root? x.place.root) ∧
      (∀ q : Place, q.covers x.place = true → RowKept.SameHead ((ms e).store.get? q) (now.get? q)) ∧
      (∀ q : Place, q.covers x.place = true → ∀ n, wordAt (ms e).store q n ≠ wordAt now q n →
        EarlierWrite evs i (q.below [n])) ∧
      (∀ q : Place, q.covers x.place = true → RowKept.SameHead ((ms first).store.get? q) (now.get? q)) ∧
      FillsVacancy (ms first).store now x ∧
      (now.root? x.place.root = (ms e).store.root? x.place.root ∨
        AtCutStorage (R.functions src) r (ms e) fr now name j b x.place
          (PrefixStorage model.tc (model.rootTy st.frames (ms e).store) (ms e).store now evs i x.place) →
        RowCovers c env (R.functions src) r ms e A (ms first).store true x.place ∧
          (∃ strand y g f b, RunningFrame c env (ms first) strand y g ∧ g.act = A ∧
            AtNode (R.functions src) r g.point name (w.views.node fn 0) f b ∧
            FailedSelection r (ms first) g name (w.views.node fn 0) f x.place) ∧
          ∀ u, first ≤ u → u ≤ e → (ms u).hasFrame fr.act →
            NodePath (R.functions src) r (ms e) fr (ms u).store name j b true x.place)

/-- From the store the arguments were read in to the end of the last row, a
root older than the replaced activation changes only at places the new
activation's own row covers, whose parents the store of its first row had. -/
theorem replacement_edits {W : Ongoing (w.realized src env start received).run}
    {last n : Machine SourcePt} {history later : List (Machine SourcePt)}
    {m v a : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {st z under : Strand SourcePt}
    {old g f : Frame SourcePt} {k : Nat} {store out : Store} {events evs : List RowEvent}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {ctl : Control SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (last :: history)) (none_ : NoneTaken last)
    (inner : (n :: later) <:+ history)
    (P : Replacement w src env start received W (n :: later) m v earlier a prior st old z g k store events args rel)
    (segment : AboveIn W.call.strand W.call.depth v m earlier (n :: later))
    (run : RunningFrame (R.started src start received) env n W.call.strand under f)
    (lastRow : (∃ next, (next :: n :: later) <:+ (last :: history) ∧
        stepBy (R.started src start received) env n W.call.strand = some next) ∨
      (under.frames = f :: W.below ∧
       letI := R.bodyTypes src
       EntryWritePaths (R.functions src) (w.realization src) a g (w.views.name W.call.fn) (w.views.node W.call.fn 0) ∧
       ∀ (i : Nat) (x : Access), (RowEvent.accesses evs)[i]? = some x → x.writes = true → W.Old x.place.root →
         (∀ name, x.place.root ≠ .constant name) → Standing x.place.root v.store →
         FirstRowWrite (turn last history) prior.length later.length evs i x.place →
         ∀ d ∈ writeEntryPlaces v.store W.body g.act, d.covers x.place = true →
           FinalSelection w src env start received last history prior.length later.length g.act W.call.fn under f evs i x →
           StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src) a g.act x.place))
    (ran : (w.realized src env start received).result n under f = .ok out evs ctl) :
    letI := R.bodyTypes src
    KeptOutside W.Old
      (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
        a g.act d ∧ ParentsThere a.store d) ∧ W.Old d.root ∧ ∀ x, d.root ≠ .constant x) store out := by
  letI := R.bodyTypes src
  have sub : (n :: later) <:+ (last :: history) := inner.trans (List.suffix_cons _ _)
  have F := replacement_turns h free ex none_ inner P segment
  have atV : turn last history (earlier.length + 1) = v := turn_eq (segment.starts.trans sub)
  have atA : turn last history prior.length = a := turn_eq (P.within.trans sub)
  have atN : turn last history later.length = n := turn_eq sub
  have exN := execution_suffix _ _ _ ex sub
  have kept : KeptOutside F.Kept F.Covered (turn last history prior.length).store out := by
    rcases lastRow with ⟨next, within, step⟩ | placed
    · have atNext : turn last history (later.length + 1) = next := turn_eq within
      exact F.keeps_outside (f := f) (st := under) (ctl := ctl) (evs := evs)
        (by rw [atN]; exact run) (by rw [atN, atNext]; exact step)
        (by rw [atN]; exact ran)
    · obtain ⟨stack, ends, placed⟩ := placed
      have runN : RunningFrame (R.started src start received) env (turn last history later.length)
          W.call.strand under f := by rw [atN]; exact run
      obtain ⟨_, _, top, _⟩ := (F.progress _ F.after (Nat.le_refl _)).1
      obtain ⟨j, point⟩ := (only_top (A := w.realized src env start received) top runN.2.2.1 stack).2
      obtain ⟨owned, historyRun⟩ := (h.runsAt free runN.1).owned
      have result : (w.realized src env start received).run.result (turn last history later.length) under f =
          .ok out evs ctl := by rw [atN]; exact ran
      obtain ⟨_, _, _, _, atNode⟩ := SharesKept.at_of_node owned (Realized.run_running.mpr runN) result point
      let D : RowDone (Started SiteCode) SourcePt R.BodyTy :=
        SharesKept.contextOf owned historyRun (Realized.run_running.mpr runN) stack result atNode
      have site := h.runs.1 f.point W.call.fn j point
      obtain ⟨hy, hh⟩ := running_mem runN
      obtain ⟨_, entryAt, _⟩ := chained_all (F.premises.laid.chained runN.1 under hy) f hh
      obtain ⟨_, fn, body, declared, sourceBody, _⟩ := F.premises.laid.at_site entryAt site
      have node : AtNode (R.functions src) (w.realization src) f.point (w.views.name W.call.fn)
          (w.views.node W.call.fn j) fn body := ⟨site, declared, sourceBody⟩
      refine F.keeps_outside_of (f := f) (st := under) (ctl := ctl) (evs := evs)
        (by rw [atN]; exact run) (by rw [atN]; exact ran) ?_
      intro i x at_ writes old untouched d hd over
      have alive := old.2.2
      rw [atV] at alive
      have seen := placed i x at_ writes old.1 old.2.1 alive untouched d (by rw [P.act]; exact hd) over
      have rowN : execRow under.reach (Code.rowAt (R.started src start received) f.point f.act)
          (turn last history later.length).store [] = .ok out evs ctl := by rw [atN]; exact ran
      obtain ⟨chain, passed, now, before, reaches⟩ := F.final_node h.unlaunched runN node rowN
        at_ old.1 old.2.1 ⟨d, hd, over⟩
      rw [writes] at reaches
      by_cases stands : StandsUnderRow (R.started src start received) env (R.functions src)
          (w.realization src) (turn last history prior.length) g.act x.place
      · rw [P.act] at stands
        exact stands
      have selected : FinalSelection w src env start received last history prior.length later.length
          g.act W.call.fn under f evs i x := by
        rw [P.act]
        obtain ⟨root, heads, changed⟩ := before_first_write (point := f.point) rowN
          (List.getElem?_eq_some_iff.mp at_).1 before untouched
        have fromEntry : ∀ q : Place, q.covers x.place = true →
            RowKept.SameHead ((turn last history prior.length).store.get? q) (now.get? q) := by
          intro q above
          have onRoot : F.Kept q.root := by rw [← (ov_covers_iff.mp above).1]; exact old
          refine RowKept.SameHead.trans ((F.beforeRow _ F.ran (Nat.le_refl _)).head onRoot ?_) (heads q above)
          intro p hp
          apply Bool.eq_false_iff.mpr
          intro hit
          apply stands
          rw [P.act]
          exact F.covered_below hp (ov_covers_trans hit above)
        refine ⟨chain, passed, _, fn, body, now, node, before, reaches, root, heads, changed, fromEntry,
          fills_vacancy D.toRowContext.toRowRun at_ before fromEntry, ?_⟩
        intro evidence
        suffices path : NodePath (R.functions src) (w.realization src) (turn last history later.length) f
            (turn last history later.length).store (w.views.name W.call.fn) (w.views.node W.call.fn j)
            body true x.place by
          obtain ⟨s₀, st₀, parent, begins⟩ := F.begins
          have row := F.premises.first_write_row begins (Nat.lt_trans F.after F.last) F.first F.last chain passed
            runN node path untouched.1
          refine ⟨row, ?_, ?_⟩
          · have firstSite := h.runs.1 g.point W.call.fn 0 P.node
            obtain ⟨_, entryAt, _⟩ := chained_all (F.premises.laid.chained P.first.1 z
              (List.mem_of_find?_eq_some P.first.2.2.1)) g (by rw [P.top]; exact List.mem_cons_self)
            obtain ⟨_, entryFn, entryBody, declared, sourceBody, _⟩ := F.premises.laid.at_site entryAt firstSite
            have initial : AtNode (R.functions src) (w.realization src) g.point (w.views.name W.call.fn)
                (w.views.node W.call.fn 0) entryFn entryBody := ⟨firstSite, declared, sourceBody⟩
            have firstRun : RunningFrame (R.started src start received) env (turn last history prior.length)
                W.call.strand z g := by rw [atA]; exact P.first
            refine ⟨_, _, g, entryFn, entryBody, firstRun, P.act, initial, ?_⟩
            have entry : EntrySelection (w.realization src) (turn last history prior.length) g
                (w.views.name W.call.fn) (w.views.node W.call.fn 0) entryFn x.place := by
              refine F.premises.first_selection (j := earlier.length) (t := later.length)
                (s₀ := s₀) (st₀ := st₀) (parent := parent) ?_ F.first.after (Nat.le_trans F.ran (Nat.le_of_lt F.last))
                (Nat.le_of_lt F.last) firstRun initial ?_
              · rw [P.act]
                exact begins
              · rw [P.act]
                exact row
            obtain ⟨en, mem, wr, ts, k₀, E, base, startAt, y, walk, hit⟩ := entry
            have noCut : NoStandingCover ((w.realization src).states (w.views.name W.call.fn)
                (w.views.node W.call.fn 0)).tc ((w.realization src).val (turn last history prior.length) g)
                (turn last history prior.length).store base (stepsDuringCall ts) x.place :=
              fun tags other cut covered => stands ⟨_, _, g, _, _, _, _, firstRun, rfl, initial,
                en, mem, wr, ts, E.whole, base, startAt, tags, other, cut, covered⟩
            refine ⟨en, mem, wr, ts, k₀, E, base, startAt, ⟨y, walk, hit⟩, ?_, noCut⟩
            · obtain ⟨terminal, fits⟩ := ends entryFn initial.fn en mem wr ts E.whole
              rw [← atA] at fits
              obtain ⟨shaped, vacant⟩ := fits base startAt
              refine FailedStep.locate terminal shaped vacant ?_
                (deref_during E.plain) walk hit noCut
              apply Or.resolve_left (checked_or_failed _ _ _ _ _)
              rintro ⟨tags, held⟩
              exact noCut tags y (.inl ⟨held, walk⟩) hit
          intro u lo hi has
          exact F.premises.node_path_before hi F.last has runN node path (fun hit => untouched.1 (hit.sooner lo))
        rcases evidence with same | layouts
        · exact F.premises.node_reached_root node reaches same
        · by_cases same : now.root? x.place.root = (turn last history later.length).store.root? x.place.root
          · exact F.premises.node_reached_root node reaches same
          have noBegin := no_begin_of_changed_root D.toRowContext.toInput
            (i := i) (q := x.place) (by
              rintro p ⟨k, lt, a, ha, wr, rfl⟩ over
              exact untouched.2 ⟨k, lt, a, ha, wr, over⟩) (fun quiet => same (root quiet))
          refine F.premises.node_reached_over node reaches (cuts_of_heads heads changed ?_)
          intro X mem rooted m' small l res pre step tail inside q above atBase
          have cells : ((w.realization src).states (w.views.name W.call.fn)
              (w.views.node W.call.fn j)).tc = D.R.tc := h.ownership.views.agree.cells W.call.fn j
          rw [cells]
          exact PrefixLayout.of_row D.toRowContext.toInput untouched above noBegin
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1) before
            (layouts X mem rooted m' small l res pre step tail inside q above atBase)
      have covered := seen selected
      rw [← atA, P.act] at covered
      exact covered
  have edits := transfer_roots F (by rw [atV]; exact P.stored)
    (fun q old_ => by rw [atA]; exact P.old_kept (h.runsAt free P.first.1).source old_)
    (by rw [atV, atN]; exact segment.path exN) (by rw [atN]; exact run) kept
    (by rw [atN]; exact ran)
  refine edits.widen fun d hd old_ => ⟨d, ?_, ov_covers_refl d⟩
  obtain ⟨⟨covered, parents⟩, kept⟩ := hd
  refine ⟨⟨?_, ?_⟩, old_, ?_⟩
  · have covered : StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
        (turn last history prior.length) (W.call.act.1, k) d := covered
    rwa [atA, ← P.act] at covered
  · rwa [atA] at parents
  · exact kept.2.1

/-- Each edit of `replacement_edits` lies under a place the transfer's row
writes in the outgoing activation's own terms. -/
theorem replacement_listed {W : Ongoing (w.realized src env start received).run}
    {last n : Machine SourcePt} {history later : List (Machine SourcePt)}
    {m v a : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {st₀ z : Strand SourcePt}
    {old g : Frame SourcePt} {k : Nat} {store : Store} {events : List RowEvent}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a0 a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {fn : SourceFn} {sig : EntrySig (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (last :: history)) (none_ : NoneTaken last)
    (within : (n :: later) <:+ history)
    (P : Replacement w src env start received W (n :: later) m v earlier a prior st₀ old z g k store events args rel)
    (segment : AboveIn W.call.strand W.call.depth v m earlier (n :: later)) (under : W.At m)
    (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) (callee : info.callee = fn.name)
    (entrySig : (R.stateParams src).entry fn = some sig)
    (declared : CallEdges.Given (R.stateParams src) before info)
    (gives : ArgumentsPassed R src st before info a0 inputs store g.point args a1 values)
    (well : (st.applyAll before).WellFormed = true) (formed : info.formedIn (st.applyAll before) = true)
    {val : SValuation} (hv : values val) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 val)
    (given : ReturnArgs (R.setting src) (st.applyAll before) info val (parameters g.act info args))
    (one : let S := st.applyAll before
      ∀ x ∈ callWrites (R.setting src) info S.canon, ∃ t qs, StateProof.CallWrites.chosenTargets S val x = [t] ∧
        rowPlaces (R.setting src) S val a1.store x.1 t x.2 = some qs)
    (reads : letI := R.bodyTypes src
      EntryReadings (R.started src start received) env (R.functions src) (w.realization src) a g.act
        sig (parameters g.act info args)) :
    letI := R.bodyTypes src
    ListedAt (fun d => (StandsUnderRow (R.started src start received) env (R.functions src) (w.realization src)
        a g.act d ∧ ParentsThere a.store d) ∧ W.Old d.root ∧ ∀ x, d.root ≠ .constant x)
      (st.applyAll before) info a1 val ∧
      EntryWritePaths (R.functions src) (w.realization src) a g (w.views.name W.call.fn) (w.views.node W.call.fn 0) := by
  letI := R.bodyTypes src
  have sub : (n :: later) <:+ (last :: history) := within.trans (List.suffix_cons _ _)
  have F := replacement_turns h free ex none_ within P segment
  have atA : turn last history prior.length = a := turn_eq (P.within.trans sub)
  have l₂ := within.length_le
  have l₃ := P.starts.length_le
  have l₄ := P.within.length_le
  simp only [List.length_cons] at l₂ l₃ l₄
  obtain ⟨s₀, caller, f₀, begins⟩ := F.begins
  have begins : BeginsAt (R.started src start received) env (turn last history earlier.length) s₀ caller f₀
      (turn last history (earlier.length + 1)) g.act := by
    rw [P.act]
    exact begins
  have site : (w.realization src).site g.point = some (w.views.name W.call.fn, w.views.node W.call.fn 0) :=
    h.runs.1 g.point W.call.fn 0 P.node
  obtain ⟨_, entryAt, _⟩ := chained_all (F.premises.laid.chained P.first.1 z (List.mem_of_find?_eq_some P.first.2.2.1)) g
    (by rw [P.top]; exact List.mem_cons_self)
  obtain ⟨_, f, b, found, body, _⟩ := F.premises.laid.at_site entryAt site
  have node : AtNode (R.functions src) (w.realization src) g.point (w.views.name W.call.fn)
      (w.views.node W.call.fn 0) f b := ⟨site, found, body⟩
  have code : (R.bodies src)[W.call.fn]? = some W.body := under.body
  obtain ⟨boundary, named, layout, _⟩ := ViewsProof.body_view h.ownership.views.agree code
  obtain rfl : f.boundary = boundary := by
    have named := named
    simp only [boundaryOf, found, Option.map_some] at named
    exact Option.some.inj named
  -- The function's name in chapter 9 is the callee's.
  have same : w.views.name W.call.fn = fn.name :=
    ((h.callees.functions g.point W.call.fn 0 P.node).source fn mem
      (by rw [point]; exact (Formed.entry_point fn).1)).symm
  obtain ⟨tyOf, reading⟩ := h.callsRead
  obtain ⟨sig', found', agree, _⟩ := stateCallsAgree h.reads reading mem (by rw [← same]; exact named)
  rw [Option.some.inj (found'.symm.trans entrySig), ← callee] at agree
  obtain ⟨_, found'', name, _⟩ := h.reads.entry fn mem
  rw [Option.some.inj (found''.symm.trans entrySig)] at name
  have entered := EntryRows.entered_signature h.accepts h.reads mem entrySig declared callee
  have none' : (R.setting src).rowOp info.callee = none := by rw [callee, h.reads.rows.source fn mem]
  have signature : R.SignatureOf src g.point info.callee sig := .inl ⟨fn, mem, point, callee.symm, entrySig⟩
  have copies := copies_ready P.ready
  have result := listed_at (k := prior.length) F.premises begins (by omega) (by omega) (by rw [atA]; exact P.first) node
    W.Old none' well formed given one (name.trans callee.symm) entered.formed entered.same agree layout
    P.checked.bind (by rw [atA]; exact copies) (at_entry (info := info) (passed := args) g.act).2
    (passed_capture gives signature hv cov) (by rw [atA]; exact reads)
  rw [atA] at result
  refine ⟨result, ?_⟩
  intro other atFn en memE wr ts res
  obtain rfl := Option.some.inj (atFn.symm.trans node.fn)
  obtain ⟨lawful, _, entries⟩ := reads _ _ _ _ _ _ _ P.first rfl node
  obtain ⟨known, _⟩ := written_formal agree formed given entered.formed entered.same memE wr
  obtain ⟨_, _, _, _, _, _, _, E⟩ := entries _ _ known
  obtain ⟨row, written, spelled, _⟩ := entry_write agree formed memE wr
  have hr : row ∈ (formalReads (R.setting src) sig en.root).writes := by
    refine List.mem_filterMap.mpr ⟨(en.root, row), by rw [name, ← callee]; exact written, ?_⟩
    simp
  have inRows : row ∈ (formalReads (R.setting src) sig en.root).rows := List.mem_append_right _ hr
  obtain ⟨en', _, _, _, spelled', ts', res', goes, _⟩ := E.listed.rows _ _ E.read row inRows
  have steps : en'.steps = en.steps := written_steps (of_decide_eq_true spelled') (of_decide_eq_true spelled)
  have path : ts' = ts := by
    rw [steps] at res'
    have eq := Option.some.inj (res'.symm.trans res)
    injection eq with eq
    injection eq
  subst path
  have typed := (StateProof.UnderRow.goes_from (StateProof.goes_during goes) E.sel E.mode E.elem E.keyed).2
  constructor
  case right =>
    intro x root
    rw [← Option.some.inj (E.root.symm.trans root)]
    refine ⟨fits_of_cut (StateProof.TypedPath.cut_from lawful .none E.fit typed E.comes), ?_⟩
    intro pre step post q eq nd tags stood
    exact vacant_at_cut lawful E.fit typed E.comes eq nd tags stood
  unfold RegionReads.FromTyped at typed
  split at typed
  · exact rangeEnds_path typed
  · exact rangeEnds_run typed

end Kernel.DescribeProof.Returns
