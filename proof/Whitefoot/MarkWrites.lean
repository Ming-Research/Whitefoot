module

public import Whitefoot.CallProof.CopyDeclarations
public import Whitefoot.CallProof.WriteOccurrences
public import Whitefoot.ConcurrencyProof.CopyAccess
public import Whitefoot.ConcurrencyProof.WaitOrigins

/-! # Which child wrote a copy that the join finds marked (#2409)

The copy of a mark starts with no value (`Family.initialCopy`), and the join writes
the cell only where some copy has one. So a child of the same launch wrote that copy
between the launch and the join (`copy_written`). The joining strand waits from the
launch to the join (`joined_launch`), so nothing but the child, and what runs below
it, touches the copy in between.

The premise `Lineage.Preserves` is about sites and rows alone (`copyLineage`): it
asks for no cover and no absence of a race.
-/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p t : Nat} {m n start : Machine SourcePt}
  {s z : StrandId} {x : Strand SourcePt} {ids : List StrandId} {cells : List Cell} {next : SourcePt}

/-- A strand at a join owes no step. -/
theorem joining_idle (reach : Reaches c env (Machine.start c) m) :
    ∀ s x, m.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next → x.pending = [] := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine SourcePt => ∀ s x, m.strand? s = some x →
      ∀ ids cells next, x.mode = .joining ids cells next → x.pending = []) ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  · intro a b src past ih step s x look ids cells next mode
    rcases SerialJoins.records past step look with same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
    · exact ih s x same ids cells next mode
    · rcases entered ids cells next mode with ⟨owes, eq⟩ | ⟨_, _, idle, _⟩
      · exact absurd (ih s y old ids cells next (eq.symm.trans mode)) owes
      · exact idle
    · exact (never ids cells next mode).elim
    · cases run.symm.trans mode

theorem strand_stays (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (look : ∃ x, m.strand? z = some x) : ∃ x, n.strand? z = some x := by
  induction path with
  | refl => exact look
  | step u u' n src step _ ih =>
    obtain ⟨x, look⟩ := look
    obtain ⟨X, now, _⟩ := redirect_kept reach step look
    exact ih (reach.tail step) ⟨X, now⟩

theorem member_stays (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    {d : StrandId × MemberKey} (mem : d ∈ m.members) : d ∈ n.members := by
  induction path with
  | refl => exact mem
  | step u u' n src step _ ih =>
    exact ih (reach.tail step)
      ((FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).members _ mem)

/-- A strand at a join of cells launched each child it waits for in one step, with
those cells, and has waited since. -/
theorem joined_launch (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p)
    (look : (ms t).strand? s = some x) (mode : x.mode = .joining ids cells next) (some_ : cells ≠ [])
    (mem : z ∈ ids) :
    ∃ j st g es key, MemberLaunch c env ms p j st g es cells next z key ∧ j < t ∧ st.id = s ∧
      st.frames = x.frames ∧ st.reach = x.reach ∧ ∀ i, j < i → i ≤ t → (ms i).strand? s = some x := by
  induction t with
  | zero =>
    rw [run.1] at look
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  | succ t ih =>
    have lt : t < p := le
    have past := run.started (Nat.le_of_lt lt)
    obtain ⟨src, step⟩ := run.2 t lt
    rcases SerialJoins.records past step look with same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run_, _⟩
    · obtain ⟨j, st, g, es, key, L, before, starter, frames, reach_, still⟩ := ih (Nat.le_of_lt lt) same
      refine ⟨j, st, g, es, key, L, Nat.lt_succ_of_lt before, starter, frames, reach_, fun i low high => ?_⟩
      rcases Nat.lt_or_ge i (t + 1) with less | more
      · exact still i low (Nat.le_of_lt_succ less)
      · rw [Nat.le_antisymm high more]
        exact look
    · rcases entered ids cells next mode with ⟨owes, eq⟩ |
        ⟨running, idle, _, _, f, fs, store, evs, ctl, frames, row, how⟩
      · exact absurd (joining_idle past s y old ids cells next (eq.symm.trans mode)) owes
      rcases how with ⟨none_, _⟩ | ⟨entries, over, chosen, sameFrames, sameReach, _, children⟩
      · exact (some_ none_).elim
      subst over
      obtain ⟨absent, child, found, member⟩ := children z mem
      have state := steps.state ⟨run.started le, run.reaches le (Nat.le_refl p)⟩
      obtain ⟨key, listed, taken⟩ := state.marked child (Lineage.lookupSelf found) member
      rw [Lineage.foundId found] at listed
      obtain ⟨j, st, g, es, cs, pc, L⟩ := member_launched (run.before le) listed taken
      have here : j = t := by
        rcases Nat.lt_or_ge j t with less | more
        · obtain ⟨_, here⟩ := strand_stays (run.started (Nat.le_trans less (Nat.le_of_lt lt)))
            (run.reaches less (Nat.le_of_lt lt)) L.child
          cases absent.symm.trans here
        · exact Nat.le_antisymm (Nat.le_of_lt_succ L.begins.lt) more
      rw [here] at L
      have own : stepAt c env (ms t) (.strand st.id) = some (ms (t + 1)) := L.begins.begins.step
      have one : st.id = s := by
        rcases SerialJoins.records past own look with same | ⟨_, eq, _⟩ | ⟨_, _, _, never⟩ | ⟨run_, _⟩
        · rw [Option.some.inj (old.symm.trans same)] at running
          cases running.symm.trans mode
        · cases eq
          rfl
        · exact (never ids cells next mode).elim
        · cases run_.symm.trans mode
      obtain ⟨now, _, _, ⟨callers, frames'⟩, store', evs', row'⟩ := L.site
      rw [one, old] at now
      have same := Option.some.inj now
      rw [← same] at frames' row'
      rw [frames] at frames'
      obtain ⟨head, _⟩ := List.cons.inj frames'
      rw [← head, row] at row'
      injection row' with _ _ ctl
      injection ctl with _ sameCells sameNext
      rw [← sameCells, ← sameNext] at L
      refine ⟨t, st, g, es, key, L.within lt, Nat.lt_succ_self t, one, ?_, ?_, fun i low high => ?_⟩
      · rw [← same]
        exact sameFrames.symm
      · rw [← same]
        exact sameReach.symm
      · rw [Nat.le_antisymm high low]
        exact look
    · exact (never ids cells next mode).elim
    · cases run_.symm.trans mode

/-- Each step between the launch and the join is one the joining strand waits
through. -/
theorem joined_interval (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p)
    (live : (ms t).ended = none) {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : List (SourcePt × List (String × Held))} {key : MemberKey}
    (L : MemberLaunch c env ms p j st g es cells next z key) (mode : x.mode = .joining ids cells next)
    (mem : z ∈ ids) (still : ∀ i, j < i → i ≤ t → (ms i).strand? s = some x) {i : Nat} (low : j < i)
    (high : i < t) : ∃ b src, JoinCopies.IntervalStep c env (ms p) b z key (ms i) (ms (i + 1)) src := by
  have top : i < p := Nat.lt_of_lt_of_le high le
  obtain ⟨b, _, starts, start, before, _⟩ := L.occurs run L.begins.lt (Nat.le_refl p)
  have fresh : (z, key) ∉ (ms j).members := by
    rw [← before]
    exact starts.2.2.2.2.2.1
  obtain ⟨look, pending, run_, frames, store, evs, row⟩ := L.site
  let a : MemberSite SourcePt := ⟨ms j, st, g, es, cells, next, store, ms (j + 1)⟩
  have occ : a.Occurs c env (ms p) :=
    ⟨L.begins.begins.running.1, look, run_, pending, frames, ⟨evs, row⟩, L.choice, L.begins.begins.step,
      run.reaches L.begins.lt (Nat.le_refl p)⟩
  have begun : a.Starts z key := JoinProtection.startsOf occ L.begins.listed fresh
  obtain ⟨src, step⟩ := run.2 i top
  have past := run.started (Nat.le_of_lt top)
  have rest := run.reaches top (Nat.le_refl p)
  have state := steps.state ⟨past, .step _ _ _ src step rest⟩
  have here := still i low (Nat.le_of_lt high)
  have after := still (i + 1) (Nat.lt_succ_of_lt low) high
  have self := Lineage.foundId here
  have taken : Lineage.Taken (ms i) z key :=
    ⟨member_stays (run.started L.begins.lt) (run.reaches low (Nat.le_of_lt top)) L.begins.listed, L.begins.taken⟩
  refine ⟨a, src, occ, begun, run.reaches low (Nat.le_of_lt top), past, step, rest, state,
    steps _ _ src past step rest state, taken, x, ids, Lineage.lookupSelf here, mode, mem, ?_⟩
  exact JoinCopies.waiting_other past step (Lineage.openOfReaches (run.reaches high le) live) (Lineage.lookupSelf here)
    (Lineage.lookupSelf after) mode

/-- A root that gets a value by writes is written whole. -/
theorem edits_whole {S : Place → Option Held → Prop} {r : Root} {a b : Store} (edits : FrameStep.Edits S r a b)
    (none_ : a.root? r = none) {v : Held} (some_ : b.root? r = some v) :
    ∃ q w, S q w ∧ q.root = r ∧ q.path = [] := by
  induction edits generalizing v with
  | refl => cases none_.symm.trans some_
  | same _ eq ih => exact ih (eq.symm.trans some_)
  | @put t u q w _ here root put ih =>
    cases before : t.root? r with
    | some v => exact ih before
    | none =>
      cases path : q.path with
      | nil => exact ⟨q, w, here, root, path⟩
      | cons i rest =>
        obtain ⟨_, _, _, held, _⟩ := FrameStep.put_cons path put
        rw [root, before] at held
        cases held

/-- A copy that starts with no value and has one at the join was written between the
launch and the join by the child, or by what runs below it. -/
theorem copy_written (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p)
    (live : (ms t).ended = none) (names : CopiesUnnamedIn c env (ms p)) {j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : List (SourcePt × List (String × Held))} {key : MemberKey}
    (L : MemberLaunch c env ms p j st g es cells next z key) (before : j < t) (mode : x.mode = .joining ids cells next)
    (mem : z ∈ ids) (still : ∀ i, j < i → i ≤ t → (ms i).strand? s = some x) {num : Nat} {cl : Cell}
    (at_ : cells[num]? = some cl) (empty : cl.initialCopy = none) {v : Held}
    (value : (ms t).store.get? (copyPlace (z, 0) num) = some v) :
    ∃ u i e a, j < u ∧ u < t ∧ AtTurn ms u i e ∧ e.kind = .access a ∧ a.writes = true ∧
      a.place = copyPlace (z, 0) num ∧ z <+: e.strand ∧ z <+: e.origin := by
  suffices along : ∀ i, j < i → i ≤ t → (∃ v, (ms i).store.get? (copyPlace (z, 0) num) = some v) →
      ∃ u i e a, j < u ∧ u < t ∧ AtTurn ms u i e ∧ e.kind = .access a ∧ a.writes = true ∧
        a.place = copyPlace (z, 0) num ∧ z <+: e.strand ∧ z <+: e.origin from
    along t before (Nat.le_refl t) ⟨v, value⟩
  intro i
  induction i with
  | zero => exact fun low => absurd low (Nat.not_lt_zero _)
  | succ i ih =>
    intro low high ⟨v, held⟩
    rcases Nat.lt_or_ge j i with less | more
    · obtain ⟨b, src, h⟩ := joined_interval run steps le live L mode mem still less high
      have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches h.before (FrameStep.inv_start c)) h.step
      cases prior : (ms i).store.get? (copyPlace (z, 0) num) with
      | some v => exact ih less (Nat.le_of_lt high) ⟨v, prior⟩
      | none =>
        have now : (z, 0) ∈ (ms (i + 1)).store.acts := by
          refine rel.now.bound (z, 0) (copyName num) ?_
          rw [show (ms (i + 1)).store.root? (.binding (z, 0) (copyName num)) = some v from held]
          rfl
        have alloc : FrameStep.Allocated (ms i) (z, 0) :=
          ⟨rel.old.first _, WaitOrigins.reserved h.before _ h.taken.1⟩
        have was : (z, 0) ∈ (ms i).store.acts := (rel.numbered _ now).resolve_right fun no => no alloc
        obtain ⟨q, w, ⟨e, he, a, kind, write, place, _⟩, root, path⟩ :=
          edits_whole (rel.edits (.binding (z, 0) (copyName num)) fun act name eq => by cases eq; exact ⟨was, now⟩)
            prior held
        have whole : a.place = copyPlace (z, 0) num := by
          rw [place]
          obtain ⟨r, l⟩ := q
          have root : r = Root.binding (z, 0) (copyName num) := root
          have path : l = [] := path
          rw [root, path]
          rfl
        obtain ⟨active, under⟩ := h.actor he kind (i := num) (by rw [whole])
        have inside : z <+: (ms i).originOf src.concerns := by
          by_cases ok : z <+: (ms i).originOf src.concerns
          · exact ok
          have off := (h.advance.protect z active ok (z, 0) (Lineage.self z)).2 e he a kind (copyName num)
          have over : a.place.overlaps (Place.binding (z, 0) (copyName num)) = true := by
            rw [whole]
            show (copyPlace (z, 0) num).overlaps (copyPlace (z, 0) num) = true
            simp [Place.overlaps, ov_covers_refl]
          cases off.symm.trans over
        obtain ⟨k, seen⟩ := List.getElem?_of_mem he
        rw [stepEvents, List.getElem?_drop, Array.getElem?_toList] at seen
        refine ⟨i, _, e, a, less, high, ⟨Nat.le_add_right _ k, seen⟩, kind, write, whole, under, ?_⟩
        rcases StepEvents.source h.step he with ⟨_, origin, _⟩ | ⟨_, _, other⟩
        · rw [origin]
          exact inside
        · rw [kind] at other
          cases other
    · have eq : i = j := Nat.le_antisymm more (Nat.le_of_lt_succ low)
      obtain ⟨b, occurs, starts, start, _, _, same⟩ := L.occurs run L.begins.lt (Nat.le_refl p)
      have first := JoinProtection.copyRoot names occurs starts (i := num) (cl := cl) (by rw [same]; exact at_)
      rw [start, empty] at first
      rw [eq] at held
      have held : (ms (j + 1)).store.root? (copyPlace (z, 0) num).root = some v := held
      cases first.symm.trans held

#print axioms joined_launch
#print axioms copy_written

end Kernel.CallProof
