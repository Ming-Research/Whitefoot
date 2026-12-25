import Whitefoot.ConcurrencyProof.SerialMemberCalls

/-!
# The running member's last return

When the running member returns from its last function it completes, so the site
put back reduces its copies with those of the members before it, and the next
member runs. `more_cells` gives the reductions with one more member: where each
cell held what a member started its copy from, the reductions with that member's
copy leave in the cell what the member left there in order.
-/

namespace Kernel.SerialJoins

open SerialMemberStart (uncovered)

variable {P : Type} {m m' n : Machine P} {y y' : StrandId} {r : StrandReach} {acts : List ActId}

/-! ## Reductions with one more member -/

theorem write_held {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    n.store.get? p = some v := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact StateProof.get?_put_self put
  · cases ok

/-- A write of a value succeeds where the place exists, the strand may write it
and a map's entry can hold the value. -/
theorem written {hs : List ObjId} {p : Place} {v : Owned}
    (adm : ({ kind := .write, place := p } : Access).defined m.store hs = true)
    (fits : m.store.selectsEntry p = true → ∃ e, Sparse.pack (some v) = some e) :
    ∃ n, lifecycleWrite m y hs p (.owned v) = .ok n ∧ n.store.get? p = some (.owned v) := by
  obtain ⟨t, put⟩ := StorePut.putDefined (x := some v) (ReplayRows.defined_exists adm)
    fun _ eq entry => Option.some.inj eq ▸ fits entry
  have put : m.store.put p (some (.owned v)) = some t := put
  have ok : lifecycleWrite m y hs p (.owned v) = .ok (({ m with store := t } : Machine P).emit y
      (EvKind.ofWrite { kind := .write, place := p } p (.owned v))) := by
    simp only [lifecycleWrite, adm, put]
  exact ⟨_, ok, write_held ok⟩

/-- Reductions leave each place apart from the cells as it was. -/
theorem cells_apart {cells : List Cell} {i : Nat} {q : Place} (ok : reduceCells m y r acts i cells = .ok n)
    (off : ∀ cl ∈ cells, (cl.cell.redirectBy r.redirect).overlaps q = false) :
    StorePut.Agrees m.store n.store q := by
  refine ⟨PlaceFrame.observe_agrees _ _ _ fun p cover =>
    (kept_cells ok fun cl hc => uncovered (off cl hc) cover).symm,
    StorePut.selectsEntry_of_observe (kept_cells ok fun cl hc => ?_).symm⟩
  cases hit : (cl.cell.redirectBy r.redirect).covers ⟨q.root, q.path.dropLast⟩ with
  | false => rfl
  | true =>
    have apart := off cl hc
    rw [ReplayKeep.overlaps_of_covers (ov_covers_trans hit (StorePut.parentCovers _))] at apart
    cases apart

theorem write_keeps {α : Type} (F : Store → α) {hs : List ObjId} {p : Place} {v : Held}
    (each : ∀ s t w, s.put p w = some t → F t = F s) (ok : lifecycleWrite m y hs p v = .ok n) :
    F n.store = F m.store := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact each _ _ _ put
  · cases ok

theorem cell_keeps {α : Type} (F : Store → α) {i : Nat} {cl : Cell}
    (each : ∀ s t w, s.put (cl.cell.redirectBy r.redirect) w = some t → F t = F s)
    (ok : reduceCell m y r acts i cl = .ok n) : F n.store = F m.store := by
  obtain ⟨p, family⟩ := cl
  cases family with
  | op e op =>
    simp only [reduceCell] at ok
    split at ok
    · split at ok
      · cases ok
      · have kept := write_keeps F each ok
        rwa [FrameStep.emit_store] at kept
    · cases ok
  | mark x =>
    simp only [reduceCell] at ok
    split at ok
    · have kept := write_keeps F each ok
      rwa [FrameStep.emit_store] at kept
    · cases ok
      rw [FrameStep.emit_store]

/-- Reductions keep whether each cell exists. -/
theorem cells_exist {q : Place} : ∀ {cells : List Cell} {m n : Machine P} {i : Nat},
    reduceCells m y r acts i cells = .ok n →
    (∀ cl ∈ cells, (cl.cell.redirectBy r.redirect).overlaps q = false ∨ cl.cell.redirectBy r.redirect = q) →
      n.store.placeExists q = m.store.placeExists q
  | [], m, n, i, ok, _ => by
    simp only [reduceCells, Except.ok.injEq] at ok
    rw [ok]
  | cl :: cs, m, n, i, ok, off => by
    cases h : reduceCell m y r acts i cl with
    | error e => simp [reduceCells, h] at ok
    | ok u =>
      simp only [reduceCells, h] at ok
      refine (cells_exist ok fun c hc => off c (List.mem_cons_of_mem _ hc)).trans
        (cell_keeps (fun s => s.placeExists q) (fun s t w put => ?_) h)
      refine PlaceFrame.put_exists_of_not_above put fun cover => ?_
      rcases off cl List.mem_cons_self with apart | same
      · rw [ReplayKeep.overlaps_of_covers cover] at apart
        cases apart
      · rw [same]
        exact Nat.le_refl _

private def operand (h : Option Held) : Option Owned :=
  match h with
  | some (.owned w) => some w
  | _ => none

/-- What a reduction with the copy of one more member `a` takes: the cell is
written as before, the member's copy is what the member leaves of the cell's
initial copy where it leaves `w` of what the reduction before leaves, and a
map's entry can hold `w`. -/
structure More (U : Owned → Prop) (r : StrandReach) (a : ActId) (before after : Store) (i : Nat) (cl : Cell)
    (w : Option Held) : Prop where
  lawful : cl.family.Lawful U
  write : ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access).defined before r.writeHolding = true
  link : cl.family.Leaves U cl.family.initialCopy (after.get? (cl.cell.redirectBy r.redirect))
    (before.get? (copyPlace a i)) w
  entry : before.selectsEntry (cl.cell.redirectBy r.redirect) = true → ∀ v, w = some (.owned v) →
    ∃ e, Sparse.pack (some v) = some e

theorem more_cell {U : Owned → Prop} {a : ActId} {i : Nat} {cl : Cell} {w : Option Held}
    (cell : m'.store.get? (cl.cell.redirectBy r.redirect) = m.store.get? (cl.cell.redirectBy r.redirect))
    (copies : ∀ b ∈ acts, m'.store.get? (copyPlace b i) = m.store.get? (copyPlace b i))
    (more : More U r a m'.store n.store i cl w) (ok : reduceCell m y r acts i cl = .ok n) :
    ∃ n', reduceCell m' y' r (acts ++ [a]) i cl = .ok n' ∧
      n'.store.get? (cl.cell.redirectBy r.redirect) = w := by
  obtain ⟨law, adm, link, entry⟩ := more
  obtain ⟨p, family⟩ := cl
  cases family with
  | op e op =>
    simp only [reduceCell] at ok
    split at ok
    · rename_i u held
      let vs := acts.filterMap fun b => operand (m.store.get? (copyPlace b i))
      have ok : (if vs.length != acts.length then .error "a member's copy holds no value"
          else lifecycleWrite (m.emit y (EvKind.access { kind := .read, place := p.redirectBy r.redirect } ::
            acts.map fun b => EvKind.access { kind := .read, place := copyPlace b i })) y r.writeHolding
            (p.redirectBy r.redirect) (.owned (vs.foldl op u))) = Except.ok n := ok
      split at ok
      · cases ok
      · rename_i count
        have left : n.store.get? (p.redirectBy r.redirect) = some (.owned (vs.foldl op u)) := write_held ok
        dsimp only at link left
        rw [left] at link
        obtain ⟨d, typed, copy, last⟩ := link
        have unit : op e d = d := law.2.2.2.2 d typed
        rw [unit] at copy
        have values : ((acts ++ [a]).filterMap fun b => operand (m'.store.get? (copyPlace b i))) = vs ++ [d] := by
          rw [List.filterMap_append]
          congr 1
          · exact WinFacts.filterMap_congr_mem _ fun b hb => by rw [copies b hb]
          · simp [copy, operand]
        have fold : (vs ++ [d]).foldl op u = op (vs.foldl op u) d := by
          rw [List.foldl_append]
          rfl
        have same : vs.length = acts.length := by simpa using count
        obtain ⟨n', step, now⟩ := written (m := m'.emit y' (EvKind.access
              { kind := .read, place := p.redirectBy r.redirect } ::
            (acts ++ [a]).map fun b => EvKind.access { kind := .read, place := copyPlace b i })) (y := y')
          (hs := r.writeHolding) (p := p.redirectBy r.redirect) (v := (vs ++ [d]).foldl op u)
          (by rw [FrameStep.emit_store]; exact adm)
          (by rw [FrameStep.emit_store, fold]; exact fun h => entry h _ last)
        refine ⟨n', ?_, now.trans (by rw [fold, last])⟩
        simp only [reduceCell]
        have held' : m'.store.get? (p.redirectBy r.redirect) = some (.owned u) := cell.trans held
        rw [held']
        change (if ((acts ++ [a]).filterMap fun b => operand (m'.store.get? (copyPlace b i))).length !=
            (acts ++ [a]).length then _
          else lifecycleWrite (m'.emit y' (EvKind.access { kind := .read, place := p.redirectBy r.redirect } ::
            (acts ++ [a]).map fun b => EvKind.access { kind := .read, place := copyPlace b i })) y' r.writeHolding
            (p.redirectBy r.redirect) (.owned (((acts ++ [a]).filterMap fun b =>
              operand (m'.store.get? (copyPlace b i))).foldl op u))) = .ok n'
        rw [values]
        exact (ite_eq_right (by simp [same])).trans step
    · cases ok
  | mark x =>
    have marks : ((acts ++ [a]).any fun b => (m'.store.get? (copyPlace b i)).isSome) =
        ((acts.any fun b => (m.store.get? (copyPlace b i)).isSome) || (m'.store.get? (copyPlace a i)).isSome) := by
      rw [List.any_append, any_like _ fun b hb => by rw [copies b hb]]
      simp
    have writes : w = some (.owned x) →
        ∃ n', lifecycleWrite (m'.emit y' ((acts ++ [a]).map fun b =>
            EvKind.access { kind := .read, place := copyPlace b i })) y'
            r.writeHolding (p.redirectBy r.redirect) (.owned x) = .ok n' ∧
          n'.store.get? (p.redirectBy r.redirect) = some (.owned x) := fun last =>
      written (by rw [FrameStep.emit_store]; exact adm) (by rw [FrameStep.emit_store]; exact fun h => entry h _ last)
    simp only [reduceCell] at ok ⊢
    rw [marks]
    rcases link with ⟨copy, last⟩ | ⟨copy, last⟩
    · obtain ⟨n', step, now⟩ := writes last
      exact ⟨n', (ite_eq_left (by rw [copy]; simp)).trans step, now.trans last.symm⟩
    · have none : (m'.store.get? (copyPlace a i)).isSome = false := by
        rw [copy]
        rfl
      rw [none, Bool.or_false]
      split at ok
      · rename_i test
        have left : n.store.get? (p.redirectBy r.redirect) = some (.owned x) := write_held ok
        obtain ⟨n', step, now⟩ := writes (last.trans left)
        exact ⟨n', (ite_eq_left test).trans step, now.trans (last.trans left).symm⟩
      · rename_i test
        cases ok
        refine ⟨_, ite_eq_right test, ?_⟩
        rw [FrameStep.emit_store]
        rw [FrameStep.emit_store] at last
        exact cell.trans last.symm

/-- The reductions of a site's cells succeed with the copies of one more member
where they did without, and leave in each cell what `More` tells. -/
theorem more_cells {a : ActId} {U : Cell → Owned → Prop} {w : Nat → Option Held} :
    ∀ {cells : List Cell} {m m' n : Machine P} {i : Nat},
      cells.Pairwise (fun c d => (c.cell.redirectBy r.redirect).overlaps (d.cell.redirectBy r.redirect) = false) →
      (∀ cl ∈ cells, ∀ b ∈ acts ++ [a], ∀ j, (cl.cell.redirectBy r.redirect).root ≠ (copyPlace b j).root) →
      (∀ cl ∈ cells, m'.store.get? (cl.cell.redirectBy r.redirect) = m.store.get? (cl.cell.redirectBy r.redirect)) →
      (∀ b ∈ acts, ∀ j, m'.store.get? (copyPlace b j) = m.store.get? (copyPlace b j)) →
      (∀ j cl, cells[j]? = some cl → More (U cl) r a m'.store n.store (i + j) cl (w (i + j))) →
      reduceCells m y r acts i cells = .ok n →
        ∃ n', reduceCells m' y' r (acts ++ [a]) i cells = .ok n' ∧
          ∀ j cl, cells[j]? = some cl → n'.store.get? (cl.cell.redirectBy r.redirect) = w (i + j)
  | [], _, m', _, _, _, _, _, _, _, _ => ⟨m', rfl, fun j cl h => by simp at h⟩
  | cl :: cells, m, m', n, i, pairs, roots, cell, copies, more, ok => by
    obtain ⟨apart, pairs⟩ := List.pairwise_cons.mp pairs
    cases first : reduceCell m y r acts i cl with
    | error e => simp [reduceCells, first] at ok
    | ok u =>
      simp only [reduceCells, first] at ok
      have alone : reduceCells m y r acts i [cl] = .ok u := by simp only [reduceCells, first]
      have end_ : u.store.get? (cl.cell.redirectBy r.redirect) = n.store.get? (cl.cell.redirectBy r.redirect) :=
        (cells_apart ok fun d hd => ReplayKeep.overlaps_symm (apart d hd)).1.2 _ (ov_covers_refl _)
      have here := more 0 cl rfl
      obtain ⟨u', step, now⟩ := more_cell (y' := y') (cell cl List.mem_cons_self) (fun b hb => copies b hb i)
        ⟨here.lawful, here.write, by rw [end_]; exact here.link, here.entry⟩ first
      have alone' : reduceCells m' y' r (acts ++ [a]) i [cl] = .ok u' := by simp only [reduceCells, step]
      have onCells : ∀ d ∈ cells, StorePut.Agrees m.store u.store (d.cell.redirectBy r.redirect) ∧
          StorePut.Agrees m'.store u'.store (d.cell.redirectBy r.redirect) := fun d hd =>
        ⟨cells_apart alone fun c hc => by rw [List.mem_singleton.mp hc]; exact apart d hd,
          cells_apart alone' fun c hc => by rw [List.mem_singleton.mp hc]; exact apart d hd⟩
      have onCopies : ∀ b ∈ acts ++ [a], ∀ j, StorePut.Agrees m.store u.store (copyPlace b j) ∧
          StorePut.Agrees m'.store u'.store (copyPlace b j) := fun b hb j =>
        ⟨cells_apart alone fun c hc => by
            rw [List.mem_singleton.mp hc]
            exact ov_overlaps_of_root (roots cl List.mem_cons_self b hb j),
          cells_apart alone' fun c hc => by
            rw [List.mem_singleton.mp hc]
            exact ov_overlaps_of_root (roots cl List.mem_cons_self b hb j)⟩
      have read : ∀ {s t : Store} {p : Place}, StorePut.Agrees s t p → t.get? p = s.get? p := fun h =>
        (h.1.2 _ (ov_covers_refl _)).symm
      obtain ⟨n', steps, held⟩ := more_cells (y' := y') pairs
        (fun d hd => roots d (List.mem_cons_of_mem _ hd))
        (fun d hd => by
          rw [read (onCells d hd).1, read (onCells d hd).2]
          exact cell d (List.mem_cons_of_mem _ hd))
        (fun b hb j => by
          have both := onCopies b (List.mem_append_left _ hb) j
          rw [read both.1, read both.2]
          exact copies b hb j)
        (fun j d hj => by
          have there := more (j + 1) d hj
          rw [show i + (j + 1) = i + 1 + j by omega] at there
          have same := (onCells d (List.mem_of_getElem? hj)).2
          refine ⟨there.lawful, ?_, ?_, fun h => there.entry (same.2.trans h)⟩
          · have adm := there.write
            simp only [Access.defined, same.1.1] at adm ⊢
            exact adm
          · rw [read (onCopies a (List.mem_append_right _ List.mem_cons_self) _).2]
            exact there.link) ok
      refine ⟨n', by simp only [reduceCells, step, steps], fun j d hj => ?_⟩
      cases j with
      | zero =>
        obtain rfl : cl = d := Option.some.inj hj
        exact (read (cells_apart steps fun d hd => ReplayKeep.overlaps_symm (apart d hd))).trans now
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact held j d hj

end Kernel.SerialJoins

namespace Kernel.SerialReturn

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin SerialMemberRuns SerialMemberRebuilt

section idle
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {n : Machine P} {b : MemberSite P} {z s : StrandId} {k : MemberKey} {t st : Strand P}

/-! ## A member that has taken no step -/

/-- A member that still has its launch's record stands at its launch. -/
theorem idle_position (facts : MemberFacts c env J V den T n) (live : n.ended = none) (occ : b.Occurs c env n)
    (starts : b.Starts z k) (look : b.start.strand? z = some t) (now : n.strand? z = some t) :
    t.completed = false ∧ MemberPosition c env n z k t b.start b.start := by
  have before := occ.1
  have step : stepAt c env b.before (.strand b.starter.id) = some b.start := occ.2.2.2.2.2.2.2.1
  have rest := occ.2.2.2.2.2.2.2.2
  have begun := before.tail step
  have at' : ∀ {u}, Reaches c env (Machine.start c) u → Reaches c env u n → MemberFacts c env J V den T u :=
    fun reach path => memberFactsRestrict C P Q c env J V den T n facts _ ⟨reach, path⟩
  obtain ⟨_, births, _⟩ := memberBirths C P Q c env J V den T b.before b.start (.strand b.starter.id)
    (at' before (.step _ _ _ _ step rest)) (at' begun rest)
    (Lineage.openOfReaches (.step _ _ _ _ step rest) live) (Lineage.openOfReaches rest live) step
  obtain ⟨_, t', active, pos⟩ := births z k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1 starts.2.2.1
  obtain rfl : t = t' := Option.some.inj (look.symm.trans pos.strand)
  have moves : ∀ (u w : Machine P) (src : StepSource), Reaches c env (Machine.start c) u →
      stepAt c env u src = some w → Reaches c env w n →
      ((z, k) ∈ u.members ∧ ∃ x, u.strand? z = some x ∧ t.steps ≤ x.steps ∧
        (x.steps = t.steps → x = t ∧ MemberPosition c env u z k t b.start b.start)) →
      ((z, k) ∈ w.members ∧ ∃ x, w.strand? z = some x ∧ t.steps ≤ x.steps ∧
        (x.steps = t.steps → x = t ∧ MemberPosition c env w z k t b.start b.start)) := by
    rintro u w src reach move after ⟨mem, x, lookU, le, same⟩
    have live₁ : w.ended = none := Lineage.openOfReaches after live
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    refine ⟨(FrameStep.stepAt_rel inv move).members _ mem, ?_⟩
    by_cases own : StepSource.strand z = src
    · subst own
      obtain ⟨X, lookW, _⟩ := StrandSteps.stepCount reach move lookU
      have one := (SerialJoins.own_counted inv move lookU lookW).2.2.resolve_left fun h => h live₁
      exact ⟨X, lookW, by omega, fun eq => absurd eq (by omega)⟩
    · obtain ⟨lookW, keep⟩ := memberOtherSteps C P Q c env J V den T u w src
        (at' reach (.step _ _ _ src move after)) (at' (reach.tail move) after)
        (Lineage.openOfReaches (.step _ _ _ src move after) live) live₁ move z k x mem starts.2.2.1 own lookU
      refine ⟨x, lookW, le, fun eq => ?_⟩
      obtain ⟨rfl, there⟩ := same eq
      exact ⟨rfl, keep _ _ there⟩
  have kept : (z, k) ∈ n.members ∧ ∃ x, n.strand? z = some x ∧ t.steps ≤ x.steps ∧
      (x.steps = t.steps → x = t ∧ MemberPosition c env n z k t b.start b.start) :=
    SerialJoins.along (last := n)
      (I := fun u => (z, k) ∈ u.members ∧ ∃ x, u.strand? z = some x ∧ t.steps ≤ x.steps ∧
        (x.steps = t.steps → x = t ∧ MemberPosition c env u z k t b.start b.start)) moves rest begun
      ⟨starts.2.2.2.2.2.2, t, look, Nat.le_refl _, fun _ => ⟨rfl, pos⟩⟩ (.refl _)
  obtain ⟨_, x, look', _, done⟩ := kept
  obtain rfl : t = x := Option.some.inj (now.symm.trans look')
  exact ⟨active, (done rfl).2⟩

/-! ## What the cells of a waiting strand take -/

/-- A cell a waiting strand reduces is of a lawful family, may be written, and
where it is a map's entry takes each value of its type. -/
theorem target_facts (facts : MemberFacts c env J V den T n) (live : n.ended = none) (look : n.strand? s = some st)
    {ids : List StrandId} {cells : List Cell} {next : P} (mode : st.mode = .joining ids cells next) {cl : Cell}
    (hc : cl ∈ cells) :
    cl.family.Lawful (T cl.cell) ∧ (∀ v, cl.family = .mark v → T cl.cell v) ∧
      ({ kind := .write, place := st.reached cl.cell } : Access).admitted st.writes = true ∧
      (n.store.selectsEntry (st.reached cl.cell) = true → ∀ v, T cl.cell v →
        ∃ e, Sparse.pack (some v) = some e) := by
  rcases (SerialJoins.source facts live s st look ids cells next mode).2 with
    ⟨none, _⟩ | ⟨b, occ, id, rfl, rfl, frames, reach⟩
  · rw [none] at hc
    cases hc
  · obtain ⟨law, _, entry⟩ : cl.family.Lawful (T cl.cell) ∧
        cl.family.Holds (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) ∧
        cl.EntryTypeAtJoin c env n b.starter b.cells b.next (T cl.cell) := by
      obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := occ
      exact facts.lawful _ _ _ _ _ _ _ _ _ _ ⟨pre, .step _ _ _ (.strand b.starter.id) step rest⟩
        (List.mem_of_find?_eq_some current) run pending stack row hc
    obtain ⟨marks, writes⟩ := (facts.sites b occ).1.2 cl hc
    refine ⟨law, fun v eq => ?_, ?_, fun sel v typed =>
      entry n st ids ⟨facts.reached, .refl _⟩ (by rw [id, ReplaySteps.foundId look]; exact look) frames reach mode sel
        v typed⟩
    · rw [eq] at marks
      exact marks.1
    · have admit := (Bool.and_eq_true_iff.mp (writes
        { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
        (by unfold Cell.reductionAccesses; dsimp only; cases cl.family <;> simp)).2.1).2
      unfold Strand.reached Strand.writes
      rw [reach]
      exact admit

/-- What a member leaves of a value of the cell's type is one, or none for a
mark. -/
theorem leaves_typed {f : Family} {U : Owned → Prop} {h copy w : Option Held} (law : f.Lawful U)
    (mark : ∀ v, f = .mark v → U v) (was : f.Starts U h ∧ (h = none ∨ ∃ v, h = some (.owned v) ∧ U v))
    (link : f.Leaves U f.initialCopy h copy w) :
    f.Starts U w ∧ (w = none ∨ ∃ v, w = some (.owned v) ∧ U v) := by
  cases f with
  | op e op =>
    rcases was with ⟨typed, _⟩
    cases h with
    | none => exact link.elim
    | some held =>
      cases held with
      | owned u =>
        obtain ⟨d, hd, _, eq⟩ := link
        have good : U (op u d) := law.2.1 u d typed hd
        rw [eq]
        exact ⟨good, .inr ⟨_, rfl, good⟩⟩
      | _ => exact link.elim
  | mark v =>
    refine ⟨trivial, ?_⟩
    rcases link with ⟨_, eq⟩ | ⟨_, eq⟩
    · exact .inr ⟨v, eq, mark v rfl⟩
    · rw [eq]
      exact was.2

/-- The first member that has not completed completes: the members before it are
one more, and those after it are left. -/
theorem split_over {f g : StrandId → Option (Strand P)} {x x' : Strand P} {later : List (Strand P)}
    (named : ∀ s w, f s = some w → w.id = s) (was : f z = some x) (live : x.completed = false)
    (now : g z = some x') (over : x'.completed = true) (active : ∀ w ∈ later, w.completed = false) :
    ∀ {ids : List StrandId}, ids.Nodup → (∀ s ∈ ids, s ≠ z → g s = f s) →
      (ids.filterMap f).dropWhile (·.completed) = x :: later →
      (ids.filterMap g).takeWhile (·.completed) = (ids.filterMap f).takeWhile (·.completed) ++ [x'] ∧
        (ids.filterMap g).dropWhile (·.completed) = later
  | [], _, _, h => by simp at h
  | s :: ids, nodup, same, h => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have onward : ∀ t ∈ ids, t ≠ z → g t = f t := fun t ht => same t (List.mem_cons_of_mem _ ht)
    by_cases here : s = z
    · subst here
      have tail : ids.filterMap g = ids.filterMap f :=
        WinFacts.filterMap_congr_mem _ fun t ht => onward t ht fun e => fresh (e ▸ ht)
      rw [List.filterMap_cons_some was] at h ⊢
      rw [List.filterMap_cons_some now, tail]
      simp only [List.dropWhile_cons, live, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
      simp only [List.takeWhile_cons, List.dropWhile_cons, live, over, Bool.false_eq_true, ↓reduceIte, h]
      cases later with
      | nil => simp
      | cons w later => simp [active w List.mem_cons_self]
    · have ih := split_over named was live now over active rest onward
      have eq := same s List.mem_cons_self here
      cases found : f s with
      | none =>
        rw [List.filterMap_cons_none found] at h ⊢
        rw [List.filterMap_cons_none (eq.trans found)]
        exact ih h
      | some w =>
        rw [List.filterMap_cons_some found] at h ⊢
        rw [List.filterMap_cons_some (eq.trans found)]
        cases done : w.completed with
        | true =>
          simp only [List.dropWhile_cons, done, ↓reduceIte] at h
          simp only [List.takeWhile_cons, List.dropWhile_cons, done, ↓reduceIte]
          obtain ⟨before, after⟩ := ih h
          exact ⟨congrArg (w :: ·) before, after⟩
        | false =>
          exfalso
          simp only [List.dropWhile_cons, done, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
          exact here ((named s w found).symm.trans ((congrArg Strand.id h.1).trans (named z x was)))

end idle

/-! ## The member's last step -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n m' n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x x' st : Strand P}
  {later : List (Strand P)} {k : MemberKey} {a₁ v₁ a v q : Machine P} {log : List Access}

/-- A step of the running member that completes it: it held its first
activation alone and leaves the activations as they were, and the run from the
launch completes too. -/
structure Completes (c : C) (env : Env) (J : Judges Q) (T : Place → Owned → Prop) (L : Nat)
    (m n m' n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x x' st : Strand P)
    (later : List (Strand P)) (k : MemberKey) (a₁ v₁ a v : Machine P) (log : List Access) : Prop
    extends Moved c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log where
  over : x'.completed = true
  held : x.activations = [(x.id, 0)]
  gone : x'.activations = []
  acts : ∀ act, act ∈ n'.store.acts ↔ act ∈ n.store.acts
  alone : ∀ act, act ∈ v₁.store.acts ↔ act ∈ o.varied.store.acts
  ran : ∃ t, a₁.strand? x.id = some t ∧ t.completed = true

/-- What the cells hold in a store, by their number. -/
def cellValues (o : LevelSite P) (s : Store) (i : Nat) : Option Held :=
  (o.site.cells[i]?).bind fun cl => s.get? (o.site.starter.reached cl.cell)

namespace Completes
variable (S : Completes c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
include S

theorem occurs : o.site.Occurs c (env.below (L + 1)) n' := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path⟩ := S.run.site.launch
  exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path.tail S.step'⟩

theorem after {w : Strand P} (hw : w ∈ later) :
    w.id ≠ x.id ∧ w.id ∈ o.ids ∧ n.strand? w.id = some w ∧ n'.strand? w.id = some w := by
  obtain ⟨listed, look⟩ := split_mem (o := o) (n := n) (x := w)
    (.inr (by rw [S.first]; exact List.mem_cons_of_mem _ hw))
  have apart : (o.ids.filterMap n.strand?).Pairwise fun a b => a.id ≠ b.id :=
    List.Pairwise.filterMap n.strand? (fun a b r v hv w hw => by
      rw [Lineage.foundId hv, Lineage.foundId hw]
      exact r) (ids_nodup S.run)
  have dropped := apart.sublist (List.dropWhile_sublist (·.completed))
  have eqs := S.first
  rw [split_eq] at eqs
  have cut : (o.ids.filterMap n.strand?).dropWhile (·.completed) = x :: later := eqs
  rw [cut] at dropped
  have ne := Ne.symm ((List.pairwise_cons.mp dropped).1 w hw)
  exact ⟨ne, listed, look, (S.strand_same ne).trans look⟩

/-- A member after the running one stands at its launch. -/
theorem waits {w : Strand P} (hw : w ∈ later) : ∃ kw, o.site.Starts w.id kw ∧ w.completed = false ∧
    MemberPosition c (env.below (L + 1)) n' w.id kw w o.site.start o.site.start := by
  obtain ⟨_, listed, _, now⟩ := S.after hw
  obtain ⟨kw, starts⟩ := (S.run.site.children _).mp listed
  obtain ⟨_, _, facts⟩ := S.run.stage.all n' S.reach'
  exact ⟨kw, starts, idle_position facts S.live' S.occurs starts
    ((S.run.site.running x later S.first).1 w hw) now⟩

theorem split' : (o.split n').1 = (o.split n).1 ++ [x'] ∧ (o.split n').2 = later := by
  have first := S.first
  rw [split_eq] at first
  rw [split_eq, split_eq]
  exact split_over (z := x.id) (fun s w look => Lineage.foundId look) S.run.look S.run.live S.now S.over
    (fun w hw => by
      obtain ⟨_, _, active, _⟩ := S.waits hw
      exact active) (ids_nodup S.run) (fun s _ ne => S.strand_same ne) first

theorem ends' : ended o n' = ended o n ++ [(x.id, 0)] := by
  unfold ended
  rw [S.split'.1, List.map_append, List.map_singleton, S.id']

theorem ended_off {act : ActId} (h : act ∈ ended o n') : ∃ z ∈ o.ids, act = (z, 0) := by
  rw [S.ends'] at h
  rcases List.mem_append.mp h with old | new
  · exact ended_mem old
  · exact ⟨x.id, S.run.listed, List.mem_singleton.mp new⟩

theorem cell_away {cl : Cell} (hc : cl ∈ o.site.cells) {act : ActId} (h : act ∈ ended o n') (name : String) :
    (o.site.starter.reached cl.cell).root ≠ .binding act name := by
  intro root
  obtain ⟨z, hz, rfl⟩ := S.ended_off h
  exact cell_off S.run hc root hz (Lineage.self _)

/-- The member had no other activation than its first, and leaves none. -/
theorem held_none {act : ActId} (own : x.id <+: act.1) (ne : act ≠ (x.id, 0)) (name : String) :
    act ∉ n.store.acts ∧ act ∉ n'.store.acts ∧ n'.store.root? (.binding act name) = none ∧
      v₁.store.root? (.binding act name) = none := by
  have off : act ∉ n.store.acts := fun there => by
    have mem := held_own S.run there own
    rw [S.held] at mem
    exact ne (List.mem_singleton.mp mem)
  have none_ : ∀ {s : Store}, FrameStep.Bound s → act ∉ s.acts → s.root? (.binding act name) = none := by
    intro s bound no
    cases found : s.root? (.binding act name) with
    | none => rfl
    | some _ => exact absurd (bound act name (by rw [found]; rfl)) no
  obtain ⟨_, _, _, _, legal, _, _, path, _⟩ := S.run.site.running x later S.first
  have bound : FrameStep.Bound v₁.store :=
    (inv_along (path.trans (one_on S.runs.goes).2) (copies_inv S.run.site.launch S.run.starts legal)).bound
  have off' := fun h => off ((S.acts act).mp h)
  exact ⟨off, off', none_ (FrameStep.inv_reaches S.reach' (FrameStep.inv_start c)).bound off',
    none_ bound fun h => off ((own_acts S.run own).mpr ((S.alone act).mp h))⟩

/-- The member's copies hold after the step what the run from the launch
leaves in them. -/
theorem copy_left (i : Nat) : PlaceAgrees n'.store a₁.store (copyPlace (x.id, 0) i) := by
  refine PlaceFrame.observe_agrees _ _ _ fun p cover => ?_
  have root : p.root = .binding (x.id, 0) (copyName i) := (ov_covers_iff.mp cover).1
  by_cases hit : ∃ e ∈ stepEvents o.actual a₁, ∃ y, e.kind = .access y ∧ y.writes = true ∧
      y.place.covers p = true
  · obtain ⟨e, he, y, kind, _, above⟩ := hit
    exact observe_under ((S.matched he).2.2.1 e he y kind) above
  have away : ∀ e ∈ stepEvents o.actual a₁, ∀ y, e.kind = .access y → y.writes = true →
      y.place.covers p = false := by
    intro e he y kind writes
    cases above : y.place.covers p with
    | false => rfl
    | true => exact absurd ⟨e, he, y, kind, writes, above⟩ hit
  have one : n.store.observe p = n'.store.observe p :=
    observes S.run S.step S.runs.matched (fun act _ _ => (S.acts act).symm) (S.binding_kept root) away
  have two : n.store.observe p = o.actual.store.observe p :=
    observe_under (own_agrees S.run (a := (x.id, 0)) (Lineage.self _) (copyName i)) cover
  have three : o.actual.store.observe p = a₁.store.observe p := by
    rcases S.runs.goes.matched with ⟨_, eq, _⟩ | ⟨_, move, _⟩
    · rw [eq]
    · have occ := S.run.site.launch
      have begun := occ.1.tail (s := .strand o.site.starter.id) occ.2.2.2.2.2.2.2.1
      have valid := PlaceFrame.alone_valid (PlaceFrame.reached begun) S.run.position.alone
      refine (PlaceFrame.step valid (src := .strand x.id)
        (show stepAt c (env.below (L + 1)).solo o.actual (.strand x.id) = some a₁ from move)).observes away
        fun act _ _ => ?_
      rw [← S.run.twin.acts, ← S.runs.once.acts]
      exact (S.alone act).symm
  exact one.symm.trans (two.trans three)

/-- What the member leaves of a cell: of what the reductions before it leave
there, what the run `varied` holds in its copy. -/
theorem link (red : o.reduced n = some q) {i : Nat} {cl : Cell} (hi : o.site.cells[i]? = some cl) :
    cl.family.Leaves (T cl.cell) cl.family.initialCopy (q.store.get? (o.site.starter.reached cl.cell))
        (n'.store.get? (copyPlace (x.id, 0) i)) (v₁.store.get? (copyPlace (x.id, 0) i)) ∧
      cl.family.Starts (T cl.cell) (q.store.get? (o.site.starter.reached cl.cell)) ∧
      (q.store.get? (o.site.starter.reached cl.cell) = none ∨
        ∃ w, q.store.get? (o.site.starter.reached cl.cell) = some (.owned w) ∧ T cl.cell w) := by
  obtain ⟨_, _, copies, r, legal, red', hold, alone, _⟩ := S.run.site.running x later S.first
  obtain rfl : q = r := Option.some.inj (red.symm.trans red')
  obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
  have occ := S.run.site.launch
  have starts := S.run.starts
  obtain ⟨init, own, pairs⟩ := (facts.sites o.site occ).2 x.id k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨moveA, moveV⟩ := one_on S.runs.goes
  obtain ⟨_, w, path, strand, _, _, _, _, _, _, leaves⟩ :=
    pairs o.site.start.store copies own legal a₁ (S.run.position.alone.trans moveA)
  obtain ⟨⟨t, look, ok⟩, _⟩ := born occ starts
  have eq : w = v₁ := solo_one (member_nonroot starts) (copies_inv occ starts legal) look ok path
    (alone.trans moveV) (strand.trans S.runs.once.strand.symm)
  obtain ⟨t', look', over⟩ := S.ran
  have left : cl.family.Leaves (T cl.cell) (o.site.start.store.get? (copyPlace (x.id, 0) i))
      (copies.get? (copyPlace (x.id, 0) i)) (a₁.store.get? (copyPlace (x.id, 0) i))
      (w.store.get? (copyPlace (x.id, 0) i)) := leaves t' look' over i cl hi
  have typed : cl.family.Starts (T cl.cell) (copies.get? (copyPlace (x.id, 0) i)) ∧
      (copies.get? (copyPlace (x.id, 0) i) = none ∨
        ∃ w, copies.get? (copyPlace (x.id, 0) i) = some (.owned w) ∧ T cl.cell w) := legal.2 i cl hi
  rw [hold i cl hi] at typed left
  rw [init i cl hi, eq, ← (S.copy_left i).2 _ (ov_covers_refl _)] at left
  exact ⟨left, typed⟩

theorem redirected (cl : Cell) : cl.cell.redirectBy st.reach.redirect = o.site.starter.reached cl.cell := by
  rw [S.run.known.redirect]
  rfl

theorem apart_or {cl d : Cell} (hc : cl ∈ o.site.cells) (hd : d ∈ o.site.cells) :
    (o.site.starter.reached cl.cell).overlaps (o.site.starter.reached d.cell) = false ∨
      o.site.starter.reached cl.cell = o.site.starter.reached d.cell := by
  rcases JoinStorage.pairwise_mem _ (near S.run).apart cl d hc hd with rfl | one | two
  · exact .inr rfl
  · exact .inl one
  · exact .inl (ReplayKeep.overlaps_symm two)

theorem cell_there {cl : Cell} (hc : cl ∈ o.site.cells) :
    n'.store.placeExists (o.site.starter.reached cl.cell) = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨_, _, _, q, _, red, _, _, _, _, puts⟩ := S.run.site.running x later S.first
  obtain ⟨_, put⟩ := Option.isSome_iff_exists.mp (puts i cl hi)
  have live := exists_of_put (cell_root S.run red hc) put
  obtain ⟨st', p, look, cells, rfl⟩ := reduced_some.mp red
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  have drop := (dropped_agrees p (acts := ended o n) (p := o.site.starter.reached cl.cell) fun act ha name =>
    S.cell_away hc (by rw [S.ends']; exact List.mem_append_left _ ha) name).1.1
  have red' := SerialJoins.cells_exist (q := o.site.starter.reached cl.cell) cells fun d hd => by
    rw [S.redirected]
    exact S.apart_or hd hc
  have same := ((alike S.run S.mem S.first S.step S.runs.matched).cell cl hc).1.1
  rw [S.redirected] at same
  exact same.symm.trans (red'.symm.trans (drop.trans live))

/-- The reductions with the member's copies leave in each cell what the run
`varied` left in its copy. -/
theorem reduced' : ∃ p, reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p ∧
    o.reduced n' = some (p.dropActivations (ended o n')) ∧ ∀ i cl, o.site.cells[i]? = some cl →
      (p.dropActivations (ended o n')).store.get? (o.site.starter.reached cl.cell) =
          v₁.store.get? (copyPlace (x.id, 0) i) ∧
        (p.dropActivations (ended o n')).store.placeExists (o.site.starter.reached cl.cell) = true ∧
        cl.family.Starts (T cl.cell) (v₁.store.get? (copyPlace (x.id, 0) i)) ∧
        (v₁.store.get? (copyPlace (x.id, 0) i) = none ∨
          ∃ w, v₁.store.get? (copyPlace (x.id, 0) i) = some (.owned w) ∧ T cl.cell w) := by
  obtain ⟨q, red, _⟩ := lowered S.between S.mem S.first
  obtain ⟨st', u, look, cells, eq⟩ := reduced_some.mp red
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  have away : ∀ cl ∈ o.site.cells, ∀ b ∈ ended o n ++ [(x.id, 0)], ∀ j,
      (cl.cell.redirectBy st.reach.redirect).root ≠ (copyPlace b j).root := by
    intro cl hc b hb j root
    rw [S.redirected] at root
    exact S.cell_away hc (by rw [S.ends']; exact hb) _ root
  obtain ⟨u', cells', same⟩ := SerialJoins.like_cells (y' := st.id)
    (fun cl hc b hb j => away cl hc b (List.mem_append_left _ hb) j) (fun _ h => h)
    (alike S.run S.mem S.first S.step S.runs.matched) cells
  obtain ⟨_, _, facts⟩ := S.run.stage.all n' S.reach'
  have typed : ∀ i cl, o.site.cells[i]? = some cl →
      cl.family.Starts (T cl.cell) (v₁.store.get? (copyPlace (x.id, 0) i)) ∧
        (v₁.store.get? (copyPlace (x.id, 0) i) = none ∨
          ∃ w, v₁.store.get? (copyPlace (x.id, 0) i) = some (.owned w) ∧ T cl.cell w) := by
    intro i cl hi
    obtain ⟨law, mark, _⟩ := target_facts facts S.live' S.starter' S.run.waiter.mode (List.mem_of_getElem? hi)
    obtain ⟨leaves, was⟩ := S.link red hi
    exact leaves_typed law mark was leaves
  have more : ∀ i cl, o.site.cells[i]? = some cl → SerialJoins.More (T cl.cell) st.reach (x.id, 0) n'.store
      u'.store (0 + i) cl (v₁.store.get? (copyPlace (x.id, 0) (0 + i))) := by
    intro i cl hi
    rw [Nat.zero_add]
    have hc := List.mem_of_getElem? hi
    obtain ⟨law, _, admit, entry⟩ := target_facts facts S.live' S.starter' S.run.waiter.mode hc
    refine ⟨law, ?_, ?_, fun sel w eq => ?_⟩
    · refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩, admit⟩
      show n'.store.placeExists (cl.cell.redirectBy st.reach.redirect) = true
      rw [S.redirected]
      exact S.cell_there hc
    · have now := (same.cell cl hc).1.2 _ (ov_covers_refl _)
      have drop := (dropped_agrees u (acts := ended o n) (p := o.site.starter.reached cl.cell) fun act ha name =>
        S.cell_away hc (by rw [S.ends']; exact List.mem_append_left _ ha) name).1.2 _ (ov_covers_refl _)
      have leaves := (S.link red hi).1
      rw [eq, drop, ← S.redirected, now] at leaves
      exact leaves
    · refine entry sel w ?_
      rcases (typed i cl hi).2 with none_ | ⟨w', eq', good⟩
      · rw [none_] at eq
        cases eq
      · rw [eq'] at eq
        cases eq
        exact good
  obtain ⟨p, joined, values⟩ := SerialJoins.more_cells (y' := st.id) (a := (x.id, 0)) (U := fun cl => T cl.cell)
    (w := fun i => v₁.store.get? (copyPlace (x.id, 0) i))
    ((near S.run).apart.imp fun {b d} apart => by rw [S.redirected, S.redirected]; exact apart) away
    (fun _ _ => rfl) (fun _ _ _ => rfl) more cells'
  rw [← S.ends'] at joined
  refine ⟨p, joined, reduced_some.mpr ⟨st, p, S.starter', joined, rfl⟩, fun i cl hi => ?_⟩
  have hc := List.mem_of_getElem? hi
  have drop := (dropped_agrees p (acts := ended o n') (p := o.site.starter.reached cl.cell) fun act ha name =>
    S.cell_away hc ha name).1
  refine ⟨?_, ?_, typed i cl hi⟩
  · rw [← drop.2 _ (ov_covers_refl _), ← S.redirected]
    have value := values i cl hi
    rw [Nat.zero_add] at value
    exact value
  · refine drop.1.symm.trans (Eq.trans ?_ (S.cell_there hc))
    exact SerialJoins.cells_exist joined fun d hd => by
      rw [S.redirected]
      exact S.apart_or hd hc

end Completes

end

end Kernel.SerialReturn
