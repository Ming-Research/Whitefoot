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
      obtain ⟨n', steps, held⟩ := more_cells (m := u) (m' := u') pairs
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
      rw [eq, ← drop, ← S.redirected, now] at leaves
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

/-! ## The site after the step -/

/-- The site stays open where the next member, if there is one, starts from
copies that hold what the cells do. -/
theorem open_next {b w : Machine P} (red' : o.reduced n' = some q)
    (values : ∀ (i : Nat) (cl : Cell), o.site.cells[i]? = some cl →
      q.store.placeExists (o.site.starter.reached cl.cell) = true ∧
        cl.family.Starts (T cl.cell) (q.store.get? (o.site.starter.reached cl.cell)) ∧
        (q.store.get? (o.site.starter.reached cl.cell) = none ∨
          ∃ w, q.store.get? (o.site.starter.reached cl.cell) = some (.owned w) ∧ T cl.cell w))
    (next : ∀ z l, later = z :: l → b = o.site.start ∧ w = { o.site.start with
      store := Segments.copyStore o.site.start.store z.id (cellValues o q.store) o.site.cells.length }) :
    (went o b w).OpenAt c env T L n' := by
  obtain ⟨st', look, idle, mode, frames⟩ := S.run.site.waiting
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  refine ⟨by rw [← S.run.starts.1]; exact S.run.level, ⟨S.occurs, ⟨st, S.starter', idle, mode, frames⟩,
    S.run.site.children, ⟨S.run.site.ordered.1, fun z hz => ?_⟩, ?_⟩⟩
  · by_cases here : z = x.id
    · exact ⟨x', here ▸ S.now⟩
    · obtain ⟨w, look⟩ := S.run.site.ordered.2 z hz
      exact ⟨w, (S.strand_same here).trans look⟩
  · intro z l first'
    have eq : later = z :: l := S.split'.2.symm.trans first'
    obtain ⟨rfl, rfl⟩ := next z l eq
    have inside : ∀ w ∈ z :: l, w ∈ later := fun w hw => by rw [eq]; exact hw
    obtain ⟨kz, starts, _, pos⟩ := S.waits (inside z List.mem_cons_self)
    have copy : ∀ i cl, o.site.cells[i]? = some cl →
        (Segments.copyStore o.site.start.store z.id (cellValues o q.store) o.site.cells.length).get?
          (copyPlace (z.id, 0) i) = q.store.get? (o.site.starter.reached cl.cell) := by
      intro i cl hi
      refine (Segments.copyStore_get_copy (List.getElem?_eq_some_iff.mp hi).1).trans ?_
      simp [cellValues, hi]
    refine ⟨fun w hw => (S.run.site.running x later S.first).1 w (inside w (List.mem_cons_of_mem _ hw)),
      ⟨kz, starts, pos⟩, _, q, ⟨.inr ⟨cellValues o q.store, rfl⟩, fun i cl hi => ?_⟩, red', copy, .refl _, rfl,
      rfl, fun i cl hi => ?_⟩
    · have typed := (values i cl hi).2
      rw [← copy i cl hi] at typed
      exact typed
    · have there := put_held (t := q.store) (values i cl hi).1 rfl
      rw [← copy i cl hi] at there
      exact there

/-- A root of the member after the running one that is not a copy is not one of
the running member's or of those before it. -/
theorem next_own {z : Strand P} (hz : z ∈ later) {act : ActId} {name : String}
    (own : SerialSites.ownRoot z (.binding act name) = true) :
    z.id <+: act.1 ∧ act ∉ ended o n' ∧ ¬ x.id <+: act.1 := by
  obtain ⟨ne, listed, look, _⟩ := S.after hz
  have under := S.run.known.own _ listed _ look act (List.contains_iff_mem.mp own)
  have only : ∀ y ∈ o.ids, y <+: act.1 → y = z.id := by
    intro y hy pre
    obtain ⟨i, e⟩ := S.run.waiter.members _ hy
    obtain ⟨j, e'⟩ := S.run.waiter.members _ listed
    exact Lineage.equal (Lineage.shorter pre under (by rw [e, e']; simp)) (by rw [e, e']; simp)
  refine ⟨under, fun over => ?_, fun pre => ne (only x.id S.run.listed pre).symm⟩
  unfold ended at over
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp over
  obtain ⟨listed', look'⟩ := split_mem (o := o) (n := n') (x := y) (.inl hy)
  have same := only y.id listed' (Lineage.self _)
  rw [same, (S.after hz).2.2.2] at look'
  obtain rfl := Option.some.inj look'
  obtain ⟨_, _, active, _⟩ := S.waits hz
  rw [split_eq] at hy
  have done : z.completed = true := List.all_eq_true.mp List.all_takeWhile z hy
  rw [active] at done
  cases done

variable {b w p : Machine P}

omit [Code C P] S in
/-- A root that is no copy, cell or root of the next member holds in the site
put back what the reductions leave there. -/
theorem placed_plain {r : Root} {s : Store} (copy : copyRoot o r = false)
    (own : ∀ z ∈ later, SerialSites.ownRoot z r = false)
    (cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).root ≠ r) :
    (placed (went o b w) s later).root? r = s.root? r := by
  cases rest : later with
  | nil => rfl
  | cons z l =>
    show ((went o b w).inPlace z s).root? r = _
    have copy' : copyRoot (went o b w) r = false := copy
    rw [inPlace_root, copy', own z (by rw [rest]; exact List.mem_cons_self)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine fold_other (fun _ c hc => putAt_other _ _ fun eq => ?_) s
    obtain ⟨j, hj, eq'⟩ := ReplayPlaces.mem_numbered.mp hc
    rw [eq'] at eq
    exact cells _ (List.getElem_mem hj) eq.symm

/-- What the reductions leave at a root no cell is in: nothing at the first
activations of the members that completed, and what the machine holds
elsewhere. -/
theorem reduced_root (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p) {r : Root}
    (cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).root ≠ r)
    (none_ : (∃ act ∈ ended o n', ∃ name, r = .binding act name) ∨ n'.store.root? r = none) :
    (p.dropActivations (ended o n')).store.root? r = none := by
  by_cases over : ∃ act ∈ ended o n', ∃ name, r = .binding act name
  · obtain ⟨act, ha, name, rfl⟩ := over
    exact SerialJoins.dropped_gone ha
  · rw [SerialJoins.dropped_other fun act ha name eq => over ⟨act, ha, name, eq⟩,
      (SerialJoins.changed_cells joined).roots r fun ⟨cl, hc, eq⟩ =>
        cells cl hc (by rw [← S.redirected]; exact eq.symm)]
    exact none_.resolve_left over

/-- A place off the cells, the copies and the bindings of the members that
completed shows in the site put back what it does in the machine. -/
theorem placed_observe (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p)
    (next : ∀ z l, later = z :: l → w = { o.site.start with
      store := Segments.copyStore o.site.start.store z.id
        (cellValues o (p.dropActivations (ended o n')).store) o.site.cells.length })
    {d : Place} (copy : copyRoot o d.root = false)
    (gone : ∀ act ∈ ended o n', ∀ name, d.root ≠ .binding act name)
    (off : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).covers d = false) :
    (placed (went o b w) (p.dropActivations (ended o n')).store later).observe d = n'.store.observe d := by
  have quiet : (p.dropActivations (ended o n')).store.observe d = n'.store.observe d := by
    refine (PlaceFrame.agrees_observe (dropped_agrees p gone).1).symm.trans (SerialJoins.kept_cells joined ?_)
    intro cl hc
    rw [S.redirected]
    exact off cl hc
  cases rest : later with
  | nil => exact quiet
  | cons z l =>
    have hz : z ∈ later := by rw [rest]; exact List.mem_cons_self
    have copy' : copyRoot (went o b w) d.root = false := copy
    show ((went o b w).inPlace z (p.dropActivations (ended o n')).store).observe d = _
    cases own : SerialSites.ownRoot z d.root with
    | false =>
      have fill : (filled (went o b w) z (p.dropActivations (ended o n')).store).observe d =
          (p.dropActivations (ended o n')).store.observe d :=
        fold_observe (to := fun c : Nat × Cell => o.site.starter.reached c.2.cell)
          (v := fun c : Nat × Cell => w.store.get? (copyPlace (z.id, 0) c.1)) _ _ fun c hc => by
            obtain ⟨j, hj, eq⟩ := ReplayPlaces.mem_numbered.mp hc
            rw [eq]
            exact off _ (List.getElem_mem hj)
      refine (ReplayEdits.observe_of_root ?_ (exists_like fun _ _ _ => ?_)).trans (fill.trans quiet)
      · rw [inPlace_root, copy', own]
        simp
      · rw [inPlace_acts, filled_acts]
    | true =>
      obtain ⟨act, name, root⟩ : ∃ act name, d.root = .binding act name := by
        cases root : d.root with
        | binding act name => exact ⟨act, name, rfl⟩
        | _ =>
          rw [root] at own
          cases own
      have own' := own
      rw [root] at own'
      obtain ⟨under, _, _⟩ := S.next_own hz own'
      obtain ⟨_, listed, _, now⟩ := S.after hz
      obtain ⟨kz, starts, active, pos⟩ := S.waits hz
      obtain ⟨_, _, facts⟩ := S.run.stage.all n' S.reach'
      obtain ⟨t, _, _, agree⟩ := pos.control
      have mem : (z.id, kz) ∈ n'.members :=
        members_kept (S.occurs.1.tail (s := .strand o.site.starter.id) S.occurs.2.2.2.2.2.2.2.1)
          S.occurs.2.2.2.2.2.2.2.2 _ starts.2.2.2.2.2.2
      have hist := memberLineage C P Q c _ J _ _ T n' facts z.id kz z o.site.start mem starts.2.2.1 S.live' now
        active pos.birth
      have same : n'.store.root? (.binding act name) = o.site.start.store.root? (.binding act name) := by
        rw [← Store.get?_root, ← Store.get?_root]
        exact (agree (Place.binding act name) (by trivial) (hist.bindingOutside memberPlaceFrame under name)).2 _
          (ov_covers_refl _)
      have kept : w.store.root? (.binding act name) = o.site.start.store.root? (.binding act name) := by
        rw [next z l rest]
        refine Segments.copyStore_root_other fun j _ eq => ?_
        have hit : copyRoot o (copyPlace (z.id, 0) j).root = true :=
          Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr listed, Segments.copyStarts j⟩
        rw [← eq, ← root, copy] at hit
        cases hit
      refine ReplayEdits.observe_of_root ?_ (exists_like fun act' name' eq => ?_)
      · rw [inPlace_root, copy', own]
        simp only [Bool.false_eq_true, ↓reduceIte]
        show w.store.root? d.root = _
        rw [root, kept, same]
      · rw [inPlace_acts, StrandOrigins.mem_dropAll, (SerialJoins.changed_cells joined).acts]
        exact ⟨And.left, fun h => ⟨h, fun ha => gone act' ha name' eq⟩⟩

/-- Each cell holds in the site put back what the reductions leave there. -/
theorem placed_cell {s : Store} (next : ∀ z l, later = z :: l → w = { o.site.start with
      store := Segments.copyStore o.site.start.store z.id (cellValues o s) o.site.cells.length })
    (there : ∀ cl ∈ o.site.cells, s.placeExists (o.site.starter.reached cl.cell) = true) {cl : Cell}
    (hc : cl ∈ o.site.cells) :
    (placed (went o b w) s later).placeExists (o.site.starter.reached cl.cell) = true ∧
      (placed (went o b w) s later).get? (o.site.starter.reached cl.cell) =
        s.get? (o.site.starter.reached cl.cell) := by
  cases rest : later with
  | nil => exact ⟨there cl hc, rfl⟩
  | cons z l =>
    have hz : z ∈ later := by rw [rest]; exact List.mem_cons_self
    obtain ⟨_, listed, look, _⟩ := S.after hz
    have value : ∀ j d, o.site.cells[j]? = some d →
        w.store.get? (copyPlace (z.id, 0) j) = s.get? (o.site.starter.reached d.cell) := by
      intro j d hj
      rw [next z l rest]
      refine (Segments.copyStore_get_copy (List.getElem?_eq_some_iff.mp hj).1).trans ?_
      simp [cellValues, hj]
    have pairs : ((List.range o.site.cells.length).zip o.site.cells).Pairwise fun c d =>
        (o.site.starter.reached c.2.cell).overlaps (o.site.starter.reached d.2.cell) = false := by
      refine (List.pairwise_map (f := Prod.snd) (R := fun c d : Cell =>
        (o.site.starter.reached c.cell).overlaps (o.site.starter.reached d.cell) = false)).mp ?_
      rw [List.map_snd_zip (by simp)]
      exact (near S.run).apart
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨live, get⟩ := fold_filled (to := fun c : Nat × Cell => o.site.starter.reached c.2.cell)
      (v := fun c : Nat × Cell => w.store.get? (copyPlace (z.id, 0) c.1)) _ s pairs
      (by
        rintro ⟨j, d⟩ hj
        obtain ⟨j', hj', eq⟩ := ReplayPlaces.mem_numbered.mp hj
        cases eq
        dsimp only
        have exist := there _ (List.getElem_mem hj')
        rw [value j _ (List.getElem?_eq_getElem hj')]
        exact ⟨put_held exist rfl, exist⟩) (i, cl)
      (ReplayPlaces.mem_numbered.mpr ⟨i, (List.getElem?_eq_some_iff.mp hi).1,
        congrArg (Prod.mk i) (List.getElem?_eq_some_iff.mp hi).2.symm⟩)
    have copy : copyRoot (went o b w) (o.site.starter.reached cl.cell).root = false := (not_copy S.run hc).1
    have own : SerialSites.ownRoot z (o.site.starter.reached cl.cell).root = false := by
      cases own : SerialSites.ownRoot z (o.site.starter.reached cl.cell).root with
      | false => rfl
      | true =>
        exfalso
        cases root : (o.site.starter.reached cl.cell).root with
        | binding act name =>
          rw [root] at own
          exact cell_off S.run hc root listed (S.next_own hz own).1
        | _ =>
          rw [root] at own
          cases own
    have same : ((went o b w).inPlace z s).root? (o.site.starter.reached cl.cell).root =
        (filled (went o b w) z s).root? (o.site.starter.reached cl.cell).root := by
      rw [inPlace_root, copy, own]
      simp
    have agree : PlaceAgrees ((went o b w).inPlace z s) (filled (went o b w) z s)
        (o.site.starter.reached cl.cell) :=
      ReplayEdits.agrees_of_root same (exists_like fun _ _ _ => by rw [inPlace_acts, filled_acts])
    exact ⟨agree.1.trans live, (agree.2 _ (ov_covers_refl _)).trans (get.trans (value i cl hi))⟩

/-- Below, once the member's first activation has ended, the site's region
holds what the site put back does. -/
theorem next_root (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p)
    (values : ∀ i cl, o.site.cells[i]? = some cl →
      (p.dropActivations (ended o n')).store.get? (o.site.starter.reached cl.cell) =
          v₁.store.get? (copyPlace (x.id, 0) i) ∧
        (p.dropActivations (ended o n')).store.placeExists (o.site.starter.reached cl.cell) = true)
    (next : ∀ z l, later = z :: l → w = { o.site.start with
      store := Segments.copyStore o.site.start.store z.id
        (cellValues o (p.dropActivations (ended o n')).store) o.site.cells.length })
    {M : Store} (dropped : ∀ name, M.root? (.binding (x.id, 0) name) = none)
    (kept : ∀ r, (∀ name, r ≠ .binding (x.id, 0) name) → M.root? r = m'.store.root? r) {r : Root}
    (reg : o.region r) :
    M.root? r = (placed (went o b w) (p.dropActivations (ended o n')).store later).root? r := by
  obtain ⟨q, red, roots, acts⟩ := lowered S.between S.mem S.first
  cases copy : copyRoot o r with
  | true =>
    have right : (placed (went o b w) (p.dropActivations (ended o n')).store later).root? r = none := by
      cases rest : later with
      | cons z l =>
        have copy' : copyRoot (went o b w) r = true := copy
        show ((went o b w).inPlace z _).root? r = none
        rw [inPlace_root, copy']
        rfl
      | nil =>
        show (p.dropActivations (ended o n')).store.root? r = none
        unfold copyRoot at copy
        split at copy
        · rename_i z name
          have hz : z ∈ o.ids := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp copy).1
          refine SerialJoins.dropped_gone ?_
          obtain ⟨y, look⟩ : ∃ y, n'.strand? z = some y := by
            by_cases here : z = x.id
            · exact ⟨x', here ▸ S.now⟩
            · obtain ⟨y, look⟩ := S.run.site.ordered.2 z hz
              exact ⟨y, (S.strand_same here).trans look⟩
          have mem : y ∈ o.ids.filterMap n'.strand? := List.mem_filterMap.mpr ⟨z, hz, look⟩
          have none_ := S.split'.2
          have all := S.split'.1
          rw [split_eq] at none_ all
          dsimp only at none_ all
          rw [← List.takeWhile_append_dropWhile (p := fun w : Strand P => w.completed)
              (l := o.ids.filterMap n'.strand?),
            none_, rest, List.append_nil] at mem
          unfold ended
          rw [split_eq]
          exact List.mem_map.mpr ⟨y, mem, by rw [Lineage.foundId look]⟩
        · cases copy
    rw [right]
    unfold copyRoot at copy
    split at copy
    · rename_i z name
      obtain ⟨listed, pre⟩ := Bool.and_eq_true_iff.mp copy
      have hz : z ∈ o.ids := List.contains_iff_mem.mp listed
      by_cases here : z = x.id
      · rw [here]
        exact dropped name
      · rw [kept _ fun name' eq => here (by cases eq; rfl), S.sibling_root hz here name, roots _ reg, inPlace_root,
          show copyRoot o (.binding (z, 0) name) = true from copy]
        rfl
    · cases copy
  | false =>
    by_cases own : ∃ act name, r = .binding act name ∧ x.id <+: act.1
    · obtain ⟨act, name, rfl, pre⟩ := own
      have cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).root ≠ .binding act name :=
        fun cl hc root => cell_off S.run hc root S.run.listed pre
      rw [placed_plain copy (fun z hz => Bool.eq_false_iff.mpr fun mine => (S.next_own hz mine).2.2 pre) cells]
      by_cases first : act = (x.id, 0)
      · rw [first, dropped name]
        refine (S.reduced_root joined (by rw [← first]; exact cells) (.inl ⟨_, ?_, name, rfl⟩)).symm
        rw [S.ends']
        exact List.mem_append_right _ List.mem_cons_self
      · obtain ⟨_, _, none', noneV⟩ := S.held_none pre first name
        rw [S.reduced_root joined cells (.inr none'), kept _ fun name' eq => first (by cases eq; rfl)]
        exact S.below_none pre (by rw [S.held]; exact fun h => first (List.mem_singleton.mp h))
          (by rw [S.gone]; exact List.not_mem_nil) reg copy noneV
    · have out : ∀ act name, r = .binding act name → ¬ x.id <+: act.1 := fun act name eq pre =>
        own ⟨act, name, eq, pre⟩
      rw [kept r fun name eq => out _ _ eq (Lineage.self _)]
      refine S.outer_root reg copy out (fun i cl hi => ?_) (fun act ha name eq => ?_) fun over d hd off => ?_
      · have hc := List.mem_of_getElem? hi
        obtain ⟨live, get⟩ := S.placed_cell (b := b) next (fun d hd => by
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
          exact (values j d hj).2) hc
        have held : v₁.store.placeExists (copyPlace (x.id, 0) i) = true := by
          show v₁.store.placeExists ⟨.binding (x.id, 0) (copyName i), []⟩ = true
          rw [JoinStorage.exists_root]
          exact List.contains_iff_mem.mpr ((S.alone _).mpr
            ((own_acts S.run (a := (x.id, 0)) (Lineage.self _)).mp (first_live S.run)))
        exact ReplayRows.projects_iff.mpr ⟨live.trans held.symm, get.trans (values i cl hi).1⟩
      · have ha' : act ∈ ended o n' := by
          rw [S.ends']
          exact List.mem_append_left _ ha
        have cells : ∀ cl ∈ o.site.cells, (o.site.starter.reached cl.cell).root ≠ r := fun cl hc root =>
          S.cell_away hc ha' name (root.trans eq)
        rw [placed_plain copy (fun z hz => Bool.eq_false_iff.mpr fun mine => by
          rw [eq] at mine
          exact (S.next_own hz mine).2.1 ha') cells]
        exact S.reduced_root joined cells (.inl ⟨act, ha', name, eq⟩)
      · subst hd
        refine S.placed_observe joined next copy (fun act ha name eq => ?_) off
        rw [S.ends'] at ha
        rcases List.mem_append.mp ha with old | new
        · exact over act old name eq
        · rw [List.mem_singleton.mp new] at eq
          exact out _ _ eq (Lineage.self _)

/-- So do its activations. -/
theorem next_acts (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p) {act : ActId}
    (reg : o.actRegion act) : (act ∈ m'.store.acts ∧ act ≠ (x.id, 0)) ↔
      act ∈ (p.dropActivations (ended o n')).store.acts := by
  obtain ⟨q, red, _, acts⟩ := lowered S.between S.mem S.first
  rw [StrandOrigins.mem_dropAll, (SerialJoins.changed_cells joined).acts, S.ends', List.mem_append,
    List.mem_singleton, S.acts]
  by_cases first : act = (x.id, 0)
  · simp [first]
  have away : ¬ (act ∈ x.activations ∨ act ∈ x'.activations) := by
    rw [S.held, S.gone]
    simp [first]
  have below : act ∈ m'.store.acts ↔ act ∈ n.store.acts ∧ act ∉ ended o n :=
    (S.beside.others act away).trans ((acts act reg).trans (reduced_acts red))
  simp [below, first]

/-- The machines are related after the step, where the machine below is the
starter's step once the member's first activation has ended. -/
theorem level {M : Machine P} {y' : Strand P} (dropped : ∀ name, M.store.root? (.binding (x.id, 0) name) = none)
    (kept : ∀ r, (∀ name, r ≠ .binding (x.id, 0) name) → M.store.root? r = m'.store.root? r)
    (acts : ∀ act, act ∈ M.store.acts ↔ act ∈ m'.store.acts ∧ act ≠ (x.id, 0))
    (look : M.strand? o.site.starter.id = some y') (bare : y'.bare = (stacked o st later).bare)
    (others : ∀ s, s ≠ o.site.starter.id → M.strand? s = m.strand? s)
    (members : ∀ z, z ∈ M.members ↔
      z ∈ n'.members.map fun (w, key) => (w, { key with taken := key.taken && key.origin.length != L })) :
    ∃ os', n'.LevelSites c env T L os' ∧ M.LevelAt L n' os' := by
  obtain ⟨p, joined, red, values⟩ := S.reduced'
  obtain ⟨b, w, next⟩ : ∃ b w : Machine P, ∀ z l, later = z :: l → b = o.site.start ∧ w = { o.site.start with
      store := Segments.copyStore o.site.start.store z.id
        (cellValues o (p.dropActivations (ended o n')).store) o.site.cells.length } := by
    cases later with
    | nil => exact ⟨o.actual, o.varied, fun z l eq => by cases eq⟩
    | cons z l =>
      refine ⟨o.site.start, { o.site.start with
        store := Segments.copyStore o.site.start.store z.id
          (cellValues o (p.dropActivations (ended o n')).store) o.site.cells.length }, fun z' l' eq => ?_⟩
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨rfl, rfl⟩
  have here : (went o b w).OpenAt c env T L n' := S.open_next red (fun i cl hi => by
    obtain ⟨value, live, typed⟩ := values i cl hi
    rw [value]
    exact ⟨live, typed⟩) next
  refine ⟨wentAll os o b w, S.sites_open here, S.level_of (fun r out => ?_) (fun act out => ?_) ?_ others members⟩
  · exact kept r fun name eq => out (by rw [eq]; exact region_member S.run.listed (Lineage.self _) name)
  · refine (acts act).trans ⟨And.left, fun h => ⟨h, fun eq => out ?_⟩⟩
    rw [eq]
    exact .inl ⟨x.id, S.run.listed, Lineage.self _⟩
  · have low : (went o b w).lower n' = some _ := lower_some.mpr ⟨st, _, S.starter', red, rfl⟩
    have rest : ((went o b w).split n').2 = later := S.split'.2
    obtain ⟨st', known'⟩ := known S.run.stage.all S.reach' here.isOpen
    obtain rfl : st = st' := Option.some.inj (S.starter'.symm.trans known'.look)
    refine ⟨_, low, fun r hr => ?_, fun act ha => ?_, ?_⟩
    · rw [rest]
      exact S.next_root joined (fun i cl hi => ⟨(values i cl hi).1, (values i cl hi).2.1⟩)
        (fun z l eq => (next z l eq).2) dropped kept hr
    · rw [rest]
      refine (acts act).trans ((S.next_acts joined ha).trans ?_)
      show _ ↔ act ∈ (placed (went o b w) _ later).acts
      rw [placed_acts]
    · rw [known'.lower_starter low, rest, look]
      exact congrArg some bare

end Completes

end

/-! ## The starter's record -/

section record
variable {P : Type} {o : LevelSite P} {st y : Strand P} {x : Strand P} {later : List (Strand P)}

theorem goto_shape : ∀ {t : Strand P} (p : P), t.mode = .run → t.pending = [] → t.goto p =
    { t.goto p with
      frames := [].flatMap (fun z : Strand P => z.frames) ++ (t.goto p).frames
      mode := .run
      pending := []
      holding := t.holding
      readOnly := t.readOnly } := by
  intro t p mode pending
  cases t
  dsimp only at mode pending
  subst mode pending
  unfold Strand.goto
  dsimp only
  split <;> rfl

/-- The starter's record with members stacked on it that have taken no step:
their frames over its own. -/
theorem stacked_idle (idle : st.pending = [])
    (blank : ∀ z ∈ later, z.mode = .run ∧ z.pending = [] ∧ z.holding = []) :
    stacked o st later = { Strand.goto { st with mode := .run } o.site.next with
      frames := later.flatMap (·.frames) ++ (Strand.goto { st with mode := .run } o.site.next).frames
      mode := .run
      pending := []
      holding := st.holding
      readOnly := st.readOnly } := by
  cases later with
  | nil => exact goto_shape (t := { st with mode := .run }) o.site.next rfl idle
  | cons z l =>
    obtain ⟨mode, pending, holding⟩ := blank z List.mem_cons_self
    rw [stacked_cons o st l mode holding, pending, List.flatMap_cons]
    rfl

end record

/-! ## The member's last return below -/

section returned
open SerialMemberStep SerialMemberClose SerialMemberCalls

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n n₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y : Strand P} {later : List (Strand P)}
  {e : List Effect}

theorem aside_refl (m : Machine P) : Aside m m := ⟨m.store, m.trace, m.endedBindings, rfl, rfl⟩

/-- Where the running member returns from its last function, its starter's step
below returns to the first frame of the next member, or to the starter's own
after the site. -/
theorem member_returned (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id)) (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) (empty : x.pending = []) {f : Frame P}
    (frames : x.frames = [f]) {above : Store} {evs : List RowEvent} {r : List Owned}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs (.ret r)) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelated c env T L m' (commit n₁ e) := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have between := running_between faithful run
  have ne := member_nonroot h.starts
  obtain ⟨_, framesY, ⟨modeY, pendingY, liveY⟩, _⟩ := memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨_, completed, _, _, _, mode, _, _, memberX, memberT, _⟩ := control
  -- The rows of the member, of the two runs and of the starter.
  obtain ⟨v, alone, below, evs', ctl', ⟨lookV, emptyV, framesV, reachV⟩, rowV, checked, rowM, kind, beside, sites,
      claims, twins, _⟩ :=
    row_lowers faithful run empty mode frames row (more := fun _ => False) fun _ no => no.elim
  obtain ⟨storeA, u₁, w₁, uc, wc, eA, eV, stepA, stepV, ctlA, rfl, ctlV, rfl, tw⟩ := twins
  have calls' : ctl'.serialKind = .calls := kind
  have tv : t = v := Option.some.inj (lookA.symm.trans (h.twin.strand.symm.trans lookV))
  rw [tv] at completed memberT
  have activeV : v.completed = false := completed.symm.trans h.live
  have idV : v.id = x.id := ReplaySteps.foundId lookV
  have namedX : x.id.isEmpty = false := List.isEmpty_eq_false_iff.mpr ne
  have namedV : v.id.isEmpty = false := by
    rw [idV]
    exact namedX
  obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
  have up := raw
  rw [row_step hend h.look h.live full empty mode frames row] at up
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_row faithful run empty raw
  have emptyY : y.pending = [] := by
    rw [pendingY, empty]
    rfl
  have framesM : y.frames =
      f :: (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, frames]
    rfl
  have down := low
  rw [row_step (run.pair.related.1.ended.1.trans run.unended) run.starter liveY
    (room faithful run.pair.inside.reaches) emptyY (modeY.trans mode) framesM rowM] at down
  have lookRow : ∀ {w : Machine P} {i : StrandId} {r : Strand P} (s : StrandId) (store : Store)
      (evs : List RowEvent), w.strand? i = some r → (ReplaySteps.rowMachine w s store evs).strand? i = some r :=
    fun s store evs look => (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ s store evs) _).trans look
  have lookV' : o.varied.strand? v.id = some v := by rw [idV]; exact lookV
  have lookA' : o.actual.strand? v.id = some v := by rw [idV, ← tv]; exact lookA
  -- The run `varied` returns too: its record completes as that of the run from the launch does.
  obtain ⟨resA, strandA⟩ := last_strand (t := { v with steps := v.steps + 1 }) memberT namedV ctlA
    (lookRow v.id storeA evs lookA')
  have strandA : uc.strand? v.id = _ := strandA
  have twins : wc.strand? v.id = uc.strand? v.id := by
    rw [idV]
    exact tw.strand
  obtain ⟨r', rfl⟩ : ∃ r', ctl' = .ret r' := Classical.byContradiction fun no => by
    have turnV := turned calls' (fun _ r eq => no ⟨r, eq⟩) ctlV
    have strandV := turnV.strand (lookRow v.id alone evs' lookV')
    have over : v.completed = true :=
      congrArg Strand.completed (Option.some.inj (strandV.symm.trans (twins.trans strandA)))
    rw [activeV] at over
    cases over
  -- The frame is the member's first, and has no destination.
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have act : f.act = (x.id, 0) := by
    have bottom := SerialFirst.first mf h.stage.live x.id x h.look ((state h).member h.look h.taken) h.live
    rw [frames] at bottom
    exact (List.mem_singleton.mp (SerialFirst.bottom_mem (fs := [f]) bottom)).symm
  have dests : f.dests = [] := by
    have bottom := (SerialMemberShared.dests h).bottom
    rw [frames] at bottom
    exact bottom
  -- What the return makes of each machine.
  obtain ⟨X, eqN⟩ := ReplayTurn.last_parts up memberX namedX
  rw [Machine.lastReturn_first act] at eqN
  obtain ⟨W, eqV⟩ := ReplayTurn.last_parts ctlV memberT namedV
  rw [Machine.lastReturn_first (by rw [act, ← idV])] at eqV
  have turnM := turned calls' (fun none_ => by
    obtain ⟨gs, eq⟩ := h.site.launch.2.2.2.2.1
    exfalso
    have no := (List.append_eq_nil_iff.mp none_).2
    simp only [Strand.goto, eq] at no
    cases no) down
  have idY : y.id = o.site.starter.id := Lineage.foundId run.starter
  have strandM := turnM.strand (lookRow y.id below (evs'.map (RowEvent.onStack o.site x.id))
    (by rw [idY]; exact run.starter))
  obtain ⟨Y, eqM⟩ : ∃ Y, m₁ = (ReplayTurn.ended (ReplaySteps.rowMachine m y.id below
      (evs'.map (RowEvent.onStack o.site x.id))) y.id f.act).setStrand Y := by
    cases turnM with
    | begins _ no => cases no
    | returns _ w _ ok =>
      rw [dests] at ok
      simp only [List.map_nil, List.zip_nil_left, writePairs] at ok
      cases ok
      exact ⟨_, rfl⟩
  have storeN : n₁.store = above := by
    rw [eqN]
    exact ReplaySteps.rowMachine_store _ _ _ _
  have storeV : wc.store = alone := by
    rw [eqV]
    exact ReplaySteps.rowMachine_store _ _ _ _
  have storeM : m₁.store = below.dropActivation (x.id, 0) := by
    rw [eqM, ← act]
    show (ReplayTurn.ended _ y.id f.act).store = _
    rw [ReplayTurn.ended_store, ReplaySteps.rowMachine_store]
  -- What the levels share.
  have like := SerialMemberShared.row_shared h run.listed (like_running faithful run) sites
    (claims (by rintro i eq; cases eq)) y.id x.id below above
  have both := like_aside like (aside_ended _ y.id f.act) (aside_refl _)
  have shared : (commit m₁ e).LevelShared (commit n₁ e) := by
    rw [eqM, eqN]
    exact like_shared both _ _ e
  have members := both.members
  -- The member's record and the runs after the step.
  obtain ⟨res, strandN⟩ := last_strand (t := { x with steps := x.steps + 1 }) memberX namedX up
    (lookRow x.id above evs h.look)
  obtain ⟨_, a₁, v₁, a, v', _, goes, _, _⟩ :=
    memberRunsExtend C P Q c env J T L m n _ os o x later y faithful run step
  obtain ⟨x', B⟩ := beside_of h run.first step (a₁ := a₁) (v₁ := v₁) (a := a) (v := v')
    ⟨goes.matched, goes.beside, goes.cleaned, goes.after, goes.rested⟩
  have now : (commit n₁ e).strand? x.id = some x' := B.position.strand
  have record : x' = { x with steps := x.steps + 1, completed := true, frames := [], result := res } :=
    Option.some.inj (now.symm.trans strandN)
  have none_ : ¬ n.OwesCleanup x.id := by
    rintro ⟨r, _, _, look, pend, _⟩
    obtain rfl := Option.some.inj (h.look.symm.trans look)
    rw [empty] at pend
    cases pend
  obtain ⟨moveA, moveV⟩ : stepBy c (env.below (L + 1)).solo o.actual x.id = some a₁ ∧
      stepBy c (env.below (L + 1)).solo o.varied x.id = some v₁ := by
    rcases goes.matched with ⟨owes, _⟩ | ⟨_, both⟩
    · exact absurd owes none_
    · exact both
  obtain rfl := Option.some.inj (moveA.symm.trans stepA)
  obtain rfl := Option.some.inj (moveV.symm.trans stepV)
  have invV : FrameStep.Inv o.varied := by
    obtain ⟨_, _, _, _, inv, _⟩ := twin_step h run.first stepA
    exact inv
  have logs : Logs o.varied (commit wc eV) (RowEvent.accesses evs') := by
    have all := (logs_row invV.record v.id alone evs').trans (Logs.still (u := commit wc eV) (by rw [eqV]; rfl))
    rw [List.append_nil] at all
    exact all
  have held : x.activations = [(x.id, 0)] := by
    simp only [Strand.activations, frames, empty, act, List.map_cons, List.map_nil, List.filterMap_nil,
      List.append_nil]
  have gone : x'.activations = [] := by
    rw [record]
    simp only [Strand.activations, empty, List.map_nil, List.filterMap_nil, List.append_nil]
  have frees : ∀ r, ¬ n.Frees x r := by
    rintro r ⟨_, _, _, _, pend, _⟩
    rw [empty] at pend
    cases pend
  have stores : o.site.Beside x.id m.store (fun a => a ∈ x.activations ∨ a ∈ x'.activations)
      (RowEvent.accesses evs') (n.Frees x)
      (ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).store
      (commit wc eV).store := by
    have acts : (fun a => a ∈ x.activations ∨ a ∈ x'.activations) = (· ∈ x.activations) := by
      funext a
      rw [gone]
      simp
    have freed : n.Frees x = fun _ => False := funext fun r => propext ⟨fun no => frees r no, False.elim⟩
    have left : (commit wc eV).store = alone := storeV
    rw [acts, freed, left, ReplaySteps.rowMachine_store]
    exact beside
  have S : Completes c env J T L m n
      (ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))) (commit n₁ e) os o x x' st
      later k (commit uc eA) (commit wc eV) a v' (RowEvent.accesses evs') :=
    { run := h
      between := between
      mem := run.listed
      first := run.first
      step := step
      now := now
      runs := B
      logs := logs.events
      beside := stores
      freed := fun r no => absurd no (frees r)
      over := by rw [record]
      held := held
      gone := gone
      acts := fun a => by
        show a ∈ n₁.store.acts ↔ _
        rw [storeN, (PlaceFrame.rowFrame row).1]
      alone := fun a => by
        show a ∈ wc.store.acts ↔ _
        rw [storeV, (PlaceFrame.rowFrame rowV).1]
      ran := ⟨{ v with steps := v.steps + 1, completed := true, frames := [], result := resA },
        by rw [← idV]; exact strandA, rfl⟩ }
  -- The starter's record.
  obtain ⟨y₀, look₀, bare₀, _⟩ := between.starter run.listed h.waiter h.known
  rw [h.waiter.id, run.starter] at look₀
  obtain rfl : y = y₀ := Option.some.inj look₀
  rw [run.first, stacked_cons o st later mode (((state h).get h.look).empty memberX)] at bare₀
  have blank : ∀ z ∈ later, z.mode = .run ∧ z.pending = [] ∧ z.holding = [] := by
    intro z hz
    obtain ⟨_, starts, _⟩ := S.waits hz
    obtain ⟨_, _, mode, pending, _, _, holding⟩ :=
      SerialMemberShared.born_blank h.site.launch starts ((h.site.running x later run.first).1 z hz)
    exact ⟨mode, pending, holding⟩
  have bare : (after { y with steps := y.steps + 1 } f
      (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
      ((ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).counts f.origin).acts
      (.ret r')).bare = (stacked o st later).bare := by
    rw [stacked_idle h.waiter.idle blank]
    obtain ⟨st', waits, _, _, framesS⟩ := h.site.waiting
    obtain rfl : st' = st := Option.some.inj (waits.symm.trans h.known.look)
    have stack := goto_frames (p := { st' with mode := .run }) (q := o.site.starter) framesS o.site.next
    have edited := congrArg (fun w : Strand P => ({ w with
        frames := later.flatMap (·.frames) ++ (Strand.goto { st' with mode := .run } o.site.next).frames
        pending := [] } : Strand P)) bare₀
    rw [← stack]
    refine Eq.trans ?_ edited
    show ({ y with
        steps := 0
        frames := later.flatMap (·.frames) ++ (Strand.goto { st' with mode := .run } o.site.next).frames
        pending := y.pending } : Strand P) = _
    rw [emptyY]
    rfl
  obtain ⟨kept, turn⟩ := member_turn faithful run early step raw low
  obtain ⟨os', sites', holds⟩ := S.level (M := commit m₁ e)
    (fun name => by
      show m₁.store.root? _ = none
      rw [storeM]
      exact FrameStep.root?_drop_self _ _ _)
    (fun r off => by
      show m₁.store.root? _ = _
      rw [storeM, ReplaySteps.rowMachine_store]
      exact FrameStep.root?_drop_other _ _ off)
    (fun a => by
      show a ∈ m₁.store.acts ↔ _
      rw [storeM, ReplaySteps.rowMachine_store]
      exact FrameStep.mem_drop)
    (by rw [← idY]; exact strandM) bare
    (fun s other => by
      show m₁.strand? s = _
      have Yid : Y.id = y.id := by
        have found := strandM
        rw [eqM] at found
        by_cases same : Y.id = y.id
        · exact same
        · exfalso
          have old := (FrameStep.strand?_setStrand_other (t := y.id) (ReplayTurn.ended (ReplaySteps.rowMachine m y.id
            below (evs'.map (RowEvent.onStack o.site x.id))) y.id f.act) (Ne.symm same)).symm.trans found
          rw [StrandOrigins.strand?_same (aside_ended _ y.id f.act).strands,
            lookRow y.id below _ (by rw [idY]; exact run.starter)] at old
          have steps := congrArg Strand.steps (Option.some.inj old)
          have steps : y.steps = y.steps + 1 := steps
          omega
      rw [eqM]
      exact (FrameStep.strand?_setStrand_other _ fun eq => other (eq.trans (Yid.trans idY))).trans
        ((StrandOrigins.strand?_same (aside_ended _ y.id f.act).strands s).trans
          (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ _ _ _) s)))
    (by rw [eqM, eqN]; exact members)
  exact ⟨kept, _, turn,
    related_of ⟨faithful, serial_tail (src := .strand x.id) run.pair.outside early step⟩ shared sites' holds⟩

end returned

end Kernel.SerialReturn
