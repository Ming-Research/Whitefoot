module

public import Whitefoot.ConcurrencyProof.SerialMemberCalls

/-!
# The running member's last return

When the running member returns from its last function it completes, so the site
put back reduces its copies with those of the members before it, and the next
member runs. `more_cells` gives the reductions with one more member: where each
part of a cell held what a member started its copy from, the reductions with
that member's copy leave in the part what the member left there in order.
-/

@[expose] public section


namespace Kernel.SerialJoins

open SerialMemberStart (uncovered)

variable {P : Type} {m m' n : Machine P} {y y' : StrandId} {r : StrandReach} {acts : List ActId}

/-! ## Reductions with one more member -/

/-- A write of a value succeeds where the place exists and takes the value, and
the strand may write it. -/
theorem written {hs : List ObjId} {p : Place} {v : Owned}
    (adm : ({ kind := .write, place := p } : Access).defined m.store hs = true)
    (fits : m.store.takesAt p v = true) :
    ∃ n, lifecycleWrite m y hs p (.owned v) = .ok n ∧ n.store.get? p = some (.owned v) := by
  obtain ⟨t, put⟩ := StorePut.putDefined (x := some v) (ReplayRows.defined_exists adm)
    fun _ eq => by cases eq; exact fits
  have put : m.store.put p (some (.owned v)) = some t := put
  have ok : lifecycleWrite m y hs p (.owned v) = .ok (({ m with store := t } : Machine P).emit y
      (EvKind.ofWrite { kind := .write, place := p } p (.owned v))) := by
    simp only [lifecycleWrite, adm, put]
  exact ⟨_, ok, write_held ok⟩

/-- The parent of a place apart from `x` is not under `x`. -/
theorem parent_off {x q : Place} (off : x.overlaps q = false) : x.covers ⟨q.root, q.path.dropLast⟩ = false := by
  cases hit : x.covers ⟨q.root, q.path.dropLast⟩ with
  | false => rfl
  | true =>
    rw [ReplayKeep.overlaps_of_covers (ov_covers_trans hit (StorePut.parentCovers _))] at off
    cases off

theorem cell_apart {x : CellPart} {q : Place} (ok : reduceCell m y r acts x = .ok n)
    (off : (x.cell.redirectBy r.redirect).overlaps q = false) : StorePut.Agrees m.store n.store q :=
  ⟨PlaceFrame.observe_agrees _ _ _ fun _ cover => (kept_cell ok (uncovered off cover)).symm,
    StorePut.selectsEntry_of_observe (kept_cell ok (parent_off off)).symm⟩

theorem parts_apart {parts : List CellPart} {q : Place} (ok : reduceParts m y r acts parts = .ok n)
    (off : ∀ x ∈ parts, (x.cell.redirectBy r.redirect).overlaps q = false) :
    StorePut.Agrees m.store n.store q :=
  reduceParts_keeps (R := fun u => StorePut.Agrees m.store u.store q) ok (StorePut.Agrees.refl _ _)
    fun _ _ x mem before one => StorePut.Agrees.compose before (cell_apart one (off x mem))

/-- Reductions leave each place apart from the parts they combine as it was. -/
theorem cells_apart {cells : List Cell} {q : Place} (ok : reduceCells m y r acts 0 cells = .ok n)
    (off : ∀ x ∈ joinedParts m.store acts 0 cells, (x.cell.redirectBy r.redirect).overlaps q = false) :
    StorePut.Agrees m.store n.store q := by
  unfold reduceCells at ok
  have kept := parts_apart ok off
  rwa [FrameStep.emit_store] at kept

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

theorem cell_keeps {α : Type} (F : Store → α) {x : CellPart}
    (each : ∀ s t w, s.put (x.cell.redirectBy r.redirect) w = some t → F t = F s)
    (ok : reduceCell m y r acts x = .ok n) : F n.store = F m.store := by
  obtain ⟨_, _, p, family⟩ := x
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

/-- Reductions keep whether each part exists. -/
theorem cells_exist {q : Place} {cells : List Cell} (ok : reduceCells m y r acts 0 cells = .ok n)
    (off : ∀ x ∈ joinedParts m.store acts 0 cells,
      (x.cell.redirectBy r.redirect).overlaps q = false ∨ x.cell.redirectBy r.redirect = q) :
    n.store.placeExists q = m.store.placeExists q := by
  unfold reduceCells at ok
  refine reduceParts_keeps (R := fun u => u.store.placeExists q = m.store.placeExists q) ok
    (by rw [FrameStep.emit_store]) fun a b x mem before one =>
      (cell_keeps (fun s => s.placeExists q) (fun s t w put => ?_) one).trans before
  refine PlaceFrame.put_exists_of_not_above put fun cover => ?_
  rcases off x mem with apart | same
  · rw [ReplayKeep.overlaps_of_covers cover] at apart
    cases apart
  · rw [same]
    exact Nat.le_refl _

/-- What a reduction with the copy of one more member `a` takes: the part is
written as before, the member's copy is what the member leaves of the part's
initial copy where it leaves `w` of `was`, which the reduction before leaves,
and the part takes the values of its type. -/
structure More (U : Owned → Prop) (r : StrandReach) (a : ActId) (before : Store) (was : Option Held) (x : CellPart)
    (w : Option Held) : Prop where
  lawful : x.family.Lawful U
  write : ({ kind := .write, place := x.cell.redirectBy r.redirect } : Access).defined before r.writeHolding = true
  link : x.family.Leaves U x.family.initialCopy was (before.get? (x.copy a)) w
  starts : x.family.Starts U was
  held : was = none ∨ ∃ v, was = some (.owned v) ∧ U v
  takes : ∀ v, U v → before.takesAt (x.cell.redirectBy r.redirect) v = true
  typed : w = none ∨ ∃ v, w = some (.owned v) ∧ U v

theorem More.entry {U : Owned → Prop} {a : ActId} {s : Store} {was w : Option Held} {x : CellPart}
    (h : More U r a s was x w) {v : Owned} (eq : w = some (.owned v)) :
    s.takesAt (x.cell.redirectBy r.redirect) v = true := by
  rcases h.typed with none_ | ⟨v', eq', good⟩
  · rw [none_] at eq
    cases eq
  · rw [eq'] at eq
    cases eq
    exact h.takes _ good

theorem more_cell {U : Owned → Prop} {a : ActId} {x : CellPart} {w : Option Held}
    (more : More U r a m.store (n.store.get? (x.cell.redirectBy r.redirect)) x w)
    (ok : reduceCell m y r acts x = .ok n) :
    ∃ n', reduceCell m y' r (acts ++ [a]) x = .ok n' ∧ n'.store.get? (x.cell.redirectBy r.redirect) = w := by
  have law := more.lawful
  have link := more.link
  have adm := more.write
  cases fam : x.family with
  | op e op =>
    rw [fam] at law link
    obtain ⟨u, held, same, left⟩ := reduced_op fam ok
    rw [left] at link
    obtain ⟨d, typed, copy, last⟩ := link
    have unit : op e d = d := law.2.2.2.2 d typed
    rw [unit] at copy
    have values : copyValues m.store (acts ++ [a]) x = copyValues m.store acts x ++ [d] := by
      unfold copyValues
      rw [List.filterMap_append]
      congr 1
      simp [copy, operand]
    have fold : (copyValues m.store acts x ++ [d]).foldl op u = op ((copyValues m.store acts x).foldl op u) d := by
      rw [List.foldl_append]
      rfl
    obtain ⟨n', step, now⟩ := written (m := m.emit y' (EvKind.access
          { kind := .read, place := x.cell.redirectBy r.redirect } ::
        (acts ++ [a]).map fun b => EvKind.access { kind := .read, place := x.copy b })) (y := y')
      (hs := r.writeHolding) (p := x.cell.redirectBy r.redirect) (v := (copyValues m.store acts x ++ [d]).foldl op u)
      (by rw [FrameStep.emit_store]; exact adm)
      (by rw [FrameStep.emit_store, fold]; exact more.entry last)
    refine ⟨n', ?_, now.trans (by rw [fold, last])⟩
    rw [reduce_op fam held, values]
    exact (ite_eq_right (by simp [same])).trans step
  | mark v =>
    rw [fam] at link
    have writes : w = some (.owned v) →
        ∃ n', lifecycleWrite (m.emit y' ((acts ++ [a]).map fun b =>
            EvKind.access { kind := .read, place := x.copy b })) y'
            r.writeHolding (x.cell.redirectBy r.redirect) (.owned v) = .ok n' ∧
          n'.store.get? (x.cell.redirectBy r.redirect) = some (.owned v) := fun last =>
      written (by rw [FrameStep.emit_store]; exact adm) (by rw [FrameStep.emit_store]; exact more.entry last)
    rw [reduce_mark fam] at ok ⊢
    rw [List.any_append]
    rcases link with ⟨copy, last⟩ | ⟨copy, last⟩
    · obtain ⟨n', step, now⟩ := writes last
      exact ⟨n', (ite_eq_left (by simp [copy])).trans step, now.trans last.symm⟩
    · have copy : m.store.get? (x.copy a) = none := copy
      have none_ : ([a].any fun b => (m.store.get? (x.copy b)).isSome) = false := by simp [copy]
      rw [none_, Bool.or_false]
      split at ok
      · rename_i test
        have left : n.store.get? (x.cell.redirectBy r.redirect) = some (.owned v) := write_held ok
        obtain ⟨n', step, now⟩ := writes (last.trans left)
        exact ⟨n', (ite_eq_left test).trans step, now.trans (last.trans left).symm⟩
      · rename_i test
        cases ok
        refine ⟨_, ite_eq_right test, ?_⟩
        rw [FrameStep.emit_store]
        rw [FrameStep.emit_store] at last
        exact last.symm

private theorem idle_values {s : Store} {x : CellPart} {e : Owned} : ∀ acts : List ActId,
    (∀ b ∈ acts, s.get? (x.copy b) = some (.owned e)) → copyValues s acts x = acts.map fun _ => e
  | [], _ => rfl
  | a :: acts, all => by
    have rest := idle_values acts fun b hb => all b (List.mem_cons_of_mem _ hb)
    unfold copyValues at rest ⊢
    rw [List.filterMap_cons, all a List.mem_cons_self, rest]
    rfl

private theorem idle_fold {op : Owned → Owned → Owned} {u e : Owned} (unit : op u e = u) :
    ∀ acts : List ActId, (acts.map fun _ => e).foldl op u = u
  | [] => rfl
  | _ :: acts => by
    rw [List.map_cons, List.foldl_cons, unit]
    exact idle_fold unit acts

/-- Where every copy is as the launch left it, a reduction is defined and leaves
the part's value. -/
theorem idle_cell {U : Owned → Prop} {x : CellPart} (law : x.family.Lawful U)
    (was : x.family.Starts U (m.store.get? (x.cell.redirectBy r.redirect)))
    (copies : ∀ b ∈ acts, m.store.get? (x.copy b) = x.family.initialCopy)
    (adm : ({ kind := .write, place := x.cell.redirectBy r.redirect } : Access).defined m.store r.writeHolding = true)
    (takes : ∀ v, U v → m.store.takesAt (x.cell.redirectBy r.redirect) v = true) :
    ∃ n, reduceCell m y r acts x = .ok n ∧
      n.store.get? (x.cell.redirectBy r.redirect) = m.store.get? (x.cell.redirectBy r.redirect) := by
  cases fam : x.family with
  | op e op =>
    rw [fam] at law was copies
    obtain ⟨u, held, good⟩ : ∃ u, m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u) ∧ U u := by
      cases held : m.store.get? (x.cell.redirectBy r.redirect) with
      | none =>
        rw [held] at was
        exact was.elim
      | some h =>
        rw [held] at was
        cases h with
        | owned u => exact ⟨u, rfl, was⟩
        | ref _ => exact was.elim
        | range _ _ => exact was.elim
    have unit : op u e = u := (law.2.2.2.1 u e good law.1).trans (law.2.2.2.2 u good)
    have values : copyValues m.store acts x = acts.map fun _ => e := idle_values acts copies
    obtain ⟨n, step, now⟩ := written (m := m.emit y (EvKind.access
          { kind := .read, place := x.cell.redirectBy r.redirect } ::
        acts.map fun b => EvKind.access { kind := .read, place := x.copy b })) (y := y)
      (hs := r.writeHolding) (p := x.cell.redirectBy r.redirect) (v := u)
      (by rw [FrameStep.emit_store]; exact adm) (by rw [FrameStep.emit_store]; exact takes u good)
    refine ⟨n, ?_, now.trans held.symm⟩
    rw [reduce_op fam held, values, idle_fold unit]
    exact (ite_eq_right (by simp)).trans step
  | mark v =>
    rw [fam] at copies
    have none_ : (acts.any fun a => (m.store.get? (x.copy a)).isSome) = false := by
      rw [List.any_eq_false]
      intro b hb
      rw [copies b hb]
      simp [Family.initialCopy]
    refine ⟨m.emit y (acts.map fun a => EvKind.access { kind := .read, place := x.copy a }), ?_, by
      rw [FrameStep.emit_store]⟩
    rw [reduce_mark fam, none_]
    exact ite_eq_right (by simp)

/-! ### A list of reductions, part by part -/

theorem agrees_read {s t : Store} {p : Place} (h : StorePut.Agrees s t p) : t.get? p = s.get? p :=
  (h.1.2 _ (ov_covers_refl _)).symm

theorem Alike.symm {parts : List CellPart} {s t : Store} (h : Alike r acts parts s t) : Alike r acts parts t s :=
  ⟨fun x hx => ⟨StorePut.agrees_symm (h.cell x hx).1, (h.cell x hx).2.symm⟩, fun a ha j => (h.copy a ha j).symm⟩

theorem Alike.one {parts : List CellPart} {s t : Store} (h : Alike r acts parts s t) {x : CellPart}
    (hx : x ∈ parts) : Alike r acts [x] s t :=
  ⟨fun d hd => by rw [List.mem_singleton.mp hd]; exact h.cell x hx, h.copy⟩

/-- The places of the parts lie apart from each other. -/
def PartsApart (r : StrandReach) (parts : List CellPart) : Prop :=
  ∀ x ∈ parts, ∀ z ∈ parts, x ≠ z → (x.cell.redirectBy r.redirect).overlaps (z.cell.redirectBy r.redirect) = false

private theorem alike_cell {x d : CellPart} (ok : reduceCell m y r acts d = .ok n)
    (apart : (d.cell.redirectBy r.redirect).overlaps (x.cell.redirectBy r.redirect) = false)
    (off : ∀ a ∈ acts, ∀ j, (d.cell.redirectBy r.redirect).root ≠ (copyPlace a j).root) :
    Alike r acts [x] m.store n.store :=
  ⟨fun e he => by rw [List.mem_singleton.mp he]; exact cell_apart ok apart,
    fun a ha j => agrees_read (cell_apart ok (ov_overlaps_of_root (off a ha j)))⟩

private theorem like_one {x : CellPart} (off : ∀ a ∈ acts, ∀ j, (x.cell.redirectBy r.redirect).root ≠ (copyPlace a j).root)
    (same : Alike r acts [x] m.store m'.store) (ok : reduceCell m y r acts x = .ok n) :
    ∃ n', reduceCell m' y' r acts x = .ok n' ∧
      n'.store.get? (x.cell.redirectBy r.redirect) = n.store.get? (x.cell.redirectBy r.redirect) := by
  have mem : x ∈ [x] := List.mem_cons_self
  obtain ⟨n', one, done⟩ := like_cell (y' := y') (fun d hd => by rw [List.mem_singleton.mp hd]; exact off) same mem ok
  exact ⟨n', one, agrees_read (done.cell x mem)⟩

/-- Where a list of reductions is defined, each part's is from the machine
before them all, and leaves in the part what the list does. -/
theorem each_part : ∀ {parts : List CellPart} {m n : Machine P}, parts.Nodup → PartsApart r parts →
    CopiesApart r acts parts → reduceParts m y r acts parts = .ok n → ∀ x ∈ parts,
      ∃ u, reduceCell m y r acts x = .ok u ∧
        u.store.get? (x.cell.redirectBy r.redirect) = n.store.get? (x.cell.redirectBy r.redirect)
  | [], _, _, _, _, _, _, x, hx => by cases hx
  | d :: parts, m, n, nodup, apart, off, ok, x, hx => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    cases first : reduceCell m y r acts d with
    | error e => simp [reduceParts, first] at ok
    | ok u =>
      simp only [reduceParts, first] at ok
      rcases List.mem_cons.mp hx with eq | old
      · subst eq
        refine ⟨u, first, (agrees_read (parts_apart ok fun e he => ?_)).symm⟩
        exact apart e (List.mem_cons_of_mem _ he) x List.mem_cons_self fun eq => fresh (by rw [← eq]; exact he)
      · obtain ⟨v, one, value⟩ := each_part rest
          (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          (fun e he => off e (List.mem_cons_of_mem _ he)) ok x old
        have ne : d ≠ x := fun eq => fresh (by rw [eq]; exact old)
        obtain ⟨v', one', value'⟩ := like_one (y' := y) (off x hx)
          (alike_cell first (apart d List.mem_cons_self x hx ne) (off d List.mem_cons_self)).symm one
        exact ⟨v', one', value'.trans value⟩

/-- Where each part's reduction is defined, a list of them is, in any order, and
leaves in each part what its own does. -/
theorem build_parts {w : CellPart → Option Held} : ∀ {parts : List CellPart} {m : Machine P}, parts.Nodup →
    PartsApart r parts → CopiesApart r acts parts →
    (∀ x ∈ parts, ∃ u, reduceCell m y r acts x = .ok u ∧ u.store.get? (x.cell.redirectBy r.redirect) = w x) →
      ∃ n, reduceParts m y r acts parts = .ok n ∧
        ∀ x ∈ parts, n.store.get? (x.cell.redirectBy r.redirect) = w x
  | [], m, _, _, _, _ => ⟨m, rfl, fun _ h => by cases h⟩
  | d :: parts, m, nodup, apart, off, each => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    obtain ⟨u, first, value⟩ := each d List.mem_cons_self
    obtain ⟨n, steps, values⟩ := build_parts (m := u) (w := w) rest
      (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun e he => off e (List.mem_cons_of_mem _ he)) fun x hx => by
        have hx' := List.mem_cons_of_mem d hx
        obtain ⟨v, one, val⟩ := each x hx'
        have ne : d ≠ x := fun eq => fresh (by rw [eq]; exact hx)
        obtain ⟨v', one', val'⟩ := like_one (y' := y) (off x hx')
          (alike_cell first (apart d List.mem_cons_self x hx' ne) (off d List.mem_cons_self)) one
        exact ⟨v', one', val'.trans val⟩
    refine ⟨n, by simp only [reduceParts, first, steps], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with eq | old
    · subst eq
      refine (agrees_read (parts_apart steps fun e he => ?_)).trans value
      exact apart e (List.mem_cons_of_mem _ he) x List.mem_cons_self fun eq => fresh (by rw [← eq]; exact he)
    · exact values x old

/-- The reductions of a site's cells succeed with the copies of one more member
where they did without, and leave in each part what `More` tells. The new
member's copies may store entries no copy did, so the two combine different
parts: at one the first leaves out every copy is as it started, and so is every
copy at one the second leaves out. -/
theorem more_cells {a : ActId} {U : CellPart → Owned → Prop} {w : CellPart → Option Held}
    {parts : List CellPart} {cells : List Cell} (apart : PartsApart r parts)
    (roots : CopiesApart r (acts ++ [a]) parts) (sub : ∀ x ∈ joinedParts m.store acts 0 cells, x ∈ parts)
    (sub' : ∀ x ∈ joinedParts m'.store (acts ++ [a]) 0 cells, x ∈ parts)
    (same : Alike r acts parts m.store m'.store)
    (idle : ∀ x ∈ parts, x ∉ joinedParts m.store acts 0 cells → ∀ b ∈ acts,
      m.store.get? (x.copy b) = x.family.initialCopy)
    (idle' : ∀ x ∈ parts, x ∉ joinedParts m'.store (acts ++ [a]) 0 cells → ∀ b ∈ acts ++ [a],
      m'.store.get? (x.copy b) = x.family.initialCopy)
    (wider : ∀ x ∈ joinedParts m.store acts 0 cells, x ∈ joinedParts m'.store (acts ++ [a]) 0 cells)
    (more : ∀ x ∈ parts, More (U x) r a m'.store (n.store.get? (x.cell.redirectBy r.redirect)) x (w x))
    (ok : reduceCells m y r acts 0 cells = .ok n) :
    ∃ n', reduceCells m' y' r (acts ++ [a]) 0 cells = .ok n' ∧
      ∀ x ∈ parts, n'.store.get? (x.cell.redirectBy r.redirect) = w x := by
  have off : CopiesApart r acts parts := fun x hx b hb j => roots x hx b (List.mem_append_left _ hb) j
  -- What the first reductions leave at a part they do not combine.
  have still : ∀ x ∈ parts, x ∉ joinedParts m.store acts 0 cells →
      m'.store.get? (x.cell.redirectBy r.redirect) = n.store.get? (x.cell.redirectBy r.redirect) := by
    intro x hx out
    refine (agrees_read (same.cell x hx)).trans (agrees_read (cells_apart ok fun d hd => ?_)).symm
    exact apart d (sub d hd) x hx fun eq => out (by rw [← eq]; exact hd)
  -- Each part's reduction with the members before, from `m'`.
  have before : ∀ x ∈ parts, ∃ u, reduceCell m' y' r acts x = .ok u ∧
      u.store.get? (x.cell.redirectBy r.redirect) = n.store.get? (x.cell.redirectBy r.redirect) := by
    intro x hx
    by_cases here : x ∈ joinedParts m.store acts 0 cells
    · have steps := ok
      unfold reduceCells at steps
      obtain ⟨u, one, value⟩ := each_part (joinedParts_nodup _ _ _ _)
        (fun a ha b hb => apart a (sub a ha) b (sub b hb)) (fun d hd => off d (sub d hd)) steps x here
      obtain ⟨u', one', value'⟩ := like_one (m' := m') (y' := y') (off x hx)
        (by rw [FrameStep.emit_store]; exact same.one hx) one
      exact ⟨u', one', value'.trans value⟩
    · have facts := more x hx
      obtain ⟨u, one, value⟩ := idle_cell (m := m') (y := y') (acts := acts) facts.lawful
        (by rw [still x hx here]; exact facts.starts)
        (fun b hb => (FrameStep.get?_of_root (q := x.copy b) (same.copy b hb x.index)).trans (idle x hx here b hb))
        facts.write facts.takes
      exact ⟨u, one, value.trans (still x hx here)⟩
  -- With the member's copy too.
  have now : ∀ x ∈ parts, ∃ u, reduceCell m' y' r (acts ++ [a]) x = .ok u ∧
      u.store.get? (x.cell.redirectBy r.redirect) = w x := by
    intro x hx
    obtain ⟨u, one, value⟩ := before x hx
    have facts := more x hx
    rw [← value] at facts
    exact more_cell facts one
  obtain ⟨n', steps, values⟩ := build_parts (m := m'.emit y' (familyReads (acts ++ [a]) 0 cells)) (y := y') (w := w)
    (joinedParts_nodup m'.store (acts ++ [a]) cells 0) (fun a ha b hb => apart a (sub' a ha) b (sub' b hb))
    (fun d hd => roots d (sub' d hd)) fun x hx => by
      obtain ⟨u, one, value⟩ := now x (sub' x hx)
      obtain ⟨u', one', value'⟩ := like_one (m' := m'.emit y' (familyReads (acts ++ [a]) 0 cells)) (y' := y')
        (roots x (sub' x hx)) (by
          rw [FrameStep.emit_store]
          exact ⟨fun _ _ => StorePut.Agrees.refl _ _, fun _ _ _ => rfl⟩) one
      exact ⟨u', one', value'.trans value⟩
  have done : reduceCells m' y' r (acts ++ [a]) 0 cells = .ok n' := steps
  refine ⟨n', done, fun x hx => ?_⟩
  by_cases here : x ∈ joinedParts m'.store (acts ++ [a]) 0 cells
  · exact values x here
  · have facts := more x hx
    have away : x ∉ joinedParts m.store acts 0 cells := fun h => here (wider x h)
    obtain ⟨u, one, value⟩ := now x hx
    obtain ⟨u', one', value'⟩ := idle_cell (m := m') (y := y') (acts := acts ++ [a]) facts.lawful
      (by rw [still x hx away]; exact facts.starts) (idle' x hx here) facts.write facts.takes
    rw [one] at one'
    cases one'
    refine (agrees_read (cells_apart done fun d hd => ?_)).trans (value'.symm.trans value)
    exact apart d (sub' d hd) x hx fun eq => here (by rw [← eq]; exact hd)

end Kernel.SerialJoins

namespace Kernel.SerialReturn

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin SerialMemberRuns SerialMemberRebuilt

section idle
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {n : Machine P} {b : MemberSite P} {z s : StrandId} {k : MemberKey} {t st : Strand P}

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
      obtain ⟨X, lookW, _⟩ := StrandSteps.stepCount reach move lookU (fun ne => (ne rfl).elim)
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

/-- A part a waiting strand's join may combine is of a lawful family, may be
written, and takes each value of its type. -/
theorem target_facts (facts : MemberFacts c env J V den T n) (occ : b.Occurs c env n)
    (look : n.strand? b.starter.id = some st) {ids : List StrandId} (mode : st.mode = .joining ids b.cells b.next)
    (frames : st.frames = b.starter.frames) (reach : st.reach = b.starter.reach) {X : CellPart}
    (hX : b.Uses c env X) :
    X.family.Lawful (T X) ∧ (∀ v, X.family = .mark v → T X v) ∧
      ({ kind := .write, place := st.reached X.cell } : Access).admitted st.writes = true ∧
      ∀ v, T X v → n.store.takesAt (st.reached X.cell) v = true := by
  obtain ⟨law, _, entry⟩ := JoinProtection.partLawful facts occ X hX.1
  have targets := (facts.sites b occ).1
  refine ⟨law, fun v eq => (Segments.markTargets targets hX eq).1, ?_, fun v typed =>
    entry n st ids ⟨facts.reached, .refl _⟩ look frames reach mode v typed⟩
  have admit := (Bool.and_eq_true_iff.mp ((targets.2 X hX).2
    { kind := .write, place := X.cell.redirectBy b.starter.reach.redirect }
    (by unfold CellPart.reductionAccesses; dsimp only; cases X.family <;> simp)).2.1).2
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
    (now : g z = some x') (over : x'.completed = true) (active : ∀ w ∈ later, w.completed = false)
    {ids : List StrandId} (nodup : ids.Nodup) (same : ∀ s ∈ ids, s ≠ z → g s = f s)
    (h : (ids.filterMap f).dropWhile (·.completed) = x :: later) :
    (ids.filterMap g).takeWhile (·.completed) = (ids.filterMap f).takeWhile (·.completed) ++ [x'] ∧
      (ids.filterMap g).dropWhile (·.completed) = later := by
  obtain ⟨before, all, eqF, eqG⟩ := split_first named was live now nodup same h
  rw [eqF, eqG]
  simp only [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all, List.takeWhile_cons,
    List.dropWhile_cons, live, over, Bool.false_eq_true, ↓reduceIte]
  cases later with
  | nil => simp
  | cons w later => simp [active w List.mem_cons_self]

end idle

/-! ## The member's last step -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n m' n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x x' st : Strand P}
  {later : List (Strand P)} {k : MemberKey} {a₁ v₁ a v q : Machine P} {log : List Access}

/-- A step of the running member that completes it: it held its first
activation alone and leaves the activations as they were, and the run from the
launch completes too. -/
structure Completes (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n m' n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x x' st : Strand P)
    (later : List (Strand P)) (k : MemberKey) (a₁ v₁ a v : Machine P) (log : List Access) : Prop
    extends Moved c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log where
  over : x'.completed = true
  only : x.activations = [(x.id, 0)]
  gone : x'.activations = []
  acts : ∀ act, act ∈ n'.store.acts ↔ act ∈ n.store.acts
  alone : ∀ act, act ∈ v₁.store.acts ↔ act ∈ o.varied.store.acts
  ran : ∃ t, a₁.strand? x.id = some t ∧ t.completed = true

namespace Completes
variable (S : Completes c env J T L m n m' n' os o x x' st later k a₁ v₁ a v log)
include S

theorem occurs : o.site.Occurs c (env.below (L + 1)) n' := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path⟩ := S.run.site.launch
  exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, path.tail S.step'⟩

theorem after {w : Strand P} (hw : w ∈ later) :
    w.id ≠ x.id ∧ w.id ∈ o.ids ∧ n.strand? w.id = some w ∧ n'.strand? w.id = some w := by
  obtain ⟨ne, listed, look⟩ := later_member S.run S.first hw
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

theorem cell_away {cl : CellPart} (hc : cl ∈ o.parts) {act : ActId} (h : act ∈ ended o n') (name : String) :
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
    rw [S.only] at mem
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

theorem part_left (X : CellPart) : n'.store.get? (X.copy (x.id, 0)) = a₁.store.get? (X.copy (x.id, 0)) :=
  (S.copy_left X.index).2 _ (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩)

theorem keys_left (i : Nat) :
    n'.store.storedKeys (copyPlace (x.id, 0) i) = a₁.store.storedKeys (copyPlace (x.id, 0) i) := by
  simp only [Store.storedKeys, (S.copy_left i).2 _ (ov_covers_refl _)]

/-- The copies of the members that completed before hold what they did. -/
theorem copy_kept {act : ActId} (ha : act ∈ ended o n) (i : Nat) :
    n'.store.get? (copyPlace act i) = n.store.get? (copyPlace act i) :=
  (alike S.run S.mem S.first S.step S.runs.matched).copy act ha i

/-- A part that members before left something for is still one. -/
theorem wider {X : CellPart} (hX : X ∈ joinedParts n.store (ended o n) 0 o.site.cells) :
    X ∈ joinedParts n'.store (ended o n') 0 o.site.cells := by
  refine CopyEntries.stored_joined (joinedParts_in hX) ((CopyEntries.joined_stored hX).imp id ?_)
  rintro ⟨key, sub, act, ha, stored⟩
  refine ⟨key, sub, act, by rw [S.ends']; exact List.mem_append_left _ ha, ?_⟩
  simp only [Store.storedKeys, S.copy_kept ha] at stored ⊢
  exact stored

/-- The site is compared at each part the member or one before it left something
for: what the member's copy stores it accessed. -/
theorem stored' {X : CellPart} (hX : X ∈ joinedParts n'.store (ended o n') 0 o.site.cells) : X ∈ o.parts := by
  have inside := joinedParts_in hX
  rcases CopyEntries.joined_stored hX with one | ⟨key, sub, act, ha, stored⟩
  · exact S.run.site.whole X inside one
  rw [S.ends'] at ha
  rcases List.mem_append.mp ha with old | new
  · refine S.run.site.stored X (CopyEntries.stored_joined inside (.inr ⟨key, sub, act, old, ?_⟩))
    simp only [Store.storedKeys, S.copy_kept old] at stored ⊢
    exact stored
  · rw [List.mem_singleton.mp new] at stored
    have listed : (⟨(copyPlace (x.id, 0) X.index).root, [key, 0]⟩ : Place) ∈ n'.touches :=
      Machine.touches_key stored
    rw [S.keys_left] at stored
    obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
    have occ := S.run.site.launch
    have touched := JoinProtection.copyTouched facts.faithful.names occ (facts.sites o.site occ).2 S.run.starts
      (S.run.position.alone.trans (one_on S.runs.goes).1) inside sub stored
    refine S.held X ⟨inside, .inr touched⟩ x.id S.run.listed _ listed ?_
    exact ov_covers_iff.mpr ⟨rfl, by rw [show (X.copy (x.id, 0)).path = [key, 0] from sub]; exact List.prefix_refl _⟩

/-- A part that no member that completed left anything for reads in each of
their copies as the copy started. -/
theorem idle' {X : CellPart} (hX : X ∈ o.parts) (out : X ∉ joinedParts n'.store (ended o n') 0 o.site.cells)
    {act : ActId} (ha : act ∈ ended o n') : n'.store.get? (X.copy act) = X.family.initialCopy := by
  have inside := S.run.waiter.inside X hX
  rw [S.ends'] at ha
  rcases List.mem_append.mp ha with old | new
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp old
    exact (FrameStep.get?_of_root (q := X.copy (y.id, 0)) (S.copy_kept old X.index)).trans
      (S.run.site.idle X hX y hy fun h => out (S.wider h))
  · rw [List.mem_singleton.mp new, S.part_left]
    obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
    have occ := S.run.site.launch
    refine JoinProtection.copyIdle facts.faithful.names occ (facts.sites o.site occ).2 S.run.starts
      (S.run.position.alone.trans (one_on S.runs.goes).1) inside
      (fun one => out (CopyEntries.stored_joined inside (.inl one))) ?_ (.inr fun key sub stored => out ?_)
    · rw [← S.runs.once.acts]
      exact (S.alone _).mpr ((own_acts S.run (a := (x.id, 0)) (Lineage.self _)).mp (first_live S.run))
    · rw [← S.keys_left] at stored
      have last : ((x.id, 0) : ActId) ∈ ended o n' := by
        rw [S.ends']
        exact List.mem_append_right _ List.mem_cons_self
      exact CopyEntries.stored_joined inside (.inr ⟨key, sub, _, last, stored⟩)

/-- What the member leaves of a part: of what the reductions before it leave
there, what the run `varied` holds in its copy. -/
theorem link (red : o.reduced n = some q) {X : CellPart} (hX : X ∈ o.parts) :
    X.family.Leaves (T X) X.family.initialCopy (q.store.get? (o.site.starter.reached X.cell))
        (n'.store.get? (X.copy (x.id, 0))) (v₁.store.get? (X.copy (x.id, 0))) ∧
      X.family.Starts (T X) (q.store.get? (o.site.starter.reached X.cell)) ∧
      (q.store.get? (o.site.starter.reached X.cell) = none ∨
        ∃ w, q.store.get? (o.site.starter.reached X.cell) = some (.owned w) ∧ T X w) := by
  obtain ⟨_, _, copies, r, legal, red', hold, alone, _⟩ := S.run.site.running x later S.first
  obtain rfl : q = r := Option.some.inj (red.symm.trans red')
  obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
  have occ := S.run.site.launch
  have starts := S.run.starts
  have inside := S.run.waiter.inside X hX
  obtain ⟨init, own, pairs⟩ := (facts.sites o.site occ).2 x.id k starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨moveA, moveV⟩ := one_on S.runs.goes
  obtain ⟨_, w, path, strand, _, _, _, _, _, _, leaves⟩ :=
    pairs o.site.start.store copies own legal a₁ (S.run.position.alone.trans moveA)
  obtain ⟨⟨t, look, ok⟩, _⟩ := born occ starts
  have eq : w = v₁ := solo_one (member_nonroot starts) (copies_inv occ starts legal) look ok path
    (alone.trans moveV) (strand.trans S.runs.once.strand.symm)
  obtain ⟨t', look', over⟩ := S.ran
  have left : X.family.Leaves (T X) (o.site.start.store.get? (X.copy (x.id, 0)))
      (copies.get? (X.copy (x.id, 0))) (a₁.store.get? (X.copy (x.id, 0)))
      (w.store.get? (X.copy (x.id, 0))) := leaves t' look' over X inside
  have typed : X.family.Starts (T X) (copies.get? (X.copy (x.id, 0))) ∧
      (copies.get? (X.copy (x.id, 0)) = none ∨
        ∃ w, copies.get? (X.copy (x.id, 0)) = some (.owned w) ∧ T X w) :=
    ⟨(legal.2 X inside).1, (legal.2 X inside).2.1⟩
  rw [hold X hX] at typed left
  rw [init X inside, eq, ← S.part_left X] at left
  exact ⟨left, typed⟩

theorem redirected (X : CellPart) : X.cell.redirectBy st.reach.redirect = o.site.starter.reached X.cell := by
  rw [S.run.known.redirect]
  rfl

theorem parts_apart : SerialJoins.PartsApart st.reach o.parts := by
  intro X hX Y hY ne
  rw [S.redirected, S.redirected]
  exact (near S.run).apart X hX Y hY ne

theorem cell_there {X : CellPart} (hX : X ∈ o.parts) :
    n'.store.placeExists (o.site.starter.reached X.cell) = true := by
  obtain ⟨_, _, _, q, _, red, _, _, _, _, puts⟩ := S.run.site.running x later S.first
  obtain ⟨_, put⟩ := Option.isSome_iff_exists.mp (puts X hX)
  have live := exists_of_put (cell_root S.run red hX) put
  obtain ⟨st', p, look, cells, rfl⟩ := reduced_some.mp red
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  have drop := (dropped_agrees p (acts := ended o n) (p := o.site.starter.reached X.cell) fun act ha name =>
    S.cell_away hX (by rw [S.ends']; exact List.mem_append_left _ ha) name).1.1
  have red' := SerialJoins.cells_exist (q := o.site.starter.reached X.cell) cells fun Y hY => by
    by_cases eq : Y = X
    · rw [eq]
      exact .inr (S.redirected X)
    · rw [S.redirected]
      exact .inl ((near S.run).apart Y (S.run.site.stored Y hY) X hX eq)
  have same := ((alike S.run S.mem S.first S.step S.runs.matched).cell X hX).1.1
  rw [S.redirected] at same
  exact same.symm.trans (red'.symm.trans (drop.trans live))

/-- The reductions with the member's copies leave in each part what the run
`varied` left in its copy. -/
theorem reduced' : ∃ p, reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p ∧
    o.reduced n' = some (p.dropActivations (ended o n')) ∧ ∀ X ∈ o.parts,
      (p.dropActivations (ended o n')).store.get? (o.site.starter.reached X.cell) =
          v₁.store.get? (X.copy (x.id, 0)) ∧
        (p.dropActivations (ended o n')).store.placeExists (o.site.starter.reached X.cell) = true ∧
        X.family.Starts (T X) (v₁.store.get? (X.copy (x.id, 0))) ∧
        (v₁.store.get? (X.copy (x.id, 0)) = none ∨
          ∃ w, v₁.store.get? (X.copy (x.id, 0)) = some (.owned w) ∧ T X w) := by
  obtain ⟨q, red, _⟩ := lowered S.between S.mem S.first
  obtain ⟨st', u, look, cells, eq⟩ := reduced_some.mp red
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  have away : SerialJoins.CopiesApart st.reach (ended o n ++ [(x.id, 0)]) o.parts := by
    intro X hX b hb j root
    rw [S.redirected] at root
    exact S.cell_away hX (by rw [S.ends']; exact hb) _ root
  obtain ⟨_, _, facts⟩ := S.run.stage.all n' S.reach'
  obtain ⟨st', look', _, mode, frames⟩ := S.run.site.waiting
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look')
  have target := fun {X : CellPart} (hX : X ∈ o.parts) =>
    target_facts facts S.occurs S.starter' mode frames (S.run.site.reach st look') (S.run.site.used X hX)
  have typed : ∀ X ∈ o.parts, X.family.Starts (T X) (v₁.store.get? (X.copy (x.id, 0))) ∧
      (v₁.store.get? (X.copy (x.id, 0)) = none ∨
        ∃ w, v₁.store.get? (X.copy (x.id, 0)) = some (.owned w) ∧ T X w) := by
    intro X hX
    obtain ⟨law, mark, _⟩ := target hX
    obtain ⟨leaves, was⟩ := S.link red hX
    exact leaves_typed law mark was leaves
  have more : ∀ X ∈ o.parts, SerialJoins.More (T X) st.reach (x.id, 0) n'.store
      (u.store.get? (X.cell.redirectBy st.reach.redirect)) X (v₁.store.get? (X.copy (x.id, 0))) := by
    intro X hX
    obtain ⟨law, _, admit, takes⟩ := target hX
    have drop := (dropped_agrees u (acts := ended o n) (p := o.site.starter.reached X.cell) fun act ha name =>
      S.cell_away hX (by rw [S.ends']; exact List.mem_append_left _ ha) name).1.2 _ (ov_covers_refl _)
    obtain ⟨leaves, starts, held⟩ := S.link red hX
    rw [eq, ← drop, ← S.redirected] at leaves starts held
    refine ⟨law, ?_, leaves, starts, held, takes, (typed X hX).2⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, rfl⟩, admit⟩
    show n'.store.placeExists (X.cell.redirectBy st.reach.redirect) = true
    rw [S.redirected]
    exact S.cell_there hX
  have ends := S.ends'
  obtain ⟨p, joined, values⟩ := SerialJoins.more_cells (y' := st.id) (a := (x.id, 0)) (m' := n')
    (U := fun X => T X) (w := fun X => v₁.store.get? (X.copy (x.id, 0))) S.parts_apart away S.run.site.stored
    (fun X hX => S.stored' (by rw [ends]; exact hX)) (alike S.run S.mem S.first S.step S.runs.matched)
    (fun X hX out b hb => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact S.run.site.idle X hX y hy out)
    (fun X hX out b hb => S.idle' hX (by rw [ends]; exact out) (by rw [ends]; exact hb))
    (fun X hX => by rw [← ends]; exact S.wider hX) more cells
  rw [← ends] at joined
  refine ⟨p, joined, reduced_some.mpr ⟨st, p, S.starter', joined, rfl⟩, fun X hX => ?_⟩
  have drop := (dropped_agrees p (acts := ended o n') (p := o.site.starter.reached X.cell) fun act ha name =>
    S.cell_away hX ha name).1
  refine ⟨?_, ?_, typed X hX⟩
  · rw [← drop.2 _ (ov_covers_refl _), ← S.redirected]
    exact values X hX
  · refine drop.1.symm.trans (Eq.trans ?_ (S.cell_there hX))
    refine SerialJoins.cells_exist joined fun Y hY => ?_
    by_cases eq : Y = X
    · rw [eq]
      exact .inr (S.redirected X)
    · rw [S.redirected]
      exact .inl ((near S.run).apart Y (S.stored' hY) X hX eq)

/-! ## The site after the step -/

/-- The next member has a start whose copies hold what the parts do. -/
theorem next_start {z : Strand P} (hz : z ∈ later) {s : Store}
    (values : ∀ X ∈ o.parts, X.family.Starts (T X) (s.get? (o.site.starter.reached X.cell)) ∧
      (s.get? (o.site.starter.reached X.cell) = none ∨
        ∃ w, s.get? (o.site.starter.reached X.cell) = some (.owned w) ∧ T X w)) :
    ∃ t, StartFrom T o.site o.parts z.id s t := by
  obtain ⟨kz, starts, _, _⟩ := S.waits hz
  obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
  have occ := S.run.site.launch
  have chosen : ∀ X : CellPart, X.In o.site.cells → X.sub = [] ∨ X ∈ o.parts → X ∈ o.parts := fun X hX how =>
    how.elim (S.run.site.whole X hX) id
  exact start_from facts occ starts S.run.waiter.inside S.run.site.whole values

/-- The site stays open where the next member, if there is one, starts from
copies that hold what the parts do. -/
theorem open_next {b w : Machine P} (red' : o.reduced n' = some q)
    (there : ∀ X ∈ o.parts, q.store.placeExists (o.site.starter.reached X.cell) = true)
    (next : ∀ z l, later = z :: l → b = o.site.start ∧ ∃ t, StartFrom T o.site o.parts z.id q.store t ∧
      w = { o.site.start with store := t }) :
    (went o b w).OpenAt c env T L n' := by
  obtain ⟨st', look, idle, mode, frames⟩ := S.run.site.waiting
  obtain rfl : st = st' := Option.some.inj (S.run.known.look.symm.trans look)
  refine ⟨by rw [← S.run.starts.1]; exact S.run.level, ⟨S.occurs, ⟨st, S.starter', idle, mode, frames⟩,
    fun t ht => ?_, S.run.site.children, ⟨S.run.site.ordered.1, fun z hz => ?_⟩, S.run.site.used,
    S.run.site.whole, fun X hX => S.stored' hX,
    fun X hX y hy out => S.idle' hX out (List.mem_map.mpr ⟨y, hy, rfl⟩), ?_, LevelSite.initialWindows (o := went o b w) rfl⟩⟩
  · obtain rfl : st = t := Option.some.inj (S.starter'.symm.trans ht)
    exact S.run.site.reach st look
  · by_cases here : z = x.id
    · exact ⟨x', here ▸ S.now⟩
    · obtain ⟨w, look⟩ := S.run.site.ordered.2 z hz
      exact ⟨w, (S.strand_same here).trans look⟩
  · intro z l first'
    have eq : later = z :: l := S.split'.2.symm.trans first'
    obtain ⟨rfl, t, start, rfl⟩ := next z l eq
    have inside : ∀ w ∈ z :: l, w ∈ later := fun w hw => by rw [eq]; exact hw
    obtain ⟨kz, starts, _, pos⟩ := S.waits (inside z List.mem_cons_self)
    refine ⟨fun w hw => (S.run.site.running x later S.first).1 w (inside w (List.mem_cons_of_mem _ hw)),
      ⟨kz, starts, pos⟩, t, q, start.legal, red', start.values, .refl _, rfl, rfl, fun X hX => ?_⟩
    have back := put_held (t := q.store) (there X hX) rfl
    rw [← start.values X hX] at back
    exact back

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
    (cells : ∀ cl ∈ o.parts, (o.site.starter.reached cl.cell).root ≠ r) :
    (placed (went o b w) s later).root? r = s.root? r := by
  cases rest : later with
  | nil => rfl
  | cons z l =>
    show ((went o b w).inPlace z s).root? r = _
    have copy' : copyRoot (went o b w) r = false := copy
    rw [inPlace_root, copy', own z (by rw [rest]; exact List.mem_cons_self)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fold_other (fun _ c hc => putAt_other _ _ fun eq => cells c hc eq.symm) s

/-- What the reductions leave at a root no cell is in: nothing at the first
activations of the members that completed, and what the machine holds
elsewhere. -/
theorem reduced_root (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p) {r : Root}
    (cells : ∀ cl ∈ o.parts, (o.site.starter.reached cl.cell).root ≠ r)
    (none_ : (∃ act ∈ ended o n', ∃ name, r = .binding act name) ∨ n'.store.root? r = none) :
    (p.dropActivations (ended o n')).store.root? r = none := by
  by_cases over : ∃ act ∈ ended o n', ∃ name, r = .binding act name
  · obtain ⟨act, ha, name, rfl⟩ := over
    exact SerialJoins.dropped_gone ha
  · rw [SerialJoins.dropped_other fun act ha name eq => over ⟨act, ha, name, eq⟩,
      (SerialJoins.changed_cells joined).roots r fun ⟨cl, hc, eq⟩ =>
        cells cl (S.stored' hc) (by rw [← S.redirected]; exact eq.symm)]
    exact none_.resolve_left over

/-- A place off the cells, the copies and the bindings of the members that
completed shows in the site put back what it does in the machine. -/
theorem placed_observe (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p)
    (next : ∀ z l, later = z :: l → ∃ t, StartFrom T o.site o.parts z.id (p.dropActivations (ended o n')).store t ∧
      w = { o.site.start with store := t })
    {d : Place} (copy : copyRoot o d.root = false)
    (gone : ∀ act ∈ ended o n', ∀ name, d.root ≠ .binding act name)
    (off : ∀ cl ∈ o.parts, (o.site.starter.reached cl.cell).covers d = false) :
    (placed (went o b w) (p.dropActivations (ended o n')).store later).observe d = n'.store.observe d := by
  have quiet : (p.dropActivations (ended o n')).store.observe d = n'.store.observe d := by
    refine (PlaceFrame.agrees_observe (dropped_agrees p gone).1).symm.trans (SerialJoins.kept_cells joined ?_)
    intro cl hc
    rw [S.redirected]
    exact off cl (S.stored' hc)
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
        fold_observe (to := fun X : CellPart => o.site.starter.reached X.cell)
          (v := fun X : CellPart => w.store.get? (X.copy (z.id, 0))) _ _ off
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
        obtain ⟨t, start, eq⟩ := next z l rest
        rw [eq]
        refine start.others _ fun j eq => ?_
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

/-- Each part holds in the site put back what the reductions leave there. -/
theorem placed_cell {s : Store} (next : ∀ z l, later = z :: l → ∃ t, StartFrom T o.site o.parts z.id s t ∧
      w = { o.site.start with store := t })
    (there : ∀ cl ∈ o.parts, s.placeExists (o.site.starter.reached cl.cell) = true) {cl : CellPart}
    (hc : cl ∈ o.parts) :
    (placed (went o b w) s later).placeExists (o.site.starter.reached cl.cell) = true ∧
      (placed (went o b w) s later).get? (o.site.starter.reached cl.cell) =
        s.get? (o.site.starter.reached cl.cell) := by
  cases rest : later with
  | nil => exact ⟨there cl hc, rfl⟩
  | cons z l =>
    have hz : z ∈ later := by rw [rest]; exact List.mem_cons_self
    obtain ⟨_, listed, look, _⟩ := S.after hz
    have value : ∀ d ∈ o.parts, w.store.get? (d.copy (z.id, 0)) = s.get? (o.site.starter.reached d.cell) := by
      obtain ⟨t, start, eq⟩ := next z l rest
      rw [eq]
      exact start.values
    obtain ⟨live, get⟩ := fold_filled (to := fun X : CellPart => o.site.starter.reached X.cell)
      (v := fun X : CellPart => w.store.get? (X.copy (z.id, 0))) o.parts s (near S.run).apart
      (fun d hd => by
        rw [value d hd]
        exact ⟨put_held (there d hd) rfl, there d hd⟩) cl hc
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
    exact ⟨agree.1.trans live, (agree.2 _ (ov_covers_refl _)).trans (get.trans (value cl hc))⟩

/-- Below, once the member's first activation has ended, the site's region
holds what the site put back does. -/
theorem next_root (joined : reduceCells n' st.id st.reach (ended o n') 0 o.site.cells = .ok p)
    (values : ∀ cl ∈ o.parts,
      (p.dropActivations (ended o n')).store.get? (o.site.starter.reached cl.cell) =
          v₁.store.get? (cl.copy (x.id, 0)) ∧
        (p.dropActivations (ended o n')).store.placeExists (o.site.starter.reached cl.cell) = true)
    (next : ∀ z l, later = z :: l → ∃ t, StartFrom T o.site o.parts z.id (p.dropActivations (ended o n')).store t ∧
      w = { o.site.start with store := t })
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
      have cells : ∀ cl ∈ o.parts, (o.site.starter.reached cl.cell).root ≠ .binding act name :=
        fun cl hc root => cell_off S.run hc root S.run.listed pre
      rw [placed_plain copy (fun z hz => Bool.eq_false_iff.mpr fun mine => (S.next_own hz mine).2.2 pre) cells]
      by_cases first : act = (x.id, 0)
      · rw [first, dropped name]
        refine (S.reduced_root joined (by rw [← first]; exact cells) (.inl ⟨_, ?_, name, rfl⟩)).symm
        rw [S.ends']
        exact List.mem_append_right _ List.mem_cons_self
      · obtain ⟨_, _, none', noneV⟩ := S.held_none pre first name
        rw [S.reduced_root joined cells (.inr none'), kept _ fun name' eq => first (by cases eq; rfl)]
        exact S.below_none pre (by rw [S.only]; exact fun h => first (List.mem_singleton.mp h))
          (by rw [S.gone]; exact List.not_mem_nil) reg copy noneV
    · have out : ∀ act name, r = .binding act name → ¬ x.id <+: act.1 := fun act name eq pre =>
        own ⟨act, name, eq, pre⟩
      rw [kept r fun name eq => out _ _ eq (Lineage.self _)]
      refine S.outer_root reg copy out (fun cl hc => ?_) (fun act ha name eq => ?_) fun over d hd off => ?_
      · obtain ⟨live, get⟩ := S.placed_cell (b := b) next (fun d hd => (values d hd).2) hc
        obtain ⟨_, _, facts⟩ := SerialMemberStart.facts S.run
        obtain ⟨_, _, copies, _, legal, _, _, alone, _⟩ := S.run.site.running x later S.first
        have occ := S.run.site.launch
        have held : v₁.store.placeExists (cl.copy (x.id, 0)) = true :=
          Segments.partExists occ (facts.sites o.site occ).2 S.run.starts (born occ S.run.starts).2 legal
            (alone.trans (one_on S.runs.goes).2) (S.run.waiter.inside cl hc)
            ((S.alone _).mpr ((own_acts S.run (a := (x.id, 0)) (Lineage.self _)).mp (first_live S.run)))
        exact ReplayRows.projects_iff.mpr ⟨live.trans held.symm, get.trans (values cl hc).1⟩
      · have ha' : act ∈ ended o n' := by
          rw [S.ends']
          exact List.mem_append_left _ ha
        have cells : ∀ cl ∈ o.parts, (o.site.starter.reached cl.cell).root ≠ r := fun cl hc root =>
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
    rw [S.only, S.gone]
    simp [first]
  have below : act ∈ m'.store.acts ↔ act ∈ n.store.acts ∧ act ∉ ended o n :=
    (S.beside.others act away).trans ((acts act reg).trans (reduced_acts red))
  simp [below, first]

/-- The machines are related after the step, where the machine below is the
starter's step once the member's first activation has ended. -/
theorem level {ps : List Place} (all : ∀ q ∈ os, q.Holds c env ps) {M : Machine P} {y' : Strand P} (dropped : ∀ name, M.store.root? (.binding (x.id, 0) name) = none)
    (kept : ∀ r, (∀ name, r ≠ .binding (x.id, 0) name) → M.store.root? r = m'.store.root? r)
    (acts : ∀ act, act ∈ M.store.acts ↔ act ∈ m'.store.acts ∧ act ≠ (x.id, 0))
    (look : M.strand? o.site.starter.id = some y') (bare : y'.bare = (stacked { o with lowerWindows := none } st later).bare)
    (others : ∀ s, s ≠ o.site.starter.id → M.strand? s = m.strand? s)
    (members : ∀ z, z ∈ M.members ↔
      z ∈ n'.members.map fun (w, key) => (w, { key with taken := key.taken && key.origin.length != L })) :
    ∃ os', n'.LevelSites c env T L os' ∧ M.LevelAt L n' os' ∧ ∀ q ∈ os', q.Holds c env ps := by
  obtain ⟨p, joined, red, values⟩ := S.reduced'
  obtain ⟨b, w, next⟩ : ∃ b w : Machine P, ∀ z l, later = z :: l → b = o.site.start ∧
      ∃ t, StartFrom T o.site o.parts z.id (p.dropActivations (ended o n')).store t ∧
        w = { o.site.start with store := t } := by
    cases rest : later with
    | nil => exact ⟨o.actual, o.varied, fun z l eq => by cases eq⟩
    | cons z l =>
      obtain ⟨t, start⟩ := S.next_start (z := z) (by rw [rest]; exact List.mem_cons_self)
        (s := (p.dropActivations (ended o n')).store) fun X hX => by
          rw [(values X hX).1]
          exact (values X hX).2.2
      refine ⟨o.site.start, { o.site.start with store := t }, fun z' l' eq => ?_⟩
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨rfl, t, start, rfl⟩
  have here : (went o b w).OpenAt c env T L n' := S.open_next red (fun X hX => (values X hX).2.1) next
  refine ⟨wentAll os o b w, S.sites_open here, S.level_of (fun r out => ?_) (fun act out => ?_) ?_ others members,
    went_holds all S.mem⟩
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
      exact S.next_root joined (fun cl hc => ⟨(values cl hc).1, (values cl hc).2.1⟩)
        (fun z l eq => (next z l eq).2) dropped kept hr
    · rw [rest]
      refine (acts act).trans ((S.next_acts joined ha).trans ?_)
      show _ ↔ act ∈ (placed (went o b w) _ later).acts
      rw [placed_acts]
    · rw [known'.lower_starter low, rest, look]
      cases later <;> exact congrArg some bare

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
      readOnly := t.readOnly
      windows := t.windows } := by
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
    stacked { o with lowerWindows := none } st later = { Strand.goto { st with mode := .run } o.site.next with
      frames := later.flatMap (·.frames) ++ (Strand.goto { st with mode := .run } o.site.next).frames
      mode := .run
      pending := []
      holding := st.holding
      readOnly := st.readOnly
      windows := st.windows } := by
  cases later with
  | nil => exact goto_shape (t := { st with mode := .run }) o.site.next rfl idle
  | cons z l =>
    obtain ⟨mode, pending, holding⟩ := blank z List.mem_cons_self
    rw [stacked_cons { o with lowerWindows := none } st l mode holding, pending, List.flatMap_cons]
    rfl

end record

/-! ## The member's last return below -/

section returned
open SerialMemberStep SerialMemberClose SerialMemberCalls

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y : Strand P} {later : List (Strand P)}
  {e : List Effect}

private theorem emptyBoundary (c : C) (before after : Store) (st : Strand P)
    (f : Frame P) (ctl : Control P) :
    windowBoundary c before after st f [] ctl = none := by
  cases ctl <;> rfl

private theorem plainRow (m : Machine P) (st : Strand P) (store : Store) (es : List RowEvent)
    (f : Frame P) (fs : List (Frame P)) (ctl : Control P)
    (none_ : windowBoundary c m.store store st f fs ctl = none)
    (apart : ∀ g ∈ fs, f.origin ≠ g.origin) :
    m.afterStampedRow st.id store es (rowStamp c m store st f fs ctl) =
      ReplaySteps.rowMachine m st.id store es ∧
    windowStrand { st with steps := st.steps + 1 } fs ctl
      (windowBoundary c m.store store st f fs ctl) = { st with steps := st.steps + 1 } := by
  unfold rowStamp
  rw [none_]
  constructor
  · cases fs with
    | nil => cases ctl <;> rfl
    | cons g rest =>
      have diff := apart g List.mem_cons_self
      cases ctl <;> first | rfl | simp [publishedWindow, diff, Machine.afterStampedRow, ReplaySteps.rowMachine, Machine.afterRow]
  · cases ctl <;> cases fs <;> rfl

/-- Where the running member returns from its last function, its starter's step
below returns to the first frame of the next member, or to the starter's own
after the site. -/
theorem member_returned (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id)) (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) {ps : List Place}
    (held : ∀ q ∈ os, q.Holds c env ps) (sub : ∀ p ∈ n₁.touches, p ∈ ps) (empty : x.pending = []) {f : Frame P}
    (frames : x.frames = [f]) {above : Store} {evs : List RowEvent} {r : List Owned}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs (.ret r)) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelatedAt c env T L ps m' (commit n₁ e) := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have between := running_between faithful run
  have listed : o.Holds c env n₁.touches := (held o run.listed).mono sub
  have ne := member_nonroot h.starts
  obtain ⟨_, framesY, ⟨modeY, pendingY, liveY⟩, _⟩ := memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨_, completed, _, _, _, mode, _, _, memberX, memberT, _⟩ := control
  -- The rows of the member, of the two runs and of the starter.
  obtain ⟨v, alone, below, evs', ctl', ⟨lookV, emptyV, framesV, reachV⟩, rowV, checked, rowM, kind, beside, sites,
      claims, twins⟩ :=
    row_lowers faithful run empty mode frames row raw listed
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
  rw [MemberRows.rowThen hend h.look h.live full empty mode frames row] at up
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_row faithful run empty raw listed
  have emptyY : y.pending = [] := by
    rw [pendingY, empty]
    rfl
  have framesM : y.frames =
      f :: (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, frames]
    rfl
  have down := low
  rw [MemberRows.rowThen (run.pair.related.shared.ended.1.trans run.unended) run.starter liveY
    (room faithful run.pair.inside.reaches) emptyY (modeY.trans mode) framesM rowM] at down
  have lookV' : o.varied.strand? v.id = some v := by rw [idV]; exact lookV
  have lookA' : o.actual.strand? v.id = some v := by rw [idV, ← tv]; exact lookA
  -- Neither isolated run has a receiver. In the serial execution the
  -- remaining frames are siblings or the waiting starter, never callers.
  have plainA := plainRow o.actual v storeA evs f [] (.ret r) (emptyBoundary c _ _ _ _ _) (by simp)
  have plainV := plainRow o.varied v alone evs' f [] ctl' (emptyBoundary c _ _ _ _ _) (by simp)
  have plainN := plainRow n x above evs f [] (.ret r) (emptyBoundary c _ _ _ _ _) (by simp)
  rw [plainA.1, plainA.2] at ctlA
  rw [plainV.1, plainV.2] at ctlV
  rw [plainN.1, plainN.2] at up
  obtain ⟨inside, apart⟩ := window_frames h run.first
  have under := (inside f (by rw [frames]; exact List.mem_cons_self)).1
  let rest := later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
  have separate : windowBoundary c m.store below y f rest ctl' = none := by
    cases eq : rest with
    | nil => exact emptyBoundary _ _ _ _ _ _
    | cons g gs =>
      apply ReplayPlaces.windowBoundary_other
      intro same
      apply apart g (show g ∈ rest by rw [eq]; exact List.mem_cons_self)
      exact same ▸ under
  have plainM := plainRow m y below (evs'.map (RowEvent.onStack o.site x.id)) f rest ctl' separate
    (fun g mem eq => apart g mem (eq ▸ under))
  rw [plainM.1, plainM.2] at down
  -- The run `varied` returns too: its record completes as that of the run from the launch does.
  obtain ⟨resA, strandA⟩ := last_strand (t := { v with steps := v.steps + 1 }) memberT namedV ctlA
    (row_look v.id storeA evs lookA')
  have strandA : uc.strand? v.id = _ := strandA
  have twins : wc.strand? v.id = uc.strand? v.id := by
    rw [idV]
    exact tw.strand
  obtain ⟨r', rfl⟩ : ∃ r', ctl' = .ret r' := Classical.byContradiction fun no => by
    have turnV := turned calls' (fun _ r eq => no ⟨r, eq⟩) ctlV
    have strandV := turnV.strand (row_look v.id alone evs' lookV')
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
  have strandM := turnM.strand (row_look y.id below (evs'.map (RowEvent.onStack o.site x.id))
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
  have both := SerialRowShared.like_same like (same_ended _ y.id f.act) (.refl _)
  have shared : (commit m₁ e).LevelShared (commit n₁ e) := by
    rw [eqM, eqN]
    exact like_shared both _ _ e
  have members := both.members
  -- The member's record and the runs after the step.
  obtain ⟨res, strandN⟩ := last_strand (t := { x with steps := x.steps + 1 }) memberX namedX up
    (row_look x.id above evs h.look)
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
  have only : x.activations = [(x.id, 0)] := by
    simp only [Strand.activations, frames, empty, act, List.map_cons, List.map_nil, List.filterMap_nil,
      List.append_nil]
  have gone : x'.activations = [] := by
    rw [record]
    simp only [Strand.activations, empty, List.map_nil, List.filterMap_nil, List.append_nil]
  have freed := frees_none n empty
  have frees : ∀ r, ¬ n.Frees x r := fun r no => by
    rw [freed] at no
    exact no
  have stores : o.site.Beside o.parts x.id m.store (fun a => a ∈ x.activations ∨ a ∈ x'.activations)
      (RowEvent.accesses evs') (n.Frees x)
      (ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).store
      (commit wc eV).store := by
    have acts : (fun a => a ∈ x.activations ∨ a ∈ x'.activations) = (· ∈ x.activations) := by
      funext a
      rw [gone]
      simp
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
      held := listed
      only := only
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
  -- A live member cannot own an origin already owned by the waiting starter.
  have away : ∀ entry ∈ st.windows, ¬ x.id <+: entry.1.1 := by
    intro entry mem under
    have parent := (state h).get h.waiter.look
    have le := Lineage.lengthLe ((parent.windowOwners entry mem).longest x.id ⟨x, h.look⟩ under)
    have bound := Lineage.lengthLe parent.owner.under
    obtain ⟨i, xi⟩ := h.waiter.members x.id h.listed
    rw [xi, List.length_append, List.length_singleton] at le
    omega
  have saved : y.windows = o.lowerWindows.getD st.windows := congrArg Strand.windows bare₀
  have restored := finished_windows (h.site.carried st h.known.look x later run.first y saved away) frames
  have clear := saved.symm.trans restored
  rw [clear] at bare₀
  have blank : ∀ z ∈ later, z.mode = .run ∧ z.pending = [] ∧ z.holding = [] := by
    intro z hz
    obtain ⟨_, starts, _⟩ := S.waits hz
    obtain ⟨_, _, mode, pending, _, _, holding⟩ :=
      SerialMemberShared.born_blank h.site.launch starts ((h.site.running x later run.first).1 z hz)
    exact ⟨mode, pending, holding⟩
  have bare : (after { y with steps := y.steps + 1 } f
      (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
      ((ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id))).counts f.origin).acts
      (.ret r')).bare = (stacked { o with lowerWindows := none } st later).bare := by
    rw [stacked_idle (o := o) h.waiter.idle blank]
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
  obtain ⟨os', sites', holds, held'⟩ := S.level held (M := commit m₁ e)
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
          rw [StrandOrigins.strand?_same (same_ended _ y.id f.act).strands,
            row_look y.id below _ (by rw [idY]; exact run.starter)] at old
          have steps := congrArg Strand.steps (Option.some.inj old)
          have steps : y.steps = y.steps + 1 := steps
          omega
      rw [eqM]
      exact (FrameStep.strand?_setStrand_other _ fun eq => other (eq.trans (Yid.trans idY))).trans
        ((StrandOrigins.strand?_same (same_ended _ y.id f.act).strands s).trans
          (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ _ _ _) s)))
    (by rw [eqM, eqN]; exact members)
  exact ⟨kept, _, turn,
    related_of ⟨faithful, serial_tail (src := .strand x.id) run.pair.outside early step⟩ shared sites' holds held'⟩

end returned

end Kernel.SerialReturn
