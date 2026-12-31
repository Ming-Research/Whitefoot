module

public import Whitefoot.ConcurrencyProof.SerialApart
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.ReplayEdits
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-!
# A join's reductions in two stores that agree at the cells

`SerialJoins.same_cells` compares the reductions in two stores that hold the
same roots. A member that runs may write beside a cell in the cell's own root,
so its machines before and after a step agree at the cells and at the copies
alone. The reductions read no more (`like_cells`), so what a site put back
starts from is the same after such a step (`Known.reduced_like`), and they
leave what no cell covers (`kept_cells`), as writes at other places do
(`fold_observe`).
-/

@[expose] public section


namespace Kernel.SerialJoins

variable {P : Type} {m m' n : Machine P} {y y' : StrandId} {r : StrandReach} {acts : List ActId}

/-- The two stores hold the same at the cells, down their subtrees, and at the
copies of the members `acts`. -/
structure Alike (r : StrandReach) (acts : List ActId) (parts : List CellPart) (s t : Store) : Prop where
  cell : ∀ cl ∈ parts, StorePut.Agrees s t (cl.cell.redirectBy r.redirect)
  copy : ∀ a ∈ acts, ∀ j, t.get? (copyPlace a j) = s.get? (copyPlace a j)

/-- No cell is in a root of a member's copy. -/
def CopiesApart (r : StrandReach) (acts : List ActId) (parts : List CellPart) : Prop :=
  ∀ cl ∈ parts, ∀ a ∈ acts, ∀ j, (cl.cell.redirectBy r.redirect).root ≠ (copyPlace a j).root

theorem Alike.emit {parts : List CellPart} (same : Alike r acts parts m.store m'.store) (ks ks' : List EvKind) :
    Alike r acts parts (m.emit y ks).store (m'.emit y' ks').store := by
  rw [FrameStep.emit_store, FrameStep.emit_store]
  exact same

/-- A write that succeeds in one of two stores that agree at its place
succeeds in the other, and every agreement stays. -/
theorem like_write {hs : List ObjId} {p : Place} {v : Held} (same : StorePut.Agrees m.store m'.store p)
    (ok : lifecycleWrite m y hs p v = .ok n) :
    ∃ n', lifecycleWrite m' y' hs p v = .ok n' ∧
      (∀ q, StorePut.Agrees m.store m'.store q → StorePut.Agrees n.store n'.store q) ∧
      ∀ q : Place, q.root ≠ p.root → n.store.get? q = m.store.get? q ∧ n'.store.get? q = m'.store.get? q := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t defined put
    cases ok
    have parts := defined
    simp only [Access.defined, Bool.and_eq_true] at parts
    have live : m.store.placeExists p = true := parts.1.1
    have live' : m'.store.placeExists p = true := same.1.1.symm.trans live
    obtain ⟨t', put'⟩ := StorePut.Agrees.putDefined (s := m'.store) (t := m.store)
      ⟨StorePut.agrees_symm same.1, same.2.symm⟩ live put
    have defined' : ({ kind := .write, place := p } : Access).defined m'.store hs = true := by
      unfold Access.defined at defined ⊢
      dsimp only at defined ⊢
      rw [live']
      rw [live] at defined
      exact defined
    refine ⟨({ m' with store := t' } : Machine P).emit y'
      (EvKind.ofWrite { kind := .write, place := p } p v), ?_, ?_, ?_⟩
    · simp only [lifecycleWrite, defined', put']
    · intro q hq
      rw [FrameStep.emit_store, FrameStep.emit_store]
      exact hq.put put put' live live'
    · intro q ne
      rw [FrameStep.emit_store, FrameStep.emit_store]
      exact ⟨StorePut.putOther put ne, StorePut.putOther put' ne⟩
  · cases ok

theorem like_wrote {parts : List CellPart} (apart : CopiesApart r acts parts)
    (same : Alike r acts parts m.store m'.store) {cl : CellPart} (mem : cl ∈ parts) {hs : List ObjId} {v : Held}
    (ok : lifecycleWrite m y hs (cl.cell.redirectBy r.redirect) v = .ok n) :
    ∃ n', lifecycleWrite m' y' hs (cl.cell.redirectBy r.redirect) v = .ok n' ∧
      Alike r acts parts n.store n'.store := by
  obtain ⟨n', wrote, keep, other⟩ := like_write (y' := y') (same.cell cl mem) ok
  refine ⟨n', wrote, fun c hc => keep _ (same.cell c hc), fun a ha j => ?_⟩
  have ne := Ne.symm (apart cl mem a ha j)
  rw [(other _ ne).1, (other _ ne).2]
  exact same.copy a ha j

/-! ## One reduction, evaluated -/

theorem write_held {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    n.store.get? p = some v := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact StateProof.get?_put_self put
  · cases ok

/-- The value a copy that holds one gives. -/
def operand (h : Option Held) : Option Owned :=
  match h with
  | some (.owned w) => some w
  | _ => none

/-- The values the copies of a part hold. -/
def copyValues (s : Store) (acts : List ActId) (x : CellPart) : List Owned :=
  acts.filterMap fun a => operand (s.get? (x.copy a))

theorem reduce_op {e : Owned} {op : Owned → Owned → Owned} {x : CellPart} {u : Owned}
    (fam : x.family = .op e op) (held : m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u)) :
    reduceCell m y r acts x =
      if (copyValues m.store acts x).length != acts.length then .error "a member's copy holds no value"
      else lifecycleWrite (m.emit y (EvKind.access { kind := .read, place := x.cell.redirectBy r.redirect } ::
          acts.map fun a => EvKind.access { kind := .read, place := x.copy a })) y r.writeHolding
        (x.cell.redirectBy r.redirect) (.owned ((copyValues m.store acts x).foldl op u)) := by
  unfold reduceCell
  first
    | (simp only [fam, held]; done)
    | (simp only [fam, held]; rfl)

theorem reduce_mark {v : Owned} {x : CellPart} (fam : x.family = .mark v) :
    reduceCell m y r acts x =
      if (acts.any fun a => (m.store.get? (x.copy a)).isSome) = true then
        lifecycleWrite (m.emit y (acts.map fun a => EvKind.access { kind := .read, place := x.copy a })) y
          r.writeHolding (x.cell.redirectBy r.redirect) (.owned v)
      else .ok (m.emit y (acts.map fun a => EvKind.access { kind := .read, place := x.copy a })) := by
  unfold reduceCell
  first
    | (simp only [fam]; done)
    | (simp only [fam]; rfl)

/-- What an operation's reduction that is defined read and left. -/
theorem reduced_op {e : Owned} {op : Owned → Owned → Owned} {x : CellPart} (fam : x.family = .op e op)
    (ok : reduceCell m y r acts x = .ok n) : ∃ u, m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u) ∧
      (copyValues m.store acts x).length = acts.length ∧
      n.store.get? (x.cell.redirectBy r.redirect) = some (.owned ((copyValues m.store acts x).foldl op u)) := by
  cases held : m.store.get? (x.cell.redirectBy r.redirect) with
  | none =>
    unfold reduceCell at ok
    simp [fam, held] at ok
  | some h =>
    cases h with
    | owned u =>
      rw [reduce_op fam held] at ok
      split at ok
      · cases ok
      · rename_i count
        exact ⟨u, rfl, by simpa using count, write_held ok⟩
    | ref _ =>
      unfold reduceCell at ok
      simp [fam, held] at ok
    | range _ _ =>
      unfold reduceCell at ok
      simp [fam, held] at ok

/-- `same_cell`, where the stores agree at the cells alone. -/
theorem like_cell {parts : List CellPart} (apart : CopiesApart r acts parts)
    (same : Alike r acts parts m.store m'.store) {cl : CellPart} (mem : cl ∈ parts)
    (ok : reduceCell m y r acts cl = .ok n) :
    ∃ n', reduceCell m' y' r acts cl = .ok n' ∧ Alike r acts parts n.store n'.store := by
  have cell : m'.store.get? (cl.cell.redirectBy r.redirect) = m.store.get? (cl.cell.redirectBy r.redirect) :=
    ((same.cell cl mem).1.2 _ (ov_covers_refl _)).symm
  have copy : ∀ a ∈ acts, m'.store.get? (cl.copy a) = m.store.get? (cl.copy a) := fun a ha =>
    FrameStep.get?_of_root (q := cl.copy a) (same.copy a ha cl.index)
  cases fam : cl.family with
  | op e op =>
    have values : copyValues m'.store acts cl = copyValues m.store acts cl := by
      unfold copyValues
      exact WinFacts.filterMap_congr_mem _ fun a ha => by rw [copy a ha]
    obtain ⟨u, held, _⟩ := reduced_op fam ok
    rw [reduce_op fam held] at ok
    split at ok
    · cases ok
    · rename_i count
      obtain ⟨n', wrote, done⟩ := like_wrote (y' := y') apart (same.emit (y := y) (y' := y') _
        (EvKind.access { kind := .read, place := cl.cell.redirectBy r.redirect } ::
          acts.map fun a => EvKind.access { kind := .read, place := cl.copy a })) mem ok
      refine ⟨n', ?_, done⟩
      rw [reduce_op fam (cell.trans held), values]
      exact (ite_eq_right count).trans wrote
  | mark v =>
    have marks : (acts.any fun a => (m'.store.get? (cl.copy a)).isSome) =
        acts.any fun a => (m.store.get? (cl.copy a)).isSome :=
      any_like _ fun a ha => by rw [copy a ha]
    rw [reduce_mark fam] at ok
    split at ok
    · rename_i test
      obtain ⟨n', wrote, done⟩ := like_wrote (y' := y') apart (same.emit (y := y) (y' := y') _
        (acts.map fun a => EvKind.access { kind := .read, place := cl.copy a })) mem ok
      refine ⟨n', ?_, done⟩
      rw [reduce_mark fam, marks]
      exact (ite_eq_left test).trans wrote
    · rename_i test
      cases ok
      refine ⟨_, ?_, same.emit (y := y) (y' := y') _
        (acts.map fun a => EvKind.access { kind := .read, place := cl.copy a })⟩
      rw [reduce_mark fam, marks]
      exact ite_eq_right test

theorem like_parts {parts : List CellPart} (apart : CopiesApart r acts parts) :
    ∀ {cs : List CellPart} {m m' n : Machine P}, (∀ cl ∈ cs, cl ∈ parts) →
      Alike r acts parts m.store m'.store → reduceParts m y r acts cs = .ok n →
        ∃ n', reduceParts m' y' r acts cs = .ok n' ∧ Alike r acts parts n.store n'.store
  | [], m, m', n, _, same, ok => by
    simp only [reduceParts, Except.ok.injEq] at ok
    subst ok
    exact ⟨m', rfl, same⟩
  | cl :: cs, m, m', n, sub, same, ok => by
    cases h : reduceCell m y r acts cl with
    | error e => simp [reduceParts, h] at ok
    | ok u =>
      simp only [reduceParts, h] at ok
      obtain ⟨u', h', same'⟩ := like_cell (y' := y') apart same (sub cl List.mem_cons_self) h
      obtain ⟨n', ok', done⟩ := like_parts apart (fun c hc => sub c (List.mem_cons_of_mem _ hc)) same' ok
      exact ⟨n', by simp only [reduceParts, h', ok'], done⟩

theorem like_cells {parts : List CellPart} (apart : CopiesApart r acts parts) {cells : List Cell}
    (sub : ∀ cl ∈ joinedParts m.store acts 0 cells, cl ∈ parts) (same : Alike r acts parts m.store m'.store)
    (ok : reduceCells m y r acts 0 cells = .ok n) :
    ∃ n', reduceCells m' y' r acts 0 cells = .ok n' ∧ Alike r acts parts n.store n'.store := by
  have joined : joinedParts m'.store acts 0 cells = joinedParts m.store acts 0 cells :=
    joinedParts_congr same.copy cells 0
  unfold reduceCells at ok ⊢
  rw [joined]
  exact like_parts apart sub (same.emit _ _) ok

/-! ## What the reductions leave -/

theorem kept_write {hs : List ObjId} {p q : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n)
    (away : p.covers q = false) : n.store.observe q = m.store.observe q := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact (PlaceFrame.put_observe put away).symm
  · cases ok

theorem kept_cell {cl : CellPart} {q : Place} (ok : reduceCell m y r acts cl = .ok n)
    (away : (cl.cell.redirectBy r.redirect).covers q = false) : n.store.observe q = m.store.observe q := by
  obtain ⟨i, below, p, family⟩ := cl
  cases family with
  | op e op =>
    simp only [reduceCell] at ok
    split at ok
    · split at ok
      · cases ok
      · have kept := kept_write ok away
        rwa [FrameStep.emit_store] at kept
    · cases ok
  | mark x =>
    simp only [reduceCell] at ok
    split at ok
    · have kept := kept_write ok away
      rwa [FrameStep.emit_store] at kept
    · cases ok
      rw [FrameStep.emit_store]

/-- A join's reductions leave each place that no part they combine covers as it
was. -/
theorem kept_cells {q : Place} {cells : List Cell} (ok : reduceCells m y r acts 0 cells = .ok n)
    (away : ∀ cl ∈ joinedParts m.store acts 0 cells, (cl.cell.redirectBy r.redirect).covers q = false) :
    n.store.observe q = m.store.observe q := by
  unfold reduceCells at ok
  exact reduceParts_keeps (R := fun u => u.store.observe q = m.store.observe q) ok
    (by rw [FrameStep.emit_store]) fun _ _ x mem before one => (kept_cell one (away x mem)).trans before

end Kernel.SerialJoins

namespace Kernel.SerialSites

open SerialJoins

variable {P : Type} {n n' r : Machine P} {o : LevelSite P} {st : Strand P}

/-- Writes that do not cover a place leave what it shows. -/
theorem fold_observe {α : Type} {p : Place} {to : α → Place} {v : α → Option Held} : ∀ (l : List α) (s : Store),
    (∀ c ∈ l, (to c).covers p = false) →
    (l.foldl (fun s c => putAt s (to c) (v c)) s).observe p = s.observe p
  | [], _, _ => rfl
  | c :: l, s, off => by
    have first : (putAt s (to c) (v c)).observe p = s.observe p := by
      unfold putAt
      cases put : s.put (to c) (v c) with
      | none => rfl
      | some t => exact (PlaceFrame.put_observe put (off c List.mem_cons_self)).symm
    exact (fold_observe l _ fun d hd => off d (List.mem_cons_of_mem _ hd)).trans first

/-- A root exists in both stores where its activation does. -/
theorem exists_like {s t : Store} {r : Root}
    (acts : ∀ a name, r = .binding a name → (a ∈ s.acts ↔ a ∈ t.acts)) : s.rootExists r = t.rootExists r := by
  cases r with
  | binding a name =>
    show s.acts.contains a = t.acts.contains a
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact acts a name rfl
  | _ => rfl

/-- Ending activations a place is in none of changes nothing at the place. -/
theorem dropped_agrees (M : Machine P) {acts : List ActId} {p : Place}
    (off : ∀ a ∈ acts, ∀ name, p.root ≠ .binding a name) :
    StorePut.Agrees M.store (M.dropActivations acts).store p := by
  have root := dropped_other (m := M) off
  refine ⟨ReplayEdits.agrees_of_root root.symm (exists_like fun a name eq => ?_), ?_⟩
  · rw [StrandOrigins.mem_dropAll]
    exact ⟨fun there => ⟨there, fun gone => off a gone name eq⟩, fun both => both.1⟩
  · have parent : (M.dropActivations acts).store.get? ⟨p.root, p.path.dropLast⟩ =
        M.store.get? ⟨p.root, p.path.dropLast⟩ := FrameStep.get?_of_root root
    unfold Store.selectsEntry
    rw [parent]

/-- The reductions of a site read its cells and the copies of the members that
completed: where another machine agrees there, they are defined there and
leave the cells the same. -/
theorem Known.reduced_like (k : Known o n st) (starter : n'.strand? o.site.starter.id = some st)
    (ends : ended o n' = ended o n)
    (off : ∀ cl ∈ o.parts, ∀ a ∈ ended o n, ∀ name,
      (o.site.starter.reached cl.cell).root ≠ .binding a name)
    (same : Alike st.reach (ended o n) o.parts n.store n'.store) (red : o.reduced n = some r) :
    ∃ r', o.reduced n' = some r' ∧ ∀ cl ∈ o.parts,
      StorePut.Agrees r.store r'.store (o.site.starter.reached cl.cell) := by
  obtain ⟨st', q, look, cells, rfl⟩ := reduced_some.mp red
  cases Option.some.inj (k.look.symm.trans look)
  have to : ∀ cl : CellPart, cl.cell.redirectBy st.reach.redirect = o.site.starter.reached cl.cell := by
    intro cl
    rw [k.redirect]
    rfl
  have apart : CopiesApart st.reach (ended o n) o.parts := by
    intro cl hc a ha j
    rw [to]
    exact off cl hc a ha _
  obtain ⟨q', cells', done⟩ := like_cells (y' := st.id) apart k.stored same cells
  refine ⟨q'.dropActivations (ended o n), reduced_some.mpr
    ⟨st, q', starter, by rw [ends]; exact cells', by rw [ends]⟩, fun cl hc => ?_⟩
  have agree := done.cell cl hc
  rw [to] at agree
  have before := dropped_agrees q (off cl hc)
  exact .compose ⟨StorePut.agrees_symm before.1, before.2.symm⟩
    (agree.compose (dropped_agrees q' (off cl hc)))

end Kernel.SerialSites
