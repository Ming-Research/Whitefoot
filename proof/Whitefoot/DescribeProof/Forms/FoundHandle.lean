import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.DescribeProof.Forms.Walks
import Whitefoot.OwnProofs.StrandLocal

/-!
# The handles read by a successful begin (part L8, #2123)

The header names one object or several. Its row reads the handles one after
another and then writes the bindings, so no walk of a handle finds a store
other than the one the row began at. Recover each walk and its read, the
writes, and the block entry the row will go on to after the wait.
-/

namespace Kernel.FormsProof

open DescribeProof

section Rows

variable {P : Type}

/-- The row makes no access but reads and consumptions. -/
private def Unwritten : Row P → Prop
  | .read _ k => ∀ h, Unwritten (k h)
  | .consume _ k _ => ∀ h, Unwritten (k h)
  | .outside _ | .finish _ => True
  | .write .. | .claim .. => False

private theorem unwritten_row : OperandRelation (fun (r _ : Row P) => Unwritten r) where
  outside := fun _ => trivial
  read := fun _ {_ _} h => h
  consume := fun _ {_ _} _ h => h

private theorem prefix_unwritten {r : StrandReach} {start row : Row P} {s u : Store} {es : List RowEvent}
    (path : RowPrefix r start s row u es) (first : Unwritten start) :
    Unwritten row ∧ ∀ a ∈ RowEvent.accesses es, a.kind ≠ .write := by
  induction path with
  | entry => exact ⟨first, fun _ mem => by cases mem⟩
  | @step before v prior a added next last path move ih =>
    obtain ⟨here, old⟩ := ih
    have now : Unwritten next ∧ a.kind ≠ .write := by
      cases move with
      | read eq _ _ => exact ⟨here _, by rw [eq]; exact fun h => by cases h⟩
      | consume eq _ _ _ => exact ⟨here _, by rw [eq]; exact fun h => by cases h⟩
      | write => exact here.elim
      | claim => exact here.elim
    refine ⟨now.1, fun b mem => ?_⟩
    rw [RowEvent.accesses_append, move.one_access] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact old b mem
    · rw [List.mem_singleton.mp mem]
      exact now.2

private theorem prefix_store {r : StrandReach} {start row : Row P} {s u : Store} {es : List RowEvent}
    (path : RowPrefix r start s row u es) (reads : ∀ a ∈ RowEvent.accesses es, a.kind = .read) : u = s := by
  induction path with
  | entry => rfl
  | @step before v prior a added next last path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads
    exact (move.read_store (reads a (List.mem_append_right _ List.mem_cons_self))).trans
      (ih fun b mem => reads b (List.mem_append_left _ mem))

private theorem writes_finish {r : StrandReach} {ws : List (Place × Held)} {s t : Store} {acc evs : List RowEvent}
    {c ctl : Control P} (ran : execRow r (writeAll ws (.finish c)) s acc = .ok t evs ctl) : ctl = c :=
  own_execRow_finishes r (Q := fun x => x = c) (RowFinishes.of_writeAll (.finish c rfl)) ran

/-- Each of a batch of writes is in the log. -/
private theorem writes_logged {r : StrandReach} (plain : r.redirect = []) {rest : Row P} {w : Place × Held}
    {t : Store} {evs : List RowEvent} {ctl : Control P} : ∀ {ws : List (Place × Held)} {s : Store} {acc : List RowEvent},
      w ∈ ws → execRow r (writeAll ws rest) s acc = .ok t evs ctl →
        RowEvent.access { kind := .write, place := w.1 } none ∈ evs
  | [], _, _, mem, _ => by cases mem
  | (p, v) :: ws, s, acc, mem, ran => by
    have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
    simp only [writeAll, execRow, same] at ran
    split at ran
    · rcases List.mem_cons.mp mem with here | mem
      · obtain ⟨more, eq⟩ := own_execRow_extends r _ _ _ _ _ _ ran
        rw [here, eq]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold RowEvent.ofWrite
        split <;> simp
      · exact writes_logged plain mem ran
    · cases ran

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

/-- A completed row that begins with the lookups of handles comes to what it
does with their objects, and looks each up in the store it began at. -/
private theorem handles_ran {r : StrandReach} (plain : r.redirect = []) {t : Store} {evs : List RowEvent}
    {ctl : Control P} (only : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.kind = .write) :
    ∀ {ps : List Tree} {k : List ObjId → Row P} {s : Store} {acc : List RowEvent},
      execRow r (withHandles prm src act scope fuel ps k) s acc = .ok t evs ctl →
      (∃ os more, os.length = ps.length ∧ execRow r (k os) s more = .ok t evs ctl) ∧
      ∀ p ∈ ps, ∃ i events place, Passes (P := P) r s (withPlace prm src act scope fuel p) (.gives s events place) ∧
        ({ kind := .read, place := place.place } : Access).defined s r.holding = true ∧
        s.get? place.place = some (.owned (.handle i)) ∧
        ∀ a ∈ RowEvent.accesses events ++ [{ kind := .read, place := place.place }],
          a.kind = .read ∧ a ∈ RowEvent.accesses evs
  | [], k, s, acc, ran => ⟨⟨[], acc, rfl, ran⟩, fun _ mem => by cases mem⟩
  | q :: ps, k, s, acc, ran => by
    obtain ⟨fin, walk, passes⟩ := ends_place (P := P) (r := r) prm src act scope fuel q s
    rw [withHandles] at ran
    cases fin with
    | stops why =>
      simp only [Walks] at walk
      rw [walk] at ran
      cases ran
    | gives u es place =>
      have passes : ∀ k, RowPrefix r (withPlace prm src act scope fuel q k) s (k place) u es := passes
      have quiet : ∀ a ∈ RowEvent.accesses es, a.kind ≠ .write :=
        (prefix_unwritten (passes fun _ => .outside "")
          ((unwritten_row.operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun _ => trivial)).2
      simp only [Walks] at walk
      rw [walk] at ran
      have same : place.place.redirectBy r.redirect = place.place := by rw [plain]; rfl
      simp only [execRow, same] at ran
      split at ran
      · rename_i held defined got
        split at ran
        · rename_i o
          obtain ⟨more, eq⟩ := own_execRow_extends r _ _ _ _ _ _ ran
          have logged : ∀ a ∈ RowEvent.accesses es ++ [{ kind := .read, place := place.place }],
              a ∈ RowEvent.accesses evs := by
            intro a mem
            rw [eq, RowEvent.accesses_append, RowEvent.accesses_append, RowEvent.accesses_append]
            rcases List.mem_append.mp mem with mem | mem
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
            · exact List.mem_append_left _ (List.mem_append_right _ mem)
          have reads : ∀ a ∈ RowEvent.accesses es, a.kind = .read := fun a mem =>
            Classical.byContradiction fun nonread =>
              quiet a mem (only a (logged a (List.mem_append_left _ mem)) nonread)
          obtain rfl := prefix_store (passes fun _ => .outside "") reads
          obtain ⟨⟨os, rest, len, done⟩, walks⟩ := handles_ran plain only (k := fun os => k (o :: os)) ran
          refine ⟨⟨o :: os, rest, congrArg Nat.succ len, done⟩, fun p mem => ?_⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · refine ⟨o, es, place, passes, defined, got, fun a mem => ⟨?_, logged a mem⟩⟩
            rcases List.mem_append.mp mem with mem | mem
            · exact reads a mem
            · rw [List.mem_singleton.mp mem]
          · exact walks p mem
        · cases ran
      · cases ran

end Rows

/-- What the row of a begin did for each target of its header. The hypothesis
`only` is what the node of the row says of its log. -/
theorem found_handles {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {s0 : Tree} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {o : ObjId} {hd : Atomic} {next : SourcePt}
    (plain : r.redirect = []) (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (only : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.kind = .write)
    (ran : execRow r (sourceRowOf prm src posInfo pt act) s [] = .ok t evs (.atomicBegin o hd next)) :
    (∃ entry : Arrival, enterWith fn.body pt.pos 0 = some entry ∧
      next = { fn := pt.fn, pos := entry.1.1, phase := entry.1.2 }) ∧
    (∀ z ∈ atomicTargets s0.stmt,
      RowEvent.access { kind := .write, place := Place.binding act (binderName z.1 (pt.pos ++ [0])) } none ∈ evs) ∧
    ∀ z ∈ atomicTargets s0.stmt, ∃ i events place, Passes (P := SourcePt) r s
        (withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) z.2) (.gives s events place) ∧
      ({ kind := .read, place := place.place } : Access).defined s r.holding = true ∧
      s.get? place.place = some (.owned (.handle i)) ∧
      ∀ a ∈ RowEvent.accesses events ++ [{ kind := .read, place := place.place }],
        a.kind = .read ∧ a ∈ RowEvent.accesses evs := by
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info stands
  have stage : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, caller, fn_, info, stmt, scope, stage, Opening.whole_atomic kind] at ran
  simp only [stmtRow, first, Formed.early0, stmt, kind, scope, fuels, ↓reduceIte] at ran
  split at ran
  · cases ran
  · cases ran
  · rename_i entry _ entered
    obtain ⟨⟨os, more, len, done⟩, walks⟩ := handles_ran plain only ran
    try dsimp only at done
    rw [List.length_map] at len
    split at done
    · have eq := (Control.atomicBegin.inj (writes_finish done)).2.2
      refine ⟨⟨entry, entered, eq⟩, fun z hz => ?_, fun z hz => walks z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩)⟩
      obtain ⟨j, _, pair⟩ := zip_of_left len.symm hz
      exact writes_logged (w := (Place.binding act (binderName z.1 (pt.pos ++ [0])), .ref ⟨.state j, []⟩)) plain
        (List.mem_map.mpr ⟨(z, j), pair, rfl⟩) done
    · cases done

open StrandLocal

section Repeat

variable {r r' : StrandReach} {s u t : Store} {Z : Root → Prop} {id : StrandId}

private theorem defined_again (same : SameOn Z s t) {a : Access}
    (near : Readable id [] a.place.root) (kept : Z a.place.root)
    (defined : a.defined s r.holding = true) : a.defined t r'.holding = true := by
  have admitted : a.admitted r'.holding = a.admitted r.holding := by
    unfold Access.admitted
    cases eq : a.place.root with
    | state o => rw [eq] at near; cases near
    | _ => rfl
  have exists_ : t.placeExists a.place = s.placeExists a.place := same.placeExists _ kept
  have holds : t.holds a.place = s.holds a.place := same.holds _ kept
  rwa [Access.defined, exists_, holds, admitted]

/-- A prefix of reads takes the same branches when each root read is
unchanged. Reads of local bindings and constants do not depend on the
objects the strand holds. -/
private theorem prefix_again {start row : Row SourcePt} {events : List RowEvent}
    (path : RowPrefix r start s row u events) (same : SameOn Z s t)
    (redirect : r'.redirect = r.redirect)
    (reads : ∀ a ∈ RowEvent.accesses events, a.kind = .read ∧ Readable id [] a.place.root ∧ Z a.place.root) :
    u = s ∧ ∀ acc, execRow r' start t acc = execRow r' row t (acc ++ events) := by
  induction path with
  | entry => exact ⟨rfl, fun acc => by rw [List.append_nil]⟩
  | @step before v prior a added next last path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads
    obtain ⟨eq, repeat_⟩ := ih fun b mem => reads b (List.mem_append_left _ mem)
    subst v
    obtain ⟨read, near, kept⟩ := reads a (List.mem_append_right _ List.mem_cons_self)
    cases move with
    | @read p k _ _ value ha hd hg =>
      refine ⟨rfl, fun acc => ?_⟩
      rw [repeat_, ← List.append_assoc]
      have got : t.get? a.place = s.get? a.place := same.get? _ kept
      have advance : RowAdvance r' (.read p k) t a [.access a none] (k value) t :=
        .read (by rw [redirect]; exact ha) (defined_again same near kept hd) (got.trans hg)
      exact advance.runs _
    | consume ha _ _ _ | write ha _ _ | claim ha _ _ _ _ => rw [ha] at read; cases read

/-- Repeat the handle walk at the machine that tests the guard. -/
theorem handle_again {W : (KeyedPlace → Row SourcePt) → Row SourcePt} {events : List RowEvent}
    {p : KeyedPlace} {o : ObjId} (passes : Passes r s W (.gives u events p))
    (defined : ({ kind := .read, place := p.place } : Access).defined u r.holding = true)
    (got : u.get? p.place = some (.owned (.handle o))) (same : SameOn Z s t)
    (redirect : r'.redirect = r.redirect)
    (reads : ∀ a ∈ RowEvent.accesses events, a.kind = .read ∧ Readable id [] a.place.root ∧ Z a.place.root)
    (kept : Z p.place.root) :
    Walks r' t W (.gives t events p) ∧ t.placeExists p.place = true ∧
      t.get? p.place = some (.owned (.handle o)) := by
  have again := fun k => prefix_again (passes k) same redirect reads
  refine ⟨fun k => (again k).2, ?_⟩
  have eq := (again (fun _ => .outside "")).1
  rw [eq] at defined got
  have there := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 defined).1).1
  exact ⟨(same.placeExists _ kept).trans there, (same.get? _ kept).trans got⟩

end Repeat

end Kernel.FormsProof
