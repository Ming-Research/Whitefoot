import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.DescribeProof.Forms.Walks
import Whitefoot.OwnProofs.StrandLocal

/-!
# The handle read by a successful begin (part L8, #2123)

The realized header has one target. Recover its walk and read before
the row writes the binding, and the block entry it will go on to after
the wait. The single target is a hypothesis about this execution.
-/

namespace Kernel.FormsProof

open DescribeProof

theorem found_handle {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {s0 p : Tree} {x : String} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {o : ObjId} {hd : Atomic} {next : SourcePt}
    (plain : r.redirect = []) (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (single : atomicTargets s0.stmt = [(x, p)])
    (ran : execRow r (sourceRowOf prm src posInfo pt act) s [] = .ok t evs (.atomicBegin o hd next)) :
    ∃ entry : Arrival, enterWith fn.body pt.pos 0 = some entry ∧
      next = { fn := pt.fn, pos := entry.1.1, phase := entry.1.2 } ∧
      ∃ u events place, Passes (P := SourcePt) r s
          (withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) p) (.gives u events place) ∧
        ({ kind := .read, place := place.place } : Access).defined u r.holding = true ∧
        u.get? place.place = some (.owned (.handle o)) ∧
        let d := Place.binding act (binderName x (pt.pos ++ [0]))
        u.put d (some (.ref ⟨.state o, []⟩)) = some t ∧
        evs = events ++ [.access { kind := .read, place := place.place } none] ++
          RowEvent.ofWrite { kind := .write, place := d } d (.ref ⟨.state o, []⟩) := by
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info stands
  have stage : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, caller, fn_, info, stmt, scope, stage, Opening.whole_atomic kind] at ran
  simp only [stmtRow, first, Formed.early0, stmt, kind, scope, fuels, ↓reduceIte, single,
    List.length_singleton, atomicChoice] at ran
  cases ro : prm.readOnlyTarget src pt 0 with
  | none => rw [ro] at ran; cases ran
  | some b =>
    rw [ro] at ran
    cases entered : enterWith fn.body pt.pos 0 with
    | none => rw [entered] at ran; cases ran
    | some entry =>
      rw [entered] at ran
      simp only [List.map_cons, List.map_nil, withHandles] at ran
      obtain ⟨fin, walk, passes⟩ := ends_place (P := SourcePt) (r := r) prm src act (scopeAt fn pt.pos)
        (s0.stmt.tokens.length * 4 + 8) p s
      cases fin with
      | stops why =>
        simp only [Walks] at walk
        rw [walk] at ran
        cases ran
      | gives u events place =>
        simp only [Walks] at walk
        rw [walk, List.nil_append] at ran
        have same : ∀ q : Place, q.redirectBy r.redirect = q := by intro q; rw [plain]; rfl
        rw [execRow] at ran
        simp only [same] at ran
        split at ran
        · rename_i held defined got
          split at ran
          · simp only [List.getElem?_cons_zero, List.zip_cons_cons, List.zip_nil_left,
              List.map_cons, List.map_nil, writeAll, execRow, same] at ran
            split at ran
            · rename_i stored _ put
              cases ran
              exact ⟨entry, rfl, rfl, u, events, place, passes, defined, got, put, rfl⟩
            · cases ran
          · cases ran
        · cases ran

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
