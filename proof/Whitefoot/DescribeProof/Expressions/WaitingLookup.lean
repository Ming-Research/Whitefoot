import Whitefoot.DescribeProof.Expressions.ResolutionWalk
import Whitefoot.DescribeProof.Forms.BeginApart
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.RowSelection
import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.DescribeProof.Forms.Walks
import Whitefoot.OwnProofs.StrandLocal

/-!
# The handle read by a successful begin (adapted from #2123 for keyed places, #2225)

The realized header has one target. Recover its walk and read before
the row writes the binding, and the block entry it will go on to after
the wait. The single target is a hypothesis about this execution.
-/

namespace Kernel.DescribeProof

open FormsProof

theorem found_target {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {s0 p : Tree} {x : String} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {o : ObjId} {hd : Atomic} {next : SourcePt}
    (plain : r.redirect = []) (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (single : atomicTargets s0.stmt = [(x, p)])
    (ran : execRow r (sourceRowOf prm src posInfo pt act) s [] = .ok t evs (.atomicBegin o hd next)) :
    (∃ k, sourceRowOf prm src posInfo pt act =
      withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) p k) ∧
    ∃ entry : Arrival, enterWith fn.body pt.pos 0 = some entry ∧
      next = { fn := pt.fn, pos := entry.1.1, phase := entry.1.2 } ∧
      ∃ u events place, FormsProof.Passes (P := SourcePt) r s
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
      constructor
      · simp only [sourceRowOf, sourceRowWith, caller, fn_, info, stmt, scope, stage, Opening.whole_atomic kind]
        simp only [stmtRow, first, Formed.early0, stmt, kind, scope, fuels, ↓reduceIte, single,
          List.length_singleton, atomicChoice, ro, entered, List.map_cons, List.map_nil, withHandles]
        exact ⟨_, rfl⟩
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

/-- Carry the matched prefix through the final write and the subsequent
wait. Only the begin machine must have executed a row. The later store may
differ from the waiting machine's at the binding just written and at the
reserved names, since the prefix reads none of them. -/
theorem resolution_done {D Ty : Type} [Code D SourcePt] [DecidableEq Ty]
    (d : RowDone D SourcePt Ty) (attempts : RowsAttemptTheirNode d.R)
    (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin n p guard])
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (reach : d.R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hf : st.frames = d.f :: callers)
    (localAct : d.f.readAct = d.f.act) (plain : d.st.reach.redirect = []) (unheld : d.st.reach.holding = [])
    {W : (KeyedPlace → Row SourcePt) → Row SourcePt} {k : KeyedPlace → Row SourcePt}
    (start : Code.rowAt d.R.code d.f.point d.f.act = W k)
    {u : Store} {es : List RowEvent} {place : KeyedPlace}
    (passes : FormsProof.Passes d.st.reach d.m.store W (.gives u es place))
    {fetch bind : Access} (events : RowEvent.accesses d.events = RowEvent.accesses es ++ [fetch, bind])
    {b : String} (written : bind = { kind := .write, place := Place.binding d.f.act b })
    (since : SameOn (Readable d.f.act.1 []) d.store m.store)
    (within : ReadsOpen (W fun _ => .outside "end of handle resolution")) (store : StorePlain d.m.store)
    {t : Store} (cut : ∀ q : Place, Readable d.f.act.1 [] q.root → q.root ≠ .binding d.f.act b → q.Open →
      ∀ v, t.get? q = some v → m.store.get? q = some v) :
    HandleReads m d.f.readAct t (W fun _ => .outside "end of handle resolution") := by
  have split : RowEvent.accesses d.events = (RowEvent.accesses es ++ [fetch]) ++ [bind] := by
    rw [List.append_assoc]; exact events
  obtain rfl : b = n := by
    obtain ⟨x, eq⟩ := SelectionKept.access_of d.toRowRun
      (show bind ∈ RowEvent.accesses d.events by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have dest := (RowShares.begin_write d.toRowContext only x
      (by rw [eq, written]; intro read; cases read)).1
    rw [eq, written] at dest
    exact (Root.binding.inj (congrArg Place.root dest)).2
  let Z := fun r => Readable d.f.act.1 [] r ∧ r ≠ Root.binding d.f.act b
  have row := d.result
  rw [d.starts] at row
  have kept : SameOn Z d.m.store d.store := by
    refine (ExitSeparate.row_apart (Z := Z) row ?_).1
    intro a mem nonread
    obtain ⟨x, eq⟩ := SelectionKept.access_of d.toRowRun mem
    have dest := (RowShares.begin_write d.toRowContext only x (by rw [eq]; exact nonread)).1
    rw [← eq, dest]
    exact fun h => h.2 rfl
  have later : SameOn Z d.store m.store :=
    ⟨fun r h => since.root r h.1, fun act y h => since.act act y h.1⟩
  have path := passes k
  rw [← start] at path
  let part := RowPart.ofPrefix d.reached attempts d.running d.point d.body d.toRowWhole.atNode d.state path
  have count := resolution_count d.toRowRun only events
  have near : ∀ a ∈ RowEvent.accesses es, a.kind = .read ∧ Readable d.f.act.1 [] a.place.root :=
    fun a mem => begin_readable d.toRowRun only split (List.mem_append_left _ mem) unheld
  have apart : ∀ a ∈ RowEvent.accesses es, a.place.root ≠ .binding d.f.act b :=
    fun a mem => begin_apart d named only split (List.mem_append_left _ mem)
  have opened := (prefix_open (passes fun _ => .outside "end of handle resolution") plain within store
    fun a mem => (near a mem).1).2.2
  exact resolution_walk part headers named states only reach live hs hp hm hf rfl localAct localAct
    plain start passes (Nat.le_of_eq count) fun a mem h got =>
      ((kept.trans later).get? a.place.path ⟨(near a mem).2, apart a mem⟩).symm.trans
        (cut a.place (near a mem).2 (apart a mem) (opened a mem) h got)

end Kernel.DescribeProof
