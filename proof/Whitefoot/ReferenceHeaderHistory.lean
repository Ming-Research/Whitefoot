module

public import Whitefoot.ReferenceOuter

/-! # Header keys on checked histories

The statement check for the outer code visits nested positions as well.
Its current fragment has neither kind of loop. Derive the absence of
fresh header keys from that check, including on a nested member's return.
The general delivery equations also apply to programs with loops. -/

@[expose] public section


namespace Kernel.ReferenceRoots

variable {code : SiteCode} {roots : List String} {fn : SourceFn}

private theorem kinds (checked : outerChecked code roots = true) (mem : fn ∈ code.base.source.fns)
    {p : SPos} {s : Tree} (found : stmtAt fn.body p = some s) :
    s.stmt.prod ≠ "loop_stmt" ∧ s.stmt.prod ≠ "for_stmt" := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp checked fn mem) p (mem_bodyPositions found)
  have info : ∃ pi, posInfo fn p = some pi ∧ pi.stmt = s.stmt := by
    simp only [posInfo, found, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨pi, atPos, same⟩ := info
  rw [atPos, Option.all_some] at test
  rw [← same]
  split at test
  · rename_i kind
    rw [kind]
    decide
  · have plain := (Bool.and_eq_true_iff.mp test).1
    simp only [ReferenceControls.statement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at plain
    rcases plain.2 with ((((bind | set) | branch) | value) | inner) | give
    · rw [bind.1.1.1]; decide
    · rw [set.1.1.1]; decide
    · rw [branch.1.1.1]; decide
    · rw [value.1.1.1.1]; decide
    · rw [inner.1.1.1]; decide
    · rw [give.1.1]; decide

private theorem noHeader (checked : outerChecked code roots = true)
    (mem : fn ∈ code.base.source.fns) (n : FlowNode) :
    (FnReads.of code.base.params code.base.source fn).headerAt n = none := by
  have body (b : SPos) : isLoopBody fn.body b = false := by
    unfold isLoopBody
    cases atPos : stmtAt fn.body b.dropLast with
    | none =>
      cases b.getLast? with
      | none => rfl
      | some i => cases i <;> rfl
    | some s =>
      cases b.getLast? with
      | none => rfl
      | some i =>
        cases i with
        | zero => exact beq_eq_false_iff_ne.mpr (kinds checked mem atPos).1
        | succ => rfl
  have counted : (stmtAt fn.body n.1).any (·.stmt.prod == "for_stmt") = false := by
    cases atPos : stmtAt fn.body n.1 with
    | none => rfl
    | some s => exact beq_eq_false_iff_ne.mpr (kinds checked mem atPos).2
  simp [FnReads.headerAt, FnReads.of, body, counted]

private theorem noArrival (checked : outerChecked code roots = true)
    {pt : SourcePt} {w : RefFlow} (flow : flowOf code.base.params code.base.source pt = some w)
    (n : FlowNode) (now : String → LastBound) (key : String) :
    w.arrives n now key = none := by
  obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp flow
  have absent := noHeader checked (fn := f) (List.mem_of_find?_eq_some found) n
  unfold RefFlow.arrives
  rw [RefFlow.of_reads]
  simp [FnReads.stepAt, absent]

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}

private theorem rowSaved (checked : outerChecked code roots = true)
    (before : ∀ a k, L.saved a k = false) {f : Frame SourcePt} {w : RefFlow}
    (flow : flowOf code.base.params code.base.source f.point = some w)
    (st : Store) (a : ActId) (k : String) : (L.row code w f st).saved a k = false := by
  have left : (L.leave w f).saved a k = false := by
    simp [Ledger.leave, noArrival checked flow, before]
  have pass (v : MemberAt) : (L.deliver v f.act st).saved a k = false := by
    simp [Ledger.deliver, Ledger.sendsHeader, before]
  unfold Ledger.row
  repeat' first
    | exact before a k
    | exact left
    | exact pass _
    | split

theorem CheckedRoots.saved (ok : CheckedRoots c.code roots) (past : Followed c env m L) :
    ∀ a k, L.saved a k = false := by
  induction past with
  | start => exact fun _ _ => rfl
  | @step u z R src _ _ ih =>
    intro a k
    unfold Ledger.step Ledger.stepIn
    split
    · cases frame : rowFrame? u src with
      | none => exact ih a k
      | some f =>
        dsimp only
        cases flow : flowOf c.code.base.params c.code.base.source f.point with
        | none => simp [ih]
        | some w => simp [rowSaved ok.outer ih flow]
    · exact ih a k

theorem CheckedRoots.noSend (ok : CheckedRoots c.code roots) (past : Followed c env m L)
    (v : MemberAt) (own : ActId) (st : Store) (a : ActId) (k : String) :
    L.sendsHeader v own st a k = false := by
  simp [Ledger.sendsHeader, ok.saved past]

theorem CheckedRoots.commute (ok : CheckedRoots c.code roots) (past : Followed c env m L)
    {v w : MemberAt} {a b : ActId} {s t : Store}
    (left : Ledger.Spares v a s b) (right : Ledger.Spares w b t a)
    (names : ∀ r, w.delivers b t r = true → v.delivers a s r = true →
      w.owner b r ≠ v.owner a r) :
    (L.deliver v a s).deliver w b t = (L.deliver w b t).deliver v a s := by
  apply Ledger.deliver_commute left right names
  intro x k sent
  rw [ok.noSend past] at sent
  cases sent

#print axioms CheckedRoots.commute

end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- At each actual normal hand-back, every activation already present
keeps every header entry, including the direct receiver. -/
def HeaderHistories (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m : Machine SourcePt} {L : Ledger},
    let c : Started SiteCode := ⟨code, start, formed⟩
    Followed c env m L →
    ∀ {n : Machine SourcePt} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
      {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {d : ReferenceDelivery},
      Launch.Running c env m t f fs store evs ctl → stepBy c env m t.id = some n → n.ended = none →
      code.siteAt f.point = none → f.point.caller = some (.member v) →
      f.point.phase = memberReturnPhase → L.owed f.act = some d →
      ∀ a ∈ m.store.acts, ∀ k, (L.step code m (.strand t.id) n).headers a k = L.headers a k

theorem CheckedRoots.headerHistories {code : SiteCode} {roots : List String}
    (ok : CheckedRoots code roots) : HeaderHistories code := by
  intro start formed env m L c past n t f fs store evs ctl v d run step live away role last due a ha k
  have result := (ReferenceRun.returned (c := c) ok.run past run step live away role last due).2
  have no := CheckedRoots.noSend (c := c) ok past v f.act m.store a k
  simpa only [no, Bool.false_eq_true, and_false, ↓reduceIte] using result.headers a ha k

#print axioms CheckedRoots.headerHistories

end Kernel.ReferenceRoots
