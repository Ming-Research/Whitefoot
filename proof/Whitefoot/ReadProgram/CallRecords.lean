module

public import Whitefoot.ReadProgram.CallExpansion
public import Whitefoot.ReadProgram.RecordOrigins
public import Whitefoot.TypeProof.Calls
public import Whitefoot.DescribeProof.Forms.Params

/-! # Positions in a return statement before boundary filtering -/

@[expose] public section

namespace Kernel.ReadRecords

/-- Gathering expressions cannot shift a later call over an earlier
result, including a result which makes no call. -/
private theorem gathered_position {w : Where} {xs : List Tree}
    (valid : ∀ n ∈ xs, Good n ∧ n.prod = "expr") {i : Nat} {e : Modules.ExprW}
    (hit : (gather (readExpr w) xs).1[i]? = some e) :
    ∃ n, xs[i]? = some n ∧ Good n ∧ (readExpr w n).1 = some e := by
  induction xs generalizing i with
  | nil => cases hit
  | cons n ns ih =>
    obtain ⟨good, prod⟩ := valid n List.mem_cons_self
    obtain ⟨x, read, _⟩ := readExpr_ok (w := w) good prod
    simp only [gather, List.filterMap_cons, read] at hit
    cases i with
    | zero =>
      change some x = some e at hit
      exact ⟨n, rfl, good, read.trans hit⟩
    | succ i =>
      obtain ⟨t, atT, rest⟩ := ih (fun k hk => valid k (List.mem_cons_of_mem _ hk)) (i := i) hit
      exact ⟨t, atT, rest⟩

/-- The record also represents truth applications as calls. Keep that
case distinct from an argument list with an original callee child. -/
theorem expr_call_origin {w : Where} {e : Tree} {c : Modules.CallW}
    (good : Good e) (hit : (readExpr w e).1 = some (.call c)) :
    (∃ ck, child? e "call" = some (.node "call" ck) ∧ Good (.node "call" ck) ∧
      (readCall w (.node "call" ck)).1 = some c) ∨
    (child? e "call" = none ∧ ∃ t, child? e "truth_apply" = some t ∧ (readTruth w t).1 = some c) := by
  unfold readExpr at hit
  cases hc : child? e "call" with
  | some n =>
    have part := good.child hc
    obtain ⟨ck, rfl⟩ := FormsProof.node_of_prod (by decide) part.prod
    rw [hc] at hit
    obtain ⟨_, read, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact .inl ⟨ck, rfl, part.good, read⟩
  | none =>
    rw [hc] at hit
    cases ht : child? e "truth_apply" with
    | some t =>
      rw [ht] at hit
      obtain ⟨_, read, eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact .inr ⟨rfl, t, ht, read⟩
    | none =>
      rw [ht] at hit
      repeat' split at hit
      all_goals
        first
        | contradiction
        | (obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit; cases bad)
        | (obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp hit
           obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp more
           cases bad)

theorem StmtOk.return_item {stmt : Modules.StmtW} {es : List Modules.ExprW}
    {i : Nat} {c : Modules.CallW} (ok : StmtOk stmt) (ret : stmt.kind = .ret es)
    (item : es[i]? = some (.call c)) :
    ∃ w n e, Good n ∧ n.prod = "return_stmt" ∧ (children n "expr")[i]? = some e ∧
      Good e ∧ (readExpr w e).1 = some (.call c) := by
  have form := ok.form
  unfold FormOk at form
  rw [ret] at form
  obtain ⟨w, n, good, prod, rfl⟩ := form
  obtain ⟨e, atE, rest⟩ := gathered_position (fun k hk =>
    ⟨(good.childIn hk).good, (good.childIn hk).prod⟩) item
  exact ⟨w, n, e, good, prod, atE, rest⟩

end Kernel.ReadRecords

namespace Kernel.ReadProgram

theorem RecordBody.statement_ok {g : Given} {src : SourceProgram} {f : SourceFn}
    {r : RecordBody} {pos : SPos} {i : Nat} {stmt : Modules.StmtW} {tree : Tree}
    (record : recordBody (builtOf g src) f = some r) (written : stmtAt r.fn.body pos = some tree)
    (selected : r.statement pos = some (i, stmt)) : ReadRecords.StmtOk stmt := by
  have mem := List.mem_of_getElem? (RecordBody.statement_site written selected).1
  unfold recordBody at record
  obtain ⟨caller, _, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨⟨m,file,d⟩, defn, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
  cases record
  have inside : d ∈ ((ReadRecords.readProgram src).view file).decls := by
    cases h : caller.inst.fn with
    | prel => rw [h] at defn; contradiction
    | decl =>
      rw [h] at defn
      exact (L3.definitionRecord defn).2.2.1
  exact (Declarations.recordShape inside).stmts stmt mem

/-- The declaration used by the final call supplies the names, while
the expression at the original result ordinal supplies the labels.
Keep the grammar's truth-row alternative explicit. -/
theorem StatementReader.return_arguments {g : Given} {src : SourceProgram} {s : StatementReader}
    {es : List Modules.ExprW} {item : Nat} {c : Modules.CallW} {use : CallUse}
    {prior j : Nat} {callee : Boundary Ty RelClause} {site : CallSite}
    (record : recordBody (builtOf g src) s.reader.f = some s.reader.r)
    (selected : s.reader.r.statement s.pos = some (s.i, s.stmt))
    (written : stmtAt s.reader.f.body s.pos = some s.tree)
    (ret : s.stmt.kind = .ret es) (atItem : es[item]? = some (.call c))
    (offsets : s.Offsets use j prior callee c site) :
    ∃ w n e, ReadRecords.Good n ∧ n.prod = "return_stmt" ∧
      (ReadRecords.children n "expr")[item]? = some e ∧ (ReadRecords.readExpr w e).1 = some (.call c) ∧
      ((∃ ck, ReadRecords.child? e "call" = some (.node "call" ck) ∧
        ReadRecords.Good (.node "call" ck) ∧ (ReadRecords.readCall w (.node "call" ck)).1 = some c ∧
        c.site = ReadRecords.nodeSpan w.file (.node "call" ck) ∧
        (callArgs ck).length = callee.params.length ∧
        (∀ (k : Nat) arg, (callArgs ck)[k]? = some arg → ReadRecords.recordOperand w arg = c.args[k]?) ∧
        (functionNamesAt ck (some (callee.params.map (·.name))) = some [] ↔
          (callArgs ck).map Prod.fst = (callee.params.map (·.name)).map some)) ∨
       (ReadRecords.child? e "call" = none ∧ ∃ t, ReadRecords.child? e "truth_apply" = some t ∧
         (ReadRecords.readTruth w t).1 = some c)) := by
  have fn : s.reader.r.fn = s.reader.f := by
    unfold recordBody at record
    obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
    obtain ⟨⟨_, _, _⟩, _, record⟩ := Option.bind_eq_some_iff.mp record
    obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
    exact congrArg RecordBody.fn (Option.some.inj record).symm
  have ok := RecordBody.statement_ok (tree := s.tree) record (by rw [fn]; exact written) selected
  obtain ⟨w, n, e, good, prod, index, shaped, read⟩ := ok.return_item ret atItem
  refine ⟨w, n, e, good, prod, index, read, ?_⟩
  rcases ReadRecords.expr_call_origin shaped read with ⟨ck, child, valid, call⟩ | truth
  · obtain ⟨⟨_, head⟩, span, len, args⟩ := ReadRecords.call_arguments_at valid call
    exact .inl ⟨ck, child, valid, call, span, len.symm.trans (Exists.choose_spec offsets).2.1,
      args, functionNamesAt_iff head _⟩
  · exact .inr truth

end Kernel.ReadProgram
