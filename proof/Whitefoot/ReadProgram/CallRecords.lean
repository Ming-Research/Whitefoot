module

public import Whitefoot.ReadProgram.CallExpansion
public import Whitefoot.ReadProgram.CallIdentity
public import Whitefoot.ReadProgram.OffsetOrder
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
      exact .inr ⟨rfl, t, rfl, read⟩
    | none =>
      rw [ht] at hit
      cases ha : child? e "atom" with
      | none => rw [ha] at hit; cases hit
      | some a =>
        simp only [ha] at hit
        cases tail : child? e "infix_tail" with
        | none =>
          simp only [tail] at hit
          obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
          cases bad
        | some t =>
          simp only [tail] at hit
          split at hit <;> try contradiction
          obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp more
          cases bad

/-- The reports of a call in a return list reach the statement through
the expression at its original index, including after non-call items. -/
theorem return_call_clean {w : Where} {n e : Tree} {i : Nat} {ck : List Tree}
    (prod : n.prod = "return_stmt") (index : (children n "expr")[i]? = some e)
    (child : child? e "call" = some (.node "call" ck))
    (clean : (readSimple w n).2.unread = []) :
    (readCall w (.node "call" ck)).2.unread = [] := by
  unfold readSimple at clean
  simp only [prod, String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at clean
  have quiet := gather_clean clean (List.mem_of_getElem? index)
  unfold readExpr at quiet
  rw [child] at quiet
  exact quiet

theorem StmtReading.return_item {clean : Prop} {stmt : Modules.StmtW} {es : List Modules.ExprW}
    {i : Nat} {c : Modules.CallW} (ok : StmtReading stmt clean) (ret : stmt.kind = .ret es)
    (item : es[i]? = some (.call c)) :
    ∃ w n e, Good n ∧ n.prod = "return_stmt" ∧ (children n "expr")[i]? = some e ∧
      Good e ∧ (readExpr w e).1 = some (.call c) ∧ (clean → (readSimple w n).2.unread = []) := by
  have form := ok.form
  unfold FormOk at form
  rw [ret] at form
  obtain ⟨w, n, good, prod, rfl, reports⟩ := form
  obtain ⟨e, atE, valid, found⟩ := gathered_position (fun k hk =>
    ⟨(good.childIn hk).good, (good.childIn hk).prod⟩) item
  exact ⟨w, n, e, good, prod, atE, valid, found, reports⟩

open DeliveryProof

theorem Good.subtree {n t : Tree} (good : Good n) (sub : Desc t n) : t ∈ n.subtrees := by
  unfold Tree.subtrees
  exact (all_mem _ _ _ (by have := size_bound good.shapes; omega)).mpr sub

theorem good_return {n t : Tree} (good : Good n) (sub : Desc t n)
    (kind : t.prod = "return_stmt") : Good t := by
  induction sub with
  | refl => exact good
  | kid mem inside ih =>
    rcases good.below mem with ⟨x, rfl⟩ | valid
    · have eq := Desc.leaf_inv inside
      rw [eq] at kind
      exact absurd kind (by change "" ≠ "return_stmt"; decide)
    exact ih valid

/-- The returned expression comes from the declaration selected by the
source builder, at its written list index before filtering calls. -/
theorem record_return_item {p : SourceProgram} {f : Modules.FileId} {d : Modules.DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) (fn : d.kind = .func)
    {s : Modules.StmtW} {es : List Modules.ExprW} (hs : s ∈ d.stmts) (ret : s.kind = .ret es)
    {i : Nat} {c : Modules.CallW} (item : es[i]? = some (.call c)) :
    ∃ n t e, ReadProgram.declarationNode (treesOf p .source) f d = some n ∧ Good n ∧
      Desc t n ∧ t.prod = "return_stmt" ∧ s.site = nodeSpan f t ∧
      (children t "expr")[i]? = some e ∧ Good e ∧ Desc e n ∧
      (readExpr {file := f} e).1 = some (.call c) ∧
      (ReadProgram.Declarations.FileClean p f → (readSimple {file := f} t).2.unread = []) := by
  obtain ⟨n, t, picked, good, sub, prod, site, exprs, quiet⟩ :=
    ReadProgram.Declarations.recordReturn hd fn hs ret
  have valid := good_return good sub prod
  rw [← exprs] at item
  obtain ⟨e, index, ge, read⟩ := gathered_position (fun k hk =>
    ⟨(valid.childIn hk).good, (valid.childIn hk).prod⟩) item
  exact ⟨n, t, e, picked, good, sub, prod, site, index, ge,
    child_desc sub (valid.childIn (List.mem_of_getElem? index)).mem, read, quiet⟩

/-- A return call in the record belongs to the original declaration's
subtree traversal. Keep the separate encoding of truth applications. -/
theorem record_return_call {p : SourceProgram} {f : Modules.FileId} {d : Modules.DeclView}
    (hd : d ∈ ((readProgram p).view f).decls) (fn : d.kind = .func)
    {s : Modules.StmtW} {es : List Modules.ExprW} (hs : s ∈ d.stmts) (ret : s.kind = .ret es)
    {i : Nat} {c : Modules.CallW} (item : es[i]? = some (.call c)) :
    let w : Where := {file := f}
    ∃ n t e, ReadProgram.declarationNode (treesOf p .source) f d = some n ∧
      t ∈ n.subtrees ∧ s.site = nodeSpan f t ∧ (children t "expr")[i]? = some e ∧
      ((∃ ck, child? e "call" = some (.node "call" ck) ∧ Tree.node "call" ck ∈ n.subtrees ∧
        Good (.node "call" ck) ∧ (readCall w (.node "call" ck)).1 = some c ∧
        c.site = nodeSpan f (.node "call" ck) ∧
        (ReadProgram.Declarations.FileClean p f → (readCall w (.node "call" ck)).2.unread = [])) ∨
       (child? e "call" = none ∧ ∃ a, child? e "truth_apply" = some a ∧ (readTruth w a).1 = some c)) := by
  obtain ⟨n, t, e, picked, good, sub, prod, site, index, valid, inside, read, quiet⟩ :=
    record_return_item hd fn hs ret item
  refine ⟨n, t, e, picked, good.subtree sub, site, index, ?_⟩
  rcases expr_call_origin valid read with ⟨ck, child, formed, called⟩ | truth
  · exact .inl ⟨ck, child, good.subtree (child_desc inside (valid.child child).mem),
      formed, called, (call_arguments_at formed called).2.1,
      fun clean => return_call_clean prod index child (quiet clean)⟩
  · exact .inr truth

end Kernel.ReadRecords

namespace Kernel.ReadProgram

theorem RecordBody.statement_ok {g : Given} {src : SourceProgram} {f : SourceFn}
    {r : RecordBody} {pos : SPos} {i : Nat} {stmt : Modules.StmtW} {tree : Tree}
    (record : recordBody (builtOf g src) f = some r) (written : stmtAt r.fn.body pos = some tree)
    (selected : r.statement pos = some (i, stmt)) :
    ReadRecords.StmtReading stmt (Declarations.FileClean src r.scope.f) := by
  have mem := List.mem_of_getElem? (RecordBody.statement_site written selected).1
  unfold recordBody at record
  obtain ⟨caller, _, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨⟨m,file,d⟩, defn, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
  cases record
  have inside : d ∈ ((ReadRecords.readProgram src).view file).decls ∧ d.kind = .func := by
    cases h : caller.inst.fn with
    | prel => rw [h] at defn; contradiction
    | decl =>
      rw [h] at defn
      have info := L3.definitionRecord defn
      exact ⟨info.2.2.1, info.2.2.2.2.1⟩
  exact Declarations.recordStatement inside.1 inside.2 mem

/-- No label agreement is needed to recover the operand. When the
resolved call passes GRAM-8 the very same ordinal supplies its name. -/
theorem written_operand {w : ReadRecords.Where} {ck : List Tree} {c : Modules.CallW}
    {callee : Boundary Ty RelClause} {i : Nat} {label : Option String} {atom : Tree}
    (good : ReadRecords.Good (.node "call" ck))
    (read : (ReadRecords.readCall w (.node "call" ck)).1 = some c)
    (count : c.args.length = callee.params.length)
    (arg : (callArgs ck)[i]? = some (label, atom)) :
    ∃ formal a, callee.params[i]? = some formal ∧ (ReadRecords.readAtom w atom).1 = some a ∧
      c.args[i]? = some (label.getD "", a) ∧
      (functionNamesAt ck (some (callee.params.map (·.name))) = some [] → label = some formal.name) := by
  obtain ⟨⟨_, head⟩, _, len, args⟩ := ReadRecords.call_arguments_at good read
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp arg
  have inside : i < c.args.length := by rw [len]; exact lt
  have param : i < callee.params.length := by rw [← count]; exact inside
  have operand := args i _ arg
  rw [List.getElem?_eq_getElem inside] at operand
  obtain ⟨a, source, eq⟩ := Option.map_eq_some_iff.mp operand
  refine ⟨_, a, List.getElem?_eq_getElem param, source, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem inside]
    exact congrArg some eq.symm
  · intro ok
    have names := (functionNamesAt_iff head _).mp ok
    have same := congrArg (fun xs => xs[i]?) names
    simpa only [List.getElem?_map, arg, List.getElem?_eq_getElem param,
      Option.map_some, Option.some.injEq] using same

/-- A single ordered list accounts for the entire site. Each written
argument selects its own entry before expanding the offsets at the event.
Only the final implication depends on the label comparison. -/
def StatementReader.WrittenGroups (s : StatementReader) (use : CallUse) (j prior : Nat)
    (callee : Boundary Ty RelClause) (c : Modules.CallW) (site : CallSite)
    (w : ReadRecords.Where) (ck : List Tree) : Prop :=
  ∃ inputs : List (String × Modules.AtomW), inputs.length = (callArgs ck).length ∧
    site.borrowOffsets = (Modules.indexed inputs).flatMap (fun (i,a) => (use.places.borrowPaths a).map (i, ·)) ∧
    ∀ (i : Nat) label atom, (callArgs ck)[i]? = some (label, atom) →
      ∃ formal a actual, ∃ groups : List ActualPlaces,
        callee.params[i]? = some formal ∧ (ReadRecords.readAtom w atom).1 = some a ∧
        c.args[i]? = some (label.getD "", a) ∧ inputs[i]? = some actual ∧
        groups.length = (writtenOffsets formal a).length ∧ (use.places.borrowPaths actual) = groups.flatMap (·.paths) ∧
        (∀ (k : Nat) p, (writtenOffsets formal a)[k]? = some p →
          ∃ g, groups[k]? = some g ∧ use.places.read p = some g ∧
            s.reader.points.flow.atOccurrence j prior = some use.state ∧ s.Expansion use p g.paths) ∧
        ((ReadRecords.readCall w (.node "call" ck)).2.unread = [] →
          ∀ p, a = .borrow p →
            ReadRecords.OffsetOrder w ((offsetsOf atom).flatMap fun t => atomReads t.size t)
              (writtenOffsets formal a)) ∧
        (functionNamesAt ck (some (callee.params.map (·.name))) = some [] → label = some formal.name)

theorem StatementReader.written_groups {s : StatementReader} {use : CallUse} {j prior : Nat}
    {callee : Boundary Ty RelClause} {c : Modules.CallW} {site : CallSite}
    {w : ReadRecords.Where} {ck : List Tree}
    (offsets : s.Offsets use j prior callee c site)
    (good : ReadRecords.Good (.node "call" ck))
    (read : (ReadRecords.readCall w (.node "call" ck)).1 = some c) :
    s.WrittenGroups use j prior callee c site w ck := by
  obtain ⟨inputs, len, arity, flat, each⟩ := offsets
  obtain ⟨_, _, count, _⟩ := ReadRecords.call_arguments_at good read
  refine ⟨inputs, len.trans count, flat, ?_⟩
  intro i label atom arg
  obtain ⟨formal, a, param, source, atArg, names⟩ :=
    written_operand (callee := callee) good read arity arg
  obtain ⟨actual, groups, pos, ref, size, paths, expand⟩ := each i formal _ a param atArg
  refine ⟨formal, a, actual, groups, param, source, atArg, pos, size, paths, expand, ?_, names⟩
  intro clean p borrowed
  have mode := ref p borrowed
  subst a
  obtain ⟨v, _, atomRead, order⟩ := ReadRecords.call_offset_order good read clean arg
  have same : v = .borrow p := Option.some.inj (atomRead.symm.trans source)
  subst v
  rw [writtenOffsets, ite_eq_left mode]
  exact order

private theorem flat_position {α β : Type} {xs : List α} {f : α → List β}
    {i j : Nat} {x : α} {y : β} (atX : xs[i]? = some x) (atY : (f x)[j]? = some y) :
    (xs.flatMap f)[((xs.take i).flatMap f).length + j]? = some y := by
  induction xs generalizing i with
  | nil => cases atX
  | cons a xs ih =>
    cases i with
    | zero =>
      change some a = some x at atX
      cases atX
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atY
      rw [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add,
        List.flatMap_cons, List.getElem?_append_left lt]
      exact atY
    | succ i =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih atX

private theorem indexed_position {α : Type} {xs : List α} {i : Nat} {x : α}
    (hit : xs[i]? = some x) : (Modules.indexed xs)[i]? = some (i, x) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  unfold Modules.indexed
  rw [List.getElem?_eq_getElem (by simpa using lt), List.getElem_zip, List.getElem_range]

/-- The target at position l of read k in argument i lands after all
earlier arguments and the earlier reads in that argument. Empty groups
still have an occurrence number. Equal paths do not merge. -/
theorem StatementReader.WrittenGroups.positions {s : StatementReader} {use : CallUse} {j prior : Nat}
    {callee : Boundary Ty RelClause} {c : Modules.CallW} {site : CallSite}
    {w : ReadRecords.Where} {ck : List Tree}
    (groups : s.WrittenGroups use j prior callee c site w ck)
    (clean : (ReadRecords.readCall w (.node "call" ck)).2.unread = []) :
    ∃ inputs : List (String × Modules.AtomW), inputs.length = (callArgs ck).length ∧
      site.borrowOffsets = (Modules.indexed inputs).flatMap (fun (i,a) => (use.places.borrowPaths a).map (i, ·)) ∧
      ∀ (i : Nat) label atom, (callArgs ck)[i]? = some (label, atom) →
        ∃ a actual, (ReadRecords.readAtom w atom).1 = some a ∧
          c.args[i]? = some (label.getD "", a) ∧ inputs[i]? = some actual ∧
          ∀ p, a = .borrow p →
          ∃ gs : List ActualPlaces,
            gs.length = ((offsetsOf atom).flatMap fun t => atomReads t.size t).length ∧
            (use.places.borrowPaths actual) = gs.flatMap (·.paths) ∧
            ∀ (k : Nat) t, ((offsetsOf atom).flatMap fun u => atomReads u.size u)[k]? = some t →
              ∃ place tree fuel g, offsetPlace t = some tree ∧ tree.size ≤ fuel ∧
                (ReadRecords.placeAt fuel w tree).1 = place ∧
                (ReadRecords.placeAt fuel w tree).2.unread = [] ∧
                gs[k]? = some g ∧ use.places.read place = some g ∧
                s.reader.points.flow.atOccurrence j prior = some use.state ∧ s.Expansion use place g.paths ∧
                ∀ (l : Nat) path, g.paths[l]? = some path →
                  site.borrowOffsets[(((Modules.indexed inputs).take i).flatMap
                    (fun (n,v) => (use.places.borrowPaths v).map (n, ·))).length +
                    (((gs.take k).flatMap (·.paths)).length + l)]? = some (i,path) := by
  obtain ⟨inputs, count, flat, each⟩ := groups
  refine ⟨inputs, count, flat, ?_⟩
  intro i label atom arg
  obtain ⟨formal, a, actual, gs, _, read, encoded, pos, size, paths, expand, order, _⟩ :=
    each i label atom arg
  refine ⟨a, actual, read, encoded, pos, ?_⟩
  intro p borrow
  have paired := order clean p borrow
  refine ⟨gs, ?_, paths, ?_⟩
  · obtain ⟨pairs, left, right, _⟩ := paired
    rw [size, ← right, ← left, List.length_map, List.length_map]
  intro k t hit
  obtain ⟨place, tree, fuel, atPlace, syntaxTree, depth, found, quiet⟩ :=
    ReadRecords.OffsetOrder.at_index paired hit
  obtain ⟨g, atGroup, resolved, state, targets⟩ := expand k place atPlace
  refine ⟨place, tree, fuel, g, syntaxTree, depth, found, quiet, atGroup, resolved, state, targets, ?_⟩
  intro l path target
  have inside := flat_position (f := ActualPlaces.paths) atGroup target
  rw [flat]
  refine flat_position (xs := Modules.indexed inputs) (f := fun (n,v) => (use.places.borrowPaths v).map (n, ·))
    (indexed_position pos) ?_
  change ((use.places.borrowPaths actual).map (i, ·))[_]? = _
  rw [paths, List.getElem?_map, inside]
  rfl

/-- Keep the declaration selected by the caller instance with the
statement and its original expression, before filtering boundary calls. -/
def RecordBody.ReturnTree (r : RecordBody) (src : SourceProgram) (stmt : Modules.StmtW)
    (w : ReadRecords.Where) (n e : Tree) : Prop :=
  w.file = r.scope.f ∧ stmt.site = ReadRecords.nodeSpan w.file n ∧
  Modules.definitionOf (ReadRecords.readProgram src) r.caller.inst.fn =
    some (r.scope.m, r.scope.f, r.scope.d) ∧
  ∃ root, declarationNode (ReadRecords.treesOf src .source) r.scope.f r.scope.d = some root ∧
    ReadRecords.Good root ∧ DeliveryProof.Desc n root ∧ DeliveryProof.Desc e root

theorem RecordBody.return_tree {g : Given} {src : SourceProgram} {f : SourceFn}
    {r : RecordBody} {pos : SPos} {i : Nat} {stmt : Modules.StmtW} {tree : Tree}
    {es : List Modules.ExprW} {item : Nat} {c : Modules.CallW}
    (record : recordBody (builtOf g src) f = some r) (written : stmtAt f.body pos = some tree)
    (selected : r.statement pos = some (i, stmt)) (ret : stmt.kind = .ret es)
    (atItem : es[item]? = some (.call c)) :
    ∃ w n e, r.ReturnTree src stmt w n e ∧ ReadRecords.Good n ∧ n.prod = "return_stmt" ∧
      (ReadRecords.children n "expr")[item]? = some e ∧ ReadRecords.Good e ∧
      (ReadRecords.readExpr w e).1 = some (.call c) ∧
      (Declarations.FileClean src r.scope.f → (ReadRecords.readSimple w n).2.unread = []) := by
  unfold recordBody at record
  obtain ⟨caller, _, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨⟨m,file,d⟩, defn, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
  cases record
  have mem := List.mem_of_getElem? (RecordBody.statement_site (tree := tree) (by exact written) selected).1
  have inside : d ∈ ((ReadRecords.readProgram src).view file).decls ∧ d.kind = .func := by
    cases h : caller.inst.fn with
    | prel => rw [h] at defn; contradiction
    | decl =>
      rw [h] at defn
      have info := L3.definitionRecord defn
      exact ⟨info.2.2.1, info.2.2.2.2.1⟩
  obtain ⟨root, n, e, decl, good, sub, prod, site, index, valid, below, hit, quiet⟩ :=
    ReadRecords.record_return_item inside.1 inside.2 mem ret atItem
  exact ⟨{file := file}, n, e, ⟨rfl, site, defn, root, decl, good, sub, below⟩,
    ReadRecords.good_return good sub prod, prod, index, valid, hit, quiet⟩

/-- Decoding the callee token suffices to compare full call spans.
Neither a matching function name nor equal operands identify a call. -/
theorem RecordBody.ReturnTree.linked_site {g : Given} {src : SourceProgram}
    {r : RecordBody} {stmt : Modules.StmtW} {w : ReadRecords.Where} {n e : Tree}
    {ck : List Tree} {c : Modules.CallW} {entry : OuterCall} {a : Tok}
    (tree : r.ReturnTree src stmt w n e)
    (child : ReadRecords.child? e "call" = some (.node "call" ck))
    (span : c.site = ReadRecords.nodeSpan w.file (.node "call" ck))
    (mem : entry ∈ (outerOf (builtOf g src)).calls)
    (caller : entry.caller = (builtOf g src).parts.name r.caller.inst)
    (token : CalleeAt (.node "call" ck) a)
    (decoded : ((builtOf g src).spread.back entry.offset entry.offset).2.1 = a.start) :
    c.site = entry.site := by
  obtain ⟨file, _, defn, root, decl, good, _, below⟩ := tree
  obtain ⟨m, f, d, original, call, _, found, picked, _, _, _, site, _, unique⟩ :=
    outer_written mem caller
  change Modules.definitionOf (ReadRecords.readProgram src) r.caller.inst.fn = _ at found
  rw [defn] at found
  cases found
  change declarationNode (ReadRecords.treesOf src .source) r.scope.f r.scope.d = _ at picked
  rw [decl] at picked
  cases picked
  have sub := good.subtree (ReadRecords.child_desc below (List.mem_of_find?_eq_some child))
  have same := unique _ _ sub token decoded
  rw [span, file, same, site]

/-- The declaration used by the final call supplies the names, while
the expression at the original result ordinal supplies the labels.
Keep the grammar's truth-row alternative explicit. -/
def StatementReader.ReturnArguments (s : StatementReader) (src : SourceProgram) (use : CallUse) (j prior : Nat)
    (site : CallSite) (item : Nat) (c : Modules.CallW) (callee : Boundary Ty RelClause) : Prop :=
    ∃ w n e, s.reader.r.ReturnTree src s.stmt w n e ∧ ReadRecords.Good n ∧ n.prod = "return_stmt" ∧
      (ReadRecords.children n "expr")[item]? = some e ∧ (ReadRecords.readExpr w e).1 = some (.call c) ∧
      (Declarations.FileClean src s.reader.r.scope.f → (ReadRecords.readSimple w n).2.unread = []) ∧
      ((∃ ck, ReadRecords.child? e "call" = some (.node "call" ck) ∧
        ReadRecords.Good (.node "call" ck) ∧ (ReadRecords.readCall w (.node "call" ck)).1 = some c ∧
        c.site = ReadRecords.nodeSpan w.file (.node "call" ck) ∧
        (callArgs ck).length = callee.params.length ∧
        (∀ (k : Nat) arg, (callArgs ck)[k]? = some arg → ReadRecords.recordOperand w arg = c.args[k]?) ∧
        ((ReadRecords.readSimple w n).2.unread = [] →
          (ReadRecords.readCall w (.node "call" ck)).2.unread = []) ∧
        s.WrittenGroups use j prior callee c site w ck ∧
        (functionNamesAt ck (some (callee.params.map (·.name))) = some [] ↔
          (callArgs ck).map Prod.fst = (callee.params.map (·.name)).map some)) ∨
       (ReadRecords.child? e "call" = none ∧ ∃ t, ReadRecords.child? e "truth_apply" = some t ∧
         (ReadRecords.readTruth w t).1 = some c))

theorem StatementReader.return_arguments {g : Given} {src : SourceProgram} {s : StatementReader}
    {es : List Modules.ExprW} {item : Nat} {c : Modules.CallW} {use : CallUse}
    {prior j : Nat} {callee : Boundary Ty RelClause} {site : CallSite}
    (record : recordBody (builtOf g src) s.reader.f = some s.reader.r)
    (selected : s.reader.r.statement s.pos = some (s.i, s.stmt))
    (written : stmtAt s.reader.f.body s.pos = some s.tree)
    (ret : s.stmt.kind = .ret es) (atItem : es[item]? = some (.call c))
    (offsets : s.Offsets use j prior callee c site) :
    s.ReturnArguments src use j prior site item c callee := by
  obtain ⟨w, n, e, tree, good, prod, index, shaped, read, reports⟩ :=
    RecordBody.return_tree record written selected ret atItem
  refine ⟨w, n, e, tree, good, prod, index, read, reports, ?_⟩
  rcases ReadRecords.expr_call_origin shaped read with ⟨ck, child, valid, call⟩ | truth
  · obtain ⟨⟨_, head⟩, span, len, args⟩ := ReadRecords.call_arguments_at valid call
    exact .inl ⟨ck, child, valid, call, span, len.symm.trans (Exists.choose_spec offsets).2.1,
      args, ReadRecords.return_call_clean prod index child,
      StatementReader.written_groups offsets valid call, functionNamesAt_iff head _⟩
  · exact .inr truth

/-- Both the boundary ordinal and the original expression ordinal come
from the final node. Neither a visit witness nor a successful call
judgment is required. -/
theorem production_arguments {g : Given} {src : SourceProgram} {sites : List SourceSite}
    {calls : CallReading} {name : String} {body : FunctionReading} {j : Nat}
    {node : NodeView Ty} {site : CallSite}
    (read : readCallsChecked (builtOf g src) (outerOf (builtOf g src)) sites = .ok calls)
    (mem : (name, body) ∈ calls.readings) (hit : body.view.nodes[j]? = some node)
    (atSite : node.callSite? = some site) :
    ∃ s : StatementReader, ∃ pre : List (Nat × Nat), ∃ ph post cs c prior use callee,
      s.reader.f.name = name ∧ recordBody (builtOf g src) s.reader.f = some s.reader.r ∧
      s.reader.points.flow.analysis = body.analysis ∧
      s.reader.r.statement s.pos = some (s.i, s.stmt) ∧ stmtAt s.reader.f.body s.pos = some s.tree ∧
      s.reader.r.boundaryCalls s.i s.stmt = some cs ∧
      s.reader.subnodes s.pos = some (pre ++ (ph,j) :: post) ∧
      cs[(pre.filter s.consumes).length]? = some c ∧
      s.prior j = some (some prior) ∧ s.useAt j prior = some use ∧
      callTarget (builtOf g src) (outerOf (builtOf g src)) s.reader.r.caller.inst c = some site.callee ∧
      boundaryOf calls.functions site.callee = some callee ∧ s.Offsets use j prior callee c site ∧
      ∀ es, s.stmt.kind = .ret es → ∃ item k : Nat, es[item]? = some (.call c) ∧
        k = ((es.take item).flatMap itemCalls).length ∧ s.stmt.calls[k]? = some c ∧
        s.ReturnArguments src use j prior site item c callee := by
  obtain ⟨s, pre, ph, post, cs, c, prior, use, callee, named, record, analysis, selected,
    written, retained, phases, ordinal, event, used, target, boundary, offsets, returns⟩ :=
    production_offsets read mem hit atSite
  refine ⟨s, pre, ph, post, cs, c, prior, use, callee, named, record, analysis, selected,
    written, retained, phases, ordinal, event, used, target, boundary, offsets, ?_⟩
  intro es ret
  obtain ⟨item, k, here, count, original⟩ := returns es ret
  exact ⟨item, k, here, count, original, StatementReader.return_arguments record selected written ret here offsets⟩

end Kernel.ReadProgram
