module

public import Whitefoot.DescribeProof.Forms.DeliveryScope
public import Whitefoot.DescribeProof.Forms.ObjectStatements
public import Whitefoot.DescribeProof.Forms.SharingHead
public import Whitefoot.DescribeProof.Forms.SharingJumps
public import Whitefoot.DescribeProof.Forms.StartGoes

/-!
# The source expression behind a sharing row (part L8, #2123)

A return of several expressions on one row needs ordinary evaluation acts
for every expression. Neither making a handle nor launching a call has such
acts. A list with a separate row per expression goes through `SharingHead.listed`.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {s0 e : Tree} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat}
  {written : Tree → Tree} {gone : List String}

private theorem sharing_single {name : String} {pos : SPos} {t : Tree}
    (kind : t.prod = "return_stmt") (mem : e ∈ rowExprs t)
    (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
      ∃ callee args, startedCall? prm src name e = some (callee, args))
    (edge : stmtEdges prm sp src fn { fn := name, pos, phase := 0 } t rd fuel ≠ []) :
    t.kids.filter (·.prod == "expr") = [e] := by
  have absent : ∀ tag, exprActs prm sp src rd σ.truth fuel tag e = none := by
    intro tag
    rcases makes with ⟨op, args, made⟩ | ⟨callee, args, spawn⟩
    · exact object_no_value made σ.truth tag
    · unfold startedCall? at spawn
      split at spawn
      · rename_i g vals body
        obtain ⟨ck, _, kids, _, resolved, _⟩ := start_call body
        simp only [exprActs, kids, resolved]
      · obtain ⟨⟨t, vals⟩, inst, _⟩ := Option.map_eq_some_iff.1 spawn
        obtain ⟨ck, _, marker, resolved, _⟩ := instance_start_call inst
        simp only [exprActs, (SourceStarts.spawnCall_shape marker).1, resolved]
  have test : testKind? t = none := by simp [testKind?, valueForm?, kind]
  rw [SourceStarts.return_rows kind] at mem
  cases es : t.kids.filter (·.prod == "expr") with
  | nil => rw [es] at mem; cases mem
  | cons x xs =>
    rw [es] at mem
    cases xs with
    | nil => rw [List.mem_singleton.1 mem]
    | cons y ys =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mem
      have pair : (e, i) ∈ (x :: y :: ys).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hi
      exfalso
      apply edge
      simp only [stmtEdges, early0, test, Option.getD_none, kind, es, ↓reduceIte]
      split
      · next parts eq =>
        obtain ⟨v, value⟩ := mapM_some _ _ _ eq _ pair
        simp only [absent, reduceCtorEq] at value
      · rfl

/-- A second row may change all the arguments. The original return still
has just one expression because replacing operands preserves the list length. -/
theorem OpenAt.sharing_kids (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone)
    (grown : Grown s0.stmt) (form : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none)
    (mem : e ∈ rowExprs pi.stmt) (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
      ∃ callee args, startedCall? prm src pt.fn e = some (callee, args))
    (edge : stmtEdges prm sp src fn { fn := pt.fn, pos := pt.pos, phase := 0 } pi.stmt rd fuel ≠ []) :
    ∃ original, RowKids original s0.stmt := by
  have single := fun ret => sharing_single ret mem makes edge
  rcases row.either with ⟨_, _, _, same, _⟩ | ⟨mv, _, moved, _, _, same, _⟩
  · rw [same] at mem single
    exact ⟨e, row_kids grown form mem single⟩
  · by_cases ret : s0.stmt.prod = "return_stmt"
    · have one := single (row.kind.trans ret)
      rw [same] at one
      obtain ⟨original, _, back, _⟩ := SourceStarts.moved_return moved ret one
      refine ⟨original, row_kids grown form ?_ (fun _ => back)⟩
      rw [SourceStarts.return_rows ret, back]
      exact List.mem_singleton.2 rfl
    · obtain ⟨original, inside⟩ := List.exists_mem_of_ne_nil _ (SourceStarts.moved_rows moved)
      exact ⟨original, row_kids grown form inside (fun eq => absurd eq ret)⟩

open DeliveryProof in
/-- Only the tuple production has a call as an immediate child. -/
private theorem tuple_prefix {t c : Tree} (derived : RootTypes.Derived t) (kind : t.prod = "let_stmt")
    (inside : c ∈ t.kids) (call : c.prod = "call") :
    ∃ k b rest, t = .node "let_stmt" (.leaf k :: .leaf b :: rest) ∧ b.text = "(" := by
  obtain ⟨ks, rfl⟩ := RootTypes.node_of kind (by decide)
  obtain ⟨cs, rfl⟩ := RootTypes.node_of call (by decide)
  have mem : Tree.node "call" cs ∈ ks := inside
  obtain ⟨pr, hp, shape⟩ := derived
  rw [rhs_of chk_let hp] at shape
  obtain ⟨_, _, rfl, first, tail⟩ := inv_seqCons shape
  obtain ⟨k, rfl, _⟩ := inv_term first
  obtain ⟨m, _, rfl, rest, last⟩ := inv_seqCons tail
  cases inv_seqNil last
  obtain ⟨y, hy, g⟩ := inv_alt rest
  have mem : Tree.node "call" cs ∈ m := by simpa using mem
  have named := kid_ref g mem
  simp only [letOthers, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact absurd named (by decide +kernel)
  · obtain ⟨_, _, rfl, bracket, _⟩ := inv_seqCons g
    obtain ⟨b, rfl, token⟩ := inv_term bracket
    exact ⟨k, b, _, rfl, text_of_fixed token⟩
  · exact absurd named (by decide +kernel)

/-- Without a nested right side a call in the row must be the first
immediate call. The move in a destructuring would instead give an atom. -/
private theorem direct_call {ck : List Tree} (call : e.kids = [.node "call" ck]) (move : Bool)
    (ks : List Tree) (none_ : ∀ k ∈ ks, k.prod ∉ letRights)
    (found : (ks.findSome? fun k =>
      if k.prod == "call" then some (Tree.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && move then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none) = some e) :
    ∃ c, ks.find? (·.prod == "call") = some c ∧ e = .node "expr" [c] := by
  induction ks with
  | nil => cases found
  | cons k ks ih =>
    have no : letRights.contains k.prod = false := by
      simpa using none_ k List.mem_cons_self
    rw [List.findSome?_cons] at found
    by_cases is : (k.prod == "call") = true
    · simp [is] at found
      exact ⟨k, by simp [is], found.symm⟩
    · simp only [List.find?_cons, is]
      by_cases moved : (k.prod == "place" && move) = true
      · simp only [is, no, Bool.false_eq_true, moved, ↓reduceIte] at found
        cases found
        simp [Tree.kids] at call
      · apply ih (fun y hy => none_ y (List.mem_cons_of_mem _ hy))
        simpa only [is, no, Bool.false_eq_true, moved, ↓reduceIte] using found

/-- A tuple binding needs a declared call. An object or start in that
position would leave the point without an edge. -/
theorem OpenAt.sharing_form (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone)
    (root : RootTypes.Root s0.stmt) (mem : e ∈ rowExprs pi.stmt)
    (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
      ∃ callee args, startedCall? prm src pt.fn e = some (callee, args))
    (edge : stmtEdges prm sp src fn { fn := pt.fn, pos := pt.pos, phase := 0 } pi.stmt rd fuel ≠ [])
    (kind : s0.stmt.prod = "let_stmt") : formOf s0.stmt = none := by
  apply Classical.byContradiction
  intro other
  have carries : SourceStarts.Carries (scopeAt fn pt.pos) s0.stmt pi.stmt := by
    rcases row.either with ⟨_, _, _, same, _⟩ | ⟨mv, _, moved, _, _, same, _⟩
    · exact .inl same
    · exact .inr ⟨mv, moved, same⟩
  have back : ∀ k ∈ pi.stmt.kids, ∃ orig ∈ s0.stmt.kids, orig.prod = k.prod := by
    intro k hk
    have hit : k.prod ∈ pi.stmt.kids.map Tree.prod := List.mem_map.2 ⟨k, hk, rfl⟩
    rw [SourceStarts.Carries.sides kind carries] at hit
    exact List.mem_map.1 hit
  have no : ∀ k ∈ pi.stmt.kids, k.prod ∉ letRights := by
    intro k hk right
    obtain ⟨r, hr, eq⟩ := back k hk
    obtain ⟨a, x, b, shape, low, readable, _⟩ := RootTypes.name_after root kind hr (eq.symm ▸ right)
    have ne : x.text ≠ "(" := fun h => by
      have punct := RootTypes.readable_text RootTypes.paren_formed (by decide) readable h
      rw [low] at punct
      cases punct
    exact other (by rw [shape]; simp [formOf, low, ne])
  have lets := row.kind.trans kind
  have call : ∃ ck, e.kids = [.node "call" ck] ∧ declaredCall? prm sp src fn.name e = none := by
    rcases makes with ⟨_, _, obj⟩ | ⟨_, _, start⟩
    · obtain ⟨ck, kids, _⟩ := object_call obj
      exact ⟨ck, kids, (object_alone (sp := sp) fn.name obj).2.1⟩
    · obtain ⟨ck, marker⟩ := started_marked start
      exact ⟨ck, (SourceStarts.spawnCall_shape marker).1, start_alone fn.name marker⟩
  obtain ⟨ck, kids, declared⟩ := call
  rw [rowExprs, lets] at mem
  obtain ⟨c, found, eq⟩ := direct_call kids (hasLeaf pi.stmt.kids "move") pi.stmt.kids no (Option.mem_toList.1 mem)
  obtain ⟨orig, inside, prod⟩ := back c (List.mem_of_find?_eq_some found)
  obtain ⟨k, b, rest, prefix_, text⟩ := tuple_prefix root.derived.self kind inside (prod.trans (RootTypes.found_prod found))
  have tuple : formOf pi.stmt = some ("let_stmt", "tuple") := by
    rcases carries with same | ⟨mv, moved, same⟩
    · rw [same, prefix_]
      simp [formOf, text]
    · rw [same]
      unfold partMove? at moved
      split at moved
      · cases moved
      · dsimp only at moved
        cases moved
        rw [prefix_]
        simp [withRowExprs, Tree.prod, Tree.kids, letRights, formOf, text]
  have value : valueForm? pi.stmt = none := by
    cases h : valueForm? pi.stmt with
    | none => rfl
    | some v =>
      obtain ⟨_, hv, right⟩ := RootTypes.value_right h
      exact absurd right (no v hv)
  have test : testKind? pi.stmt = none := by simp [testKind?, value, lets]
  rw [eq] at declared
  apply edge
  simp [stmtEdges, leavePhase, test, lets, tuple, found, declared]

/-- Both kinds of call use the same written argument positions, including
when a first row moved parts of the arguments to temporary bindings. -/
theorem sharing_expression {R : Reader} {source : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting source)} {inputs : SValuation → Prop} {reads : ActReads (R.setting source)}
    (h : DescribePremises w permits source env start received)
    (free : RaceFreeRuns (R.started source start received) env)
    (so : DescribedSoFar (R := R) source env start received m prior)
    (others : OthersKeep R source env m prior) (expressions : ExpressionsTake R source env start m prior)
    (writes : WritesTake R source env start m prior)
    (H : Here R source m prior s f strand fn s0 st0 inputs)
    (row : OpenAt (R.params source) (R.stateParams source) (R.source source) fn f.point s0 pi reads fuel written gone)
    (mem : e ∈ rowExprs pi.stmt)
    (makes : (∃ op args, objectOf (R.params source) (R.source source) e = some (op, args)) ∨
      ∃ callee args, startedCall? (R.params source) (R.source source) f.point.fn e = some (callee, args)) :
    SharingRow R source env m prior s f strand := by
  have edge := row.some_ (H.listed h.accepts h.reads).1
  rw [opening_at H] at edge
  have root := RootTypes.root_of (RootTypes.stmt_derived h.reads H.mem H.stands)
  have form := row.sharing_form root mem makes edge
  obtain ⟨original, kids⟩ := row.sharing_kids (grown_at h.reads H.mem H.stands) form mem makes edge
  rcases makes with ⟨op, args, made⟩ | ⟨callee, args, spawn⟩
  · have reach := newest_reached so.execution
    exact object_goes h H row kids mem made (deliveries_stay h H)
      (machine_plain h.static (fun u source before step => h.contexts.places u m source before (free u before) step) reach)
      free reach (Arrivals.stores_within (h.runsAt free reach).toLandsAt so.execution) others expressions writes
  · exact start_goes h H row kids mem spawn free so.execution others expressions writes

end Kernel.FormsProof
