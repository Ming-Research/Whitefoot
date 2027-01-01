module

public import Whitefoot.DescribeProof.Forms.CounterStep
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Forms.Plain
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.Operations
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.ReadRecords.Derived

/-!
# A counted loop's first row and its update, where an execution stands (part L8, #2122)

The grammar writes a counted loop with one binder and two endpoints
[GRAM-4] (`counted_shape`), and the endpoints have the type of the 1 its update
adds, `u64` [GRAM-13] (`counted_operand`). So the binder has it too, and the
rows of the preheader and of the update go on by their edges
(`Here.loop_opens`, `Here.loop_updates`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

/-! ## The loop as the source writes it -/

section Trees

open DeliveryProof ReadRecords in
/-- A counted loop has one binder and two endpoints. -/
theorem counted_shape {t : Tree} (derived : Each RootTypes.Derived t) (kind : t.prod = "for_stmt") :
    ∃ fb lo hi x, t.kids.find? (·.prod == "for_binding") = some fb ∧ fb.kids.filter (·.prod == "atom") = [lo, hi] ∧
      bindsIn t 0 = [x] := by
  have found : ∃ fs, t.kids.find? (·.prod == "for_binding") = some (.node "for_binding" fs) := by
    obtain ⟨ks, rfl⟩ := node_of kind (by decide)
    obtain ⟨pr, hp, shape⟩ := derived.self
    rw [rhs_of (e := .seq [Ebnf.k "for", .opt (.term .label), Ebnf.k "(", Ebnf.r "for_binding",
      .star (.seq [Ebnf.k ",", Ebnf.r "header_invariant"]), .opt (.seq [Ebnf.k ",", Ebnf.r "apart_clause"]),
      Ebnf.k ")", Ebnf.k "{", .star (Ebnf.r "stmt"), Ebnf.k "}"]) (by decide +kernel) hp] at shape
    obtain ⟨_, _, rfl, _, named⟩ := seq_term shape
    rcases seq_opt named with opened | ⟨_, _, rfl, label, opened⟩
    · obtain ⟨_, _, rfl, _, binding⟩ := seq_term opened
      obtain ⟨fs, _, rfl, _⟩ := seq_ref binding
      exact ⟨fs, by simp [Tree.kids, Tree.prod]⟩
    · obtain ⟨_, rfl, _⟩ := inv_term label
      obtain ⟨_, _, rfl, _, binding⟩ := seq_term opened
      obtain ⟨fs, _, rfl, _⟩ := seq_ref binding
      exact ⟨fs, by simp [Tree.kids, Tree.prod]⟩
  obtain ⟨fs, found⟩ := found
  obtain ⟨pr, hp, shape⟩ := (derived.kid (List.mem_of_find?_eq_some found)).self
  rw [rhs_of (e := .seq [.term .ident, Ebnf.k "in", Ebnf.r "atom", Ebnf.k "..", Ebnf.r "atom"]) (by decide +kernel)
    hp] at shape
  obtain ⟨x, _, rfl, _, afterName⟩ := seq_term shape
  obtain ⟨_, _, rfl, _, afterIn⟩ := seq_term afterName
  obtain ⟨lo, _, rfl, afterLow⟩ := seq_ref afterIn
  obtain ⟨_, _, rfl, _, afterDots⟩ := seq_term afterLow
  obtain ⟨hi, _, rfl, afterHigh⟩ := seq_ref afterDots
  obtain rfl := inv_seqNil afterHigh
  refine ⟨_, .node "atom" lo, .node "atom" hi, x.text, found, by simp [Tree.kids, Tree.prod], ?_⟩
  unfold bindsIn
  simp only [stmt_same (s := t) (by rw [kind]; decide), kind, found, BEq.rfl, ↓reduceIte]
  rfl

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {f : SourceFn} {pos : SPos} {s0 fb a : Tree}

/-- An endpoint is an expression the reading types. -/
theorem counted_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (here : pos ∈ fnPositions f)
    (stands : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "for_stmt")
    (found : s0.stmt.kids.find? (·.prod == "for_binding") = some fb) (mem : a ∈ fb.kids.filter (·.prod == "atom")) :
    (pos, atomExpr a) ∈ typedExprs f := by
  have root := root_of (stmt_derived reads hf stands)
  have binding := found_prod found
  have own : Own s0.stmt fb := by
    refine own_child root.small (Own.self (t := s0.stmt) (by rw [kind]; decide)) (List.mem_of_find?_eq_some found)
      (by rw [binding]; decide) ?_
    unfold Listed.nestedIn
    rw [binding, kind] <;> rfl
  have whole : beforeGuard s0 = s0.stmt :=
    Listed.no_guard (by rw [kind]; decide) (no_when root.derived (by rw [kind]; decide))
  obtain ⟨inside, atom⟩ := List.mem_filter.1 mem
  have atom := eq_of_beq atom
  refine Listed.typed_at here stands ?_
  rw [whole]
  exact Listed.trees_atom (own.kid root inside (by rw [atom]; decide)) (.inl atom)

/-- An endpoint has the type of the 1 the update adds [GRAM-13]. -/
theorem counted_operand (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (here : pos ∈ fnPositions f)
    (stands : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "for_stmt")
    (found : s0.stmt.kids.find? (·.prod == "for_binding") = some fb) (mem : a ∈ fb.kids.filter (·.prod == "atom")) :
    operandTy sp f pos a = some (σ.int 64 false) := by
  refine reads.types.passed f hf (sp.litTy (.int 64 false 1), operandTy sp f pos a) ?_ _ reads.step
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  dsimp only
  rw [ite_eq_right (by rw [kind]; decide), ite_eq_right (by rw [kind]; decide), ite_eq_left (by rw [kind]; decide),
    found]
  exact List.mem_map.2 ⟨a, mem, rfl⟩

/-- The source gives the binder the type of its lower endpoint. -/
theorem counted_binder (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (here : pos ∈ fnPositions f)
    (stands : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "for_stmt") {lo hi : Tree} {x : String}
    (found : s0.stmt.kids.find? (·.prod == "for_binding") = some fb)
    (two : fb.kids.filter (·.prod == "atom") = [lo, hi]) (one : bindsIn s0.stmt 0 = [x]) :
    binderName x (pos ++ [0]) ∈ bindingRoots f ∧ Fixed prm sp src f (binderName x (pos ++ [0])) (σ.int 64 false) := by
  have one0 : bindsIn s0 0 = [x] := by
    rw [← one]
    unfold bindsIn
    dsimp only
    rw [stmt_same (s := s0.stmt) (by rw [kind]; decide)]
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  have blocks : 0 < (blocksOf s0).length := by simp [blocksOf, valueForm?, formBlocks, kind]
  refine ⟨introduced_root (e := (x, binderName x (pos ++ [0]))) here stands
    (.inr ⟨0, blocks, by rw [one0]; exact List.mem_cons_self, rfl⟩), ?_⟩
  obtain ⟨t, same, fixed⟩ := map.toMapGiven.binding here stands (b := binderName x (pos ++ [0]))
    (ty := operandTy sp f pos lo) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [kind, found]
      show _ ∈ (match some (fb.kids.filter (·.prod == "atom")) with
        | some [lo, hi] => (bindsIn s0 0).map (fun x => (binderName x (pos ++ [0]), operandTy sp f pos lo)) ++
            [(hiddenName "lower" pos, operandTy sp f pos lo), (hiddenName "upper" pos, operandTy sp f pos hi)]
        | _ => [])
      rw [two, one0]
      exact List.mem_cons_self)
  rw [counted_operand reads hf here stands kind found (a := lo) (by rw [two]; exact List.mem_cons_self)] at same
  cases same
  exact fixed

end Trees

/-! ## The rows -/

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The row and the edges of a point of a counted loop read its own statement:
it returns no list and evaluates no expression that moves a part. -/
theorem Here.loop_read (h : Here R src m prior s f strand fn s0 st0 inputs) (kind : s0.stmt.prod = "for_stmt") :
    ∃ pi : PosInfo, pi.stmt = s0.stmt ∧ ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (s0.stmt.tokens.length * 4 + 8) id := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    simp [listStage?, kind]
  refine statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed ?_
  cases moved : partMove? (scopeAt fn f.point.pos) s0.stmt with
  | none => rfl
  | some pm =>
    obtain ⟨e, mem, _⟩ := partMove_moves moved
    unfold rowExprs at mem
    rw [kind] at mem
    have mem : e ∈ ([] : List Tree) := mem
    cases mem

/-- The binder's version has the type of the 1 the update adds. -/
theorem Here.counter_typed (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) {root : String} (mem : root ∈ bindingRoots fn)
    (fixed : Fixed (R.params src) (R.stateParams src) (R.source src) fn root ((R.setting src).int 64 false))
    {ver : String} (at_ : st0.rootVer root = some ver) : st0.tyOf ver = some ((R.setting src).int 64 false) := by
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  obtain ⟨ty, has⟩ := StateProof.Writes.version_typed wf at_
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  have own := (typed _ ty (rootTyOf_some at_ has)).binding mem
  exact has.trans ((own _ _ map.toMapGiven).symm.trans (fixed _ _ map.toMapGiven))

/-- What the store holds at the binder is a `u64`. -/
theorem Here.counter_counts (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) {x : String} {q : SPos}
    (mem : binderName x q ∈ bindingRoots fn)
    (fixed : Fixed (R.params src) (R.stateParams src) (R.source src) fn (binderName x q)
      ((R.setting src).int 64 false)) (plain : st0.formal? (binderName x q) = none) {i : Int} {ver : String}
    (at_ : st0.rootVer (binderName x q) = some ver)
    (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct (binderName x q)) =
      some (.owned (.int 64 false i))) : IntTy.u64.mem i = true := by
  obtain ⟨_, _, covers⟩ := h.admits
  have typed := counter_fits laws covers plain at_ (h.counter_typed accepts reads laws mem fixed at_)
    (reading_place (binder_own _ _)) got
  exact (inRange_iff IntTy.u64 i).1 (reads.words i typed)

/-- **The first row of a counted loop goes on by its edge.** -/
theorem Here.loop_opens (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none)
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) (first : f.point.phase = 0)
    (kind : s0.stmt.prod = "for_stmt") :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨pi, is, read⟩ := h.loop_read kind
  have row := h.atRow ordinary premises.static expressions writes read
  have begun := h.begun premises.validity source read
  obtain ⟨fb, lo, hi, x, found, two, one⟩ := counted_shape (stmt_derived premises.reads h.mem h.stands) kind
  have here := (h.listed premises.accepts premises.reads).2.2
  have point : f.point = ⟨fn.name, f.point.pos, 0, none⟩ := source_same h.named rfl first h.caller
  have each : ∀ a ∈ [lo, hi], (f.point.pos, atomExpr a) ∈ typedExprs fn ∧
      (R.stateParams src).exprTy fn f.point.pos (atomExpr a) = some ((R.setting src).int 64 false) := fun a mem => by
    rw [← two] at mem
    exact ⟨counted_typed premises.reads h.mem here h.stands kind found mem,
      counted_operand premises.reads h.mem here h.stands kind found mem⟩
  rw [point] at row begun
  have takes := for_takes row first (by rw [is]; exact kind) h.stands is.symm (by rw [is]; exact found) two
    (by rw [is]; exact one) (fun a mem => (each a mem).1) (fun a mem => by
      show ((R.stateParams src).exprTy fn f.point.pos (atomExpr a)).isSome = true
      rw [(each a mem).2]
      rfl)
    (fun a mem => by
      cases borrow : borrowedOutright (atomExpr a) with
      | none => rfl
      | some p =>
        obtain ⟨_, refers, _⟩ := premises.reads.types.borrows fn h.mem _ (each a mem).1 p _ borrow (each a mem).2
        rw [premises.laws.int_no_referent] at refers
        cases refers)
    begun
  rw [← point] at takes
  rw [source, read.row, read.edges, ← h.own]
  exact takes

/-- **The update of a counted loop goes on by its edge.** -/
theorem Here.loop_updates (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered) (plain : m.Plain)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) (third : f.point.phase = 3)
    (kind : s0.stmt.prod = "for_stmt") :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨pi, is, read⟩ := h.loop_read kind
  have row := h.atRow (h.after_start (by omega)) premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have accepts := premises.accepts
  have reads := premises.reads
  have laws := premises.laws
  obtain ⟨fb, lo, hi, x, found, two, one⟩ := counted_shape (stmt_derived reads h.mem h.stands) kind
  have here := (h.listed accepts reads).2.2
  have point : f.point = ⟨fn.name, f.point.pos, 3, none⟩ := source_same h.named rfl third h.caller
  obtain ⟨mem, fixed⟩ := counted_binder reads h.mem here h.stands kind found two one
  have own : st0.formal? (binderName x (f.point.pos ++ [0])) = none :=
    (states_referents laws (acceptedCodeFormed R src accepts reads)
      (Formed.accepted_wellFormed R src accepts reads laws) _ _ h.state).own (binder_own _ _)
  rw [point] at row begun
  have takes := for_next_takes row (by rw [is]; exact kind) h.stands is.symm (by rw [is]; exact one) reads own
    (fun ty lit ver at_ => by
      rw [reads.step] at lit
      cases lit
      exact h.counter_typed accepts reads laws mem fixed at_)
    (fun i ver at_ got => h.counter_counts accepts reads laws mem fixed own at_ got)
    (spare_of premises.static plain) (fun r there => (slots_apart h accepts reads laws r there).1)
    (acceptedOperationsDefined covered acceptedCodeFormed R src accepts reads laws premises.sound) begun
  rw [← point] at takes
  rw [source, read.row, read.edges, ← h.own]
  exact takes

end Rows

end Kernel.FormsProof
