module

public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Forms.SetOrigin

/-!
# The condition a call returned (part L8, #2122)

A conditional is at its phase 1 only once the call of its condition has
returned (`condition_back`). So the state there has the call's result, of the
truth type (`Here.condition_type`), as the value the run gives it
(`Here.condition_value`). `tested_back` gives the statement the source writes
from the one the row evaluates, whose operands a part move may have replaced.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open DescribeProof.Formed (prodAt live_edge edge_at stays_here)

section Trees

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- No stage of a returned list has the number 1. -/
theorem unstaged_one {name : String} {t : Tree} : listStage? prm src name t 1 = none := by
  cases stage : listStage? prm src name t 1 with
  | none => rfl
  | some x => rcases (stage_return stage).2.1 with bad | bad <;> exact absurd bad (by decide)

/-- A test that a binding holds is a part of the statement. -/
theorem value_part {t : Tree} (is : t.prod = "let_stmt") (test : (testKind? t).isSome = true) :
    ∃ v, valueForm? t = some v ∧ v ∈ t.kids ∧ (v.prod = "value_if" ∨ v.prod = "value_match") := by
  cases form : valueForm? t with
  | none => simp [testKind?, form, is] at test
  | some v =>
    refine ⟨v, rfl, ?_⟩
    unfold valueForm? at form
    rw [ite_eq_left (by rw [is]; rfl)] at form
    refine ⟨List.mem_of_find?_eq_some form, ?_⟩
    have kind := List.find?_some form
    simpa using kind

/-- The statement of a test's rows is the source's, once the held values' moves
are written back. -/
theorem tested_back (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (hs : stmtAt fn.body pos = some s0)
    (test : (testKind? (RootTypes.rowStmt fn pos s0)).isSome = true) : ∃ pm, Back s0 pm (RootTypes.rowStmt fn pos s0) := by
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move]
    have same := written_none (m := noMove) rfl
    exact ⟨noMove, (fun _ mem => by cases mem), rfl, (map_same fun k _ => same k).symm, .inl same⟩
  | some pm =>
    rw [rowStmt_some move] at test ⊢
    have root := root_of (stmt_derived reads hf hs)
    have other : s0.stmt.prod ≠ "return_stmt" := by
      intro kind
      have ret := (Formed.partMove_prod move).trans kind
      simp [testKind?, valueForm?, ret] at test
    have mem : pm ∈ heldMoves prm src fn pos 1 := by
      simp [heldMoves, hs, unstaged_one, statementMove?, stagedList?, other, move]
    have held := held_reads (body_derived reads hf) hs mem
    refine ⟨pm, second_back root (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) move fun is k hk place => ?_⟩
    obtain ⟨v, _, inside, kind⟩ := value_part ((Formed.partMove_prod move).trans is) test
    obtain ⟨v0, there, prod⟩ := RootTypes.let_kids root move is v inside
    have none_ := let_alone root.derived.self is there (by rw [prod]; rcases kind with e | e <;> rw [e] <;> decide)
      (q := "place") (by decide) (by rw [prod]; rcases kind with e | e <;> rw [e] <;> decide)
    exact List.find?_eq_none.1 none_ k hk (by rw [place]; rfl)

/-- The source's statement makes the same test, of the condition the held
values' moves are written back into. -/
theorem condition_restored {pm : PartMove} {t c : Tree} (b : Back s0 pm t) (test : testKind? t = some "if_stmt")
    (expr : ((valueForm? t).getD t).kids.find? (·.prod == "expr") = some c) :
    testKind? s0.stmt = some "if_stmt" ∧
      ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some (pm.written c) := by
  have parts : ((valueForm? s0.stmt).getD s0.stmt).prod = ((valueForm? t).getD t).prod ∧
      ((valueForm? s0.stmt).getD s0.stmt).kids = ((valueForm? t).getD t).kids.map pm.written := by
    by_cases is : t.prod = "let_stmt"
    · obtain ⟨v, form, _, kind⟩ := value_part is (by rw [test]; rfl)
      rw [value_back b is, form]
      exact ⟨written_prod b.atoms v, kids_back (by rcases kind with e | e <;> rw [e] <;> decide)
        (by rcases kind with e | e <;> rw [e] <;> decide)⟩
    · have one : valueForm? t = none := by simp [valueForm?, is]
      have two : valueForm? s0.stmt = none := by simp [valueForm?, ← b.prod, is]
      rw [one, two]
      exact ⟨b.prod.symm, b.kids⟩
  constructor
  · unfold testKind? at test ⊢
    rw [parts.1]
    exact test
  · rw [parts.2, find_back b.atoms, expr]
    rfl

/-- The condition of a conditional the source writes is one of the statement's
expressions. -/
theorem condition_listed (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (here : pos ∈ fnPositions fn)
    (hs : stmtAt fn.body pos = some s0) (test : testKind? s0.stmt = some "if_stmt") {c : Tree}
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some c) :
    (pos, c) ∈ typedExprs fn := by
  have grown := grown_at reads hf hs
  have mem := List.mem_of_find?_eq_some expr
  have is := found_prod expr
  by_cases kind : s0.stmt.prod = "let_stmt"
  · obtain ⟨v, form, inside, value⟩ := value_part kind (by rw [test]; rfl)
    rw [form, Option.getD_some] at mem
    obtain ⟨k, x, o, shape, low, readable, _⟩ := name_after (root_of (stmt_derived reads hf hs)) kind inside
      (by rcases value with e | e <;> rw [e] <;> decide)
    have paren : x.text ≠ "(" := fun e => by
      have p := readable_text paren_formed (by decide) readable e
      rw [low] at p
      cases p
    have one : formOf s0.stmt = none := by
      rw [shape]
      simp [formOf, low, paren]
    exact inner_typed here hs (unguarded grown (.inr ⟨kind, one⟩)) inside (by rw [kind]; decide)
      (by rw [kind]; rcases value with e | e <;> simp [Listed.nestedIn, e]) mem
      (by rcases value with e | e <;> rw [e] <;> decide) is
  · have form : valueForm? s0.stmt = none := by simp [valueForm?, kind]
    rw [form, Option.getD_none] at mem
    have named : s0.stmt.prod ≠ "" ∧ s0.stmt.prod ∉ guardNames ∧ Listed.erased true s0.stmt.prod = false := by
      unfold testKind? at test
      rw [form, Option.getD_none] at test
      split at test
      all_goals first
        | (next e => rw [e]; decide)
        | exact absurd (Option.some.inj test) (by decide)
        | cases test
    have whole : beforeGuard s0 = s0.stmt :=
      Listed.no_guard named.1 (no_when (stmt_derived reads hf hs) named.2.1)
    exact kid_typed here hs whole mem named.2.2 is

end Trees

/-! ## The edges into phase 1 -/

namespace SlotOrigin

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

/-- The edge enters the call that gives the condition of `s`. -/
def FromCondition (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (s : Tree) (x : String)
    (e : SymEdge σ) : Prop :=
  e.passed = [] ∧ ∃ c dc k, ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c ∧
    declaredCall? prm sp src fn.name c = some dc ∧ e.call = some k ∧ k.info.result = x ∧
    k.info.resultTy = dc.decl.resultTy

def Tests (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (s : Tree)
    (pt : SourcePt) (edges : List (SymEdge σ)) : Prop :=
  ∀ e ∈ edges, e.exit = none → e.dst.pos = pt.pos → e.dst.phase = 1 →
    FromCondition prm sp src fn s (takenName pt.pos) e

private theorem elsewhere {s : Tree} {edges : List (SymEdge σ)} (off : Formed.To (RootTypes.Off pt) edges) :
    Tests prm sp src fn s pt edges := fun e he live pos one => (off e he live ⟨pos, one⟩).elim

private theorem tests_append {s : Tree} {xs ys : List (SymEdge σ)} (h : Tests prm sp src fn s pt xs)
    (h' : Tests prm sp src fn s pt ys) : Tests prm sp src fn s pt (xs ++ ys) :=
  fun e he => (List.mem_append.1 he).elim (h e) (h' e)

set_option maxHeartbeats 1000000 in
private theorem condition_sends (rd : ActReads σ) (fuel : Nat) {s : Tree}
    (stands : stmtAt fn.body pt.pos = some s0) (zero : pt.phase = 0)
    (test : testKind? s = some "if_stmt") (still : prodAt fn.body pt.pos ≠ some "loop_stmt") :
    Tests prm sp src fn s pt (stmtEdges prm sp src fn pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have forward : RootTypes.AimsOff pt next :=
    RootTypes.off_between still fun a h => RootTypes.resume_between _ _ _ _ _ a h
  have aims : ∀ est (k : Nat), RootTypes.AimsOff pt (onEdge est k) := by
    intro est k a e
    simp only [onEdge] at e
    unfold testTarget at e
    obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 e
    have aims : RootTypes.Off pt t.1.1 t.1.2 := by
      unfold testEdge at found
      split at found
      · exact RootTypes.off_between still (fun a h => RootTypes.resume_between _ _ _ _ _ a h) t found
      · exact forward t found
    dsimp only at eq
    subst eq
    refine RootTypes.off_ite (RootTypes.off_through aims) (RootTypes.off_phase fun e => ?_)
    have e : 20 + k = 1 := e
    omega
  have onward : ∀ (k : Nat) acts, Tests prm sp src fn s pt (edge k (onEdge [] k) acts none []) :=
    fun k _ => elsewhere (RootTypes.off_mk (aims [] k))
  have continued : ∀ (k : Nat) dc after, Tests prm sp src fn s pt (callEdge k (onEdge [] k) dc after) := by
    intro k dc after
    simp only [callEdge, callEdgeWith]
    split
    · exact elsewhere (RootTypes.off_mk (aims [] k))
    · exact fun _ h => by cases h
  have entered : ∀ c dc, form.kids.find? (·.prod == "expr") = some c → declaredCall? prm sp src fn.name c = some dc →
      Tests prm sp src fn s pt (callEdge 0 again dc []) := by
    intro c dc found called
    simp only [callEdge, callEdgeWith]
    split
    · next made =>
      intro e he _ _ _
      simp only [mkEdge, again, Option.map_some, stays_here stands, Option.toList_some,
        List.map_cons, List.map_nil, List.mem_singleton] at he
      subst e
      obtain ⟨result, ty⟩ := RootTypes.info_result made
      exact ⟨rfl, c, dc, _, found, called, rfl, result, ty⟩
    · exact fun _ h => by cases h
  simp only [zero, Formed.early0, test, Option.getD_some, ↓reduceIte]
  split
  · next c found =>
    split
    · next dc called =>
      split
      · exact entered c dc found called
      · exact tests_append (continued 0 dc _) (continued 1 dc _)
    · split
      · exact tests_append (onward 0 _) (onward 1 _)
      · exact fun _ h => by cases h
  · exact fun _ h => by cases h

private theorem condition_leaves {e : SymEdge σ} {s : Tree} {x : String} (h : FromCondition prm sp src fn s x e)
    (leaves alone : List (Act σ)) (p : SourcePt) :
    FromCondition prm sp src fn s x (match e.call with
      | some c => { e with src := p, call := some { c with after := c.after ++ leaves } }
      | none => { e with src := p, acts := e.acts ++ alone }) := by
  obtain ⟨passed, c, dc, k, found, declared, called, name, ty⟩ := h
  rw [called]
  exact ⟨passed, c, dc, _, found, declared, rfl, name, ty⟩

/-- An edge into phase 1 of a conditional leaves the row that evaluates its
condition and enters the call the condition is. -/
theorem condition_back {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (one : e.dst.phase = 1) (hs : stmtAt fn.body e.dst.pos = some s0)
    (test : testKind? (RootTypes.rowStmt fn e.dst.pos s0) = some "if_stmt") :
    e.dst.pos = pt.pos ∧ pt.phase = evalPhase fn pt.pos ∧
      FromCondition prm sp src fn (RootTypes.rowStmt fn pt.pos s0) (takenName pt.pos) e := by
  have other : s0.stmt.prod ≠ "loop_stmt" ∧ s0.stmt.prod ≠ "expr_stmt" ∧ s0.stmt.prod ≠ "return_stmt" := by
    rw [← rowStmt_prod fn e.dst.pos s0]
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro is
      simp [testKind?, valueForm?, is] at test
  rcases (symEdges_land prm sp src e he live).result one with bad | bad | ⟨same, first⟩
  · exact (other.1 (by simpa [prodAt, hs] using bad)).elim
  · exact (other.2.1 (by simpa [prodAt, hs] using bad)).elim
  refine ⟨same, first, ?_⟩
  rw [same] at hs test
  have still : prodAt fn.body pt.pos ≠ some "loop_stmt" := by simpa [prodAt, hs] using other.1
  have stage : listStage? prm src fn.name s0.stmt pt.phase = none := by simp [listStage_eq, other.2.2]
  unfold evalPhase at first
  rw [hs, Option.bind_some] at first
  unfold symEdgesOf at he
  rw [hs] at he
  dsimp only at he
  rw [stage] at he
  dsimp only at he
  have raw : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt =
      partMove? (scopeAt fn pt.pos) s0.stmt := by simp [statementMove?, stagedList?, other.2.2]
  rw [raw] at he
  cases moves : partMove? (scopeAt fn pt.pos) s0.stmt with
  | none =>
    rw [moves] at he first
    rw [rowStmt_none moves] at test ⊢
    exact condition_sends _ _ hs first test still e he live same one
  | some m =>
    rw [moves] at he first
    have first : pt.phase = afterPartMove := first
    rw [rowStmt_some moves] at test ⊢
    dsimp only at he
    rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
    obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
    have before : e0.exit = none ∧ e0.dst.pos = pt.pos ∧ e0.dst.phase = 1 := by
      cases called : e0.call <;> rw [called] at live same one <;> exact ⟨live, same, one⟩
    exact condition_leaves (condition_sends (pt := { pt with phase := 0 }) _ _ hs rfl test still
      e0 mem before.1 before.2.1 before.2.2) ((m.names pt.pos).map fun (_, r) => .leave r)
      ((if e0.dst.phase == 16 then [] else m.names pt.pos).map fun (_, r) => .leave r) pt

end SlotOrigin

/-! ## The state and the run at phase 1 -/

section Here

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The state has the condition's value, of the truth type. -/
theorem Here.condition_type (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (test : testKind? (RootTypes.rowStmt fn f.point.pos s0) = some "if_stmt") :
    valueTy st0 (takenName f.point.pos) = some (R.setting src).truth := by
  refine h.call_result_type accepts reads laws (by omega) (evalPhase fn f.point.pos) (takenName f.point.pos)
    (R.setting src).truth ?_
  intro e he dst
  obtain ⟨mem, none_⟩ := live_edge he
  have stands := h.stands
  have here := (h.listed accepts reads).2.2
  obtain ⟨pm, back⟩ := tested_back reads h.mem h.stands (by rw [test]; rfl)
  have there := (edge_at _ _ _ fn mem).1
  have stands' : stmtAt fn.body e.dst.pos = some s0 := by rw [dst]; exact stands
  obtain ⟨pos, first, passed, c, dc, k, found, declared, called, name, ty⟩ :=
    SlotOrigin.condition_back there none_ (by rw [dst]; exact one) stands' (by rw [dst]; exact test)
  have pos : e.src.pos = f.point.pos := by rw [← pos, dst]
  rw [pos] at first found name
  refine ⟨pos, first, passed, k, called, name, ty.trans ?_⟩
  obtain ⟨test0, expr0⟩ := condition_restored back test found
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  have row : RowReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos pm False
      (heldReads pm f.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)) :=
    ⟨fun _ => rfl, back.atoms, fun bad => bad.elim⟩
  exact (evals reads laws h.mem map row (condition_listed reads h.mem here stands test0 expr0)
    (condition_typed here stands reads.types h.mem test0 expr0)).decl declared

/-- The run gives the condition an owned value of its type. -/
theorem Here.condition_value (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (test : testKind? (RootTypes.rowStmt fn f.point.pos s0) = some "if_stmt") :
    SlotValueWith (fun value => value.targets = none) st0 inputs (takenName f.point.pos) := by
  refine h.result_value (B := fun value => value.targets = none) accepts reads laws one (fun _ => rfl) ?_
  intro e he dst
  obtain ⟨mem, none_⟩ := live_edge he
  have there := (edge_at _ _ _ fn mem).1
  have stands' : stmtAt fn.body e.dst.pos = some s0 := by rw [dst]; exact h.stands
  obtain ⟨pos, first, passed, _, _, k, _, _, called, name, _⟩ :=
    SlotOrigin.condition_back there none_ (by rw [dst]; exact one) stands' (by rw [dst]; exact test)
  have pos : e.src.pos = f.point.pos := by rw [← pos, dst]
  rw [pos] at first name
  exact ⟨pos, first, passed, .inl ⟨k, called, name⟩⟩

end Here

end Kernel.FormsProof
