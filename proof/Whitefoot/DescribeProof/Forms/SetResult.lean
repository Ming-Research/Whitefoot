module

public import Whitefoot.DescribeProof.Forms.ConditionOrigin
public import Whitefoot.DescribeProof.Forms.SecondStatement

/-!
# The result an assignment writes at its phase 1 (part L8, #2122)

An assignment is at its phase 1 only once its right side, a call or an operation
on an object, has given its result (`assigned_back`). A part move replaces
operands of the right side and leaves the target as the source writes it
(`SetRead`). So the state there has the result, of the type the reading gives
the source's right side (`Here.set_type`), which is the target's [TYPE-5].
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open DescribeProof.Formed (prodAt live_edge edge_at stays_here liveEdges)

/-! ## The trees of the row's statement -/

section Trees

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- The assignment `s` a row evaluates, by the reads `rd`, writes to the target
`p` of the source's assignment, and its right side `e` is the source's once the
held values' moves are written back. -/
structure SetRead (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) (s0 s : Tree) (rd : ActReads σ)
    (written : Tree → Tree) (pm : PartMove) (p e : Tree) : Prop where
  target0 : s0.stmt.kids.find? (·.prod == "place") = some p
  expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (pm.written e)
  target : s.kids.find? (·.prod == "place") = some p
  expr : s.kids.find? (·.prod == "expr") = some e
  still : pm.written p = p
  atoms : HeldAtoms pm.held
  numbered : Numbered pm.held
  names : ∀ x, rd.names.lookup x = (pm.names pos ++ scopeAt fn pos).lookup x
  exprs : ∀ c, rd.exprTy c = sp.exprTy fn pos (pm.written c)
  refers : rd.referent = referentAt fn pos
  walked : (pos, placeExpr p) ∈ typedExprs fn → Walked fn pos written p

/-- The source's own assignment is one. -/
theorem set_source (grown : Grown s0.stmt) (kind : s0.stmt.prod = "set_stmt") :
    ∃ p e, SetRead sp fn pos s0 s0.stmt (scopeReads prm sp src fn pos) id noMove p e := by
  obtain ⟨ks, eq⟩ := node_of kind (by decide)
  obtain ⟨x, p, y, e, z, rfl⟩ := set_kids (grown _ _ eq)
  have kids : s0.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" e, .leaf z] := by rw [eq]; rfl
  have same : ∀ t, noMove.written t = t := written_none rfl
  exact ⟨.node "place" p, .node "expr" e, {
    target0 := by simp [kids, Tree.prod]
    expr0 := by rw [same]; simp [kids, Tree.prod]
    target := by simp [kids, Tree.prod]
    expr := by simp [kids, Tree.prod]
    still := same _
    atoms := HeldAtoms.nil
    numbered := fun _ _ h => nomatch h
    names := fun _ => rfl
    exprs := fun c => by rw [same]; rfl
    refers := rfl
    walked := .inl }⟩

/-- So is what a part move leaves of it. -/
theorem set_second (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (hs : stmtAt fn.body pos = some s0)
    (kind : s0.stmt.prod = "set_stmt") {pm : PartMove} (moves : partMove? (scopeAt fn pos) s0.stmt = some pm) :
    ∃ p e, SetRead sp fn pos s0 pm.stmt (heldReads pm pos (scopeReads prm sp src fn pos)) pm.written pm p e := by
  have grown := grown_at reads hf hs
  have root := root_of (stmt_derived reads hf hs)
  obtain ⟨ks, eq⟩ := node_of kind (by decide)
  obtain ⟨x, p, y, e, z, rfl⟩ := set_kids (grown _ _ eq)
  have kids : s0.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" e, .leaf z] := by rw [eq]; rfl
  have rows : rowExprs s0.stmt = [.node "expr" e] := by
    rw [eq]
    simp [rowExprs, Tree.prod, Tree.kids]
  have mem : pm ∈ heldMoves prm src fn pos 1 := by simp [heldMoves, hs, unstaged_one, statementMove?, stagedList?, kind, moves]
  have held := held_reads (body_derived reads hf) hs mem
  have back := second_back root (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) moves
    (fun is => absurd (kind.symm.trans is) (by decide))
  have W := row_written root (e := .node "expr" e) (by rw [rows]; exact List.mem_singleton.2 rfl)
  obtain ⟨ops, stmt, _⟩ := moved_written moves rows W
  have is : (withOperands (.node "expr" e) ops).prod = "expr" := W.prod
  obtain ⟨ns, eq'⟩ := node_of is (by decide)
  have kids' : pm.stmt.kids = [.leaf x, .node "place" p, .leaf y, .node "expr" ns, .leaf z] := by
    rw [stmt, eq', eq]
    simp [withRowExprs, refill, Tree.prod, Tree.kids]
  have target0 : s0.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by simp [kids, Tree.prod]
  have target : pm.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by simp [kids', Tree.prod]
  have expr : pm.stmt.kids.find? (·.prod == "expr") = some (.node "expr" ns) := by simp [kids', Tree.prod]
  have still : pm.written (.node "place" p) = .node "place" p :=
    Option.some.inj ((back.find target).symm.trans target0)
  refine ⟨.node "place" p, .node "expr" ns, {
    target0 := target0
    expr0 := back.find expr
    target := target
    expr := expr
    still := still
    atoms := back.atoms
    numbered := held_numbered reads hf mem
    names := fun _ => rfl
    exprs := fun _ => rfl
    refers := rfl
    walked := fun there => .inl ?_ }⟩
  have free : ∀ t : Tok, Tree.node "place" p = .node "place" [.node "pbase" [.leaf t]] →
      pm.held.lookup t.text = none := fun t e => by
    have fit : Each Fit (Tree.node "place" p) :=
      (root.derived.imp fun _ h => h.fit).kid (List.mem_of_find?_eq_some target0)
    exact not_held back.atoms (place_shape (m := noMove) (x := t) (steps := []) HeldAtoms.nil
      (by rw [written_none rfl]; exact fit) (by rw [e]; rfl)).2.2.2
  have same : pm.written (placeExpr (.node "place" p)) = placeExpr (.node "place" p) := by
    unfold placeExpr
    rw [written_one (p := "expr") _ (by decide) (by decide), written_bare _ free, still]
  rw [same]
  exact there

variable {rd : ActReads σ} {written : Tree → Tree} {pm : PartMove} {p e s : Tree}
  {rootTy : String → Option σ.Ty}

/-- The target is typed by the row's reads as by the source's. -/
theorem SetRead.place_typed (S : SetRead sp fn pos s0 s rd written pm p e) (fit : Each Fit p) {o : Option σ.Ty}
    (typed : PlaceTyped (scopeReads prm sp src fn pos) (nameTy sp fn pos noMove rootTy) p o) :
    PlaceTyped rd (nameTy sp fn pos pm rootTy) p o := by
  have base : ∀ {x : Tok} {steps : List Tree}, p.kids = .node "pbase" [.leaf x] :: steps →
      p = .node "place" p.kids ∧ pm.held.lookup x.text = none := by
    intro x steps hk
    obtain ⟨whole, _, _, word⟩ := place_shape (m := pm) S.atoms (by rw [S.still]; exact fit) hk
    exact ⟨by rw [hk]; exact whole, not_held S.atoms word⟩
  constructor
  · intro x steps held path t u hk below ht hu
    refine typed.below x steps held path t u hk below ?_ hu
    rw [nameTy_scope (m := noMove) rfl, ← nameTy_scope (m := pm) (base hk).2]
    exact ht
  · intro x above s rest run path' ty t u hk start walk range named forms as offset borrow refers hu
    obtain ⟨whole, free⟩ := base hk
    have prod : p.prod = "place" := by rw [whole]; rfl
    refine typed.run x above s rest run path' ty t u hk start walk range ?_ forms as offset ?_ refers hu
    · rw [S.names, lookup_append] at named
      unfold PartMove.names at named
      rw [lookup_names, free] at named
      exact named
    · have all : p.kids.map pm.written = p.kids := by
        have still := S.still
        rw [whole, written_node (p := "place") (by decide) (by decide)] at still
        exact (Tree.node.inj still).2
      have each : ∀ k ∈ p.kids, pm.written k = k := fun k mem =>
        List.map_inj_left.1 (all.trans (List.map_id p.kids).symm) k mem
      have part : (Tree.node "pbase" [.leaf x] :: (above ++ [s])).map pm.written =
          Tree.node "pbase" [.leaf x] :: (above ++ [s]) := by
        refine map_same fun k mem => each k ?_
        rw [hk]
        rcases List.mem_cons.1 mem with rfl | mem
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ ?_
          rcases List.mem_append.1 mem with mem | mem
          · exact List.mem_append_left _ mem
          · rw [List.mem_singleton.1 mem]
            exact List.mem_append_right _ List.mem_cons_self
      rw [S.exprs, written_borrow, prod, written_node (p := "place") (by decide) (by decide), part] at borrow
      rw [prod]
      exact borrow

end Trees

/-! ## The edges into phase 1 -/

namespace SlotOrigin

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 : Tree} {read read' : Tree → Option σ.Ty}

/-- The edge enters the call on the right of the assignment `s`, or makes the
handle there, which has the type `read` gives the right side. -/
def FromAssigned (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    (read : Tree → Option σ.Ty) (s : Tree) (x : String) (e : SymEdge σ) : Prop :=
  e.passed = [] ∧ ∃ c, s.kids.find? (·.prod == "expr") = some c ∧
    ((∃ dc k, declaredCall? prm sp src fn.name c = some dc ∧ e.call = some k ∧ k.info.result = x ∧
        k.info.resultTy = dc.decl.resultTy) ∨
      (declaredCall? prm sp src fn.name c = none ∧ (objectOf prm src c).isSome = true ∧ e.call = none ∧
        ∃ ty, read c = some ty ∧ Act.own x ty ∈ e.acts))

theorem FromAssigned.reads {s : Tree} {x : String} {e : SymEdge σ} (h : FromAssigned prm sp src fn read s x e)
    (same : ∀ c, read c = read' c) : FromAssigned prm sp src fn read' s x e := by
  obtain rfl : read = read' := funext same
  exact h

def Assigns (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    (read : Tree → Option σ.Ty) (s : Tree) (pt : SourcePt) (edges : List (SymEdge σ)) : Prop :=
  ∀ e ∈ edges, e.exit = none → e.dst.pos = pt.pos → e.dst.phase = 1 →
    FromAssigned prm sp src fn read s (takenName pt.pos) e

private theorem none_assigns {s : Tree} : Assigns prm sp src fn read s pt [] := fun _ h => by cases h

private theorem past_assigns {s : Tree} {edges : List (SymEdge σ)} (off : Formed.To (RootTypes.Off pt) edges) :
    Assigns prm sp src fn read s pt edges := fun e he live pos one => (off e he live ⟨pos, one⟩).elim

set_option maxHeartbeats 1000000 in
private theorem assigned_sends (rd : ActReads σ) (fuel : Nat) {s : Tree}
    (stands : stmtAt fn.body pt.pos = some s0) (zero : pt.phase = 0)
    (kind : s.prod = "set_stmt") (original : s0.stmt.prod = "set_stmt") (update : updatedBy? prm src fn.name s = none) :
    Assigns prm sp src fn rd.exprTy s pt (stmtEdges prm sp src fn pt s rd fuel) := by
  have still : prodAt fn.body pt.pos ≠ some "loop_stmt" := by simp [prodAt, stands, original]
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have forward : RootTypes.AimsOff pt next :=
    RootTypes.off_between still fun a h => RootTypes.resume_between _ _ _ _ _ a h
  have ordinary : ∀ acts, Assigns prm sp src fn rd.exprTy s pt (edge 0 next acts none []) :=
    fun _ => past_assigns (RootTypes.off_mk forward)
  have continued : ∀ dc after, Assigns prm sp src fn rd.exprTy s pt (callEdge 0 next dc after) := by
    intro dc after
    simp only [callEdge, callEdgeWith]
    split
    · exact past_assigns (RootTypes.off_mk forward)
    · exact none_assigns
  have entered : ∀ c dc, s.kids.find? (·.prod == "expr") = some c → declaredCall? prm sp src fn.name c = some dc →
      Assigns prm sp src fn rd.exprTy s pt (callEdge 0 again dc []) := by
    intro c dc found called
    simp only [callEdge, callEdgeWith]
    split
    · next made =>
      intro e he _ _ _
      simp only [mkEdge, again, Option.map_some, stays_here stands, Option.toList_some,
        List.map_cons, List.map_nil, List.mem_singleton] at he
      subst e
      obtain ⟨result, ty⟩ := RootTypes.info_result made
      exact ⟨rfl, c, found, .inl ⟨dc, _, called, rfl, result, ty⟩⟩
    · exact none_assigns
  have handle : ∀ c, s.kids.find? (·.prod == "expr") = some c → declaredCall? prm sp src fn.name c = none →
      Assigns prm sp src fn rd.exprTy s pt (objectEdge again c (nm0 "result") (hiddenName "result" pt.pos) []) := by
    intro c found called
    simp only [objectEdge]
    split
    · rename_i object
      split
      · next acts v ty made type =>
        intro e he _ _ _
        obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
        obtain ⟨_, _, passed, none_, made'⟩ := RootTypes.mk_at stands mem
        refine ⟨passed, c, found, .inr ⟨called, by rw [object]; rfl, none_, ty, type, ?_⟩⟩
        change Act.own (takenName pt.pos) ty ∈ e0.acts
        rw [made']
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      · exact none_assigns
    · exact none_assigns
  simp only [zero, Formed.early0, test, Option.getD_none, kind, ↓reduceIte]
  split
  · next p e target expr =>
    have found : s.kids.find? (·.prod == "expr") = some e := expr
    rw [update]
    cases called : declaredCall? prm sp src fn.name e with
    | some dc =>
      dsimp only
      split
      · exact entered e dc found called
      · split
        · exact continued _ _
        · exact none_assigns
    | none =>
      dsimp only
      split
      · exact handle e found called
      · split
        · split
          · exact ordinary _
          · exact none_assigns
        · exact none_assigns
  · exact none_assigns

private theorem assigned_leaves {e : SymEdge σ} {s : Tree} {x : String} (h : FromAssigned prm sp src fn read s x e)
    (leaves alone : List (Act σ)) (p : SourcePt) :
    FromAssigned prm sp src fn read s x (match e.call with
      | some c => { e with src := p, call := some { c with after := c.after ++ leaves } }
      | none => { e with src := p, acts := e.acts ++ alone }) := by
  obtain ⟨passed, c, found, ⟨dc, k, declared, called, name, ty⟩ | ⟨declared, object, none_, ty, type, mem⟩⟩ := h
  · rw [called]
    exact ⟨passed, c, found, .inl ⟨dc, _, declared, rfl, name, ty⟩⟩
  · rw [none_]
    exact ⟨passed, c, found, .inr ⟨declared, object, rfl, ty, type, List.mem_append_left _ mem⟩⟩

/-- An edge into phase 1 of an assignment that updates nothing in place leaves the
row that evaluates its right side, and gives the result there. -/
theorem assigned_back {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (one : e.dst.phase = 1) (hs : stmtAt fn.body e.dst.pos = some s0) (kind : s0.stmt.prod = "set_stmt")
    (update : updatedBy? prm src fn.name (RootTypes.rowStmt fn e.dst.pos s0) = none) :
    e.dst.pos = pt.pos ∧ pt.phase = evalPhase fn pt.pos ∧ ∃ pm : PartMove,
      (partMove? (scopeAt fn pt.pos) s0.stmt = none ∧ pm = noMove ∨
        partMove? (scopeAt fn pt.pos) s0.stmt = some pm) ∧
      FromAssigned prm sp src fn (fun c => sp.exprTy fn pt.pos (pm.written c)) (RootTypes.rowStmt fn pt.pos s0)
        (takenName pt.pos) e := by
  rcases (RootTypes.symEdges_land prm sp src e he live).result one with bad | bad | ⟨same, first⟩
  · simp [prodAt, hs, kind] at bad
  · simp [prodAt, hs, kind] at bad
  refine ⟨same, first, ?_⟩
  rw [same] at hs update
  have stmt := (RootTypes.rowStmt_prod fn pt.pos s0).trans kind
  have stage : listStage? prm src fn.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  unfold evalPhase at first
  rw [hs, Option.bind_some] at first
  unfold symEdgesOf at he
  rw [hs] at he
  dsimp only at he
  rw [stage] at he
  dsimp only at he
  have raw : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt =
      partMove? (scopeAt fn pt.pos) s0.stmt := by simp [statementMove?, stagedList?, kind]
  rw [raw] at he
  cases moves : partMove? (scopeAt fn pt.pos) s0.stmt with
  | none =>
    rw [moves] at he first
    rw [RootTypes.rowStmt_none moves] at stmt update ⊢
    exact ⟨noMove, .inl ⟨rfl, rfl⟩, (assigned_sends _ _ hs first stmt kind update e he live same one).reads
      fun c => by rw [written_none rfl]⟩
  | some m =>
    rw [moves] at he first
    have first : pt.phase = afterPartMove := first
    rw [RootTypes.rowStmt_some moves] at stmt update ⊢
    dsimp only at he
    rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
    obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
    have before : e0.exit = none ∧ e0.dst.pos = pt.pos ∧ e0.dst.phase = 1 := by
      cases called : e0.call <;> rw [called] at live same one <;> exact ⟨live, same, one⟩
    refine ⟨m, .inr rfl, ?_⟩
    exact assigned_leaves (assigned_sends (pt := { pt with phase := 0 }) _ _ hs rfl stmt kind update
      e0 mem before.1 before.2.1 before.2.2) ((m.names pt.pos).map fun x => .leave x.2)
      ((if e0.dst.phase == 16 then [] else m.names pt.pos).map fun x => .leave x.2) pt

end SlotOrigin

/-! ## The state and the run at phase 1 -/

section Here

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

open StateProof StateProof.Extend StateProof.Growing in
/-- An act that gives a value to no expression gives its name the type it states. -/
private theorem own_type {σ : StateSetting} (laws : StateLaws σ) {st : State σ} (wf : WF st) {x : String} {ty : σ.Ty}
    (formed : (Act.own x ty : Act σ).formedIn st = true) : valueTy (st.perform (.own x ty)) x = some ty := by
  have newName : st.fresh x = true := formed
  have mem : (⟨x, .val .own, ty⟩ : SNode σ) ∈ (st.perform (.own x ty)).nodes := by
    rw [show st.perform (.own x ty) = st.addValue x .own ty from rfl,
      addValue_new_nodes st x .own ty (fresh_name newName).new]
    exact List.mem_cons_self
  have after := (perform_addsWF laws wf _ formed).2
  have canon : (st.perform (.own x ty)).canon x = x := after.canon (has_of_mem mem)
  unfold valueTy
  rw [canon]
  exact tyOf_of_mem after.nodup mem

open StateProof StateProof.Extend StateProof.Growing in
/-- Where each edge into a point makes a value of the name `x`, one is the last
the activation took, and the state has the value, of the type the edge states. -/
theorem Here.made_type (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (later : f.point.phase ≠ 0) (producer : Nat) (x : String) (ty : (R.setting src).Ty)
    (back : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point →
      e.src.pos = f.point.pos ∧ e.src.phase = producer ∧ e.passed = [] ∧ e.call = none ∧ Act.own x ty ∈ e.acts) :
    valueTy st0 x = some ty := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws h.mem
  have states := Formed.accepted_wellFormed R src accepts reads laws
  have from_ := code_induction P.formed (fun _ s => WF s)
    (fun y _ s at_ _ => wellFormed_iff.1 (states y s at_))
  obtain ⟨ordered, came, _⟩ := from_ (SPt.of f.point) st0 h.state
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  obtain ⟨e, he, dst, shape⟩ := SlotOrigin.unique_step P entry h.caller later producer mem fun ed live toPt =>
    ⟨(back ed live toPt).1, (back ed live toPt).2.1, (back ed live toPt).2.2.1⟩
  obtain ⟨_, _, passed, none_, made⟩ := back e he dst
  rw [shape, chainOf_none fn _ e none_, passed] at came
  obtain ⟨mid, _, wf, formed, measured⟩ := came
  have formed : mid.actsFormed e.acts = true := formed
  have measured : Measured (mid.applyAll e.acts) st0 := measured
  have stable : Stable (σ := R.setting src) (fun st => valueTy st x = some ty) :=
    fun _ _ kept val => kept.value val
  refine stable_measured laws stable measured (applyAll_wf laws wf formed) ?_
  obtain ⟨pre, post, split⟩ := List.append_of_mem made
  rw [split] at formed ⊢
  obtain ⟨before, tail⟩ := formed_append formed
  have there := applyAll_wf laws wf before
  rw [State.actsFormed, Bool.and_eq_true] at tail
  rw [State.applyAll_append]
  exact (keeps_acts laws (perform_wf laws there tail.1) tail.2).value (own_type laws there tail.1)

/-- Some live edge leads to a point past the first row. -/
theorem Here.some_edge (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (later : f.point.phase ≠ 0) (producer : Nat)
    (back : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point →
      e.src.pos = f.point.pos ∧ e.src.phase = producer ∧ e.passed = []) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws h.mem
  have ordered := (code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  obtain ⟨e, he, dst, _⟩ := SlotOrigin.unique_step P entry h.caller later producer mem back
  exact ⟨e, he, dst⟩

/-- Each edge into phase 1 of an assignment gives the result of its right side. -/
theorem Here.assigned_edges (h : Here R src m prior s f strand fn s0 st0 inputs) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "set_stmt")
    (update : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (dst : e.dst = f.point) :
    e.src.pos = f.point.pos ∧ e.src.phase = evalPhase fn f.point.pos ∧ ∃ pm : PartMove,
      (partMove? (scopeAt fn f.point.pos) s0.stmt = none ∧ pm = noMove ∨
        partMove? (scopeAt fn f.point.pos) s0.stmt = some pm) ∧
      SlotOrigin.FromAssigned (R.params src) (R.stateParams src) (R.source src) fn
        (fun c => (R.stateParams src).exprTy fn f.point.pos (pm.written c)) (RootTypes.rowStmt fn f.point.pos s0)
        (takenName f.point.pos) e := by
  obtain ⟨mem, none_⟩ := live_edge he
  have stands' : stmtAt fn.body e.dst.pos = some s0 := by rw [dst]; exact h.stands
  obtain ⟨pos, first, from_⟩ := SlotOrigin.assigned_back (edge_at _ _ _ fn mem).1 none_ (by rw [dst]; exact one)
    stands' kind (by rw [dst]; exact update)
  have pos : e.src.pos = f.point.pos := by rw [← pos, dst]
  rw [pos] at first from_
  exact ⟨pos, first, from_⟩

/-- The state has the assigned value, of the type of the source's right side. -/
theorem Here.set_type (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "set_stmt")
    (update : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none)
    {e0 : Tree} (expr0 : s0.stmt.kids.find? (·.prod == "expr") = some e0) {ty : (R.setting src).Ty}
    (given : (R.stateParams src).exprTy fn f.point.pos e0 = some ty) :
    valueTy st0 (takenName f.point.pos) = some ty := by
  have here := (h.listed accepts reads).2.2
  have grown := grown_at reads h.mem h.stands
  -- The right side of the row's statement, once written back, is the source's.
  have restored : ∀ {pm : PartMove} {c : Tree}, (partMove? (scopeAt fn f.point.pos) s0.stmt = none ∧ pm = noMove ∨
      partMove? (scopeAt fn f.point.pos) s0.stmt = some pm) →
      (RootTypes.rowStmt fn f.point.pos s0).kids.find? (·.prod == "expr") = some c →
      pm.written c = e0 ∧ HeldAtoms pm.held := by
    rintro pm c (⟨none_, rfl⟩ | moves) found
    · rw [rowStmt_none none_, expr0] at found
      rw [written_none rfl]
      exact ⟨(Option.some.inj found).symm, HeldAtoms.nil⟩
    · obtain ⟨_, e, S⟩ := set_second reads h.mem h.stands kind moves
      rw [rowStmt_some moves, S.expr] at found
      rw [← Option.some.inj found]
      exact ⟨Option.some.inj (S.expr0.symm.trans expr0), S.atoms⟩
  have whole := unguarded grown (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have there : (f.point.pos, e0) ∈ typedExprs fn :=
    kid_typed here h.stands whole (List.mem_of_find?_eq_some expr0) live (found_prod expr0)
  have edges := fun e he dst => h.assigned_edges (e := e) one kind update he dst
  cases right : (RootTypes.rowStmt fn f.point.pos s0).kids.find? (·.prod == "expr") with
  | none =>
    refine h.made_type accepts reads laws (by omega) (evalPhase fn f.point.pos) _ ty fun e he dst => ?_
    obtain ⟨_, _, _, _, _, c, found, _⟩ := edges e he dst
    rw [right] at found
    cases found
  | some c =>
    cases called : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c with
    | some dc =>
      refine h.call_result_type accepts reads laws (by omega) (evalPhase fn f.point.pos) _ ty fun e he dst => ?_
      obtain ⟨pos, first, pm, which, passed, c', found, ⟨dc', k, declared, enters, name, type⟩ | ⟨none_, _⟩⟩ :=
        edges e he dst
      · obtain rfl := Option.some.inj (right.symm.trans found)
        obtain ⟨back, atoms⟩ := restored which right
        obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
        have row : RowReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos pm False
            (heldReads pm f.point.pos (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos)) :=
          ⟨fun _ => rfl, atoms, fun bad => bad.elim⟩
        exact ⟨pos, first, passed, k, enters, name, type.trans
          ((evals reads laws h.mem map row (by rw [back]; exact there) (by rw [back]; exact given)).decl declared)⟩
      · obtain rfl := Option.some.inj (right.symm.trans found)
        rw [called] at none_
        cases none_
    | none =>
      refine h.made_type accepts reads laws (by omega) (evalPhase fn f.point.pos) _ ty fun e he dst => ?_
      obtain ⟨pos, first, pm, which, passed, c', found, ⟨dc', k, declared, _⟩ | ⟨_, _, none_, ty', type, made⟩⟩ :=
        edges e he dst
      · obtain rfl := Option.some.inj (right.symm.trans found)
        rw [called] at declared
        cases declared
      · obtain rfl := Option.some.inj (right.symm.trans found)
        obtain ⟨back, _⟩ := restored which right
        have type : (R.stateParams src).exprTy fn f.point.pos (pm.written c) = some ty' := type
        rw [back, given] at type
        obtain rfl := Option.some.inj type
        exact ⟨pos, first, passed, none_, made⟩

end Here

end Kernel.FormsProof
