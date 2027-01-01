module

public import Whitefoot.DescribeProof.Forms.Destructured
public import Whitefoot.DescribeProof.Forms.ResumedMatch
public import Whitefoot.DescribeProof.Forms.ResumedRows
public import Whitefoot.DescribeProof.Forms.ResumedSet
public import Whitefoot.DescribeProof.Forms.RowRead
public import Whitefoot.DescribeProof.Forms.TupleAfter

/-!
# Every statement at the row it is resumed at (part L8, #2122)

The statement of a point of this group at phase 1 has one of the forms whose
row is known (`Here.resumed_takes`). A form with no edge there has no point of
an execution, and a `let` that destructures a place has none either: its first
row goes straight to the statement that follows (`Here.apart_elsewhere`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open DescribeProof.Formed (early1 prodAt liveEdges live_edge edge_at)

/-! ## The forms -/

section Trees

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- A statement of this group at phase 1 is no loop and no return, and
propagates nothing. -/
theorem taking_one {caller : String} {s : Tree} (group : stmtGroup prm sp src caller s 1 = .taking) :
    s.prod ≠ "loop_stmt" ∧ s.prod ≠ "return_stmt" ∧ propagated? s = none := by
  simp only [stmtGroup, early1, ↓reduceIte] at group
  split at group
  · cases group
  · next loops =>
    split at group
    · cases group
    · next rest =>
      refine ⟨fun e => loops (by rw [e] <;> rfl), fun e => rest (by rw [e] <;> rfl), ?_⟩
      cases passes : propagated? s with
      | none => rfl
      | some e => exact (rest (by rw [passes]; exact Bool.or_true _)).elim

/-- The other forms have no edge at phase 1. -/
theorem other_one {name : String} {caller : Option SiteCaller} {s : Tree} {rd : ActReads σ} {fuel : Nat}
    (other : (testKind? s).getD s.prod ∉
      ["let_stmt", "give_stmt", "set_stmt", "expr_stmt", "return_stmt", "if_stmt", "match_stmt", "loop_stmt"]) :
    stmtEdges prm sp src fn ⟨name, pos, 1, caller⟩ s rd fuel = [] := by
  simp only [stmtEdges, early1, ↓reduceIte]
  generalize (testKind? s).getD s.prod = tested at other
  split
  all_goals first
    | exact absurd (by decide) other
    | rfl
    | (exfalso; omega)
    | contradiction

open DeliveryProof in
/-- A `let` of more than one name binds a call's results or destructures a
place [GRAM-4]. -/
theorem let_forms {s : Tree} (derived : Each RootTypes.Derived s) (is : s.prod = "let_stmt") {o : String × String}
    (form : formOf s = some o) :
    (o = ("let_stmt", "tuple") ∧ ∃ c ∈ s.kids, c.prod = "call") ∨ ∃ p ∈ s.kids, p.prod = "place" := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have readable : ∀ t, Tree.leaf t ∈ ks → t.readable = true := fun t mem => (derived.kid (k := .leaf t) mem).self
  obtain ⟨pr, hp, hk⟩ := derived.self
  rw [rhs_of chk_let hp] at hk
  obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
  obtain ⟨a, rfl, _⟩ := inv_term h1
  obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
  obtain rfl := inv_seqNil rest2
  obtain ⟨z, there, h2⟩ := inv_alt h2
  simp only [letOthers, List.mem_cons, List.not_mem_nil, or_false] at there
  rcases there with rfl | rfl | rfl
  · unfold letBind at h2
    obtain ⟨_, _, rfl, h3, _⟩ := inv_seqCons h2
    obtain ⟨x, rfl, sx⟩ := inv_term h3
    have low : x.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.1 sx).1
    have ne : x.text ≠ "(" := name_text paren_formed (by decide) low (readable x (by simp))
    exact absurd form (by simp [formOf, ne, low])
  · obtain ⟨_, _, rfl, h3, rest3⟩ := inv_seqCons h2
    obtain ⟨p, rfl, sp⟩ := inv_term h3
    obtain ⟨_, _, rfl, _, rest4⟩ := inv_seqCons rest3
    obtain ⟨_, _, rfl, _, rest5⟩ := inv_seqCons rest4
    obtain ⟨_, _, rfl, _, rest6⟩ := inv_seqCons rest5
    obtain ⟨_, _, rfl, _, rest7⟩ := inv_seqCons rest6
    obtain ⟨_, _, rfl, h8, _⟩ := inv_seqCons rest7
    obtain ⟨_, cs, rfl, _, _⟩ := inv_ref h8
    have opens : p.text = "(" := text_of_fixed sp
    have named : ("let_stmt", "tuple") = o := by simpa [formOf, opens] using form
    exact .inl ⟨named.symm, .node "call" cs, by simp [Tree.kids], rfl⟩
  · obtain ⟨_, _, rfl, _, rest3⟩ := inv_seqCons h2
    obtain ⟨_, _, rfl, _, rest4⟩ := inv_seqCons rest3
    obtain ⟨_, _, rfl, _, rest5⟩ := inv_seqCons rest4
    obtain ⟨_, _, rfl, _, rest6⟩ := inv_seqCons rest5
    obtain ⟨_, _, rfl, _, rest7⟩ := inv_seqCons rest6
    obtain ⟨_, _, rfl, _, rest8⟩ := inv_seqCons rest7
    obtain ⟨_, _, rfl, h9, _⟩ := inv_seqCons rest8
    obtain ⟨_, ps, rfl, _, _⟩ := inv_ref h9
    exact .inr ⟨.node "place" ps, by simp [Tree.kids], rfl⟩

/-- A `let` with a part beside its value forms binds none of them. -/
theorem part_no_value {s c : Tree} (derived : RootTypes.Derived s) (is : s.prod = "let_stmt") (mem : c ∈ s.kids)
    (part : c.prod = "call" ∨ c.prod = "place") : valueForm? s = none := by
  cases form : valueForm? s with
  | none => rfl
  | some v =>
    unfold valueForm? at form
    rw [ite_eq_left (by rw [is]; rfl)] at form
    have inside := List.mem_of_find?_eq_some form
    have kind : v.prod = "value_if" ∨ v.prod = "value_match" := by simpa using List.find?_some form
    have none_ := let_alone derived is mem (by rcases part with e | e <;> rw [e] <;> decide) (q := v.prod)
      (by rcases kind with e | e <;> rw [e] <;> decide)
      (by rcases part with e | e <;> rcases kind with e' | e' <;> rw [e, e'] <;> decide)
    exact (List.find?_eq_none.1 none_ v inside (beq_iff_eq.2 rfl)).elim

/-- The source's statement is the one the row evaluates, with the held values'
moves written back, unless it destructures a place. -/
theorem row_back (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (hs : stmtAt fn.body pos = some s0)
    (other : s0.stmt.prod ≠ "return_stmt")
    (apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place") :
    ∃ pm, Back s0 pm (RootTypes.rowStmt fn pos s0) := by
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move]
    have same := written_none (m := noMove) rfl
    exact ⟨noMove, (fun _ mem => by cases mem), rfl, (map_same fun k _ => same k).symm, .inl same⟩
  | some pm =>
    rw [rowStmt_some move]
    have root := root_of (stmt_derived reads hf hs)
    have mem : pm ∈ heldMoves prm src fn pos 1 := by simp [heldMoves, hs, unstaged_one, statementMove?, stagedList?, other, move]
    have held := held_reads (body_derived reads hf) hs mem
    exact ⟨pm, second_back root (fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩) move apart⟩

/-! ## A destructuring that moves a part -/

/-- A part move replaces the parts of a `let` that hold its operand, each by one
of the same production. -/
theorem let_moved {scope : List (String × String)} {t : Tree} {m : PartMove} (R : RootTypes.Root t)
    (moves : partMove? scope t = some m) (is : t.prod = "let_stmt") :
    ∃ g : Tree → Tree, m.stmt = .node "let_stmt" (t.kids.map g) ∧ (∀ k, (g k).prod = k.prod) ∧
      ∀ k, (k.prod == "call") = false → letRights.contains k.prod = false → (k.prod == "place") = false → g k = k := by
  obtain ⟨_, es, stmt, _, _⟩ := partMove_restored moves fun e he => row_written R he
  refine ⟨fun k =>
    if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
    else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
    else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
    else k, ?_, fun k => ?_, fun k call right place => ?_⟩
  · rw [stmt]
    unfold withRowExprs
    rw [is] <;> rfl
  · dsimp only
    split
    · next call =>
      cases found : (es.flatMap Tree.kids).find? (·.prod == "call") with
      | none => rfl
      | some c => exact (found_prod found).trans (eq_of_beq call).symm
    · split
      · rfl
      · split
        · next place =>
          cases found : ((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place") with
          | none => rfl
          | some c => exact (found_prod found).trans (eq_of_beq place).symm
        · rfl
  · simp only [call, right, place, Bool.false_eq_true, ↓reduceIte]

/-- Such a `let` has the form it had. -/
theorem form_moved {g : Tree → Tree} (prods : ∀ k, (g k).prod = k.prod)
    (same : ∀ k, (k.prod == "call") = false → letRights.contains k.prod = false → (k.prod == "place") = false → g k = k)
    (ks : List Tree) : formOf (.node "let_stmt" (ks.map g)) = formOf (.node "let_stmt" ks) := by
  match ks with
  | [] => rfl
  | [k] => rfl
  | k :: .leaf t :: rest =>
    rw [List.map_cons, List.map_cons, same (.leaf t) (show ("" == "call") = false by decide)
      (show letRights.contains "" = false by decide) (show ("" == "place") = false by decide)] <;> rfl
  | k :: .node p l :: rest =>
    rw [List.map_cons, List.map_cons]
    by_cases path : p = "type_path"
    · subst path
      rw [same (.node "type_path" l) (show ("type_path" == "call") = false by decide)
        (show letRights.contains "type_path" = false by decide) (show ("type_path" == "place") = false by decide)] <;> rfl
    · have prod := prods (.node p l)
      cases at_ : g (.node p l) with
      | leaf t =>
        rw [at_] at prod
        obtain rfl : "" = p := prod
        rw [same (.node "" l) (show ("" == "call") = false by decide) (show letRights.contains "" = false by decide)
          (show ("" == "place") = false by decide)] at at_
        cases at_
      | node q l' =>
        rw [at_] at prod
        obtain rfl : q = p := prod
        simp [formOf, path]

/-- The row's statement destructures a place where the source's does. -/
theorem row_apart (derived : Each RootTypes.Derived s0.stmt) (kind : s0.stmt.prod = "let_stmt") {p : Tree}
    (mem : p ∈ s0.stmt.kids) (place : p.prod = "place") :
    testKind? (RootTypes.rowStmt fn pos s0) = none ∧ formOf (RootTypes.rowStmt fn pos s0) = some ("let_stmt", "destructure") ∧
      ∃ q, (RootTypes.rowStmt fn pos s0).kids.find? (·.prod == "place") = some q := by
  have root := root_of derived
  have whole : s0.stmt = .node "let_stmt" s0.stmt.kids := by
    obtain ⟨ks, eq⟩ := node_of kind (by decide)
    rw [eq] <;> rfl
  obtain ⟨g, shape, prods, same⟩ : ∃ g : Tree → Tree, RootTypes.rowStmt fn pos s0 = .node "let_stmt" (s0.stmt.kids.map g) ∧
      (∀ k, (g k).prod = k.prod) ∧
      ∀ k, (k.prod == "call") = false → letRights.contains k.prod = false → (k.prod == "place") = false → g k = k := by
    cases moves : partMove? (scopeAt fn pos) s0.stmt with
    | none =>
      refine ⟨id, ?_, fun _ => rfl, fun _ _ _ _ => rfl⟩
      rw [rowStmt_none moves, List.map_id]
      exact whole
    | some m =>
      rw [rowStmt_some moves]
      exact let_moved root moves kind
  have noValue : valueForm? (.node "let_stmt" (s0.stmt.kids.map g)) = none := by
    cases form : valueForm? (.node "let_stmt" (s0.stmt.kids.map g)) with
    | none => rfl
    | some v =>
      have form : (s0.stmt.kids.map g).find? (fun k => k.prod == "value_if" || k.prod == "value_match") = some v := form
      obtain ⟨k0, inside, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some form)
      have is : k0.prod = "value_if" ∨ k0.prod = "value_match" := by simpa [prods] using List.find?_some form
      have none_ := let_alone derived.self kind mem (by rw [place]; decide) (q := k0.prod)
        (by rcases is with e | e <;> rw [e] <;> decide) (by rw [place]; rcases is with e | e <;> rw [e] <;> decide)
      exact (List.find?_eq_none.1 none_ k0 inside (beq_iff_eq.2 rfl)).elim
  rw [shape]
  refine ⟨by simp [testKind?, noValue, Tree.prod], ?_, ?_⟩
  · rw [form_moved prods same, ← whole]
    exact let_place root kind mem place
  · cases found : (s0.stmt.kids.map g).find? (·.prod == "place") with
    | some q => exact ⟨q, found⟩
    | none =>
      exact (List.find?_eq_none.1 found (g p) (List.mem_map.2 ⟨p, mem, rfl⟩)
        (beq_iff_eq.2 ((prods p).trans place))).elim

end Trees

/-! ## The edges of a destructuring -/

section Edges

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

private theorem apart_off (rd : ActReads σ) (fuel : Nat) (stands : stmtAt fn.body pt.pos = some s0)
    (zero : pt.phase = 0) (kind0 : s0.stmt.prod = "let_stmt") {s : Tree} (kind : s.prod = "let_stmt")
    (test : testKind? s = none) {k : String} (form : formOf s = some (k, "destructure")) {p : Tree}
    (target : s.kids.find? (·.prod == "place") = some p) :
    Formed.To (Off pt) (stmtEdges prm sp src fn pt s rd fuel) := by
  have still : prodAt fn.body pt.pos ≠ some "loop_stmt" := by simp [prodAt, stands, kind0]
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := zero
  rcases apart_edges (prm := prm) (sp := sp) (src := src) (fn := fn) (name := name) (pos := pos) (caller := caller)
    (rd := rd) (fuel := fuel) kind test form target with none_ | ⟨_, _, _, _, _, _, _, _, _, _, made⟩
  · rw [none_]
    exact Formed.to_nil
  · rw [made]
    exact off_mk (off_between still fun a h => resume_between _ _ _ _ _ a h)

/-- No edge goes to phase 1 of a destructuring. -/
theorem apart_never {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (one : e.dst.phase = 1) (hs : stmtAt fn.body e.dst.pos = some s0) (kind : s0.stmt.prod = "let_stmt")
    (test : testKind? (RootTypes.rowStmt fn e.dst.pos s0) = none) {k : String}
    (form : formOf (RootTypes.rowStmt fn e.dst.pos s0) = some (k, "destructure")) {p : Tree}
    (target : (RootTypes.rowStmt fn e.dst.pos s0).kids.find? (·.prod == "place") = some p) : False := by
  rcases (symEdges_land prm sp src e he live).result one with bad | bad | ⟨same, first⟩
  · simp [prodAt, hs, kind] at bad
  · simp [prodAt, hs, kind] at bad
  rw [same] at hs test form target
  have stmt := (rowStmt_prod fn pt.pos s0).trans kind
  have stage : listStage? prm src fn.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  unfold evalPhase at first
  rw [hs, Option.bind_some] at first
  unfold symEdgesOf at he
  rw [hs] at he
  dsimp only at he
  simp only [stage] at he
  have ordinary : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt = partMove? (scopeAt fn pt.pos) s0.stmt := by
    simp [statementMove?, stagedList?, kind]
  rw [ordinary] at he
  cases moves : partMove? (scopeAt fn pt.pos) s0.stmt with
  | none =>
    rw [moves] at he first
    rw [rowStmt_none moves] at test form target
    exact apart_off _ _ hs first kind kind test form target e he live ⟨same, one⟩
  | some m =>
    rw [moves] at he first
    have first : pt.phase = afterPartMove := first
    rw [rowStmt_some moves] at stmt test form target
    dsimp only at he
    rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
    obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
    have before : e0.exit = none ∧ e0.dst.pos = pt.pos ∧ e0.dst.phase = 1 := by
      cases called : e0.call <;> rw [called] at live same one <;> exact ⟨live, same, one⟩
    exact apart_off (pt := { pt with phase := 0 }) _ _ hs rfl kind stmt test form target e0 mem before.1 before.2

end Edges

/-! ## The rows -/

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- An execution is at a later phase of a statement only by an edge that goes
there. -/
theorem Here.entered (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (later : f.point.phase ≠ 0) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point := by
  refine Classical.byContradiction fun none_ => ?_
  obtain ⟨settled, sig, entry, _, P, _⟩ := part_placed R src accepts reads laws h.mem
  have ordered := (code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  obtain ⟨e, he, dst, _⟩ := SlotOrigin.unique_step P entry h.caller later 0 mem
    fun e he dst => (none_ ⟨e, he, dst⟩).elim
  exact none_ ⟨e, he, dst⟩

/-- An execution is never at phase 1 of a destructuring. -/
theorem Here.apart_elsewhere (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "let_stmt") {p : Tree} (mem : p ∈ s0.stmt.kids) (place : p.prod = "place") : False := by
  obtain ⟨test, form, q, target⟩ := row_apart (fn := fn) (pos := f.point.pos) (stmt_derived reads h.mem h.stands)
    kind mem place
  obtain ⟨e, he, dst⟩ := h.entered accepts reads laws (by rw [one]; decide)
  obtain ⟨mem, live⟩ := live_edge he
  have stands := h.stands
  rw [← dst] at stands one test form target
  exact apart_never (edge_at _ _ _ fn mem).1 live one stands kind test form target

/-- The row of a statement of this group at phase 1 goes on by an edge of its
point. -/
theorem Here.resumed_takes (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) (plain : m.Plain)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) (one : f.point.phase = 1)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .taking) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have other : s0.stmt.prod ≠ "return_stmt" := by
    obtain ⟨pi, _, _, _, read⟩ := later_row (prm := R.params src) (sp := R.stateParams src) h.caller h.fn_ h.stands
      (by rw [one]; exact unstaged_one) (by omega) (by rw [one]; decide)
    have taken := read.group.trans group
    rw [one] at taken
    exact fun k => (taking_one taken).2.1 (read.kind.trans k)
  obtain ⟨pi, rd, fuel, written, is, read⟩ := h.resumed_read one other
  have row := h.atRow (h.after_start (by omega)) premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have taken := read.group.trans group
  rw [one] at taken
  obtain ⟨loops, returns, passes⟩ := taking_one taken
  have reads := premises.reads
  have derived := stmt_derived reads h.mem h.stands
  have grown := grown_at reads h.mem h.stands
  have point := h.point_one one
  have takes : Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
    by_cases places : s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place"
    · obtain ⟨lets, p, mem, place⟩ := places
      exact (h.apart_elsewhere premises.accepts reads premises.laws one lets mem place).elim
    obtain ⟨pm, back⟩ := row_back reads h.mem h.stands other fun lets k mem place => places ⟨lets, k, mem, place⟩
    rw [← is] at back
    by_cases lets : pi.stmt.prod = "let_stmt"
    · have lets0 := read.kind.symm.trans lets
      have sameForm := form_back back lets
      cases form : formOf s0.stmt with
      | none =>
        obtain ⟨ks, eq⟩ := node_of lets0 (by decide)
        obtain ⟨x, y, z, v, cs, rfl, _, _, _, right⟩ := FormsProof.let_kids (grown _ _ eq) (by rw [← eq]; exact form)
        have there : Tree.node v cs ∈ s0.stmt.kids := by
          rw [eq]
          simp [Tree.kids]
        have shapes : Shapes (.ref v) [.node v cs] := grown.kid there _ _ rfl
        have bare := sameForm.trans form
        simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
        rcases right with rfl | rfl | rfl | rfl
        · have value0 : valueForm? s0.stmt = none := by
            rw [eq]
            simp [valueForm?, Tree.prod, Tree.kids]
          have value : valueForm? pi.stmt = none :=
            Option.map_eq_none_iff.1 ((value_back back lets).symm.trans value0)
          obtain ⟨rhs, at_, _⟩ := back_found back (q := "ordinary_let_rhs") (c := .node "ordinary_let_rhs" cs) (by
            rw [eq]
            simp [Tree.prod, Tree.kids])
          exact resumed_jumps row one (.inr (.inr (.inl ⟨lets, value, passes, .inl ⟨bare, rhs, at_⟩⟩))) begun
        · obtain ⟨u, e, b, rfl⟩ := propagated_kids shapes
          obtain ⟨rhs, at_, same⟩ := back_found back (q := "propagate_let_rhs")
            (c := .node "propagate_let_rhs" [.leaf u, .node "expr" e, .leaf b]) (by
              rw [eq]
              simp [Tree.prod, Tree.kids])
          have kind := found_prod at_
          have inner : (rhs.kids.map pm.written).find? (·.prod == "expr") = some (.node "expr" e) := by
            rw [← kids_back (by rw [kind]; decide) (by rw [kind]; decide), same]
            simp [Tree.prod, Tree.kids]
          rw [find_back back.atoms] at inner
          obtain ⟨e', expr, _⟩ := Option.map_eq_some_iff.1 inner
          have some_ : propagated? pi.stmt = some e' := by
            unfold propagated?
            rw [at_]
            exact expr
          rw [passes] at some_
          cases some_
        · have value0 : valueForm? s0.stmt = some (.node "value_match" cs) := by
            rw [eq]
            simp [valueForm?, Tree.prod, Tree.kids]
          obtain ⟨v, at_, same⟩ := Option.map_eq_some_iff.1 ((value_back back lets).symm.trans value0)
          have kind : v.prod = "value_match" := by
            rw [← written_prod back.atoms v, same] <;> rfl
          exact h.resumed_match premises plain others source read is one row (.inr ⟨lets, bare, v, at_, kind⟩)
        · have value0 : valueForm? s0.stmt = some (.node "value_if" cs) := by
            rw [eq]
            simp [valueForm?, Tree.prod, Tree.kids]
          obtain ⟨v, at_, same⟩ := Option.map_eq_some_iff.1 ((value_back back lets).symm.trans value0)
          have kind : v.prod = "value_if" := by
            rw [← written_prod back.atoms v, same] <;> rfl
          exact h.resumed_test premises plain source read is one row (.inr ⟨lets, bare, v, at_, kind⟩)
      | some o =>
        rcases let_forms derived lets0 form with ⟨rfl, c, mem, call⟩ | ⟨p, mem, place⟩
        · have value : valueForm? pi.stmt = none :=
            Option.map_eq_none_iff.1 ((value_back back lets).symm.trans (part_no_value derived.self lets0 mem (.inl call)))
          obtain ⟨c0, found⟩ : ∃ c0, s0.stmt.kids.find? (·.prod == "call") = some c0 := by
            cases at_ : s0.stmt.kids.find? (·.prod == "call") with
            | some c0 => exact ⟨c0, rfl⟩
            | none => exact (List.find?_eq_none.1 at_ c mem (beq_iff_eq.2 call)).elim
          obtain ⟨c', at_, _⟩ := back_found back found
          cases inst : instanceOf? (R.params src) (R.source src) fn.name none (.node "expr" [c']) with
          | none =>
            refine resumed_jumps row one (.inr (.inr (.inl ⟨lets, value, passes,
              .inr ⟨⟨_, sameForm.trans form⟩, ?_⟩⟩))) begun
            rw [at_, h.named]
            exact inst
          | some x =>
            obtain ⟨t, as⟩ := x
            exact h.resumed_list premises plain others source read is one row lets (sameForm.trans form) value passes
              at_ inst
        · exact (places ⟨lets0, p, mem, place⟩).elim
    by_cases gives : pi.stmt.prod = "give_stmt"
    · obtain ⟨ks, eq⟩ := node_of (read.kind.symm.trans gives) (by decide)
      obtain ⟨x, e, y, rfl⟩ := give_kids (grown _ _ eq)
      obtain ⟨e', at_, _⟩ := back_found back (q := "expr") (c := .node "expr" e) (by
        rw [eq]
        simp [Tree.prod, Tree.kids])
      exact resumed_jumps row one (.inr (.inl ⟨gives, e', at_⟩)) begun
    by_cases calls : pi.stmt.prod = "expr_stmt"
    · exact resumed_jumps row one (.inl calls) begun
    by_cases sets : pi.stmt.prod = "set_stmt"
    · by_cases update : (updateOf (R.params src) (R.source src) pi.stmt).isSome = true ∨
          (targetUpdateOf? (R.params src) (R.source src) f.point.fn pi.stmt).isSome = true
      · exact resumed_jumps row one (.inr (.inr (.inr ⟨sets, update⟩))) begun
      · refine h.resumed_set premises covered free so plain source read is one row sets
          (Option.not_isSome_iff_eq_none.1 fun some_ => update (.inl some_)) ?_
        rw [← h.named]
        exact Option.not_isSome_iff_eq_none.1 fun some_ => update (.inr some_)
    by_cases ifs : pi.stmt.prod = "if_stmt"
    · exact h.resumed_test premises plain source read is one row (.inl (.inl ifs))
    by_cases chained : pi.stmt.prod = "value_if"
    · exact h.resumed_test premises plain source read is one row (.inl (.inr chained))
    by_cases matches_ : pi.stmt.prod = "match_stmt"
    · exact h.resumed_match premises plain others source read is one row (.inl matches_)
    by_cases valued : pi.stmt.prod = "value_match"
    · have apart : ∀ {q : String}, pi.stmt.prod = q → q ≠ "value_match" → False :=
        fun is other => other (is.symm.trans valued)
      unfold Takes
      rw [point]
      simp only [stmtRow, early1, ↓reduceIte]
      split
      all_goals first
        | exact does_outside fun owner => absurd owner (by decide +kernel)
        | (exfalso; omega)
        | exact (apart (by assumption) (by decide)).elim
        | contradiction
    · have test : testKind? pi.stmt = none := by
        have value : valueForm? pi.stmt = none := by simp [valueForm?, lets]
        unfold testKind?
        rw [value, Option.getD_none]
        split
        all_goals first
          | rfl
          | (next e => first
              | exact absurd e ifs
              | exact absurd e chained
              | exact absurd e matches_
              | exact absurd e valued)
      refine absurd ?_ row.some_
      rw [point]
      refine other_one ?_
      rw [test, Option.getD_none]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨lets, gives, sets, calls, returns, ifs, matches_, loops⟩
  rw [source, read.row, read.edges, ← h.own]
  exact takes

end Rows

end Kernel.FormsProof
