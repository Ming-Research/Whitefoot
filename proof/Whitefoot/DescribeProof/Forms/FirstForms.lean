module

public import Whitefoot.DescribeProof.CallPoints
public import Whitefoot.DescribeProof.Forms.CountedRows
public import Whitefoot.DescribeProof.Forms.DestructureOpening
public import Whitefoot.DescribeProof.Forms.ListValues
public import Whitefoot.DescribeProof.Forms.MatchOpening
public import Whitefoot.DescribeProof.Forms.PlacePremises
public import Whitefoot.DescribeProof.Forms.ResumedForms
public import Whitefoot.DescribeProof.Forms.TakingLanding

/-!
# The first row of a statement that moves no part (part L8, #2122)

Where an expression of the row calls a function, each edge of the point has that
call (`calls_first`, `tuple_first`), so the code has a continuation there. A
statement of this group without one is a match, a counted loop, a `let` that takes
a place apart, or the conditional that an `else if` nests under a value form
(`Here.first_kinds`). Its row goes on by an edge of the point
(`Here.first_takes`), which lists no hidden slot where it goes
(`Here.first_landed`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open DescribeProof.Formed (early0 same_of_nodup_map prodAt)

/-! ## What the group holds -/

section Trees

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {s e : Tree}

/-- The call the expression `e` of the function `caller` is, of a function that
ends its row or of one carried out where it stands. -/
def CallsAny (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (e : Tree) : Prop :=
  callOf prm src e ≠ none ∨ instanceOf? prm src caller none e ≠ none ∨ declaredCall? prm sp src caller e ≠ none

/-- What a statement whose first row is of this group is. -/
theorem taking_opening (group : openingGroup prm sp src caller s = .taking) :
    (∀ e ∈ rowExprs s, objectOf prm src e = none ∧ startedCall? prm src caller e = none) ∧
      s.prod ≠ "return_stmt" ∧ propagated? s = none ∧
      ((∃ e ∈ rowExprs s, CallsAny prm sp src caller e) ∨
        ((∀ e ∈ rowExprs s, callOf prm src e = none ∧ declaredCall? prm sp src caller e = none) ∧
          s.prod ∉ ["atomic_stmt", "loop_stmt", "invariant_stmt", "break_stmt", "continue_stmt", "expr_stmt",
            "give_stmt", "if_stmt", "set_stmt"] ∧
          (s.prod = "let_stmt" → formOf s = none → ∃ v, valueForm? s = some v ∧ v.prod ≠ "value_if"))) := by
  unfold openingGroup at group
  dsimp only at group
  split at group
  · cases group
  · next made =>
    split at group
    · cases group
    · next returns =>
      have apart := Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 returns)
      refine ⟨fun e mem => ?_, fun is => ?_, by simpa using apart.2, ?_⟩
      · have one := List.any_eq_false.1 (Bool.eq_false_iff.2 made) e mem
        simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] using one
      · rw [is] at apart
        exact absurd apart.1 (by decide)
      · split at group
        · next calls =>
          obtain ⟨e, mem, h⟩ := List.any_eq_true.1 calls
          simp only [callsFunction, Bool.or_eq_true, Option.isSome_iff_ne_none] at h
          exact .inl ⟨e, mem, by rcases h with (h | h) | h
                                 · exact .inl h
                                 · exact .inr (.inl h)
                                 · exact .inr (.inr h)⟩
        · next calls =>
          refine .inr ⟨fun e mem => ?_, fun is => ?_, fun is form => ?_⟩
          · have two := List.any_eq_false.1 (Bool.eq_false_iff.2 calls) e mem
            simp only [callsFunction, Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at two
            exact ⟨two.1.1, two.2⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at is
            rcases is with is | is | is | is | is | is | is | is | is <;> simp [is] at group
          · cases v : valueForm? s with
            | none => simp [is, form, v] at group
            | some v' =>
              refine ⟨v', rfl, fun one => ?_⟩
              simp [is, form, v, one] at group

/-- The row of a match evaluates its scrutinee. -/
theorem matched_evaluated {c : Tree} (is : Matches s c) (grown : Grown s) : c ∈ rowExprs s := by
  rcases is with ⟨kind, expr⟩ | ⟨kind, form, v, value, test, expr⟩
  · simp [rowExprs, kind, expr]
  · obtain ⟨ks, rfl⟩ := node_of kind (by decide)
    obtain ⟨a, x, b, q, cs, rfl, _, _, _, right⟩ := let_kids (grown _ _ rfl) form
    have mem : v ∈ [Tree.leaf a, .leaf x, .leaf b, .node q cs] := (value_right value).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact absurd (show ("" : String) = "value_match" from test) (by decide)
    · exact absurd (show ("" : String) = "value_match" from test) (by decide)
    · exact absurd (show ("" : String) = "value_match" from test) (by decide)
    · obtain rfl : q = "value_match" := test
      have expr : cs.find? (·.prod == "expr") = some c := expr
      simp [rowExprs, letRights, Tree.prod, Tree.kids]
      exact expr

/-- Where the statement of one expression `e` writes it. -/
inductive FirstShape (e s : Tree) : Prop
  | bare (rest : List Tree) (c : Tree) : s.prod = "expr_stmt" → testKind? s = none → s.kids = c :: rest →
      e = .node "expr" [c] → FirstShape e s
  | sets (p : Tree) : s.prod = "set_stmt" → testKind? s = none → s.kids.find? (·.prod == "place") = some p →
      s.kids.find? (·.prod == "expr") = some e → FirstShape e s
  | gives : s.prod = "give_stmt" → testKind? s = none → s.kids.find? (·.prod == "expr") = some e → FirstShape e s
  | lets (a rhs : Tree) (x : Tok) (rest : List Tree) : s.prod = "let_stmt" → testKind? s = none → formOf s = none →
      s.kids = a :: .leaf x :: rest → (a :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs →
      rhs.kids.find? (·.prod == "expr") = some e → FirstShape e s
  | tests : (testKind? s = some "if_stmt" ∨ testKind? s = some "match_stmt") →
      ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e → FirstShape e s

/-- A statement with one expression, which neither returns nor propagates, has
one of the shapes. -/
theorem RowKids.first (kids : RowKids e s) (ret : s.prod ≠ "return_stmt") (passed : propagated? s = none) :
    FirstShape e s := by
  have untested : ∀ {t : Tree}, t.prod ∈ ["expr_stmt", "set_stmt", "give_stmt"] → testKind? t = none := by
    intro t kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    have none_ : valueForm? t = none := by rcases kind with k | k | k <;> simp [valueForm?, k]
    rcases kind with k | k | k <;> simp [testKind?, none_, k]
  obtain ⟨es, rfl⟩ := node_of kids.prod (by decide)
  cases kids with
  | bare c b is => exact .bare _ c rfl (untested (by simp [Tree.prod])) rfl is
  | sets x p y z =>
    exact .sets (.node "place" p) rfl (untested (by simp [Tree.prod])) (by simp [Tree.kids, Tree.prod])
      (by simp [Tree.kids, Tree.prod])
  | gives x y => exact .gives rfl (untested (by simp [Tree.prod])) (by simp [Tree.kids, Tree.prod])
  | returns ks _ => exact absurd rfl ret
  | lets x y z v cs right found form =>
    have right : v = "ordinary_let_rhs" ∨ v = "propagate_let_rhs" ∨ v = "value_match" ∨ v = "value_if" := by
      simpa [letRights] using right
    rcases right with rfl | rfl | rfl | rfl
    · have none_ : valueForm? (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" cs]) = none := by
        simp [valueForm?, Tree.prod, Tree.kids]
      exact .lets (.leaf x) (.node "ordinary_let_rhs" cs) y _ rfl (by simp [testKind?, none_, Tree.prod]) form rfl
        (by simp [Tree.prod]) found
    · have it : propagated? (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "propagate_let_rhs" cs]) =
          some (.node "expr" es) := by
        unfold propagated?
        rw [show (Tree.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "propagate_let_rhs" cs]).kids.find?
          (·.prod == "propagate_let_rhs") = some (.node "propagate_let_rhs" cs) by simp [Tree.kids, Tree.prod]]
        exact found
      rw [it] at passed
      cases passed
    · have some_ : valueForm? (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "value_match" cs]) =
          some (.node "value_match" cs) := by simp [valueForm?, Tree.prod, Tree.kids]
      exact .tests (.inr (by simp [testKind?, some_, Tree.prod])) (by rw [some_]; exact found)
    · have some_ : valueForm? (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "value_if" cs]) =
          some (.node "value_if" cs) := by simp [valueForm?, Tree.prod, Tree.kids]
      exact .tests (.inl (by simp [testKind?, some_, Tree.prod])) (by rw [some_]; exact found)
  | tests p ks is found =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    have none_ : valueForm? (.node p ks) = none := by
      rcases is with rfl | rfl | rfl <;> simp [valueForm?, Tree.prod]
    refine .tests ?_ (by rw [none_]; exact found)
    rcases is with rfl | rfl | rfl
    · exact .inl (by simp [testKind?, none_, Tree.prod])
    · exact .inr (by simp [testKind?, none_, Tree.prod])
    · exact .inl (by simp [testKind?, none_, Tree.prod])

/-- An expression that calls a function has no other acts. -/
theorem calls_acts {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} (calls : CallsAny prm sp src caller e)
    (declared : declaredCall? prm sp src caller e = none) (tag : String) :
    exprActs prm sp src rd truth fuel tag e = none := by
  cases gives : exprActs prm sp src rd truth fuel tag e with
  | none => rfl
  | some r =>
    rcases calls with call | inst | decl
    · exact absurd (ListStage.no_call gives) call
    · exact absurd (no_instance gives caller none) inst
    · exact absurd declared decl

/-- A match dispatches on what such a call returns. -/
theorem calls_dispatched (calls : CallsAny prm sp src caller e) (declared : declaredCall? prm sp src caller e = none) :
    dispatchedExpr e = e := by
  have kid : ∃ ck, e.kids = [.node "call" ck] := by
    rcases calls with call | inst | decl
    · unfold callOf at call
      split at call
      · next ck kids => exact ⟨ck, kids⟩
      · exact absurd rfl call
    · unfold instanceOf? at inst
      split at inst
      · next ck kids => exact ⟨ck, kids⟩
      · exact absurd rfl inst
    · exact absurd declared decl
  obtain ⟨ck, kids⟩ := kid
  have none_ : scrutineeThrough? e = none := by simp [scrutineeThrough?, kids]
  unfold dispatchedExpr
  rw [none_]

end Trees

/-! ## The edges of a call -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

/-- Without a declaration of the function the row's expression calls, the
first row has no edge. -/
theorem undeclared_first (zero : pt.phase = 0) (shape : FirstShape e s) (passed : propagated? s = none)
    (object : objectOf prm src e = none) (started : startedCall? prm src f.name e = none)
    (calls : CallsAny prm sp src f.name e) (declared : declaredCall? prm sp src f.name e = none) :
    stmtEdges prm sp src f pt s rd fuel = [] := by
  have never := fun tag => calls_acts (rd := rd) (truth := σ.truth) (fuel := fuel) calls declared tag
  cases shape with
  | bare rest c kind test kids is =>
    subst is
    simp only [stmtEdges, early0, zero, test, kind, kids, declared, started, object, never, Option.getD_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | sets p kind test place expr =>
    simp only [stmtEdges, early0, zero, test, kind, place, expr, declared, object, never, Option.getD_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | gives kind test expr =>
    cases init : enclosingInit f.body pt.pos with
    | none =>
      simp only [stmtEdges, early0, zero, test, kind, init, Option.getD_none, ↓reduceIte]
    | some o =>
      obtain ⟨q, x⟩ := o
      simp only [stmtEdges, early0, zero, test, kind, init, expr, declared, object, never, Option.getD_none, ↓reduceIte]
  | lets a rhs x rest kind test form kids right expr =>
    simp only [stmtEdges, early0, zero, test, kind, form, passed, kids, right, expr, declared, started, object, never,
      Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
  | tests test expr =>
    rcases test with test | test
    · simp only [stmtEdges, early0, zero, test, expr, declared, never, Option.getD_some, ↓reduceIte]
    · simp only [stmtEdges, early0, zero, test, expr, declared, calls_dispatched calls declared, never, Option.getD_some,
        ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- With one, each edge has the call. -/
theorem declared_first (zero : pt.phase = 0) (shape : FirstShape e s) (passed : propagated? s = none)
    {dc : DeclaredCall σ} (declared : declaredCall? prm sp src f.name e = some dc) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form' i moved fields apart values
  have hJoin : ∀ k q acts c owns, ∀ ed ∈ edge k q acts (some c) owns, ed.call ≠ none := by
    intro k q acts c owns ed mem
    simp only [edge] at mem
    unfold mkEdge at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact Option.some_ne_none _
  have hWith : ∀ est k q after, ∀ ed ∈ callEdgeWith est k q dc after, ed.call ≠ none := by
    intro est k q after ed mem
    simp only [callEdgeWith] at mem
    split at mem
    · unfold mkEdge at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact Option.some_ne_none _
    · cases mem
  have hCall : ∀ k q after, ∀ ed ∈ callEdge k q dc after, ed.call ≠ none := fun k q after => hWith [] k q after
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none := fun _ mem => absurd mem List.not_mem_nil
  have whole : formOf s = none → apart = none := fun shape => by simp only [apart, shape]
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  cases shape with
  | bare rest c kind test kids is =>
    subst is
    simp only [early0, zero, test, kind, kids, declared, Option.getD_none, ↓reduceIte]
    exact hCall _ _ _
  | sets p kind test place expr =>
    have expr : expr? s = some e := expr
    clear_value expr?
    cases update : updatedBy? prm src f.name s with
    | none =>
      simp only [early0, zero, test, kind, place, expr, declared, Option.getD_none, ↓reduceIte]
      split
      · exact hCall _ _ _
      · split
        · exact hCall _ _ _
        · exact hNil
    | some u =>
      obtain ⟨param, target⟩ := u
      simp only [early0, zero, test, kind, place, expr, declared, Option.getD_none, ↓reduceIte]
      split
      · exact hJoin _ _ _ _ _
      · exact hNil
  | gives kind test expr =>
    have expr : expr? s = some e := expr
    clear_value expr?
    cases init : enclosingInit f.body pt.pos with
    | none =>
      simp only [early0, zero, test, kind, Option.getD_none, ↓reduceIte]
      exact hNil
    | some o =>
      obtain ⟨q, x⟩ := o
      simp only [early0, zero, test, kind, expr, declared, Option.getD_none, ↓reduceIte]
      exact hCall _ _ _
  | lets a rhs x rest kind test form kids right expr =>
    have expr : expr? rhs = some e := expr
    clear_value expr?
    simp only [early0, zero, test, kind, whole form, form, passed, kids, right, expr, declared, Option.getD_none,
      Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
    exact hCall _ _ _
  | tests test expr =>
    have expr : expr? form' = some e := expr
    clear_value expr? form'
    rcases test with test | test
    · simp only [early0, zero, test, expr, declared, Option.getD_some, ↓reduceIte]
      split
      · exact hCall _ _ _
      · exact fun ed mem => (List.mem_append.1 mem).elim (hCall _ _ _ ed) (hCall _ _ _ ed)
    · simp only [early0, zero, test, expr, declared, Option.getD_some, ↓reduceIte]
      split
      · exact hCall _ _ _
      · intro ed mem
        obtain ⟨⟨⟨_, _⟩, _⟩, _, mem⟩ := List.mem_flatMap.1 mem
        exact hWith _ _ _ _ ed mem

/-- Each edge of the first row of a statement whose expression is a call has
that call. -/
theorem calls_first (zero : pt.phase = 0) (shape : FirstShape e s) (passed : propagated? s = none)
    (object : objectOf prm src e = none) (started : startedCall? prm src f.name e = none)
    (calls : CallsAny prm sp src f.name e) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none := by
  cases declared : declaredCall? prm sp src f.name e with
  | none =>
    rw [undeclared_first zero shape passed object started calls declared]
    exact fun _ mem => absurd mem List.not_mem_nil
  | some dc => exact declared_first zero shape passed declared

set_option maxHeartbeats 4000000 in
/-- So has each edge of the first row of a `let` that names a call's results. -/
theorem tuple_first (zero : pt.phase = 0) (kind : s.prod = "let_stmt") (test : testKind? s = none)
    (form : formOf s = some ("let_stmt", "tuple")) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form' i moved fields apart values
  have hCall : ∀ k q dc after, ∀ ed ∈ callEdge k q dc after, ed.call ≠ none := by
    intro k q dc after ed mem
    simp only [callEdge, callEdgeWith] at mem
    split at mem
    · unfold mkEdge at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact Option.some_ne_none _
    · cases mem
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none := fun _ mem => absurd mem List.not_mem_nil
  have whole : apart = none := by
    first
      | (simp only [apart, form]; done)
      | (simp [apart, form]; done)
  have tuple : (some ("let_stmt", "tuple") : Option (String × String)).any (·.2 == "tuple") = true := by decide
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  subst whole
  simp only [early0, zero, test, kind, form, tuple, Option.getD_none, ↓reduceIte]
  split
  · split
    · exact hCall _ _ _ _
    · exact hCall _ _ _ _
    · exact hNil
  · exact hNil

/-- A statement of no other form has no edge at its first row. -/
theorem other_zero (zero : pt.phase = 0)
    (other : (testKind? s).getD s.prod ∉
      ["let_stmt", "give_stmt", "set_stmt", "expr_stmt", "return_stmt", "if_stmt", "match_stmt", "loop_stmt", "for_stmt",
        "break_stmt", "continue_stmt", "invariant_stmt", "atomic_stmt"]) :
    stmtEdges prm sp src f pt s rd fuel = [] := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := zero
  simp only [stmtEdges, early0, ↓reduceIte]
  generalize (testKind? s).getD s.prod = tested at other
  split
  all_goals first
    | exact absurd (by decide) other
    | rfl
    | (exfalso; omega)
    | contradiction

end Edges

/-! ## The first row -/

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- Where each edge of a point has a call, the code has a continuation there. -/
theorem Here.continues (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (called : ∀ ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, ed.call ≠ none) :
    PassesCall (R.symbolic src) (SPt.of f.point) := by
  obtain ⟨g, hg, named, _, _, e0, he0, at0⟩ := Formed.point_edge accepts reads h.caller h.state
  obtain rfl : g = fn := same_of_nodup_map reads.functionKeys g hg fn h.mem (named.symm.trans h.named)
  have mem := (Formed.edge_from he0).1
  rw [at0] at mem
  have passes := EntryCalls.edge_continues accepts reads hg he0 (called e0 mem)
  rw [at0] at passes
  exact passes

/-- A `let` that names a call's results tests nothing. -/
theorem tuple_untested {t c : Tree} (R : RootTypes.Root t) (is : t.prod = "let_stmt") (mem : c ∈ t.kids) (call : c.prod = "call") :
    testKind? t = none := by
  have none_ : valueForm? t = none := by
    cases v : valueForm? t with
    | none => rfl
    | some x =>
      obtain ⟨_, hx, right⟩ := value_right v
      have no := let_alone R.derived.self is mem (by rw [call]; decide) (right_part _ right) fun e => by
        rw [e, call] at right
        exact absurd right (by decide)
      exact absurd (beq_self_eq_true x.prod) (List.find?_eq_none.1 no x hx)
  unfold testKind?
  rw [none_, Option.getD_none, is] <;> rfl

/-- What the statement of such a first row is, where the code has no
continuation. -/
def FirstKind (R : Reader) (src : SourceProgram) (fn : SourceFn) (s : Tree) : Prop :=
  (IsMatch s ∧ ∀ c, Matches s c → callOf (R.params src) (R.source src) c = none ∧
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none ∧
    objectOf (R.params src) (R.source src) c = none) ∨
  s.prod = "for_stmt" ∨ (s.prod = "let_stmt" ∧ ∃ p ∈ s.kids, p.prod = "place") ∨
  (s.prod = "value_if" ∧ ∀ c ∈ rowExprs s, callOf (R.params src) (R.source src) c = none ∧
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none ∧
    objectOf (R.params src) (R.source src) c = none) ∨
  s.prod = "value_match"

theorem Here.first_kinds (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .taking)
    (uncalled : ¬ PassesCall (R.symbolic src) (SPt.of f.point)) :
    s0.stmt.prod ≠ "return_stmt" ∧ propagated? s0.stmt = none ∧ FirstKind R src fn s0.stmt := by
  obtain ⟨pi, stmt, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
  have opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name s0.stmt = .taking := by
    have taken := read.group.trans group
    rw [first, stmt, h.named] at taken
    simpa only [stmtGroup, early0, ↓reduceIte] using taken
  obtain ⟨single, ret, passed, kinds⟩ := taking_opening opening
  refine ⟨ret, passed, ?_⟩
  have edges := read.edges
  rw [stmt] at edges
  have calledNot : ¬ ∀ ed ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn f.point s0.stmt
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) (s0.stmt.tokens.length * 4 + 8),
      ed.call ≠ none := fun all => uncalled (h.continues accepts reads (by rw [edges]; exact all))
  have grown := grown_at reads h.mem h.stands
  have derived := stmt_derived reads h.mem h.stands
  by_cases named : s0.stmt.prod = "let_stmt" ∧ formOf s0.stmt ≠ none
  · obtain ⟨kind, some_⟩ := named
    obtain ⟨o, form⟩ := Option.ne_none_iff_exists'.1 some_
    rcases let_forms derived kind form with ⟨rfl, c, mem, call⟩ | place
    · exact (calledNot (tuple_first first kind (tuple_untested (root_of derived) kind mem call) form)).elim
    · exact .inr (.inr (.inl ⟨kind, place⟩))
  have plain : s0.stmt.prod = "let_stmt" → formOf s0.stmt = none := fun kind =>
    Classical.byContradiction fun some_ => named ⟨kind, some_⟩
  rcases kinds with ⟨e, mem, calls⟩ | ⟨none_, others, lets⟩
  · have kids := row_kids grown plain mem (fun is => absurd is ret)
    obtain ⟨object, started⟩ := single e mem
    exact (calledNot (calls_first first (kids.first ret passed) passed object started calls)).elim
  · by_cases kind : s0.stmt.prod = "let_stmt"
    · obtain ⟨v, value, other⟩ := lets kind (plain kind)
      have is : v.prod = "value_match" := by
        have right : (v.prod == "value_if" || v.prod == "value_match") = true := by
          have found := value
          unfold valueForm? at found
          rw [kind] at found
          have found := List.find?_some (by simpa using found : List.find? _ _ = some v)
          simpa using found
        exact (Bool.or_eq_true_iff.1 right).elim (fun e => absurd (eq_of_beq e) other) eq_of_beq
      exact .inl ⟨.inr ⟨kind, plain kind, v, value, is⟩, fun c at_ =>
        have mem := matched_evaluated at_ grown
        ⟨(none_ c mem).1, (none_ c mem).2, (single c mem).1⟩⟩
    · by_cases loops : s0.stmt.prod = "for_stmt"
      · exact .inr (.inl loops)
      · by_cases test : s0.stmt.prod = "match_stmt"
        · exact .inl ⟨.inl test, fun c at_ =>
            have mem := matched_evaluated at_ grown
            ⟨(none_ c mem).1, (none_ c mem).2, (single c mem).1⟩⟩
        · by_cases chained : s0.stmt.prod = "value_if"
          · exact .inr (.inr (.inr (.inl ⟨chained, fun c mem =>
              ⟨(none_ c mem).1, (none_ c mem).2, (single c mem).1⟩⟩)))
          by_cases valued : s0.stmt.prod = "value_match"
          · exact .inr (.inr (.inr (.inr valued)))
          refine absurd ?_ (h.listed accepts reads).1
          rw [edges]
          have noValue : valueForm? s0.stmt = none := by simp [valueForm?, kind]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at others
          obtain ⟨atomic, loop, invariant, breaks, goesOn, expr, gives, ifs, sets⟩ := others
          have own : testKind? s0.stmt = none := by
            unfold testKind?
            rw [noValue, Option.getD_none]
            split
            all_goals first
              | rfl
              | exact absurd (by assumption) ifs
              | exact absurd (by assumption) chained
              | exact absurd (by assumption) test
              | exact absurd (by assumption) valued
          refine other_zero first ?_
          rw [own, Option.getD_none]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨kind, gives, sets, expr, ret, ifs, test, loop, loops, breaks, goesOn, invariant, atomic⟩

/-- The conditional an `else if` nests under a value form goes on as any other. -/
theorem Here.opening_chained (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) {pi : PosInfo}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {pm : PartMove}
    (row : AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written) (first : f.point.phase = 0)
    (r : RowRead (R.stateParams src) fn f.point.pos s0 pm pi.stmt rd written) (kind : pi.stmt.prod = "value_if")
    (uncalled : ∀ c ∈ rowExprs pi.stmt, callOf (R.params src) (R.source src) c = none ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none ∧
      objectOf (R.params src) (R.source src) c = none)
    (begun : Begun R src m prior s f st0 inputs strand fn f.point pi [] (R.reading src m prior s f) inputs) :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel (R.reading src m prior s f).store [] := by
  have stands := h.stands
  have named := h.named
  have here := (h.listed premises.accepts premises.reads).2.2
  have kind0 : s0.stmt.prod = "value_if" := r.back.prod.symm.trans kind
  have derived := stmt_derived premises.reads h.mem h.stands
  have whole : beforeGuard s0 = s0.stmt :=
    Listed.no_guard (by rw [kind0]; decide) (no_when derived (by rw [kind0]; decide))
  obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind0
  obtain ⟨x, e, rest, rfl⟩ := tested_kids (.inr rfl) (grown_at premises.reads h.mem h.stands _ _ eq)
  have expr0 : s0.stmt.kids.find? (·.prod == "expr") = some (.node "expr" e) := by
    rw [eq]
    simp [Tree.prod, Tree.kids]
  obtain ⟨e', expr, back⟩ := r.found expr0
  obtain ⟨call, declared, object⟩ := uncalled e' (by simp [rowExprs, kind, expr])
  have plain : valueForm? s0.stmt = none := by simp [valueForm?, kind0]
  have test : testKind? s0.stmt = some "if_stmt" := by simp [testKind?, plain, kind0]
  have quiet : ∀ k, leavingRootsBy posInfo fn f.point.pos 0 f.point.pos (leavePhase k) [] = [] :=
    choice_quiet stands (by rw [kind0]; decide) (by rw [kind0]; decide)
  have inside : (f.point.pos, written e') ∈ typedExprs fn := by
    rw [back]
    exact kid_typed here stands whole (List.mem_of_find?_eq_some expr0) (by rw [kind0]; decide) rfl
  have typed : rd.exprTy e' = some (R.setting src).truth := by
    rw [r.exprs, back]
    exact condition_typed here stands premises.reads.types h.mem test (by rw [plain]; exact expr0)
  have stays : ∀ k, leavesAtomic fn.body f.point.pos f.point.pos (leavePhase k) = false :=
    fun k => Formed.own_stays stands _
  rw [← named] at declared
  revert row begun declared quiet
  generalize f.point = pt at first stays ⊢
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  intro row begun declared quiet
  exact if_takes row (.inr kind) expr inside call declared object typed stays quiet begun

/-- A match under a value form is no statement of its own: the row stops for no
operation. -/
theorem valued_takes {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {store : Store}
    (first : f.point.phase = 0) (kind : pi.stmt.prod = "value_match") :
    Takes R src m prior s f st0 inputs strand fn f.point pi rd fuel store [] := by
  have apart : ∀ {q : String}, pi.stmt.prod = q → q ≠ "value_match" → False :=
    fun is other => other (is.symm.trans kind)
  unfold Takes
  generalize f.point = pt at first ⊢
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  simp only [stmtRow, early0, ↓reduceIte]
  split
  all_goals first
    | exact does_outside fun owner => absurd owner (by decide +kernel)
    | (exfalso; omega)
    | exact (apart (by assumption) (by decide)).elim
    | contradiction

/-- The first row of a statement of this group, which moves no part and calls no
function, goes on by an edge of its point. -/
theorem Here.first_takes (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (placeReads : ReadsAtFoundPlaces R src env entryStart m prior)
    (placeForms : FormsAtFoundPlaces R src env entryStart m prior)
    (described : R.Described src env entryStart (m :: prior))
    (source : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none)
    (kinds : FirstKind R src fn s0.stmt) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨pi, stmt, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
  have row := h.atRow ordinary premises.static expressions writes read
  have begun := h.begun premises.validity source read
  have near := placeReads described _ _ _ inputs _ _ _ _ _ _ row.atReads
  have forms := placeForms described _ _ _ inputs _ _ _ _ _ _ row.atReads
  have own : RowRead (R.stateParams src) fn f.point.pos s0 noMove pi.stmt
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) id := RowRead.own stmt rfl
  rcases kinds with ⟨kind, uncalled⟩ | loops | ⟨kind, p, mem, place⟩ | ⟨kind, uncalled⟩ | valued
  · have takes := h.opening_match premises plain others row first own (by rw [stmt]; exact kind) (by rw [stmt])
      (fun c is => uncalled c (by rw [← stmt]; exact is)) near (forms _ (Nat.le_refl _)) begun
    rw [source, read.row, read.edges, ← h.own]
    exact takes
  · exact h.loop_opens ordinary premises expressions writes source first loops
  · have takes := h.opening_destructure premises row first stmt (by omega) kind mem place (near _ (Nat.le_refl _)) begun
    rw [source, read.row, read.edges, ← h.own]
    exact takes
  · have takes := h.opening_chained premises row first own (by rw [stmt]; exact kind) (by rw [stmt]; exact uncalled) begun
    rw [source, read.row, read.edges, ← h.own]
    exact takes
  · have takes := valued_takes (R := R) (src := src) (m := m) (prior := prior) (s := s) (f := f) (st0 := st0)
      (inputs := inputs) (strand := strand) (fn := fn)
      (rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (fuel := s0.stmt.tokens.length * 4 + 8) (store := (R.reading src m prior s f).store) first
      (by rw [stmt]; exact valued)
    rw [source, read.row, read.edges, ← h.own]
    exact takes

/-- Each edge with no call of such a row goes to a point where none of the
statement's slots is listed. -/
theorem Here.first_landed (h : Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    (first : f.point.phase = 0)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) (kinds : FirstKind R src fn s0.stmt)
    {e : SymEdge (R.setting src)}
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none) :
    TakeLanded fn f.point e := by
  obtain ⟨pi, stmt, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
  rw [read.edges, stmt] at edge_
  refine first_lands (by simp [prodAt, h.stands]) first ?_ e edge_ noCall
  have alone : ∀ {k : String}, s0.stmt.prod = k → k ∈ ["match_stmt", "value_match", "value_if", "for_stmt"] →
      valueForm? s0.stmt = none := by
    intro k kind among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;> simp [valueForm?, kind]
  rcases kinds with ⟨kind | ⟨_, _, v, value, is⟩, _⟩ | loops | ⟨kind, p, mem, place⟩ | ⟨kind, _⟩ | valued
  · exact .inl (.inl (by simp [testKind?, alone kind (by decide), kind]))
  · exact .inl (.inl (by simp [testKind?, value, is]))
  · exact .inr (.inl ⟨by simp [testKind?, alone loops (by decide), loops], loops⟩)
  · have top := root_of (stmt_derived reads h.mem h.stands)
    exact .inr (.inr ⟨apart_untested top kind mem place, kind, let_place top kind mem place, p,
      place_found top kind mem place⟩)
  · exact .inl (.inr (by simp [testKind?, alone kind (by decide), kind]))
  · exact .inl (.inl (by simp [testKind?, alone valued (by decide), valued]))

end Rows

end Kernel.FormsProof
