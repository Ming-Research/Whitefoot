import Whitefoot.DescribeProof.RowCalls
import Whitefoot.DescribeProof.Forms.Points

/-!
# The edges that carry a call (part L8, #1992)

The symbolic code gives what a call is given at a continuation of its table or
in its list of starts. Each such entry is an edge's of the point it names
(`continuation_edge`, `start_edge`), and `symEdgesOf` gives a call or a start
only on the edges of the row that evaluates its arguments, or of the join of a
start (`symEdges_sited`). What the call is given is the declaration's of the
function it names (`Given`).
-/

namespace Kernel.DescribeProof.CallEdges

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## What a call is given -/

/-- The acts `acts` evaluate the arguments of a call of a declared function,
which is given `info`. -/
def Given (sp : SourceStateParams σ) (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  ∃ dc value nm result site, sp.declared dc.callee = some dc.decl ∧
    callInfoBy value dc nm result site = some (acts, info)

theorem declared_of {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree} {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src e = some dc) : sp.declared dc.callee = some dc.decl := by
  unfold declaredCall? at h
  split at h
  · obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.1 h
    exact found
  · split at h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.1 h
          exact found
        · cases h
    · cases h

/-- The call a binding of a result list makes. -/
theorem declared_bind {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {o : Option Tree}
    {dc : DeclaredCall σ} (h : (o.bind fun c => declaredCall? prm sp src (.node "expr" [c])) = some dc) :
    sp.declared dc.callee = some dc.decl := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact declared_of h

theorem given_of {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (declared : sp.declared dc.callee = some dc.decl)
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Given sp acts info :=
  ⟨dc, _, nm, result, site, declared, h⟩

theorem given_update {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {u : UpdateCall}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {write : Act σ}
    (declared : sp.declared dc.callee = some dc.decl)
    (h : updateActs rd fuel dc u nm result site ver = some (acts, info, write)) : Given sp acts info := by
  unfold updateActs at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  case h_4 => cases h
  all_goals
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨_, _⟩, given, eq⟩ := h
    cases eq
    exact ⟨dc, _, nm, result, site, declared, given⟩

/-- What the callee of a call is given comes from its own declaration. -/
theorem Given.contract {sp : SourceStateParams σ} {acts : List (Act σ)} {info : CallInfo σ} (h : Given sp acts info) :
    ∃ d, sp.declared info.callee = some d ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧
      info.resultTy = d.resultTy := by
  obtain ⟨dc, value, nm, result, site, declared, made⟩ := h
  unfold callInfoBy at made
  obtain ⟨parts, _, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  exact ⟨dc.decl, declared, rfl, rfl, rfl⟩

/-! ## The edges of a statement -/

/-- The start of a call stands at its statement as `RowStart` lists it, where
no other form of a binding statement takes the statement. -/
def Starting (prm : RowParams) (src : Source) (s : Tree) (callee : String) : Prop :=
  (s.prod = "let_stmt" → valueForm? s = none ∧ propagated? s = none ∧ (formOf s).any (·.2 == "tuple") = false) ∧
    ∃ e g as, RowStart s e ∧ spawnOf prm src e = some (g, as) ∧ callee = g.name

/-- What an edge of the statement `s` says of a call: only the statement's own
row has a call or a start, but for the join that binds a start's result. -/
def Sited (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (phase : Nat)
    (ed : SymEdge σ) : Prop :=
  (∀ c, ed.call = some c → phase = 5 ∨ phase = 0 ∧ Given sp ed.acts c.info ∧
    (s.prod = "return_stmt" → ∃ e, s.kids.filter (·.prod == "expr") = [e])) ∧
  ∀ acts info, ed.start = some (acts, info) → phase = 0 ∧ Given sp acts info ∧ Starting prm src s info.callee

section Statement

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

/-- Edges with neither a call nor a start. -/
def Quiet (es : List (SymEdge σ)) : Prop := ∀ ed ∈ es, ed.call = none ∧ ed.start = none

theorem quiet_nil : Quiet (σ := σ) [] := fun _ h => by cases h

theorem quiet_append {es es' : List (SymEdge σ)} (h : Quiet es) (h' : Quiet es') : Quiet (es ++ es') :=
  fun ed mem => (List.mem_append.1 mem).elim (h ed) (h' ed)

theorem quiet_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x, Quiet (F x)) :
    Quiet (l.flatMap F) := by
  intro ed mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x ed mem

theorem quiet_mk {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} : Quiet (mkEdge f pt est k q acts none owns) := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨rfl, rfl⟩

/-- Edges that start nothing and whose calls are given their arguments by the
edge's acts. -/
def Calling (sp : SourceStateParams σ) (es : List (SymEdge σ)) : Prop :=
  ∀ ed ∈ es, ed.start = none ∧ ∀ c, ed.call = some c → Given sp ed.acts c.info

theorem calling_nil : Calling sp [] := fun _ h => by cases h

theorem Quiet.calling {es : List (SymEdge σ)} (h : Quiet es) : Calling sp es := fun ed mem =>
  ⟨(h ed mem).2, fun c is => by rw [(h ed mem).1] at is; cases is⟩

theorem calling_append {es es' : List (SymEdge σ)} (h : Calling sp es) (h' : Calling sp es') : Calling sp (es ++ es') :=
  fun ed mem => (List.mem_append.1 mem).elim (h ed) (h' ed)

theorem calling_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x, Calling sp (F x)) :
    Calling sp (l.flatMap F) := by
  intro ed mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x ed mem

theorem calling_mk {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {info : CallInfo σ}
    {after : List (Act σ)} {owns : List (String × String)} (given : Given sp acts info) :
    Calling sp (mkEdge f pt est k q acts (some { info, after }) owns) := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  refine ⟨rfl, fun c is => ?_⟩
  cases is
  exact given

theorem Calling.sited {s : Tree} {phase : Nat} {es : List (SymEdge σ)} (h : Calling sp es) (zero : phase = 0)
    (one : s.prod = "return_stmt" → ∃ e, s.kids.filter (·.prod == "expr") = [e]) :
    ∀ ed ∈ es, Sited prm sp src s phase ed := fun ed mem =>
  ⟨fun c is => .inr ⟨zero, (h ed mem).2 c is, one⟩, fun _ _ is => (by rw [(h ed mem).1] at is; cases is)⟩

theorem Quiet.sited {s : Tree} {phase : Nat} {es : List (SymEdge σ)} (h : Quiet es) :
    ∀ ed ∈ es, Sited prm sp src s phase ed := fun ed mem =>
  ⟨fun _ is => (by rw [(h ed mem).1] at is; cases is), fun _ _ is => (by rw [(h ed mem).2] at is; cases is)⟩

theorem joining_sited {s : Tree} {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} {phase : Nat} (five : phase = 5) :
    ∀ ed ∈ mkEdge f pt est k q acts call owns, Sited prm sp src s phase ed := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  refine ⟨fun _ _ => .inl five, fun _ _ is => ?_⟩
  revert is
  dsimp only
  split <;> exact fun is => nomatch is

/-- Where no conditional and no `match` is, the statement is of the kind
dispatched on. -/
theorem kind_of {s : Tree} {k : String} (h : (testKind? s).getD s.prod = k) (one : k ≠ "if_stmt")
    (two : k ≠ "match_stmt") : s.prod = k ∧ testKind? s = none := by
  cases test : testKind? s with
  | none =>
    rw [test] at h
    exact ⟨h, rfl⟩
  | some t =>
    rw [test] at h
    have h : t = k := h
    subst h
    unfold testKind? at test
    split at test <;> cases test <;> first | exact absurd rfl one | exact absurd rfl two

/-- A statement dispatched on as another kind than a return is no return. -/
theorem not_return {s : Tree} {k : String} (h : (testKind? s).getD s.prod = k) (other : k ≠ "return_stmt") :
    s.prod ≠ "return_stmt" := by
  intro is
  have test : testKind? s = none := by simp [testKind?, valueForm?, is]
  rw [test] at h
  exact other (h.symm.trans is)

theorem bound_start {s e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e) :
    RowStart s e := by
  obtain ⟨rhs, right, inside⟩ := Option.bind_eq_some_iff.1 found
  exact .bound kind form right inside

theorem no_value {s : Tree} (h : testKind? s = none) : valueForm? s = none := by
  cases form : valueForm? s with
  | none => rfl
  | some v =>
    have is : (v.prod == "value_if" || v.prod == "value_match") = true := by
      unfold valueForm? at form
      split at form
      · exact List.find?_some (p := fun k : Tree => k.prod == "value_if" || k.prod == "value_match") form
      · cases form
    unfold testKind? at h
    rw [form] at h
    simp only [Option.getD_some] at h
    rcases Bool.or_eq_true_iff.1 is with is | is <;> rw [eq_of_beq is] at h <;> simp at h

/-- A start that a binding or an expression statement stands for. -/
theorem started_sited {s e : Tree} {phase : Nat} {rd : ActReads σ} {fuel : Nat} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ} (zero : phase = 0) (at_ : RowStart s e)
    (form : s.prod = "let_stmt" → valueForm? s = none ∧ propagated? s = none ∧
      (formOf s).any (·.2 == "tuple") = false)
    (made : startCall prm sp src rd fuel e launch result site = some (acts, info)) {es : List (SymEdge σ)}
    (quiet : Quiet es) :
    ∀ ed ∈ es.map (fun x : SymEdge σ => { x with start := some (acts, info) }), Sited prm sp src s phase ed := by
  intro ed mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  refine ⟨fun _ is => (by rw [show x.call = none from (quiet x hx).1] at is; cases is), fun _ _ is => ?_⟩
  cases is
  unfold startCall at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨⟨g, as⟩, call, d, declared, ⟨_, _⟩, given, _, _, eq⟩ := made
  cases eq
  refine ⟨zero, given_of (dc := { callee := g.name, decl := d, args := as, enters := true }) declared given, form,
    e, g, as, at_, call, ?_⟩
  unfold callInfoOf callInfoBy at given
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 given
  cases eq
  rfl

/-- A phase that any statement goes on at. -/
theorem later_any {k : String} {ph n : Nat} (at_ : ph = n) (all : ∀ k, laterAt k n = true) : laterAt k ph = true := by
  rw [at_]
  exact all k

theorem later_kind {s : Tree} {k : String} {ph n : Nat} (kind : (testKind? s).getD s.prod = k) (at_ : ph = n)
    (one : k ≠ "if_stmt") (two : k ≠ "match_stmt") (all : laterAt k n = true) : laterAt s.prod ph = true := by
  rw [at_, (kind_of kind one two).1]
  exact all

set_option maxHeartbeats 4000000 in
/-- Every edge of a statement is at its first row, or at a phase it goes on
at. -/
theorem stmtEdges_later {s : Tree} {rd : ActReads σ} {fuel : Nat} (some_ : stmtEdges prm sp src f pt s rd fuel ≠ []) :
    pt.phase = 0 ∨ laterAt s.prod pt.phase = true := by
  refine Classical.byContradiction fun other => some_ ?_
  have notZero : pt.phase ≠ 0 := fun h => other (.inl h)
  have early : laterAt s.prod pt.phase ≠ true := fun h => other (.inr h)
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · refine absurd ?_ early
    have leaving : 20 ≤ pt.phase := leaving
    simp [laterAt, leaving]
  rw [ite_eq_right leaving]
  split
  all_goals first
    | rfl
    | exact absurd (by assumption) notZero
    | exact absurd (later_any (by assumption) fun _ => rfl) early
    | exact absurd (later_kind (by assumption) (by assumption) (by decide) (by decide) (by decide)) early

set_option maxHeartbeats 16000000 in
/-- A statement's edges carry a call or a start only as `Sited` says. -/
theorem stmtEdges_sited {s : Tree} {rd : ActReads σ} {fuel : Nat} :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, Sited prm sp src s pt.phase ed := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), Sited prm sp src s pt.phase ed := fun _ h => by cases h
  have hEdge : ∀ (k : Nat) q acts owns, Quiet (edge k q acts none owns) := fun _ _ _ _ => quiet_mk
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after holder, sp.declared dc.callee = some dc.decl →
      Calling sp (callEdgeWith est k q dc after holder) := by
    intro est k q dc after holder declared
    simp only [callEdgeWith]
    split
    · exact calling_mk (given_of declared (by assumption))
    · exact calling_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after holder, sp.declared dc.callee = some dc.decl →
      Calling sp (callEdge k q dc after holder) := fun k q dc after holder => hWith [] k q dc after holder
  have hBranches : ∀ acts c, Quiet (branches acts c) := by
    intro acts c
    simp only [branches]
    exact quiet_append (hEdge _ _ _ _) (hEdge _ _ _ _)
  have hArms : ∀ acts after v m, Quiet (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    refine quiet_flat ?_
    rintro ⟨⟨_, _⟩, _⟩
    exact quiet_mk
  have hEnding : ∀ (k : Nat) acts, Quiet (ending k acts none) := by
    intro k acts ed mem
    simp only [ending] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨rfl, rfl⟩
  have hReturning : ∀ (k : Nat) acts, Quiet (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _
    · refine quiet_flat ?_
      rintro ⟨_, _⟩
      exact hEdge _ _ _ _
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after holder, sp.declared dc.callee = some dc.decl →
      Calling sp (returningCall k dc after holder) := by
    intro k dc after holder declared
    simp only [returningCall]
    split
    · split
      · rename_i given
        intro ed mem
        simp only [ending] at mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        refine ⟨rfl, fun c is => ?_⟩
        cases is
        exact given_of declared given
      · exact calling_nil
    · refine calling_flat ?_
      rintro ⟨_, _⟩
      exact hCall _ _ _ _ _ declared
  have hObject : ∀ q e name holder after, Quiet (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · intro ed mem
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        exact hEdge _ _ _ _ x hx
      · exact quiet_nil
    · exact quiet_nil
  have hStart : ∀ q e, pt.phase = 0 → RowStart s e → (s.prod = "let_stmt" → valueForm? s = none ∧
      propagated? s = none ∧ (formOf s).any (·.2 == "tuple") = false) →
        ∀ ed ∈ startEdge q e, Sited prm sp src s pt.phase ed := by
    intro q e zero at_ form
    simp only [startEdge]
    split
    · exact started_sited zero at_ form (by assumption) (hEdge _ _ _ _)
    · exact hNil
  have hApart : ∀ es, apart = some es → Quiet es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact quiet_nil
        | exact hEdge _ _ _ _
        | split
        | (dsimp only)
    · cases h
  have hJoins : ∀ (k : Nat) q acts call owns, pt.phase = 5 →
      ∀ ed ∈ edge k q acts call owns, Sited prm sp src s pt.phase ed := fun _ _ _ _ _ five => joining_sited five
  have hUpdate : ∀ (k : Nat) q acts (info : CallInfo σ) after owns, Given sp acts info →
      Calling sp (edge k q acts (some { info, after }) owns) := fun _ _ _ _ _ _ given => calling_mk given
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact (hEdge _ _ _ _).sited
  rw [ite_eq_right leaving]
  clear leaving
  split
  all_goals
    try have ordinary : s.prod ≠ "return_stmt" := not_return (by assumption) (by decide)
  all_goals
    with_reducible repeat' first
      | exact hNil
      | exact (hEdge _ _ _ _).sited
      | exact (hBranches _ _).sited
      | exact (hArms _ _ _ _).sited
      | exact (hEnding _ _).sited
      | exact (hReturning _ _).sited
      | exact (hObject _ _ _ _ _).sited
      | exact (hApart _ rfl).sited
      | exact (quiet_append (hEdge _ _ _ _) (hReturning _ _)).sited
      | exact (quiet_append (hEdge _ _ _ _) (hEdge _ _ _ _)).sited
      | exact hJoins _ _ _ _ _ (by assumption)
      | exact (hCall _ _ _ _ _ (declared_of (by assumption))).sited (by assumption)
          (fun is => absurd is (by assumption))
      | exact (hCall _ _ _ _ _ (declared_of (by assumption))).sited (by assumption) (fun _ => ⟨_, by assumption⟩)
      | exact (hCall _ _ _ _ _ (declared_bind (by assumption))).sited (by assumption)
          (fun is => absurd is (by assumption))
      | exact (hReturningCall _ _ _ _ (declared_of (by assumption))).sited (by assumption)
          (fun _ => ⟨_, by assumption⟩)
      | exact (calling_append (hCall _ _ _ _ _ (declared_of (by assumption)))
          (hReturningCall _ _ _ _ (declared_of (by assumption)))).sited (by assumption)
          (fun is => absurd is (by assumption))
      | exact (calling_append (hCall _ _ _ _ _ (declared_of (by assumption)))
          (hCall _ _ _ _ _ (declared_of (by assumption)))).sited (by assumption)
          (fun is => absurd is (by assumption))
      | (refine Calling.sited (calling_flat ?_) (by assumption) (fun is => absurd is (by assumption))
         rintro ⟨⟨_, _⟩, _⟩
         exact hWith _ _ _ _ _ _ (declared_of (by assumption)))
      | exact (hUpdate _ _ _ _ _ _ (given_update (declared_of (by assumption)) (by assumption))).sited
          (by assumption) (fun is => absurd is (by assumption))
      | exact hStart _ _ (by assumption)
          (.alone (kind_of (by assumption) (by decide) (by decide)).1 (by assumption))
          (fun is => absurd (is.symm.trans (kind_of (k := "expr_stmt") (by assumption) (by decide) (by decide)).1)
            (by decide))
      | (have kind := kind_of (s := s) (k := "let_stmt") (by assumption) (by decide) (by decide)
         have pass : propagated? s = none := by
           first | assumption | exact Option.eq_none_iff_forall_ne_some.2 (by assumption)
         exact hStart _ _ (by assumption) (bound_start kind.1 (no_value kind.2)
             (by first | assumption | with_unfolding_all assumption)) fun _ =>
           ⟨no_value kind.2, pass, Bool.eq_false_iff.2 (by assumption)⟩)
      | split
      | (dsimp only)

end Statement

/-! ## The edges of a point -/

section Points

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

theorem listEdges_quiet {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool} :
    Quiet (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Quiet (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · intro ed mem
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        exact quiet_mk x hx
      · exact quiet_nil
    · exact quiet_nil
    · split
      · exact quiet_mk
      · exact quiet_nil
  split
  · exact quiet_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact quiet_mk
        · exact quiet_nil

/-- The statement whose first row a point's row is, where it makes a call: the
statement at the position, or the one its second row carries out where it
moves a part. -/
def Rowed (f : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  pt.phase = 0 ∧ partMove? (scopeAt f pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    pt.phase = afterPartMove ∧ ∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ s = m.stmt

/-- An edge with a call or a start is of the row that evaluates its arguments,
but for the join that binds a start's result. -/
theorem symEdges_sited {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) {ed : SymEdge σ}
    (h : ed ∈ symEdgesOf prm sp src f pt) (has : ed.call ≠ none ∨ ed.start ≠ none) :
    (pt.phase = 5 ∧ ed.start = none) ∨ (listStage? prm src f.name s0.stmt pt.phase = none ∧
      ∃ s, Rowed f pt s0 s ∧ ∃ x : SymEdge σ, Sited prm sp src s 0 x ∧ x.start = ed.start ∧
        x.call.map (·.info) = ed.call.map (·.info) ∧ (ed.call ≠ none → x.acts = ed.acts)) := by
  have off : ∀ {s : Tree} {ph : Nat} {x : SymEdge σ}, Sited prm sp src s ph x → (x.call ≠ none ∨ x.start ≠ none) →
      ph = 0 ∨ ph = 5 ∧ x.start = none := by
    intro s ph x sited has
    cases started : x.start with
    | some y => exact .inl (sited.2 y.1 y.2 started).1
    | none =>
      rcases has with has | has
      · cases called : x.call with
        | none => exact absurd called has
        | some c => exact (sited.1 c called).elim (fun h => .inr ⟨h, rfl⟩) fun h => .inl h.1
      · exact absurd started has
  unfold symEdgesOf at h
  simp only [stands] at h
  cases stage : listStage? prm src f.name s0.stmt pt.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    simp only [stage] at h
    obtain ⟨one, two⟩ := listEdges_quiet ed h
    exact has.elim (fun h => absurd one h) fun h => absurd two h
  | none =>
    simp only [stage] at h
    cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
    | none =>
      simp only [moved] at h
      have sited := stmtEdges_sited ed h
      rcases off sited has with zero | five
      · exact .inr ⟨rfl, _, .inl ⟨zero, moved, rfl⟩, ed, zero ▸ sited, rfl, rfl, fun _ => rfl⟩
      · exact .inl five
    | some m =>
      simp only [moved] at h
      split at h
      · split at h
        · obtain rfl := List.mem_singleton.1 h
          exact has.elim (fun h => absurd rfl h) fun h => absurd rfl h
        · cases h
      · rename_i notZero
        split at h
        · rename_i eleven
          obtain ⟨x, hx, eq⟩ := List.mem_map.1 h
          have sited := stmtEdges_sited x hx
          refine .inr ⟨rfl, _, .inr ⟨by simpa using eleven, m, moved, rfl⟩, x, sited, ?_⟩
          subst eq
          cases called : x.call with
          | none => exact ⟨rfl, rfl, fun h => absurd rfl h⟩
          | some c => exact ⟨rfl, rfl, fun _ => rfl⟩
        · have sited := stmtEdges_sited ed h
          rcases off sited has with zero | five
          · exact absurd (by simpa using zero) notZero
          · exact .inl five

/-- A point with an edge is at its statement's first row, at the row after a
part's owner ended, at a phase the statement goes on at, or at a stage of a
result list. -/
theorem symEdges_later {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (some_ : symEdgesOf prm sp src f pt ≠ [])
    (stage : listStage? prm src f.name s0.stmt pt.phase = none) :
    pt.phase = 0 ∨ laterAt s0.stmt.prod pt.phase = true ∨
      pt.phase = afterPartMove ∧ (partMove? (scopeAt f pt.pos) s0.stmt).isSome = true := by
  unfold symEdgesOf at some_
  simp only [stands, stage] at some_
  cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
  | none =>
    simp only [moved] at some_
    exact (stmtEdges_later some_).imp id .inl
  | some m =>
    simp only [moved] at some_
    split at some_
    · exact .inl (by simpa using ‹(pt.phase == 0) = true›)
    · split at some_
      · exact .inr (.inr ⟨by simpa using ‹(pt.phase == afterPartMove) = true›, rfl⟩)
      · exact (stmtEdges_later some_).imp id fun later => .inl (partMove_prod moved ▸ later)

end Points

/-! ## The entries of the code -/

section Table

/-- The entries of a walk past invariant statements are none of a call. -/
theorem passChain_entries (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      ∀ x ∈ (passChain f inv base label start passed j pts).1, x ∈ pts ∨
        ∀ p before info after, x.2 ≠ .continuation p before info after
  | [], _, _, _, _, h => .inl h
  | .header _ :: _, _, _, _, _, h => .inl h
  | .invariant ipos :: rest, start, j, pts, x, h => by
    unfold passChain at h
    split at h
    · rcases passChain_entries f inv base label rest _ _ _ x h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain rfl := List.mem_singleton.1 h
          exact .inr fun _ _ _ _ is => nomatch is
      · exact .inr h
    · exact passChain_entries f inv base label rest _ _ _ x h

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

/-- A continuation of a function's code is of an edge's call. -/
theorem table_call {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {x : SPt × Into σ SPt} (h : x ∈ (buildFn prm sp src f settled).table) {p : SPt} {before : List (Act σ)}
    {info : CallInfo σ} {after : List (Act σ)} (is : x.2 = .continuation p before info after) :
    ∃ e, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) ∧ p = SPt.of e.src ∧ before = e.acts ∧
      ∃ c, e.call = some c ∧ info = c.info := by
  rw [buildFn_table prm sp src f settled entry] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · cases is
            · rcases passChain_entries _ _ _ _ _ _ _ _ x h with h | h
              · cases h
              · exact absurd is (h _ _ _ _)
          · obtain rfl := List.mem_singleton.1 h
            cases is
        · obtain ⟨chain, hc, h⟩ := List.mem_flatMap.1 h
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
          refine ⟨e, .inl he, ?_⟩
          have h : x ∈ (chainOf f (sp.localInvariant f) e).2.1 := h
          cases called : e.call with
          | none =>
            unfold chainOf at h
            rw [called] at h
            rcases passChain_entries _ _ _ _ _ _ _ _ x h with h | h
            · cases h
            · exact absurd is (h _ _ _ _)
          | some c =>
            unfold chainOf at h
            rw [called] at h
            rcases passChain_entries _ _ _ _ _ _ _ _ x h with h | h
            · obtain rfl := List.mem_singleton.1 h
              cases is
              exact ⟨rfl, rfl, c, rfl, rfl⟩
            · exact absurd is (h _ _ _ _)
      · obtain ⟨part, hp, h⟩ := List.mem_flatMap.1 h
        obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨_, _, _, _, _, shape⟩ := headerPart_facts prm sp src f settled found
        rw [shape] at h
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · cases is
          · rcases passChain_entries _ _ _ _ _ _ _ _ x h with h | h
            · cases h
            · exact absurd is (h _ _ _ _)
        · obtain rfl := List.mem_singleton.1 h
          cases is
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hr
      unfold joinedOf at found
      dsimp only at found
      split at found
      · cases found
      · cases found
        cases is
      · split at found
        · cases found
          cases is
        · cases found
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    refine ⟨e, .inr he, ?_⟩
    unfold SymEdge.exitPoints at found
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
    cases called : e.call with
    | none =>
      simp only [called, List.mem_singleton] at h
      subst h
      cases is
    | some c =>
      simp only [called, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · cases is
        exact ⟨rfl, rfl, c, rfl, rfl⟩
      · cases is

/-- A start of a function's code is an edge's. -/
theorem starts_edge {settled : List (SPt × HeaderInfo)} {p : SPt} {before : List (Act σ)} {info : CallInfo σ}
    (h : (p, before, info) ∈ (buildFn prm sp src f settled).starts) :
    ∃ e ∈ liveEdges prm sp src f, p = SPt.of e.src ∧ e.start = some (before, info) := by
  unfold buildFn at h
  split at h
  · cases h
  · obtain ⟨e, he, made⟩ := List.mem_filterMap.1 h
    obtain ⟨⟨_, _⟩, started, eq⟩ := Option.map_eq_some_iff.1 made
    cases eq
    exact ⟨e, he, rfl, started⟩

end Table

section Source

variable {R : Reader} {src : SourceProgram}

theorem part_starts (R : Reader) (src : SourceProgram) (f : SourceFn) : ∃ settled,
    (partOf R src f).starts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).starts := by
  unfold partOf settledFn
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩

theorem symbolic_starts (R : Reader) (src : SourceProgram) :
    (R.symbolic src).starts = (R.source src).fns.flatMap fun f => (partOf R src f).starts := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.starts) = _
  rw [List.flatMap_map]

/-- What the code says of a call it lists: an edge of the point has it. -/
theorem owed_edge (reads : R.Reads src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (h : (p, before, info) ∈ (R.symbolic src).owedCalls) :
    ∃ f ∈ (R.source src).fns, ∃ e, (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
        e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) ∧ p = SPt.of e.src ∧
      (((∃ q after, SymCode.into (R.symbolic src) q = .continuation p before info after) ∧ p.phase ≠ 5 ∧
          before = e.acts ∧ ∃ c, e.call = some c ∧ info = c.info) ∨
        ((p, before, info) ∈ (R.symbolic src).starts ∧ e.start = some (before, info))) := by
  unfold SrcCode.owedCalls at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨mem, phase⟩ := List.mem_filter.1 h
    unfold SrcCode.continuations at mem
    obtain ⟨q, hq, made⟩ := List.mem_filterMap.1 mem
    split at made
    · rename_i p' before' info' after into
      cases made
      have hq : q ∈ topo (R.symbolic src).table := hq
      obtain ⟨⟨_, i⟩, hx, rfl⟩ := List.mem_map.1 ((topo_spec _ (table_nodup R src reads)).2.1 q hq)
      have same := into_entry (table_nodup R src reads) hx
      have is : i = _ := same.symm.trans into
      rw [symbolic_table] at hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
      obtain ⟨e, he, at_, acts, c, called, given⟩ := table_call entry (table ▸ hx) is
      exact ⟨f, hf, e, he, at_, .inl ⟨⟨_, after, into⟩, by simpa using phase, acts, c, called, given⟩⟩
    · cases made
  · have listed := h
    rw [symbolic_starts] at h
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
    obtain ⟨settled, starts⟩ := part_starts R src f
    obtain ⟨e, he, at_, started⟩ := starts_edge (starts ▸ h)
    exact ⟨f, hf, e, .inl he, at_, .inr ⟨listed, started⟩⟩

end Source

end Kernel.DescribeProof.CallEdges
