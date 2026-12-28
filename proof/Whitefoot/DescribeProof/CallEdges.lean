import Whitefoot.DescribeProof.MovedRows
import Whitefoot.DescribeProof.Forms.Evaluating
import Whitefoot.DescribeProof.RangeSources
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.RootTypes.Edges

/-!
# The edges that carry a call (part L8, #1992)

The symbolic code gives what a call is given at a continuation of its table or
in its list of starts. Each such entry is an edge's of the point it names
(`continuation_edge`, `start_edge`), and `symEdgesOf` gives a call or a start
only on the edges of the row that evaluates its arguments, a stage of a result
list among them, or of the join of a start (`symEdges_sited`). What the call is
given is the declaration's of the function or the instance it names (`Given`).
-/

namespace Kernel.DescribeProof.CallEdges

open _root_.Kernel.DescribeProof.Formed
open MovedRows

variable {σ : StateSetting}

/-! ## What a call is given -/

/-- The acts `acts` evaluate the arguments of the call `dc` of a declared
function, each by what `value` gives it, and the call is given `info`. Where they
move a binding, a row that evaluates the arguments under `names` consumes it, and
a run they form of what a reference names has that reference from a binding whose
place `place` gives, or from an earlier run (`Sourced`). -/
def GivenBy (prm : RowParams) (src : Source) (names : List (String × String)) (place : String → Option ReferentPlace)
    (sp : SourceStateParams σ) (dc : DeclaredCall σ) (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  sp.declared dc.callee = some dc.decl ∧ (∃ value nm result site, EvaluatesArguments value ∧
    callInfoBy value dc nm result site = some (acts, info)) ∧ MovesBy prm src names dc acts ∧
      Sourced (fun r => (place r).isSome = true) acts

/-- `GivenBy` for some call of a declared function. -/
def Given (sp : SourceStateParams σ) (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  ∃ prm src names place dc, GivenBy prm src names place sp dc acts info

theorem given_of {prm : RowParams} {src : Source} {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat}
    {dc : DeclaredCall σ} {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (measure : rd.measure = measured? prm src) (declared : sp.declared dc.callee = some dc.decl)
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : GivenBy prm src rd.names rd.place sp dc acts info :=
  ⟨declared, ⟨_, nm, result, site, atoms_evaluate rd fuel, h⟩, call_moves h (atoms_move measure fuel),
    call_sourced (fun name a => (walks_sourced rd fuel).atom name a) h⟩

theorem given_update {prm : RowParams} {src : Source} {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat}
    {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String} {result site ver : String}
    {acts : List (Act σ)} {info : CallInfo σ} {write : Act σ} (measure : rd.measure = measured? prm src)
    (declared : sp.declared dc.callee = some dc.decl) (first : ∃ x ∈ dc.args, ∃ m, updatedPlace? x.2 = some (place, m))
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, write)) :
    GivenBy prm src rd.names rd.place sp dc acts info := by
  unfold updateActs at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨as, q⟩, found, h⟩ := Option.bind_eq_some_iff.1 h
  have place_ := (argument_walks rd fuel).place _ _ _ found
  -- The updated place's own acts move only what its argument does.
  have moves : ∀ (take : Act σ), (∀ root ver, take ≠ .write root [] .consumed ver) →
      ∀ root name, ∀ x ∈ dc.args, Gives (if name == nm s!"argument {param}" then
        some (as ++ [take], nm s!"argument {param}") else atomActs rd name fuel x.2) fun y => MovedAmong root y.1 →
          ∃ x ∈ dc.args, ArgMoves prm src rd.names root x.2 := by
    intro take still root name x mem
    split
    · refine gives_some fun m => ?_
      obtain ⟨y, hy, k, updated⟩ := first
      have there := ((walks_moved measure root fuel).place _ _ _ found).2.1
        ((moved_append m).resolve_right (moved_one (still root)))
      exact ⟨y, hy, arg_moves there ((updated_shape updated).imp id .inr)⟩
    · exact atoms_move measure fuel root name x mem
  have sourced_ : ∀ take : Act σ, rangeParent? take = none → ∀ name a,
      Gives (if name == nm s!"argument {param}" then some (as ++ [take], nm s!"argument {param}")
        else atomActs rd name fuel a) fun y => Sourced (fun r => (rd.place r).isSome = true) y.1 := by
    intro take none_ name a
    split
    · exact gives_some (sourced_append ((walks_sourced rd fuel).place _ _ _ found).1 (sourced_one none_))
    · exact (walks_sourced rd fuel).atom name a
  dsimp only at h
  split at h
  case h_4 => cases h
  all_goals
    simp only [Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨_, _⟩, given, eq⟩ := h
    cases eq
    exact ⟨declared, ⟨_, nm, result, site, update_evaluates place_ rfl rfl, given⟩,
      call_moves given (moves _ fun _ _ h => by cases h), call_sourced (fun name a => sourced_ _ (by rfl) name a) given⟩

theorem GivenBy.callee {prm : RowParams} {src : Source} {names : List (String × String)}
    {place : String → Option ReferentPlace} {sp : SourceStateParams σ} {dc : DeclaredCall σ} {acts : List (Act σ)}
    {info : CallInfo σ}
    (h : GivenBy prm src names place sp dc acts info) : info.callee = dc.callee := by
  obtain ⟨_, ⟨value, nm, result, site, _, made⟩, _⟩ := h
  unfold callInfoBy at made
  obtain ⟨parts, _, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  rfl

/-- Evaluating the arguments neither places a root nor ends its scope. -/
theorem GivenBy.rootless {prm : RowParams} {src : Source} {names : List (String × String)}
    {place : String → Option ReferentPlace} {sp : SourceStateParams σ} {dc : DeclaredCall σ} {acts : List (Act σ)}
    {info : CallInfo σ} (h : GivenBy prm src names place sp dc acts info) : Rootless acts :=
  have ⟨_, ⟨_, _, _, _, each, made⟩, _⟩ := h
  (call_evaluates each made).1.operands.rootless

/-- What the callee of a call is given comes from its own declaration. -/
theorem Given.contract {sp : SourceStateParams σ} {acts : List (Act σ)} {info : CallInfo σ} (h : Given sp acts info) :
    ∃ d, sp.declared info.callee = some d ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧
      info.resultTy = d.resultTy := by
  obtain ⟨_, _, _, _, dc, declared, ⟨value, nm, result, site, _, made⟩, _⟩ := h
  unfold callInfoBy at made
  obtain ⟨parts, _, eq⟩ := Option.map_eq_some_iff.1 made
  cases eq
  exact ⟨dc.decl, declared, rfl, rfl, rfl⟩

/-- What evaluates a call's arguments moves whole bindings and changes nothing
else, and gives each reference the call is passed. -/
theorem Given.evaluated {sp : SourceStateParams σ} {acts : List (Act σ)} {info : CallInfo σ} (h : Given sp acts info) :
    ArgumentActs acts ∧ ∀ x r, (x, r) ∈ info.refs → GivesValue acts r := by
  obtain ⟨_, _, _, _, dc, _, ⟨value, nm, result, site, each, made⟩, _⟩ := h
  exact call_evaluates each made

/-! ## The edges of a statement -/

/-- The start of a call stands at its statement as `RowStart` lists it, where
no other form of a binding statement takes the statement. -/
def Starting (prm : RowParams) (src : Source) (caller : String) (s : Tree) (callee : String) : Prop :=
  (s.prod = "let_stmt" → valueForm? s = none ∧ propagated? s = none ∧ (formOf s).any (·.2 == "tuple") = false) ∧
    ∃ e as, RowStart s e ∧ startedCall? prm src caller e = some (callee, as)

/-- The declared function's call `dc` is one an expression makes where the first
row of the statement `s` evaluates it. -/
def Making (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (dc : DeclaredCall σ) : Prop :=
  ∃ e, RowCall s e ∧ declaredCall? prm sp src caller e = some dc

/-- The acts `acts` evaluate the arguments of the call `dc` the statement `s`
makes, by what `rd` reads there: each as an atom, or the first of an in-place
update as a read of the place the statement updates. -/
def EvaluatedBy (prm : RowParams) (src : Source) (caller : String) (s : Tree) (rd : ActReads σ) (fuel : Nat)
    (dc : DeclaredCall σ) (acts : List (Act σ)) : Prop :=
  (s.prod = "set_stmt" → updatedBy? prm src caller s = none) ∧
      (∃ nm result site info, callInfoOf rd fuel dc nm result site = some (acts, info)) ∨
    s.prod = "set_stmt" ∧ ∃ param place nm result site ver info put,
      updatedBy? prm src caller s = some (param, place) ∧
        updateActs rd fuel dc param place nm result site ver = some (acts, info, put)

/-- The statement `s` makes a call, which its acts give `info`. -/
def Called (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  ∃ dc, Making prm sp src caller s dc ∧ GivenBy prm src rd.names rd.place sp dc acts info ∧
    EvaluatedBy prm src caller s rd fuel dc acts

/-- `Sited`, with how the acts evaluate the arguments. -/
def SitedBy (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (rd : ActReads σ)
    (fuel phase : Nat) (ed : SymEdge σ) : Prop :=
  (∀ c, ed.call = some c → (phase = 5 ∧ ed.acts = []) ∨ phase = 0 ∧
    Called prm sp src caller s rd fuel ed.acts c.info) ∧
  ∀ acts info, ed.start = some (acts, info) → phase = 0 ∧ Given sp acts info ∧ Starting prm src caller s info.callee

/-- What an edge of the statement `s` says of a call: only the statement's own
row has a call or a start, but for the join that binds a start's result. -/
def Sited (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String)
    (names : List (String × String)) (place : String → Option ReferentPlace)
    (s : Tree) (phase : Nat) (ed : SymEdge σ) : Prop :=
  (∀ c, ed.call = some c → (phase = 5 ∧ ed.acts = []) ∨ phase = 0 ∧
    ∃ dc, Making prm sp src caller s dc ∧ GivenBy prm src names place sp dc ed.acts c.info) ∧
  ∀ acts info, ed.start = some (acts, info) → phase = 0 ∧ Given sp acts info ∧ Starting prm src caller s info.callee

theorem SitedBy.sited {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {s : Tree}
    {rd : ActReads σ} {fuel phase : Nat} {ed : SymEdge σ} (h : SitedBy prm sp src caller s rd fuel phase ed) :
    Sited prm sp src caller rd.names rd.place s phase ed :=
  ⟨fun c is => (h.1 c is).imp id fun ⟨zero, dc, making, given, _⟩ => ⟨zero, dc, making, given⟩, h.2⟩

section Statement

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {f : SourceFn} {pt : SourcePt}
  {names : List (String × String)} {place : String → Option ReferentPlace}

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

/-- Edges that start nothing and whose calls are ones of the statement `s`,
given their arguments by the edge's acts. -/
def Calling (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree)
    (rd : ActReads σ) (fuel : Nat) (es : List (SymEdge σ)) : Prop :=
  ∀ ed ∈ es, ed.start = none ∧ ∀ c, ed.call = some c → Called prm sp src caller s rd fuel ed.acts c.info

variable {s : Tree} {rd : ActReads σ} {fuel : Nat}

theorem calling_nil : Calling prm sp src caller s rd fuel [] := fun _ h => by cases h

theorem Quiet.calling {es : List (SymEdge σ)} (h : Quiet es) : Calling prm sp src caller s rd fuel es := fun ed mem =>
  ⟨(h ed mem).2, fun c is => by rw [(h ed mem).1] at is; cases is⟩

theorem calling_append {es es' : List (SymEdge σ)} (h : Calling prm sp src caller s rd fuel es)
    (h' : Calling prm sp src caller s rd fuel es') :
    Calling prm sp src caller s rd fuel (es ++ es') :=
  fun ed mem => (List.mem_append.1 mem).elim (h ed) (h' ed)

theorem calling_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)}
    (each : ∀ x, Calling prm sp src caller s rd fuel (F x)) :
    Calling prm sp src caller s rd fuel (l.flatMap F) := by
  intro ed mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x ed mem

theorem calling_mk {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {info : CallInfo σ}
    {after : List (Act σ)} {applies : Option String} {owns : List (String × String)}
    (given : Called prm sp src caller s rd fuel acts info) :
    Calling prm sp src caller s rd fuel (mkEdge f pt est k q acts (some { info, after, applies }) owns) := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  refine ⟨rfl, fun c is => ?_⟩
  cases is
  exact given

theorem Calling.sited {phase : Nat} {es : List (SymEdge σ)} (h : Calling prm sp src caller s rd fuel es) (zero : phase = 0) :
    ∀ ed ∈ es, SitedBy prm sp src caller s rd fuel phase ed := fun ed mem =>
  ⟨fun c is => .inr ⟨zero, (h ed mem).2 c is⟩, fun _ _ is => (by rw [(h ed mem).1] at is; cases is)⟩

theorem Quiet.sited {phase : Nat} {es : List (SymEdge σ)} (h : Quiet es) :
    ∀ ed ∈ es, SitedBy prm sp src caller s rd fuel phase ed := fun ed mem =>
  ⟨fun _ is => (by rw [(h ed mem).1] at is; cases is), fun _ _ is => (by rw [(h ed mem).2] at is; cases is)⟩

theorem joining_sited {est : List String} {k : Nat} {q : Option Arrival}
    {call : Option (SymCall σ)} {owns : List (String × String)} {phase : Nat} (five : phase = 5) :
    ∀ ed ∈ mkEdge f pt est k q [] call owns, SitedBy prm sp src caller s rd fuel phase ed := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  cases call with
  | none => exact ⟨fun _ is => (nomatch is), fun _ _ is => nomatch is⟩
  | some _ => exact ⟨fun _ _ => .inl ⟨five, rfl⟩, fun _ _ is => nomatch is⟩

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

/-- An assignment tests nothing, so a statement dispatched on as another kind
is none. -/
theorem not_assigned {s : Tree} {k : String} {X : Prop} (h : (testKind? s).getD s.prod = k) (ne : k ≠ "set_stmt") :
    s.prod = "set_stmt" → X := by
  intro is
  refine absurd (h.symm.trans ?_) ne
  have form : valueForm? s = none := by simp [valueForm?, is]
  simp [testKind?, form, is]

theorem bound_start {e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e) :
    RowStart s e := by
  obtain ⟨rhs, right, inside⟩ := Option.bind_eq_some_iff.1 found
  exact .bound kind form right inside

theorem no_value (h : testKind? s = none) : valueForm? s = none := by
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

/-! The expression an edge's acts evaluate, by the facts the edges' dispatch
leaves, is the one the statement's row evaluates. -/

section Evaluating

variable {e : Tree}

theorem call_tuple {c : Tree} (kind : (testKind? s).getD s.prod = "let_stmt")
    (tuple : (formOf s).any (·.2 == "tuple") = true) (found : s.kids.find? (·.prod == "call") = some c) :
    RowCall s (.node "expr" [c]) := by
  refine .tuple (kind_of kind (by decide) (by decide)).1 ?_ found
  cases form : formOf s with
  | none =>
    rw [form] at tuple
    exact absurd tuple (by simp)
  | some x =>
    rw [form] at tuple
    exact congrArg some (eq_of_beq (show (x.2 == "tuple") = true from tuple))

theorem call_passed (kind : (testKind? s).getD s.prod = "let_stmt") (pass : propagated? s = some e) : RowCall s e := by
  have kind := kind_of kind (by decide) (by decide)
  unfold propagated? at pass
  obtain ⟨rhs, right, inside⟩ := Option.bind_eq_some_iff.1 pass
  exact .passed kind.1 (no_value kind.2) right inside

theorem call_bound (kind : (testKind? s).getD s.prod = "let_stmt")
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e) :
    RowCall s e := by
  have kind := kind_of kind (by decide) (by decide)
  obtain ⟨rhs, right, inside⟩ := Option.bind_eq_some_iff.1 found
  exact .bound kind.1 (no_value kind.2) right inside

theorem call_assigned (kind : (testKind? s).getD s.prod = "set_stmt")
    (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e :=
  .assigned (kind_of kind (by decide) (by decide)).1 expr

theorem call_given (kind : (testKind? s).getD s.prod = "give_stmt")
    (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e :=
  .given (kind_of kind (by decide) (by decide)).1 expr

theorem call_alone {c : Tree} {rest : List Tree} (kind : (testKind? s).getD s.prod = "expr_stmt")
    (kids : s.kids = c :: rest) : RowCall s (.node "expr" [c]) :=
  .alone (kind_of kind (by decide) (by decide)).1 kids

theorem call_returned (kind : (testKind? s).getD s.prod = "return_stmt")
    (exprs : s.kids.filter (·.prod == "expr") = [e]) : RowCall s e :=
  .returned (kind_of kind (by decide) (by decide)).1 exprs

theorem call_tested {k : String} (kind : (testKind? s).getD s.prod = k) (test : k = "if_stmt" ∨ k = "match_stmt")
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e) : RowCall s e := by
  cases form : valueForm? s with
  | some v =>
    rw [form] at expr
    have kind : s.prod = "let_stmt" := by
      unfold valueForm? at form
      split at form
      · rename_i is
        simpa using is
      · cases form
    exact .value kind form expr
  | none =>
    rw [form] at expr
    refine .tested ?_ expr
    unfold testKind? at kind
    rw [form] at kind
    simp only [Option.getD_none] at kind
    split at kind
    · exact .inl (by assumption)
    · exact .inr (.inr (.inl (by assumption)))
    · exact .inr (.inl (by assumption))
    · exact .inr (.inr (.inr (by assumption)))
    · have kind : s.prod = k := kind
      exact test.elim (fun is => .inl (kind.trans is)) fun is => .inr (.inl (kind.trans is))

end Evaluating

/-! Where the edges find a call of a declared function, the statement's row
evaluates it. -/

section Making

variable {e : Tree} {dc : DeclaredCall σ}

theorem make_tuple (kind : (testKind? s).getD s.prod = "let_stmt")
    (tuple : (formOf s).any (·.2 == "tuple") = true)
    (h : ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src caller (.node "expr" [c])) = some dc) :
    Making prm sp src caller s dc := by
  obtain ⟨c, found, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨_, call_tuple kind tuple found, h⟩

theorem make_passed (kind : (testKind? s).getD s.prod = "let_stmt") (pass : propagated? s = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Making prm sp src caller s dc :=
  ⟨e, call_passed kind pass, h⟩

theorem make_bound (kind : (testKind? s).getD s.prod = "let_stmt")
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Making prm sp src caller s dc :=
  ⟨e, call_bound kind found, h⟩

theorem make_assigned (kind : (testKind? s).getD s.prod = "set_stmt") (expr : s.kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Making prm sp src caller s dc :=
  ⟨e, call_assigned kind expr, h⟩

theorem make_update {rd : ActReads σ} {fuel : Nat} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {write : Act σ}
    (measure : rd.measure = measured? prm src) (kind : (testKind? s).getD s.prod = "set_stmt")
    (expr : s.kids.find? (·.prod == "expr") = some e) (h : declaredCall? prm sp src caller e = some dc)
    (updated : updatedBy? prm src caller s = some (param, place))
    (given : updateActs rd fuel dc param place nm result site ver = some (acts, info, write)) :
    Called prm sp src caller s rd fuel acts info :=
  ⟨dc, make_assigned kind expr h, given_update measure (declared_of h) (updated_first expr h updated) given,
    .inr ⟨(kind_of kind (by decide) (by decide)).1, _, _, _, _, _, _, _, _, updated, given⟩⟩

theorem make_given (kind : (testKind? s).getD s.prod = "give_stmt") (expr : s.kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Making prm sp src caller s dc :=
  ⟨e, call_given kind expr, h⟩

theorem make_alone {c : Tree} {rest : List Tree} (kind : (testKind? s).getD s.prod = "expr_stmt")
    (kids : s.kids = c :: rest) (h : declaredCall? prm sp src caller (.node "expr" [c]) = some dc) : Making prm sp src caller s dc :=
  ⟨_, call_alone kind kids, h⟩

theorem make_returned (kind : (testKind? s).getD s.prod = "return_stmt")
    (exprs : s.kids.filter (·.prod == "expr") = [e]) (h : declaredCall? prm sp src caller e = some dc) :
    Making prm sp src caller s dc :=
  ⟨e, call_returned kind exprs, h⟩

theorem make_tested {k : String} (kind : (testKind? s).getD s.prod = k) (test : k = "if_stmt" ∨ k = "match_stmt")
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Making prm sp src caller s dc :=
  ⟨e, call_tested kind test expr, h⟩

end Making

/-- Close `Making` from the facts the edges' dispatch leaves. -/
local macro "making" : tactic => `(tactic| first
  | exact make_tuple (by assumption) (by assumption) (by assumption)
  | exact make_passed (by assumption) (by assumption) (by assumption)
  | exact make_bound (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
  | exact make_assigned (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
  | exact make_given (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
  | exact make_alone (by assumption) (by assumption) (by assumption)
  | exact make_returned (by assumption) (by assumption) (by assumption)
  | exact make_tested (by assumption) (by decide) (by first | assumption | with_unfolding_all assumption)
      (by assumption))

/-- The statement makes the call and updates no place in place by it. -/
def NoUpdate (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (dc : DeclaredCall σ) :
    Prop :=
  Making prm sp src caller s dc ∧ (s.prod = "set_stmt" → updatedBy? prm src caller s = none)

theorem NoUpdate.of {dc : DeclaredCall σ} (making : Making prm sp src caller s dc)
    (other : s.prod = "set_stmt" → updatedBy? prm src caller s = none) : NoUpdate prm sp src caller s dc :=
  ⟨making, other⟩

/-- Close `NoUpdate` from the same facts. -/
local macro "plain" : tactic => `(tactic|
  exact NoUpdate.of (by making)
    (by first | exact fun _ => (by assumption) | exact not_assigned (by assumption) (by decide)))

theorem NoUpdate.called {dc : DeclaredCall σ} {nm : String → String} {result site : String} {acts : List (Act σ)}
    {info : CallInfo σ} (measure : rd.measure = measured? prm src) (h : NoUpdate prm sp src caller s dc)
    (given : callInfoOf rd fuel dc nm result site = some (acts, info)) : Called prm sp src caller s rd fuel acts info :=
  have ⟨⟨e, at_, made⟩, other⟩ := h
  ⟨dc, ⟨e, at_, made⟩, given_of measure (declared_of made) given, .inl ⟨other, _, _, _, _, given⟩⟩

/-- A start that a binding or an expression statement stands for. -/
theorem started_sited {s e : Tree} {phase : Nat} {rd rd' : ActReads σ} {fuel fuel' : Nat} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ} (measure : rd.measure = measured? prm src)
    (zero : phase = 0) (at_ : RowStart s e)
    (form : s.prod = "let_stmt" → valueForm? s = none ∧ propagated? s = none ∧
      (formOf s).any (·.2 == "tuple") = false)
    (made : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) {es : List (SymEdge σ)}
    (quiet : Quiet es) :
    ∀ ed ∈ es.map (fun x : SymEdge σ => { x with start := some (acts, info) }),
      SitedBy prm sp src caller s rd' fuel' phase ed := by
  intro ed mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  refine ⟨fun _ is => (by rw [show x.call = none from (quiet x hx).1] at is; cases is), fun _ _ is => ?_⟩
  cases is
  unfold startCall at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨⟨callee, as⟩, call, d, declared, ⟨_, _⟩, given, _, _, eq⟩ := made
  cases eq
  have made := given_of (dc := { callee, decl := d, args := as, way := .body }) measure declared given
  refine ⟨zero, ⟨_, _, _, _, _, made⟩, form, e, as, at_, call.trans ?_⟩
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
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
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
/-- A statement's edges carry a call or a start only as `SitedBy` says. -/
theorem stmtEdges_sitedBy {s : Tree} {rd : ActReads σ} {fuel : Nat} (measure : rd.measure = measured? prm src) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, SitedBy prm sp src f.name s rd fuel pt.phase ed := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), SitedBy prm sp src f.name s rd fuel pt.phase ed := fun _ h => by cases h
  have hEdge : ∀ (k : Nat) q acts owns, Quiet (edge k q acts none owns) := fun _ _ _ _ => quiet_mk
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, NoUpdate prm sp src f.name s dc →
      Calling prm sp src f.name s rd fuel (callEdgeWith est k q dc after) := by
    intro est k q dc after makes
    simp only [callEdgeWith]
    split
    · rename_i given
      exact calling_mk (makes.called measure given)
    · exact calling_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, NoUpdate prm sp src f.name s dc →
      Calling prm sp src f.name s rd fuel (callEdge k q dc after) := fun k q dc after => hWith [] k q dc after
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
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, NoUpdate prm sp src f.name s dc →
      Calling prm sp src f.name s rd fuel (returningCall k dc after) := by
    intro k dc after making_
    simp only [returningCall]
    split
    · split
      · rename_i given
        intro ed mem
        simp only [ending] at mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        refine ⟨rfl, fun c is => ?_⟩
        cases is
        exact making_.called measure given
      · exact calling_nil
    · refine calling_flat ?_
      rintro ⟨_, _⟩
      exact hCall _ _ _ _ making_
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
        ∀ ed ∈ startEdge q e, SitedBy prm sp src f.name s rd fuel pt.phase ed := by
    intro q e zero at_ form
    simp only [startEdge]
    split
    · exact started_sited measure zero at_ form (by assumption) (hEdge _ _ _ _)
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
  have hJoins : ∀ (k : Nat) q call owns, pt.phase = 5 →
      ∀ ed ∈ edge k q [] call owns, SitedBy prm sp src f.name s rd fuel pt.phase ed := fun _ _ _ _ five => joining_sited five
  have hUpdate : ∀ (k : Nat) q acts (info : CallInfo σ) after owns,
      Called prm sp src f.name s rd fuel acts info →
        Calling prm sp src f.name s rd fuel (edge k q acts (some { info, after }) owns) :=
    fun _ _ _ _ _ _ given => calling_mk given
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact (hEdge _ _ _ _).sited
  rw [ite_eq_right leaving]
  clear leaving
  split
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
      | exact hJoins _ _ _ _ (by assumption)
      | exact (hCall _ _ _ _ (by plain)).sited (by assumption)
      | exact (hReturningCall _ _ _ (by plain)).sited (by assumption)
      | exact (calling_append (hCall _ _ _ _ (by plain)) (hReturningCall _ _ _ (by plain))).sited (by assumption)
      | exact (calling_append (hCall _ _ _ _ (by plain)) (hCall _ _ _ _ (by plain))).sited (by assumption)
      | (refine Calling.sited (calling_flat ?_) (by assumption)
         rintro ⟨⟨_, _⟩, _⟩
         exact hWith _ _ _ _ _ (by plain))
      | exact (hUpdate _ _ _ _ _ _ (make_update measure (by assumption)
          (by first | assumption | with_unfolding_all assumption) (by assumption) (by assumption) (by assumption))).sited
          (by assumption)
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

/-- A statement's edges carry a call or a start only as `Sited` says. -/
theorem stmtEdges_sited {s : Tree} {rd : ActReads σ} {fuel : Nat} (measure : rd.measure = measured? prm src) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, Sited prm sp src f.name rd.names rd.place s pt.phase ed :=
  fun ed mem => (stmtEdges_sitedBy measure ed mem).sited

end Statement

/-! ## The edges of a point -/

section Points

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

/-- A call of a function or of an instance makes no object. -/
theorem names_object {caller : String} {marked : Bool} {e : Tree} {name : String}
    (h : Names prm src caller marked e name) : objectOf prm src e = none := by
  obtain ⟨ck, kids, _, callee⟩ := h
  unfold objectOf
  rw [kids]
  rcases callee with callee | ⟨_, _, callee, _⟩ <;> simp [callee]

/-- Nor has it acts of its own. -/
theorem names_acts {caller : String} {marked : Bool} {e : Tree} {name nm : String} {rd : ActReads σ} {ty : σ.Ty}
    {fuel : Nat} {x : List (Act σ) × String} (h : Names prm src caller marked e name)
    (made : exprActs prm sp src rd ty fuel nm e = some x) : False := by
  obtain ⟨ck, kids, _, callee⟩ := h
  unfold exprActs at made
  dsimp only at made
  rw [kids] at made
  rcases callee with callee | ⟨_, _, callee, _⟩ <;> simp [callee] at made

/-- The edges of a stage of a result list start nothing. A call of theirs is the
one the stage's expression is, and where that expression is a call each of them
has it. -/
theorem listEdges_called {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    (measure : rd.measure = measured? prm src) :
    ∀ ed ∈ listEdges prm sp src f pt rd fuel es i second, ed.start = none ∧
      (∀ c, ed.call = some c → ∃ e dc, listedExpr rd.names es i second = some e ∧
        declaredCall? prm sp src f.name e = some dc ∧
          GivenBy prm src (stageNames rd.names pt.pos es i) rd.place sp dc ed.acts c.info) ∧
      ∀ e name, listedExpr rd.names es i second = some e → Names prm src f.name false e name → ed.call ≠ none := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ (rd : ActReads σ), rd.measure = measured? prm src → ∀ e leaves, ∀ ed ∈ value rd e leaves, ed.start = none ∧
      (∀ c, ed.call = some c → ∃ dc, declaredCall? prm sp src f.name e = some dc ∧
        GivenBy prm src rd.names rd.place sp dc ed.acts c.info) ∧
      ∀ name, Names prm src f.name false e name → ed.call ≠ none := by
    intro rd measure e leaves ed mem
    simp only [value] at mem
    split at mem
    · rename_i called
      split at mem
      · rename_i given
        unfold mkEdge at mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        refine ⟨rfl, fun c is => ?_, fun _ _ => Option.some_ne_none _⟩
        cases is
        exact ⟨_, called, given_of measure (declared_of called) given⟩
      · cases mem
    · rename_i object
      split at mem
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        obtain ⟨one, two⟩ := quiet_mk x hx
        refine ⟨two, fun c is => ?_, fun name named => ?_⟩
        · rw [show x.call = none from one] at is
          cases is
        · rw [names_object named] at object
          cases object
      · cases mem
    · cases mem
    · split at mem
      · rename_i made
        obtain ⟨one, two⟩ := quiet_mk ed mem
        refine ⟨two, fun c is => ?_, fun name named => (names_acts named made).elim⟩
        rw [one] at is
        cases is
      · cases mem
  split
  · exact fun _ mem => by cases mem
  · rename_i e there
    split
    · rename_i whole
      have listed : listedExpr rd.names es i second = some e := by
        simp only [listedExpr, there, Option.bind_some, whole]
      have scope : stageNames rd.names pt.pos es i = rd.names := by
        simp only [stageNames, there, Option.bind_some, whole]
      intro ed mem
      obtain ⟨start, call, has⟩ := hValue _ measure _ _ ed mem
      refine ⟨start, fun c is => ?_, fun e' name listed' named => ?_⟩
      · obtain ⟨dc, called, given⟩ := call c is
        exact ⟨e, dc, listed, called, by rw [scope]; exact given⟩
      · obtain rfl := Option.some.inj (listed.symm.trans listed')
        exact has name named
    · rename_i m whole
      split
      · rename_i second_
        have listed : listedExpr rd.names es i second = some ((rowExprs m.stmt).headD e) := by
          simp only [listedExpr, there, Option.bind_some, whole, second_, ↓reduceIte]
        have scope : stageNames rd.names pt.pos es i = m.names pt.pos ++ rd.names := by
          simp only [stageNames, there, Option.bind_some, whole]
        intro ed mem
        obtain ⟨start, call, has⟩ := hValue _ (by exact measure) _ _ ed mem
        refine ⟨start, fun c is => ?_, fun e' name listed' named => ?_⟩
        · obtain ⟨dc, called, given⟩ := call c is
          exact ⟨_, dc, listed, called, by rw [scope]; exact given⟩
        · obtain rfl := Option.some.inj (listed.symm.trans listed')
          exact has name named
      · rename_i first_
        have listed : listedExpr rd.names es i second = none := by
          simp only [listedExpr, there, Option.bind_some, whole, first_, Bool.false_eq_true, ↓reduceIte]
        split
        · intro ed mem
          obtain ⟨one, two⟩ := quiet_mk ed mem
          refine ⟨two, fun c is => ?_, fun e' name listed' _ => ?_⟩
          · rw [one] at is
            cases is
          · rw [listed] at listed'
            cases listed'
        · exact fun _ mem => by cases mem

/-- The statement whose first row a point's row is, where it makes a call: the
statement at the position, or the one its second row carries out where it
moves a part. -/
def Rowed (f : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  pt.phase = 0 ∧ partMove? (scopeAt f pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    pt.phase = afterPartMove ∧ ∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ s = m.stmt

/-- The names in scope there. -/
def rowNames (f : SourceFn) (pos : SPos) (s0 : Tree) : List (String × String) :=
  match partMove? (scopeAt f pos) s0.stmt with
  | none => scopeAt f pos
  | some m => m.names pos ++ scopeAt f pos

theorem rowNames_whole {f : SourceFn} {pos : SPos} {s0 : Tree} (h : partMove? (scopeAt f pos) s0.stmt = none) :
    rowNames f pos s0 = scopeAt f pos := by
  simp only [rowNames, h]

theorem rowNames_moved {f : SourceFn} {pos : SPos} {s0 : Tree} {m : PartMove}
    (h : partMove? (scopeAt f pos) s0.stmt = some m) : rowNames f pos s0 = m.names pos ++ scopeAt f pos := by
  simp only [rowNames, h]

/-- An edge with a call or a start is of the row that evaluates its arguments, a
stage of a result list among them, but for the join that binds a start's
result. -/
theorem symEdges_sited {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) {ed : SymEdge σ}
    (h : ed ∈ symEdgesOf prm sp src f pt) (has : ed.call ≠ none ∨ ed.start ≠ none) :
    (pt.phase = 5 ∧ ed.start = none ∧ ed.acts = []) ∨ (listStage? prm src f.name s0.stmt pt.phase = none ∧
      ∃ s, Rowed f pt s0 s ∧ ∃ x : SymEdge σ,
        Sited prm sp src f.name (rowNames f pt.pos s0) (referentPlaceAt f pt.pos) s 0 x ∧ x.start = ed.start ∧
        x.call.map (·.info) = ed.call.map (·.info) ∧ (ed.call ≠ none → x.acts = ed.acts)) ∨
      ∃ es i second, listStage? prm src f.name s0.stmt pt.phase = some (es, i, second) := by
  have off : ∀ {names : List (String × String)} {place : String → Option ReferentPlace} {s : Tree} {ph : Nat}
      {x : SymEdge σ},
      Sited prm sp src f.name names place s ph x → (x.call ≠ none ∨ x.start ≠ none) →
      ph = 0 ∨ ph = 5 ∧ x.start = none ∧ x.acts = [] := by
    intro names place s ph x sited has
    cases started : x.start with
    | some y => exact .inl (sited.2 y.1 y.2 started).1
    | none =>
      rcases has with has | has
      · cases called : x.call with
        | none => exact absurd called has
        | some c => exact (sited.1 c called).elim (fun h => .inr ⟨h.1, rfl, h.2⟩) fun h => .inl h.1
      · exact absurd started has
  unfold symEdgesOf at h
  simp only [stands] at h
  cases stage : listStage? prm src f.name s0.stmt pt.phase with
  | some x => exact .inr (.inr ⟨_, _, _, rfl⟩)
  | none =>
    simp only [stage] at h
    cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
    | none =>
      simp only [moved] at h
      have sited := stmtEdges_sited (by exact rfl) ed h
      rcases off sited has with zero | five
      · rw [zero] at sited
        exact .inr (.inl ⟨rfl, _, .inl ⟨zero, moved, rfl⟩, ed, by rw [rowNames_whole moved]; exact sited, rfl, rfl,
          fun _ => rfl⟩)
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
          have sited := stmtEdges_sited (by exact rfl) x hx
          refine .inr (.inl ⟨rfl, _, .inr ⟨by simpa using eleven, m, moved, rfl⟩, x,
            by rw [rowNames_moved moved]; exact sited, ?_⟩)
          subst eq
          cases called : x.call with
          | none => exact ⟨rfl, rfl, fun h => absurd rfl h⟩
          | some c => exact ⟨rfl, rfl, fun _ => rfl⟩
        · have sited := stmtEdges_sited (by exact rfl) ed h
          rcases off sited has with zero | five
          · exact absurd (by simpa using zero) notZero
          · exact .inl five

/-- The edges of a point at a stage of a result list are the stage's. -/
theorem symEdges_stage {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) {es : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? prm src f.name s0.stmt pt.phase = some (es, i, second)) {ed : SymEdge σ}
    (h : ed ∈ symEdgesOf prm sp src f pt) : ed.start = none ∧
      (∀ c, ed.call = some c → ∃ e dc, listedExpr (scopeAt f pt.pos) es i second = some e ∧
        declaredCall? prm sp src f.name e = some dc ∧
          GivenBy prm src (stageNames (scopeAt f pt.pos) pt.pos es i) (referentPlaceAt f pt.pos) sp dc ed.acts c.info) ∧
      ∀ e name, listedExpr (scopeAt f pt.pos) es i second = some e → Names prm src f.name false e name →
        ed.call ≠ none := by
  unfold symEdgesOf at h
  simp only [stands, stage] at h
  exact listEdges_called (by exact rfl) ed h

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
