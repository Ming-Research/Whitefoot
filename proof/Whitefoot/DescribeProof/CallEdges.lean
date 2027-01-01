module

public import Whitefoot.DescribeProof.MovedRows
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.RangeSources
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.RowActsStatements.Common

/-!
# The edges that carry a call (part L8, #1992)

The symbolic code gives what a call is given at a continuation of its table or
in its list of starts. Each such entry is an edge's of the point it names
(`continuation_edge`, `start_edge`), and `symEdgesOf` gives a call or a start
only on the edges of the row that evaluates its arguments, a stage of a result
list among them, or of the join of a start (`symEdges_sited`). What the call is
given is the declaration's of the function or the instance it names (`Given`).
-/

@[expose] public section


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

/-- The walks of a point read measures by the table's parameters. -/
theorem rowReads_measure {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
    {s : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (h : (s, rd, fuel, q, written) ∈ rowReads prm sp src f pt) : rd.measure = measured? prm src := by
  unfold rowReads at h
  split at h
  · cases h
  · dsimp only at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_cons.1 h with h | h
      · cases h
        rfl
      · obtain ⟨_, _, h⟩ := List.mem_map.1 h
        cases h
        rfl
    · split at h
      · cases List.mem_singleton.1 h
        rfl
      · cases h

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

/-- The edge's acts `acts` evaluate, by the reading `rd`, the arguments of the
call `dc` of the statement `s`, which is given `info`: each argument as an
atom, but of an in-place update the target as the read of the value the update
replaces [OP-12]. -/
def ReadBy (prm : RowParams) (src : Source) (caller : String) (rd : ActReads σ) (fuel : Nat) (s : Tree) (dc : DeclaredCall σ)
    (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  (s.prod = "set_stmt" → updatedBy? prm src caller s = none) ∧
      (∃ nm result site, callInfoOf rd fuel dc nm result site = some (acts, info)) ∨
    ∃ u nm result site ver write, s.prod = "set_stmt" ∧ updatedBy? prm src caller s = some u ∧
      updateActs rd fuel dc u.1 u.2 nm result site ver = some (acts, info, write) ∧
      ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y

theorem ReadBy.given {prm : RowParams} {src : Source} {caller : String} {sp : SourceStateParams σ} {rd : ActReads σ} {fuel : Nat}
    {s : Tree} {dc : DeclaredCall σ} {acts : List (Act σ)} {info : CallInfo σ}
    (h : ReadBy prm src caller rd fuel s dc acts info) (measure : rd.measure = measured? prm src)
    (making : Making prm sp src caller s dc) : GivenBy prm src rd.names rd.place sp dc acts info := by
  obtain ⟨e, at_, made⟩ := making
  rcases h with ⟨_, _, _, _, read⟩ | ⟨⟨param, place⟩, _, _, _, _, _, kind, updated, read, _⟩
  · exact given_of measure (declared_of made) read
  · have expr : s.kids.find? (·.prod == "expr") = some e := by
      cases at_ with
      | tested _ expr => exact expr
      | assigned _ expr => exact expr
      | given _ expr => exact expr
      | tuple other | value other | bound other | passed other | alone other | returned other =>
        exact absurd (kind.symm.trans other) (by decide)
    exact given_update measure (declared_of made) (updated_first expr made updated) read

/-- `Making` for a call that updates no place where it stands [OP-12]. -/
def Placing (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (dc : DeclaredCall σ) : Prop :=
  Making prm sp src caller s dc ∧ (s.prod = "set_stmt" → updatedBy? prm src caller s = none)

/-- What an edge of the statement `s` says of a call: only the statement's own
row has a call or a start, but for the join that binds a start's result, and
the edge evaluates the arguments by the reading `rd`. -/
def Sited (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (rd : ActReads σ) (fuel : Nat) (s : Tree)
    (phase : Nat) (ed : SymEdge σ) : Prop :=
  (∀ c, ed.call = some c → (phase = 5 ∧ ed.acts = []) ∨ phase = 0 ∧
    ∃ dc, Making prm sp src caller s dc ∧ ReadBy prm src caller rd fuel s dc ed.acts c.info) ∧
  ∀ acts info, ed.start = some (acts, info) → phase = 0 ∧ Given sp acts info ∧
    (∃ e launch result site, RowStart s e ∧
      startCall prm sp src caller rd fuel e launch result site = some (acts, info)) ∧
    Starting prm src caller s info.callee

/-- A transfer is evaluated at the initial statement row or after the
join. It contributes an exit and has no physical continuation. After the
logical return only roots leave. -/
def TailSite (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (rd : ActReads σ) (fuel : Nat) (s : Tree) (ed : SymEdge σ) : Prop :=
  s.prod = "return_stmt" ∧ atomicAround f.body pt.pos = none ∧
    pt.phase = (if startsWhole f.body then 16 else 0) ∧ ed.start = none ∧
    ∃ e dc c nm result site, s.kids.filter (·.prod == "expr") = [e] ∧
      declaredTail? prm sp src f e = some dc ∧ ed.call = some c ∧
      callInfoOf rd fuel dc nm result site = some (ed.acts, c.info) ∧ ed.exit.isSome = true ∧
      ∀ x ∈ c.after, ∃ root, x = .leave root

section Statement

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {f : SourceFn} {pt : SourcePt}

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
def Calling (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (rd : ActReads σ) (fuel : Nat) (s : Tree)
    (es : List (SymEdge σ)) : Prop :=
  ∀ ed ∈ es, ed.start = none ∧ ∀ c, ed.call = some c →
    ∃ dc, Making prm sp src caller s dc ∧ ReadBy prm src caller rd fuel s dc ed.acts c.info

variable {s : Tree} {rd : ActReads σ} {fuel : Nat}

theorem calling_nil : Calling prm sp src caller rd fuel s [] := fun _ h => by cases h

theorem Quiet.calling {es : List (SymEdge σ)} (h : Quiet es) : Calling prm sp src caller rd fuel s es := fun ed mem =>
  ⟨(h ed mem).2, fun c is => by rw [(h ed mem).1] at is; cases is⟩

theorem calling_append {es es' : List (SymEdge σ)} (h : Calling prm sp src caller rd fuel s es)
    (h' : Calling prm sp src caller rd fuel s es') :
    Calling prm sp src caller rd fuel s (es ++ es') :=
  fun ed mem => (List.mem_append.1 mem).elim (h ed) (h' ed)

theorem calling_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)}
    (each : ∀ x, Calling prm sp src caller rd fuel s (F x)) :
    Calling prm sp src caller rd fuel s (l.flatMap F) := by
  intro ed mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x ed mem

theorem calling_mk {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {info : CallInfo σ}
    {after : List (Act σ)} {applies : Option String} {owns : List (String × String)}
    (given : ∃ dc, Making prm sp src caller s dc ∧ ReadBy prm src caller rd fuel s dc acts info) :
    Calling prm sp src caller rd fuel s (mkEdge f pt est k q acts (some { info, after, applies }) owns) := by
  intro ed mem
  unfold mkEdge at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  refine ⟨rfl, fun c is => ?_⟩
  cases is
  exact given

theorem Calling.sited {phase : Nat} {es : List (SymEdge σ)} (h : Calling prm sp src caller rd fuel s es) (zero : phase = 0) :
    ∀ ed ∈ es, Sited prm sp src caller rd fuel s phase ed := fun ed mem =>
  ⟨fun c is => .inr ⟨zero, (h ed mem).2 c is⟩, fun _ _ is => (by rw [(h ed mem).1] at is; cases is)⟩

theorem Quiet.sited {phase : Nat} {es : List (SymEdge σ)} (h : Quiet es) :
    ∀ ed ∈ es, Sited prm sp src caller rd fuel s phase ed := fun ed mem =>
  ⟨fun _ is => (by rw [(h ed mem).1] at is; cases is), fun _ _ is => (by rw [(h ed mem).2] at is; cases is)⟩

theorem joining_sited {est : List String} {k : Nat} {q : Option Arrival}
    {call : Option (SymCall σ)} {owns : List (String × String)} {phase : Nat} (five : phase = 5) :
    ∀ ed ∈ mkEdge f pt est k q [] call owns, Sited prm sp src caller rd fuel s phase ed := by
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

/-- A statement of another kind than an assignment updates no place. -/
theorem no_update {k : String} (h : (testKind? s).getD s.prod = k) (other : k ≠ "set_stmt") :
    s.prod = "set_stmt" → updatedBy? prm src caller s = none := by
  intro is
  refine absurd ?_ other
  rw [← h]
  have none_ : testKind? s = none := by
    unfold testKind? valueForm?
    simp [is]
  rw [none_]
  exact is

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
    Placing prm sp src caller s dc := by
  obtain ⟨c, found, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨⟨_, call_tuple kind tuple found, h⟩, no_update kind (by decide)⟩

theorem make_passed (kind : (testKind? s).getD s.prod = "let_stmt") (pass : propagated? s = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Placing prm sp src caller s dc :=
  ⟨⟨e, call_passed kind pass, h⟩, no_update kind (by decide)⟩

theorem make_bound (kind : (testKind? s).getD s.prod = "let_stmt")
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Placing prm sp src caller s dc :=
  ⟨⟨e, call_bound kind found, h⟩, no_update kind (by decide)⟩

theorem make_assigned (kind : (testKind? s).getD s.prod = "set_stmt") (expr : s.kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) (none_ : updatedBy? prm src caller s = none) : Placing prm sp src caller s dc :=
  ⟨⟨e, call_assigned kind expr, h⟩, fun _ => none_⟩

private theorem argument_names (pt : SourcePt) (x y : String)
    (eq : s!"{pt.pos}.{pt.phase} {s!"argument {x}"}" = s!"{pt.pos}.{pt.phase} {s!"argument {y}"}") : x = y := by
  have chars := congrArg String.toList eq
  simp only [String.toList_append, List.append_cancel_left_eq] at chars
  change ("argument " ++ x).toList = ("argument " ++ y).toList at chars
  rw [String.toList_append, String.toList_append, List.append_cancel_left_eq] at chars
  exact String.toList_injective chars

theorem make_update {u : String × Tree} {nm : String → String} {result site ver : String}
    {acts : List (Act σ)} {info : CallInfo σ} {write : Act σ} (kind : (testKind? s).getD s.prod = "set_stmt")
    (expr : s.kids.find? (·.prod == "expr") = some e) (h : declaredCall? prm sp src caller e = some dc)
    (is : updatedBy? prm src caller s = some u)
    (given : updateActs rd fuel dc u.1 u.2 nm result site ver = some (acts, info, write))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y) :
    ∃ dc, Making prm sp src caller s dc ∧ ReadBy prm src caller rd fuel s dc acts info :=
  ⟨dc, ⟨e, call_assigned kind expr, h⟩, .inr ⟨u, nm, result, site, ver, write,
    (kind_of kind (by decide) (by decide)).1, is, given, names⟩⟩

theorem make_given (kind : (testKind? s).getD s.prod = "give_stmt") (expr : s.kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Placing prm sp src caller s dc :=
  ⟨⟨e, call_given kind expr, h⟩, no_update kind (by decide)⟩

theorem make_alone {c : Tree} {rest : List Tree} (kind : (testKind? s).getD s.prod = "expr_stmt")
    (kids : s.kids = c :: rest) (h : declaredCall? prm sp src caller (.node "expr" [c]) = some dc) : Placing prm sp src caller s dc :=
  ⟨⟨_, call_alone kind kids, h⟩, no_update kind (by decide)⟩

theorem make_returned (kind : (testKind? s).getD s.prod = "return_stmt")
    (exprs : s.kids.filter (·.prod == "expr") = [e]) (h : declaredCall? prm sp src caller e = some dc) :
    Placing prm sp src caller s dc :=
  ⟨⟨e, call_returned kind exprs, h⟩, no_update kind (by decide)⟩

theorem make_tested {k : String} (kind : (testKind? s).getD s.prod = k) (test : k = "if_stmt" ∨ k = "match_stmt")
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e)
    (h : declaredCall? prm sp src caller e = some dc) : Placing prm sp src caller s dc :=
  ⟨⟨e, call_tested kind test expr, h⟩, no_update kind (by rcases test with rfl | rfl <;> decide)⟩

end Making

/-- Close `Placing` from the facts the edges' dispatch leaves. -/
scoped macro "call_placed" : tactic => `(tactic| first
  | exact make_tuple (by assumption) (by assumption) (by assumption)
  | exact make_passed (by assumption) (by assumption) (by assumption)
  | exact make_bound (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
  | exact make_assigned (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
      (by assumption)
  | exact make_given (by assumption) (by first | assumption | with_unfolding_all assumption) (by assumption)
  | exact make_alone (by assumption) (by assumption) (by assumption)
  | exact make_returned (by assumption) (by assumption) (by assumption)
  | exact make_tested (by assumption) (by decide) (by first | assumption | with_unfolding_all assumption)
      (by assumption))

/-- A start that a binding or an expression statement stands for. -/
theorem started_sited {s e : Tree} {phase : Nat} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ} (measure : rd.measure = measured? prm src)
    (zero : phase = 0) (at_ : RowStart s e)
    (form : s.prod = "let_stmt" → valueForm? s = none ∧ propagated? s = none ∧
      (formOf s).any (·.2 == "tuple") = false)
    (made : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) {es : List (SymEdge σ)}
    (quiet : Quiet es) :
    ∀ ed ∈ es.map (fun x : SymEdge σ => { x with start := some (acts, info) }),
      Sited prm sp src caller rd fuel s phase ed := by
  intro ed mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  refine ⟨fun _ is => (by rw [show x.call = none from (quiet x hx).1] at is; cases is), fun _ _ is => ?_⟩
  cases is
  have whole := made
  unfold startCall at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨⟨callee, as⟩, call, d, declared, ⟨_, _⟩, given, _, _, eq⟩ := made
  cases eq
  have made := given_of (dc := { callee, decl := d, args := as, way := .body }) measure declared given
  refine ⟨zero, ⟨_, _, _, _, _, made⟩, ⟨e, launch, result, site, at_, whole⟩, form,
    e, as, at_, call.trans ?_⟩
  unfold callInfoOf callInfoBy at given
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 given
  cases eq
  rfl

/-- The point at which the guard of an atomic statement makes its call. -/
def AtGuard (pt : SourcePt) (s : Tree) : Prop := pt.phase = guardCallPhase ∧ s.prod = "atomic_stmt"

instance (pt : SourcePt) (s : Tree) : Decidable (AtGuard pt s) := inferInstanceAs (Decidable (_ ∧ _))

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
theorem stmtEdges_later {s : Tree} (some_ : stmtEdges prm sp src f pt s rd fuel ≠ []) :
    pt.phase = 0 ∨ pt.phase = 16 ∨ laterAt s.prod pt.phase = true ∨ AtGuard pt s := by
  refine Classical.byContradiction fun other => some_ ?_
  have notZero : pt.phase ≠ 0 := fun h => other (.inl h)
  have notJoined : pt.phase ≠ 16 := fun h => other (.inr (.inl h))
  have early : laterAt s.prod pt.phase ≠ true := fun h => other (.inr (.inr (.inl h)))
  have noGuard : pt.phase = 2 → (testKind? s).getD s.prod = "atomic_stmt" → False := fun phase kind =>
    other (.inr (.inr (.inr ⟨phase, (kind_of kind (by decide) (by decide)).1⟩)))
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
    | exact absurd (by assumption) notJoined
    | exact (noGuard (by assumption) (by assumption)).elim
    | exact absurd (later_any (by assumption) fun _ => rfl) early
    | exact absurd (later_kind (by assumption) (by assumption) (by decide) (by decide) (by decide)) early

set_option maxHeartbeats 4000000 in
/-- At the phase past the join of its function's calls, only a return has an
edge: one outside an atomic statement whose sole expression is a self-tail
transfer. -/
theorem stmtEdges_transfer {s : Tree} (joined : pt.phase = 16) (some_ : stmtEdges prm sp src f pt s rd fuel ≠ []) :
    s.prod = "return_stmt" ∧ atomicAround f.body pt.pos = none ∧ startsWhole f.body = true ∧
      ∃ e dc, s.kids.filter (·.prod == "expr") = [e] ∧ declaredTail? prm sp src f e = some dc := by
  refine Classical.byContradiction fun other => some_ ?_
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [joined]; decide)]
  split
  all_goals first
    | rfl
    | (exfalso
       omega)
    | (split
       · split
         · split
           · exfalso
             obtain ⟨starts, outside⟩ := Bool.and_eq_true_iff.mp
               (show (startsWhole f.body && (atomicAround f.body pt.pos).isNone) = true by assumption)
             exact other ⟨(kind_of (k := "return_stmt") (by assumption) (by decide) (by decide)).1,
               Option.isNone_iff_eq_none.mp outside, starts, _, _, by assumption, by assumption⟩
           · rfl
         · rfl
       · rfl)

/-- A transfer at its first row has no release. -/
theorem held_none : ∀ x ∈ ([] : List (Act σ)), ∃ root, x = .leave root := fun _ mem => by cases mem

/-- The releases before a joined transfer are roots leaving. -/
theorem held_leaves (f : SourceFn) (pos : SPos) :
    ∀ x ∈ heldAtTransfer (σ := σ) f pos, ∃ root, x = .leave root := by
  intro x mem
  unfold heldAtTransfer at mem
  obtain ⟨⟨_, root⟩, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨root, rfl⟩

set_option maxHeartbeats 16000000 in
/-- A statement's edges carry a call or a start only as `Sited` says, but at the
call of an atomic statement's guard (`stmtEdges_guard`). -/
theorem stmtEdges_sited {s : Tree} (measure : rd.measure = measured? prm src) (off : ¬ AtGuard pt s) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel,
      Sited prm sp src f.name rd fuel s pt.phase ed ∨ TailSite prm sp src f pt rd fuel s ed := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), Sited prm sp src f.name rd fuel s pt.phase ed := fun _ h => by cases h
  have hEdge : ∀ (k : Nat) q acts owns, Quiet (edge k q acts none owns) := fun _ _ _ _ => quiet_mk
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, Placing prm sp src f.name s dc →
      Calling prm sp src f.name rd fuel s (callEdgeWith est k q dc after) := by
    intro est k q dc after ⟨making_, plain⟩
    simp only [callEdgeWith]
    split
    · exact calling_mk ⟨dc, making_, .inl ⟨plain, nm, _, _, by assumption⟩⟩
    · exact calling_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, Placing prm sp src f.name s dc →
      Calling prm sp src f.name rd fuel s (callEdge k q dc after) := fun k q dc after => hWith [] k q dc after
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
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, Placing prm sp src f.name s dc →
      Calling prm sp src f.name rd fuel s (returningCall k dc after) := by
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
        exact ⟨dc, making_.1, .inl ⟨making_.2, nm, _, _, given⟩⟩
      · exact calling_nil
    · refine calling_flat ?_
      rintro ⟨_, _⟩
      exact hCall _ _ _ _ making_
  have ordinary : ∀ {es : List (SymEdge σ)},
      (∀ ed ∈ es, Sited prm sp src f.name rd fuel s pt.phase ed) →
      ∀ ed ∈ es, Sited prm sp src f.name rd fuel s pt.phase ed ∨ TailSite prm sp src f pt rd fuel s ed :=
    fun h ed mem => .inl (h ed mem)
  have transfer : ∀ {e dc} after, (∀ x ∈ after, ∃ root, x = Act.leave (σ := σ) root) →
      (testKind? s).getD s.prod = "return_stmt" →
      s.kids.filter (·.prod == "expr") = [e] → declaredTail? prm sp src f e = some dc →
      atomicAround f.body pt.pos = none → pt.phase = (if startsWhole f.body then 16 else 0) →
      ∀ ed ∈ returningCall 0 dc after,
        Sited prm sp src f.name rd fuel s pt.phase ed ∨ TailSite prm sp src f pt rd fuel s ed := by
    intro e dc after leaves kind sole made outside phase ed mem
    have ends : dc.endsRow = true := declared_tail_ends made
    simp only [returningCall, ends, Bool.true_or, ↓reduceIte] at mem
    split at mem
    · rename_i read
      simp only [ending] at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨(kind_of kind (by decide) (by decide)).1, outside, phase, rfl,
        e, dc, _, nm, _, _, sole, made, rfl, read, rfl, leaves⟩
    · cases mem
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
        ∀ ed ∈ startEdge q e, Sited prm sp src f.name rd fuel s pt.phase ed := by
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
      ∀ ed ∈ edge k q [] call owns, Sited prm sp src f.name rd fuel s pt.phase ed := fun _ _ _ _ five => joining_sited five
  have distinct : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y :=
    argument_names pt
  have noGuard : pt.phase = 2 → (testKind? s).getD s.prod = "atomic_stmt" → False := fun phase kind =>
    off ⟨phase, (kind_of kind (by decide) (by decide)).1⟩
  have hUpdate : ∀ (k : Nat) q acts (info : CallInfo σ) after owns,
      (∃ dc, Making prm sp src f.name s dc ∧ ReadBy prm src f.name rd fuel s dc acts info) →
        Calling prm sp src f.name rd fuel s (edge k q acts (some { info, after }) owns) :=
    fun _ _ _ _ _ _ given => calling_mk given
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact ordinary (hEdge _ _ _ _).sited
  rw [ite_eq_right leaving]
  clear leaving
  split
  all_goals
    with_reducible repeat' first
      | exact (noGuard (by assumption) (by assumption)).elim
      | (apply ordinary
         first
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
         | exact (hCall _ _ _ _ (by call_placed)).sited (by assumption)
         | exact (hReturningCall _ _ _ (by call_placed)).sited (by assumption)
         | exact (calling_append (hCall _ _ _ _ (by call_placed)) (hReturningCall _ _ _ (by call_placed))).sited (by assumption)
         | exact (calling_append (hCall _ _ _ _ (by call_placed)) (hCall _ _ _ _ (by call_placed))).sited (by assumption)
         | (refine Calling.sited (calling_flat ?_) (by assumption)
            rintro ⟨⟨_, _⟩, _⟩
            exact hWith _ _ _ _ _ (by call_placed))
         | exact (hUpdate _ _ _ _ _ _ (make_update (nm := nm) (by assumption)
             (by first | assumption | with_unfolding_all assumption) (by assumption) (by assumption)
             (by assumption) distinct)).sited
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
              ⟨no_value kind.2, pass, Bool.eq_false_iff.2 (by assumption)⟩))
      | (have both : (startsWhole f.body && (atomicAround f.body pt.pos).isNone) = true := by assumption
         obtain ⟨join, outside⟩ := Bool.and_eq_true_iff.mp both
         exact transfer _ (by first | exact held_none | exact held_leaves _ _)
             (by assumption) (by assumption) (by assumption)
           (Option.isNone_iff_eq_none.mp outside) (by rw [ite_eq_left join]; assumption))
      | exact transfer _ (by first | exact held_none | exact held_leaves _ _)
             (by assumption) (by assumption) (by assumption)
          (Option.not_isSome_iff_eq_none.mp (by assumption)) (by rw [ite_eq_right (by assumption)]; assumption)
      | split
      | (dsimp only)

theorem early2 : (leavePhase 0 ≤ 2) = False := eq_false (by decide)

/-- At the call of an atomic statement's guard the edges carry that call, its
arguments read in the scope of the statement's block. -/
theorem stmtEdges_guard {s : Tree} (at_ : AtGuard pt s) {ed : SymEdge σ}
    (mem : ed ∈ stmtEdges prm sp src f pt s rd fuel) :
    ∃ g dc nm result site info, guardCall? prm src f.name s = some g ∧ declaredCall? prm sp src f.name g = some dc ∧
      callInfoOf (guardCallReads (prm.storage src) sp f pt.pos s rd) fuel dc nm result site = some (ed.acts, info) ∧
      ed.call.map (·.info) = some info ∧ ed.start = none ∧ ed.exit = none := by
  obtain ⟨phase, is⟩ := at_
  have phase : pt.phase = 2 := phase
  have test : testKind? s = none := by simp [testKind?, valueForm?, is]
  simp only [stmtEdges, phase, early2, test, is, Option.getD_none, ↓reduceIte] at mem
  split at mem
  · rename_i dc bound
    obtain ⟨g, call, declared⟩ := Option.bind_eq_some_iff.1 bound
    split at mem
    · rename_i acts info read
      unfold mkEdge at mem
      obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨g, dc, _, _, _, info, call, declared, read, rfl, rfl, rfl⟩
    · cases mem
  · cases mem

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

/-- The names of `rd` are those the point's row reads its statement's trees by:
the scope's, and before them those of the values a part move holds. `written`
gives the tree the source wrote for one of these trees. -/
def NamedAt (f : SourceFn) (pt : SourcePt) (s0 : Tree) (rd : ActReads σ) (written : Tree → Tree) : Prop :=
  partMove? (scopeAt f pt.pos) s0.stmt = none ∧ rd.names = scopeAt f pt.pos ∧ written = id ∨
    ∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ rd.names = m.names pt.pos ++ scopeAt f pt.pos ∧
      written = m.written

theorem NamedAt.names {s0 : Tree} {rd : ActReads σ} {written : Tree → Tree} (h : NamedAt f pt s0 rd written) :
    rd.names = rowNames f pt.pos s0 := by
  rcases h with ⟨none_, names, _⟩ | ⟨m, some_, names, _⟩
  · rw [names, rowNames_whole none_]
  · rw [names, rowNames_moved some_]

/-- A join can separate the statement's rewrite from the row that evaluates
its operands. The rewrite still uses the original part move. -/
def Rewritten (fn : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  partMove? (scopeAt fn pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    ∃ m, partMove? (scopeAt fn pt.pos) s0.stmt = some m ∧ s = m.stmt

/-- An edge at the call of a guard has the guard its statement calls. -/
theorem symEdges_guard {s0 : Tree} {ed : SymEdge σ} (stands : stmtAt f.body pt.pos = some s0) (guard : AtGuard pt s0.stmt)
    (h : ed ∈ symEdgesOf prm sp src f pt) : ∃ g, guardCall? prm src f.name s0.stmt = some g := by
  have kind := guard.2
  have stage : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, kind]
  have whole : partMove? (scopeAt f pt.pos) s0.stmt = none := by
    cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
    | none => rfl
    | some m => exact (partMove_not_atomic moved ((partMove_prod moved).trans kind)).elim
  unfold symEdgesOf at h
  simp only [stands, stage, whole] at h
  obtain ⟨g, _, _, _, _, _, call, _⟩ := stmtEdges_guard guard h
  exact ⟨g, call⟩

theorem rewritten_of_row {s0 s : Tree} (h : Rowed f pt s0 s) (other : pt.phase ≠ guardCallPhase) :
    Rewritten f pt s0 s := by
  rcases h with ⟨_, whole⟩ | ⟨_, moved⟩ | ⟨guard, _⟩
  · exact .inl whole
  · exact .inr moved
  · exact (other guard).elim

/-- The names a point's row reads its call by: those of the statement's trees,
and for the guard of an atomic statement also its bindings. -/
def callNames (f : SourceFn) (pt : SourcePt) (s0 : Tree) : List (String × String) :=
  if AtGuard pt s0.stmt then boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos else rowNames f pt.pos s0

/-- The places the references that row names stand for. -/
def callPlaces (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (s0 : Tree) (r : String) :
    Option ReferentPlace :=
  selectedReferent (prm.storage src) f (if AtGuard pt s0.stmt then pt.pos ++ [0, 0] else pt.pos) r

/-- `NamedAt` at the row of a call, the guard's among them. -/
def CallNamed (f : SourceFn) (pt : SourcePt) (s0 : Tree) (rd : ActReads σ) (written : Tree → Tree) : Prop :=
  ¬ AtGuard pt s0.stmt ∧ NamedAt f pt s0 rd written ∨
    AtGuard pt s0.stmt ∧ rd.names = boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos ∧ written = id

theorem callNames_plain {s0 : Tree} (off : ¬ AtGuard pt s0.stmt) : callNames f pt s0 = rowNames f pt.pos s0 :=
  ite_eq_right off

theorem callNames_guard {s0 : Tree} (at_ : AtGuard pt s0.stmt) :
    callNames f pt s0 = boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos := ite_eq_left at_

theorem CallNamed.names {s0 : Tree} {rd : ActReads σ} {written : Tree → Tree} (h : CallNamed f pt s0 rd written) :
    rd.names = callNames f pt s0 := by
  unfold callNames
  rcases h with ⟨off, named⟩ | ⟨at_, names, _⟩
  · rw [ite_eq_right off]
    exact named.names
  · rw [ite_eq_left at_]
    exact names

theorem callPlaces_plain {prm : RowParams} {src : Source} {s0 : Tree} (off : ¬ AtGuard pt s0.stmt) :
    callPlaces prm src f pt s0 = selectedReferent (prm.storage src) f pt.pos := by
  funext r
  unfold callPlaces
  rw [ite_eq_right off]

theorem rowed_plain {s0 s : Tree} (h : Rowed f pt s0 s) (off : ¬ AtGuard pt s0.stmt) : pt.phase ≠ guardCallPhase := by
  intro guard
  rcases h with ⟨first, _⟩ | ⟨second, _⟩ | ⟨_, kind, _⟩
  · rw [guard] at first
    exact absurd first (by decide)
  · rw [guard] at second
    exact absurd second (by decide)
  · exact off ⟨guard, kind⟩

theorem Rewritten.carries {s0 s : Tree} (h : Rewritten f pt s0 s) :
    SourceStarts.Carries (scopeAt f pt.pos) s0.stmt s := by
  rcases h with ⟨_, rfl⟩ | ⟨m, moved, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨m, moved, rfl⟩

/-- A position has one such rewrite. -/
theorem rewritten_same {q : SourcePt} {s0 s s' : Tree} (pos : q.pos = pt.pos) (h : Rewritten f pt s0 s)
    (h' : Rewritten f q s0 s') : s' = s := by
  unfold Rewritten at h h'
  rw [pos] at h'
  rcases h with ⟨none_, rfl⟩ | ⟨m, some_, rfl⟩ <;> rcases h' with ⟨none_', rfl⟩ | ⟨m', some_', rfl⟩
  · rfl
  · rw [none_] at some_'
    cases some_'
  · rw [some_] at none_'
    cases none_'
  · rw [some_] at some_'
    cases some_'
    rfl

/-- The statement whose operands a transfer's row evaluates: the statement's
first row, or the row past the join of its function's calls. -/
def TransferRow (f : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  (Rowed f pt s0 s ∧ pt.phase ≠ guardCallPhase) ∨ pt.phase = 16 ∧ Rewritten f pt s0 s

theorem TransferRow.rewritten {s0 s : Tree} (h : TransferRow f pt s0 s) : Rewritten f pt s0 s :=
  h.elim (fun first => rewritten_of_row first.1 first.2) And.right

/-- The point is past the join a self-tail transfer waits for, and its
statement is that transfer. -/
def TransferAt (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (s0 : Tree) : Prop :=
  pt.phase = 16 ∧ atomicAround f.body pt.pos = none ∧ startsWhole f.body = true ∧
    ∃ s e as, Rewritten f pt s0 s ∧ s.prod = "return_stmt" ∧ s.kids.filter (·.prod == "expr") = [e] ∧
      tailArgs prm src f e = some as

/-- The actual operand row, retaining the naming and reading of a
rewritten return even when a join intervenes. The edge records an exit, and
after its call only roots leave. -/
def TailEdge (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (s0 : Tree) (ed : SymEdge σ) : Prop :=
  listStage? prm src f.name s0.stmt pt.phase = none ∧
    ∃ s, ∃ rd : ActReads σ, ∃ fuel written, TransferRow f pt s0 s ∧
      rd.place = selectedReferent (prm.storage src) f pt.pos ∧ rd.measure = measured? prm src ∧
      NamedAt f pt s0 rd written ∧
      ((SPt.of pt).phase = pt.phase → (s, rd, fuel, pt.pos, written) ∈ rowReads prm sp src f pt) ∧
      s.prod = "return_stmt" ∧ atomicAround f.body pt.pos = none ∧
      (pt.phase = 16 ↔ startsWhole f.body = true) ∧ ed.start = none ∧
      ∃ e dc c nm result site, s.kids.filter (·.prod == "expr") = [e] ∧
        declaredTail? prm sp src f e = some dc ∧ ed.call = some c ∧
        callInfoOf rd fuel dc nm result site = some (ed.acts, c.info) ∧ ed.exit.isSome = true ∧
        ∀ x ∈ c.after, ∃ root, x = .leave root

/-- An edge with a call or a start is of the row that evaluates its arguments, a
stage of a result list among them, but for the join that binds a start's result,
and evaluates them by what the point's walks read names by (`rowReads`). -/
theorem symEdges_sited {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) {ed : SymEdge σ}
    (h : ed ∈ symEdgesOf prm sp src f pt) (has : ed.call ≠ none ∨ ed.start ≠ none) :
    TailEdge prm sp src f pt s0 ed ∨
    (pt.phase = 5 ∧ ed.start = none ∧ ed.acts = []) ∨ (listStage? prm src f.name s0.stmt pt.phase = none ∧
      ∃ s rd fuel, Rowed f pt s0 s ∧ (rd.place = callPlaces prm src f pt s0 ∧ rd.measure = measured? prm src) ∧
        (∃ written, CallNamed f pt s0 rd written ∧ ((SPt.of pt).phase = pt.phase →
          (s, rd, fuel, evalPos pt, written) ∈ rowReads prm sp src f pt)) ∧
        ∃ x : SymEdge σ, Sited prm sp src f.name rd fuel s 0 x ∧ x.start = ed.start ∧
        x.call.map (·.info) = ed.call.map (·.info) ∧ (ed.call ≠ none → x.acts = ed.acts)) ∨
      ∃ es i second, listStage? prm src f.name s0.stmt pt.phase = some (es, i, second) := by
  by_cases guard : AtGuard pt s0.stmt
  · obtain ⟨phase, kind⟩ := id guard
    have stage : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, kind]
    have whole : partMove? (scopeAt f pt.pos) s0.stmt = none := by
      cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
      | none => rfl
      | some m => exact (partMove_not_atomic moved ((partMove_prod moved).trans kind)).elim
    unfold symEdgesOf at h
    simp only [stands, stage, whole] at h
    obtain ⟨g, dc, nm, result, site, info, call, declared, read, called, noStart, _⟩ := stmtEdges_guard guard h
    obtain ⟨found, expr, _⟩ := guardCall_facts call
    have first : ([g] : List Tree).find? (·.prod == "expr") = some g := by simp [expr]
    refine .inr (.inr (.inl ⟨rfl, guardTest g, guardCallReads (prm.storage src) sp f pt.pos s0.stmt
      { names := scopeAt f pt.pos, referent := referentAt f pt.pos, place := selectedReferent (prm.storage src) f pt.pos,
        litTy := sp.litTy, exprTy := sp.exprTy f pt.pos, measure := measured? prm src, key := prm.key src,
        storage := prm.storage src, fixed := knownReference f }, _, .inr (.inr ⟨phase, kind, g, found, expr, rfl⟩),
      ⟨?_, rfl⟩, ⟨id, .inr ⟨guard, rfl, rfl⟩, fun _ => ?_⟩, ed, ⟨?_, ?_⟩, rfl, rfl, fun _ => rfl⟩))
    · funext r
      unfold callPlaces
      rw [ite_eq_left guard]
      rfl
    · unfold rowReads
      rw [stands, evalPos_guard phase]
      refine List.mem_append_right _ ?_
      simp only [guardRead_call phase kind call, guardedReads_call phase]
      exact List.mem_singleton.2 rfl
    · intro c is
      rw [is] at called
      obtain rfl := Option.some.inj called
      exact .inr ⟨rfl, dc, ⟨g, .tested (.inl rfl) first, declared⟩,
        .inl ⟨fun is => absurd is (by decide), nm, result, site, read⟩⟩
    · intro acts info is
      rw [noStart] at is
      cases is
  by_cases tail : TailEdge prm sp src f pt s0 ed
  · exact .inl tail
  right
  have off : ∀ {rd : ActReads σ} {fuel : Nat} {s : Tree} {ph : Nat} {x : SymEdge σ}, Sited prm sp src f.name rd fuel s ph x →
      (x.call ≠ none ∨ x.start ≠ none) →
      ph = 0 ∨ ph = 5 ∧ x.start = none ∧ x.acts = [] := by
    intro rd fuel s ph x sited has
    cases started : x.start with
    | some y => exact .inl (sited.2 y.1 y.2 started).1
    | none =>
      rcases has with has | has
      · cases called : x.call with
        | none => exact absurd called has
        | some c => exact (sited.1 c called).elim (fun h => .inr ⟨h.1, rfl, h.2⟩) fun h => .inl h.1
      · exact absurd started has
  have give : ∀ {s : Tree} {rd : ActReads σ} {fuel : Nat} {x : SymEdge σ} {written : Tree → Tree},
      Sited prm sp src f.name rd fuel s 0 x → Rowed f pt s0 s →
      rd.place = selectedReferent (prm.storage src) f pt.pos ∧ rd.measure = measured? prm src → NamedAt f pt s0 rd written →
      ((SPt.of pt).phase = pt.phase → (s, rd, fuel, pt.pos, written) ∈ rowReads prm sp src f pt) →
      x.start = ed.start ∧ x.call.map (·.info) = ed.call.map (·.info) ∧ (ed.call ≠ none → x.acts = ed.acts) →
      ∃ s rd fuel, Rowed f pt s0 s ∧ (rd.place = callPlaces prm src f pt s0 ∧ rd.measure = measured? prm src) ∧
        (∃ written, CallNamed f pt s0 rd written ∧ ((SPt.of pt).phase = pt.phase →
          (s, rd, fuel, evalPos pt, written) ∈ rowReads prm sp src f pt)) ∧
        ∃ x : SymEdge σ, Sited prm sp src f.name rd fuel s 0 x ∧ x.start = ed.start ∧
        x.call.map (·.info) = ed.call.map (·.info) ∧ (ed.call ≠ none → x.acts = ed.acts) :=
    fun sited rowed read named listed same => ⟨_, _, _, rowed, by rw [callPlaces_plain guard]; exact read,
      ⟨_, .inl ⟨guard, named⟩, by rw [evalPos_plain (rowed_plain rowed guard)]; exact listed⟩, _, sited, same⟩
  unfold symEdgesOf at h
  simp only [stands] at h
  cases stage : listStage? prm src f.name s0.stmt pt.phase with
  | some x => exact .inr (.inr ⟨_, _, _, rfl⟩)
  | none =>
    simp only [stage] at h
    cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
    | none =>
      simp only [moved] at h
      have sited := (stmtEdges_sited (by exact rfl) guard ed h).resolve_right (by
        rintro ⟨kind, outside, phase, quiet, e, dc, c, nm, result, site, sole, made, call, read, exit, leaves⟩
        apply tail
        refine ⟨stage, s0.stmt, _, _, id, ?_, rfl, rfl, .inl ⟨moved, rfl, rfl⟩, ?_,
          kind, outside, ?_, quiet, e, dc, c, nm, result, site, sole, made, call, read, exit, leaves⟩
        · split at phase
          · exact .inr ⟨phase, .inl ⟨moved, rfl⟩⟩
          · exact .inl ⟨.inl ⟨phase, moved, rfl⟩, by rw [phase]; decide⟩
        · intro _
          unfold rowReads
          rw [stands]
          exact List.mem_append_left _ List.mem_cons_self
        · cases join : startsWhole f.body <;> simp [phase, join])
      rcases off sited has with zero | five
      · rw [zero] at sited
        refine .inr (.inl ⟨rfl, give sited (.inl ⟨zero, moved, rfl⟩) ⟨rfl, rfl⟩ (.inl ⟨moved, rfl, rfl⟩) (fun _ => ?_)
          ⟨rfl, rfl, fun _ => rfl⟩⟩)
        unfold rowReads
        rw [stands]
        exact List.mem_append_left _ List.mem_cons_self
      · exact .inl five
    | some m =>
      have whole : ∀ q : SourcePt, ¬ AtGuard q m.stmt := fun _ at_ => partMove_not_atomic moved at_.2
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
          have sited := (stmtEdges_sited (by exact rfl) (whole _) x hx).resolve_right (by
            rintro ⟨kind, outside, phase, quiet, e, dc, c, nm, result, site, sole, made, call, read, exit, leaves⟩
            have join : startsWhole f.body = false := by
              cases join : startsWhole f.body
              · rfl
              · simp [join] at phase
            apply tail
            subst ed
            simp only [call]
            refine ⟨stage, m.stmt, _, _, m.written,
              .inl ⟨.inr (.inl ⟨eq_of_beq eleven, m, moved, rfl⟩), by rw [eq_of_beq eleven]; decide⟩,
              rfl, rfl, .inr ⟨m, moved, rfl, rfl⟩,
              ?_, kind, outside, ?_, quiet, e, dc, _, nm, result, site, sole, made, rfl, read, exit, ?_⟩
            · intro actual
              unfold rowReads
              rw [stands]
              refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩))
              unfold heldMoves
              rw [actual, stands]
              simp only [stage, moved]
              exact List.mem_singleton.2 rfl
            · simp [join, eq_of_beq eleven, afterPartMove]
            · intro y mem
              rcases List.mem_append.1 mem with mem | mem
              · exact leaves y mem
              · obtain ⟨z, _, rfl⟩ := List.mem_map.1 mem
                exact ⟨_, rfl⟩)
          refine .inr (.inl ⟨rfl, give sited (.inr (.inl ⟨by simpa using eleven, m, moved, rfl⟩)) ⟨rfl, rfl⟩
            (.inr ⟨m, moved, rfl, rfl⟩) (fun phase => ?_) ?_⟩)
          · unfold rowReads
            rw [stands]
            refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩))
            unfold heldMoves
            rw [phase, stands]
            simp only [stage, moved]
            exact List.mem_singleton.2 rfl
          subst eq
          cases called : x.call with
          | none => exact ⟨rfl, rfl, fun h => absurd rfl h⟩
          | some c => exact ⟨rfl, rfl, fun _ => rfl⟩
        · have sited := (stmtEdges_sited (by exact rfl) (whole _) ed h).resolve_right (by
            rintro ⟨kind, outside, phase, quiet, e, dc, c, nm, result, site, sole, made, call, read, exit, leaves⟩
            split at phase
            · rename_i join
              apply tail
              refine ⟨stage, m.stmt, _, _, m.written, .inr ⟨phase, .inr ⟨m, moved, rfl⟩⟩,
                rfl, rfl, .inr ⟨m, moved, rfl, rfl⟩,
                ?_, kind, outside, by simp [phase, join], quiet, e, dc, c, nm, result, site, sole, made, call, read, exit, leaves⟩
              intro actual
              unfold rowReads
              rw [stands]
              refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩))
              unfold heldMoves
              rw [actual, stands]
              simp only [stage, moved]
              exact List.mem_singleton.2 rfl
            · exact notZero (by simp [phase]))
          rcases off sited has with zero | five
          · exact absurd (by simpa using zero) notZero
          · exact .inl five

/-- The edges of a point at a stage of a result list are the stage's. -/
theorem symEdges_stage {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) {es : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? prm src f.name s0.stmt pt.phase = some (es, i, second)) {ed : SymEdge σ}
    (h : ed ∈ symEdgesOf prm sp src f pt) : ed.start = none ∧
      (∀ c, ed.call = some c → ∃ e dc, listedExpr (scopeAt f pt.pos) es i second = some e ∧
        declaredCall? prm sp src f.name e = some dc ∧
          GivenBy prm src (stageNames (scopeAt f pt.pos) pt.pos es i) (selectedReferent (prm.storage src) f pt.pos) sp dc ed.acts c.info) ∧
      ∀ e name, listedExpr (scopeAt f pt.pos) es i second = some e → Names prm src f.name false e name →
        ed.call ≠ none := by
  unfold symEdgesOf at h
  simp only [stands, stage] at h
  exact listEdges_called (by exact rfl) ed h

/-- A point with an edge is at its statement's first row, at the row of a
transfer past its join, at the row after a part's owner ended, at a phase the statement goes on at, at the call of an
atomic statement's guard, or at a stage of a result list. -/
theorem symEdges_later {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (some_ : symEdgesOf prm sp src f pt ≠ [])
    (stage : listStage? prm src f.name s0.stmt pt.phase = none) :
    (pt.phase = 0 ∨ TransferAt prm src f pt s0) ∨ laterAt s0.stmt.prod pt.phase = true ∨
      pt.phase = afterPartMove ∧ (partMove? (scopeAt f pt.pos) s0.stmt).isSome = true ∨ AtGuard pt s0.stmt := by
  unfold symEdgesOf at some_
  simp only [stands, stage] at some_
  have transfer : ∀ {s : Tree} {rd : ActReads σ} {fuel : Nat}, Rewritten f pt s0 s → pt.phase = 16 →
      stmtEdges prm sp src f pt s rd fuel ≠ [] → TransferAt prm src f pt s0 := by
    intro s rd fuel rewritten joined some_
    obtain ⟨kind, outside, starts, e, dc, sole, made⟩ := stmtEdges_transfer joined some_
    exact ⟨joined, outside, starts, s, e, _, rewritten, kind, sole, (declared_tail made).2.2.2⟩
  cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
  | none =>
    simp only [moved] at some_
    rcases stmtEdges_later some_ with zero | joined | later | guard
    · exact .inl (.inl zero)
    · exact .inl (.inr (transfer (.inl ⟨moved, rfl⟩) joined some_))
    · exact .inr (.inl later)
    · exact .inr (.inr (.inr guard))
  | some m =>
    simp only [moved] at some_
    split at some_
    · exact .inl (.inl (by simpa using ‹(pt.phase == 0) = true›))
    · split at some_
      · exact .inr (.inr (.inl ⟨by simpa using ‹(pt.phase == afterPartMove) = true›, rfl⟩))
      · rcases stmtEdges_later some_ with zero | joined | later | guard
        · exact .inl (.inl zero)
        · exact .inl (.inr (transfer (.inr ⟨m, moved, rfl⟩) joined some_))
        · exact .inr (.inl (partMove_prod moved ▸ later))
        · exact (partMove_not_atomic moved guard.2).elim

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

/-- Each continuation act comes from the same call as the arguments. Exit
continuations are empty and a live chain may defer releases. -/
theorem table_call_after {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {x : SPt × Into σ SPt} (h : x ∈ (buildFn prm sp src f settled).table) {p : SPt} {before : List (Act σ)}
    {info : CallInfo σ} {after : List (Act σ)} (is : x.2 = .continuation p before info after) :
    ∃ e, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) ∧ p = SPt.of e.src ∧ before = e.acts ∧
      ∃ c, e.call = some c ∧ info = c.info ∧ after ⊆ c.after := by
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
        · obtain ⟨e, he, h⟩ := continuation_origin entry h is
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
              refine ⟨rfl, rfl, c, rfl, rfl, ?_⟩
              rw [List.partition_eq_filter_filter]
              exact fun _ mem => (List.mem_filter.mp mem).1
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
        exact ⟨rfl, rfl, c, rfl, rfl, List.nil_subset _⟩
      · cases is

/-- A continuation of a function's code is of an edge's call. -/
theorem table_call {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {x : SPt × Into σ SPt} (h : x ∈ (buildFn prm sp src f settled).table) {p : SPt} {before : List (Act σ)}
    {info : CallInfo σ} {after : List (Act σ)} (is : x.2 = .continuation p before info after) :
    ∃ e, (e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f) ∧ p = SPt.of e.src ∧ before = e.acts ∧
      ∃ c, e.call = some c ∧ info = c.info := by
  obtain ⟨e, he, at_, acts, c, called, given, _⟩ := table_call_after entry h is
  exact ⟨e, he, at_, acts, c, called, given⟩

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

/-- A continuation's call is of an edge of the point it goes on from. -/
theorem continuation_edge (reads : R.Reads src) {p q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    ∃ f ∈ (R.source src).fns, ∃ e, (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
        e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) ∧ p = SPt.of e.src ∧
      before = e.acts ∧ ∃ c, e.call = some c ∧ info = c.info := by
  have into : (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) =
    .continuation p before info after := into
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    cases into
  | some x =>
    rw [found] at into
    have hx := List.mem_of_find?_eq_some found
    rw [symbolic_table] at hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
    obtain ⟨e, he, at_, acts, c, called, given⟩ := table_call entry (table ▸ hx) into
    exact ⟨f, hf, e, he, at_, acts, c, called, given⟩

/-- A start the code lists is of an edge of its point. -/
theorem start_edge {p : SPt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (h : (p, before, info) ∈ (R.symbolic src).starts) :
    ∃ f ∈ (R.source src).fns, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
      p = SPt.of e.src ∧ e.start = some (before, info) := by
  rw [symbolic_starts] at h
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
  obtain ⟨settled, starts⟩ := part_starts R src f
  obtain ⟨e, he, at_, started⟩ := starts_edge (starts ▸ h)
  exact ⟨f, hf, e, he, at_, started⟩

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
