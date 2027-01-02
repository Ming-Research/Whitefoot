module

public import Whitefoot.ReadProgram.Reader

/-!
# The checks of acceptance, in one list

`Reader.Accepts` is a proposition. `readerChecks` lists the checks that decide
it, each with a name and what it finds, in the order a report gives them: what
the build binds and the syntax first, then whether the program was read whole,
then the judgments of chapters 5 to 12. `checksPass` is that no check finds
anything, and `accepts` proves acceptance from it. `lake exe reader` and the
fixtures report from this list.

The model leaves out which rule a syntactic failure cites and where it stands
(decision `syntax-attribution-is-outside-the-lean-model`), so such a finding
names only its class.
-/

@[expose] public section


namespace Kernel

/-! ## Loop headers and the modules' verdict, decided -/

/-- The loop headers of a symbolic code whose batch is not derived, each with
what its first input does not derive. -/
def headerRefusals {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (SPt × Rejection6) :=
  c.table.filterMap fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c derives e with
      | some est => (headerRejection derives h (est.applyAll eacts)
          ((SymCode.nextInputs c x.1).filterMap fun (p, acts) =>
            (stateAt c derives p).map (·.applyAll acts))).map fun r => (x.1, r)
      | none => none
    | _ => none

/-- `headerRefusals` with the states of the code computed once. -/
def headerRefusalsShared {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (SPt × Rejection6) :=
  let states := statesOf c derives
  c.table.filterMap fun x =>
    match x.2 with
    | .header e eacts h =>
      match states.lookup e with
      | some est => (headerRejection derives h (est.applyAll eacts)
          ((SymCode.nextInputs c x.1).filterMap fun (p, acts) =>
            (states.lookup p).map (·.applyAll acts))).map fun r => (x.1, r)
      | none => none
    | _ => none

@[csimp] theorem headerRefusals_eq_shared : @headerRefusals = @headerRefusalsShared := rfl

/-- The rejections of a symbolic code's loop headers, decided over its
table. -/
def headersPass {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : Bool :=
  (headerRefusals c derives).isEmpty

theorem headersAccepted {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (h : headersPass c derives = true) : HeadersAccepted σ c derives := by
  intro q e eacts hd est into state
  have into : ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = .header e eacts hd := into
  cases found : c.table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    cases into
  | some x =>
    rw [found] at into
    have kind : x.2 = .header e eacts hd := into
    have point : x.1 = q := by simpa using List.find?_some found
    have pass := List.filterMap_eq_nil_iff.mp (List.isEmpty_iff.mp h) x (List.mem_of_find?_eq_some found)
    simp only [kind, state, point, Option.map_eq_none_iff] at pass
    exact pass

/-- Whether the modules' check accepts, as a truth value. -/
def isAccept : Modules.Verdict → Bool
  | .accept => true
  | _ => false

theorem eq_accept {v : Modules.Verdict} (h : isAccept v = true) : v = .accept := by
  cases v <;> first | rfl | cases h

namespace ReadProgram

/-! ## What a check finds -/

/-- Where a finding stands: nowhere the judgment says, at a site of a record,
at a point of the symbolic code, or at a node of a body, the body named by its
index or by its function. -/
inductive Spot where
  | unknown
  | record (site : Modules.Site)
  | point (p : SPt)
  | node (body node : Nat)
  | nodeOf (fn : String) (node : Nat)
  deriving Repr

/-- What one failure of a check says: the requirement that is not met, the
rule it is of, or several where the judgment does not say which of them
fails, and for a syntactic failure its class. -/
structure Finding where
  what : String
  rules : List String := []
  cls : Option SyntaxClass := none
  spot : Spot := .unknown
  deriving Repr

/-- A named check. What it finds is computed only when it is asked. -/
structure Check where
  name : String
  failures : Unit → List Finding

def Check.passes (c : Check) : Bool := (c.failures ()).isEmpty

/-- The findings of a judgment that answers only yes or no: none where it
holds, and elsewhere what is found of the reason, or `otherwise`. -/
def unlessHeld : Bool → (Unit → List Finding) → String → List Finding
  | true, _, _ => []
  | false, found, otherwise =>
    match found () with
    | [] => [{ what := otherwise }]
    | x :: xs => x :: xs

theorem unlessHeld_nil {held : Bool} {found : Unit → List Finding} {otherwise : String}
    (h : unlessHeld held found otherwise = []) : held = true := by
  cases held with
  | true => rfl
  | false =>
    simp only [unlessHeld] at h
    split at h <;> cases h

/-! ## The findings of each judgment -/

/-- Whether a record derives, is its own canonical rendering and delivers its
values where GIVE-1 asks. -/
def recordPasses (r : Modules.FileId × RecordKind × Bytes) : Bool :=
  match judgeRecord r.2.1 r.2.2 with
  | .derived tree _ => canonical tree r.2.2 && (giveFailures tree).isEmpty
  | _ => false

def recordFindings (r : Modules.FileId × RecordKind × Bytes) : List Finding :=
  let of := fun (c : SyntaxClass) => ({ what := "the syntax of " ++ "/".intercalate (r.1.1 ++ [r.1.2]), cls := some c } : Finding)
  unlessHeld (recordPasses r) (fun _ =>
    match judgeRecord r.2.1 r.2.2 with
    | .segment failing => ((failing.flatMap id).map (·.cls)).eraseDups.map of
    | .complete failure => [of failure.cls]
    | .derived tree _ =>
      if canonical tree r.2.2 then (giveFailures tree).map fun w => { what := w, rules := ["GIVE-1"] }
      else [of .rendering]) "a record is refused"

def moduleFindings : Modules.Verdict → List Finding
  | .accept => []
  | .reject r => [{ what := " ".intercalate r.payload, rules := [r.rule], spot := .record r.site }]
  | .input why => [{ what := "input: " ++ why }]
  | .unfinished => [{ what := "the modules' walks do not end within the fuel" }]

/-- The rule a failed relation is of. A declaration's failure begins with its
rule (`declarationFailure`), and every other is one of REL-5's. -/
def failureRule (f : Failure) : String :=
  match f.form.splitOn " " with
  | w :: _ :: _ =>
    match w.splitOn "-" with
    | [a, b] => if !a.isEmpty && a.toList.all Char.isUpper && !b.isEmpty && b.toList.all Char.isDigit then w else "REL-5"
    | _ => "REL-5"
  | _ => "REL-5"

def relationFinding (f : Failure) : Finding :=
  { what := s!"condition {f.condition}: {f.form}", rules := [failureRule f] }

def ownershipFindings {T : Type} [DecidableEq T] (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (prog : OwnProgram T) :
    List Finding :=
  (List.range prog.length).flatMap fun i =>
    let of : List OwnRejection := match prog[i]? with
      | some b => bodyOwnership tc pr prog i b
      | none => []
    of.map fun r => { what := r.payload, rules := [r.rule], spot := .node i r.node }

def functionFinding {T : Type} (fn : String) : L6Fail T → Finding
  | .fn1 f => { what := "the results a return gives", rules := ["FN-1"], spot := .nodeOf fn f.node }
  | .fn11 f => { what := reprStr f, rules := ["FN-11"], spot := .nodeOf fn 0 }
  | .fn10 n f => { what := reprStr f, rules := ["FN-10"], spot := .nodeOf fn n }
  | .wait1 n f => { what := "the call of " ++ f.callee, rules := ["WAIT-1"], spot := .nodeOf fn n }
  | .eff1 f => { what := reprStr f, rules := ["EFF-1"], spot := .nodeOf fn 0 }
  | .eff2 f => { what := reprStr f, rules := ["EFF-2"], spot := .nodeOf fn 0 }
  | .eff5 n f => { what := reprStr f, rules := ["EFF-5"], spot := .nodeOf fn n }
  | .err2 n f => { what := reprStr f.why, rules := ["ERR-2"], spot := .nodeOf fn n }
  | .err3 n _ => { what := "the operand of a forwarding", rules := ["ERR-3"], spot := .nodeOf fn n }
  | .unresolved n callee => { what := "the callee " ++ callee ++ " has no boundary", spot := .nodeOf fn n }

/-- The rules a relation not derived may be of: where it has steps, they may
be what fails [PRF-1]. -/
def obligationRules : Obligation → List String
  | .holds _ _ _ (some _) => ["PRF-1", "REL-6"]
  | _ => ["REL-6"]

def obligationFinding (p : SPt) (r : Rejection6) : Finding :=
  { what := s!"{r.site}: {r.obligation.goalText}", rules := obligationRules r.obligation, spot := .point p }

/-- A refusal of a point's state, by the judgment that owes `rules` there. -/
def siteFinding (rules : Obligation → List String) (r : SiteRejection) : Finding :=
  let of := fun (what : String) (rules : List String) => ({ what, rules, spot := .point r.point } : Finding)
  match r.fault with
  | .noState => of "the point has no state" []
  | .unread w => of ("unread " ++ w) []
  | .operation v => of (reprStr v) v.rule?.toList
  | .obligation o => of o.goalText (rules o)
  | .unformed f => of (relationFinding f).what (relationFinding f).rules
  | .shadowing n => of ("a bound variable shadows " ++ n) ["REL-5"]
  | .repeated n => of ("a bound variable repeats " ++ n) ["REL-5"]

def stateFindings {σ : StateSetting} (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List Finding :=
  (rowRejections sp c derives).map (siteFinding fun _ => ["OP-17"]) ++
  (subscriptRejections c derives).map (siteFinding fun _ => ["OP-4"]) ++
  (payloadRejections c derives).map (siteFinding fun _ => ["REF-1"]) ++
  (rangeRejections c derives).map (siteFinding fun _ => ["REF-4"]) ++
  (exitRejections sp src c derives).map (siteFinding obligationRules) ++
  (invariantRejections c derives).map (siteFinding obligationRules) ++
  (typeInvariantRejections c derives).map (siteFinding obligationRules) ++
  (entryRejections c derives).map (siteFinding obligationRules) ++
  (formationRejections src c derives).map (siteFinding obligationRules)

theorem stateFindings_nil {σ : StateSetting} {sp : SourceStateParams σ} {src : Source} {c : SrcCode σ}
    {derives : State σ → Obligation → Bool} (h : stateFindings sp src c derives = []) :
    stateRejections sp src c derives = [] := by
  simp only [stateFindings, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rows, subscripts⟩, payloads⟩, ranges⟩, exits⟩, invariants⟩, types⟩, entries⟩, formed⟩ := h
  simp only [stateRejections, rows, subscripts, payloads, ranges, exits, invariants, types, entries, formed,
    List.append_nil]

/-- What keeps a program from a verdict though each part of it was read: a
point no state reaches, a call or a step the symbolic code does not hold. -/
def incompleteFindings {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List Finding :=
  let st := statesOf c derives
  (incompleteFlow prm src c st).map (fun p => ({ what := "a reachable point is left out", spot := .point (SPt.of p) } : Finding)) ++
  (missingCalls prm sp src c).map (fun (p, callee) => ({ what := "the call of " ++ callee ++ " is left out", spot := .point p } : Finding)) ++
  (unformedCalls c st).map (fun (p, callee) => ({ what := "the call of " ++ callee ++ " is not formed", spot := .point p } : Finding)) ++
  (unformedSteps c derives st).map (fun p => ({ what := "the step into the point is not formed", spot := .point p } : Finding))

def permissionFinding (r : PermissionRejection) : Finding :=
  { what := s!"{r.location}: {r.payload}", rules := [r.rule] }

/-! ## The list -/

/-- The name of the check that reads a record's syntax. -/
def syntaxCheck : String := "records"

/-- The name of the check that the program was read whole. -/
def readingCheck : String := "readable"

/-- The name of the check of the modules and of the entry they give. -/
def modulesCheck : String := "modules"

/-- The name of the check that the symbolic code leaves out no step. -/
def completenessCheck : String := "complete"

/-- The values of an aggregate with no vacant part. -/
def presentParts : Kernel.Parts → Option (List Owned)
  | .nil => some []
  | .vacant _ => none
  | .full v rest => (presentParts rest).map (v :: ·)

/-- The one value a path reads of a value whatever elements its subscripts
select, and none where two elements would give different values. The access
itself owes that a subscript is in range. -/
def settledRead {σ : StateSetting} : Owned → σ.Ty → SPath → Option Owned
  | w, _, [] => some w
  | w, ty, .index _ :: rest => do
    let u ← σ.element ty
    let elements ← presentParts (← w.arraySlots)
    let first :: others ← elements.mapM fun v => settledRead v u rest | none
    if others.all (· == first) then some first else none
  | w, ty, step :: rest => do
    let (p, u) ← walkPath σ (fun _ => none) w ty [step]
    settledRead (← w.at? p) u rest

/-- The integer read from a construction whose value operands are all
literals. Ask the same operation table as TableCall.gives. No result is
assumed for a reference operand, a function without a row, an index that
could select another value or a version after a write. -/
def constructionFact {σ : StateSetting} (st : State σ) (x : String) : Option Stated := do
  let some ⟨_, .val (.read ver path), _⟩ := st.node? x | none
  let some ⟨_, .ver (.value result), _⟩ := st.node? ver | none
  let some ⟨_, .val (.handed call), ty⟩ := st.node? result | none
  let args ← call.operands.mapM fun arg => do
    let .value name := arg | none
    let some ⟨_, .val (.lit w), t⟩ := st.node? name | none
    some (t, w)
  let (_, w) ← σ.rowStored call.op args
  let .int bits signed z ← settledRead w ty path | none
  return .rel (.cmp .eq (.name x) (.lit bits signed z))

/-- Branch relations already name state values. Translating them as clauses
over source bindings would ask for bindings named after internal nodes.
The false edge occurs once per test, unlike the true edge which also
appears alone for atomic guards. -/
def branchFindings {σ : StateSetting} (prm : RowParams) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List Finding :=
  (c.transfers derives).flatMap fun (p, before, acts) =>
    if prm.concrete p.fn then [] else
    match before, acts.getLast? with
    | some st, some (.branch x false _) =>
      let view := st.applyAll acts.dropLast
      let r := view.statedBy view.nodes.length x
      let facts := r.names.filterMap (constructionFact view)
      let decides := fun edge =>
        (ObligationProblem.problemOf view [] facts false (.rel edge)).any fun problem =>
          decide problem.WellFormed && Der.basis Der.TheoryChoice.first problem
      let verdict := judgeOp5 {
        ty := .bool
        contradictory := decides falsumRel
        decides := decides
        trueEdge := r
        falseEdge := .truth1 .bnot r }
      if verdict.accepts then [] else
        [{ what := (Stated.rel r).writtenKey, rules := verdict.rule?.toList, spot := .point p }]
    | _, _ => []

/-- The checks that decide whether a reader accepts a program, in the order a
report gives them. -/
def readerChecks (a : Reader) (p : SourceProgram) : List Check :=
  letI := a.bodyTypes p
  let c := a.symbolic p
  [⟨"binds", fun _ => unlessHeld p.binds (fun _ => []) "the records bind into no unit"⟩,
   ⟨syntaxCheck, fun _ => p.records.flatMap recordFindings⟩,
   ⟨readingCheck, fun _ => unlessHeld (a.readable p) (fun _ => []) "the program is not read whole"⟩,
   ⟨"invariants", fun _ => (a.invariantFailures p).map relationFinding⟩,
   ⟨modulesCheck, fun _ => moduleFindings (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances
      a.suppliedDecl (a.modules p) a.selectedEntry)⟩,
   ⟨"ownership", fun _ => unlessHeld (accepted (a.cells p) (a.answers p) (a.bodies p))
      (fun _ => ownershipFindings (a.cells p) (a.answers p) (a.bodies p)) "a loop's summary does not settle"⟩,
   ⟨"functions", fun _ => (a.functions p).filterMap fun f =>
      (fnCheck (a.functions p) (a.nodeStates p f.name) f).map (functionFinding f.name)⟩,
   ⟨completenessCheck, fun _ => incompleteFindings (a.params p) (a.stateParams p) (a.source p) c (a.derives p)⟩,
   ⟨"headers", fun _ => (headerRefusals c (a.derives p)).map fun (q, r) => obligationFinding q r⟩,
   ⟨"calls", fun _ =>
      let states := statesOf c (a.derives p)
      c.owedCalls.filterMap fun (q, before, info) =>
        (callRejection (a.derives p) (states.lookup q) before info).map (obligationFinding q)⟩,
   ⟨"states", fun _ => stateFindings (a.stateParams p) (a.source p) c (a.derives p)⟩,
   ⟨"branches", fun _ => branchFindings (a.params p) c (a.derives p)⟩,
   ⟨"contexts", fun _ => (sourceRejections (a.params p) (a.source p) (a.typing p)).map permissionFinding⟩,
   ⟨"certificates", fun _ => (a.certified p).filterMap fun l => ((a.judges p).certificate l).map permissionFinding⟩]

/-- Whether no check finds anything. -/
def checksPass (a : Reader) (p : SourceProgram) : Bool := (readerChecks a p).all Check.passes

theorem recordFindings_nil {r : Modules.FileId × RecordKind × Bytes} (h : recordFindings r = []) :
    ∃ tree toks, judgeRecord r.2.1 r.2.2 = .derived tree toks ∧ canonical tree r.2.2 = true ∧ giveFailures tree = [] := by
  have pass : recordPasses r = true := unlessHeld_nil h
  unfold recordPasses at pass
  split at pass
  · rename_i t ts eq
    exact ⟨t, ts, eq, (Bool.and_eq_true_iff.mp pass).1, List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp pass).2⟩
  · contradiction

theorem moduleFindings_nil {v : Modules.Verdict} (h : moduleFindings v = []) : v = .accept := by
  cases v <;> first | rfl | cases h

/-- A reader accepts a program in which no check finds anything. -/
theorem accepts {a : Reader} {p : SourceProgram} (pass : checksPass a p = true) : a.Accepts p := by
  letI := a.bodyTypes p
  simp only [checksPass, readerChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Check.passes,
    List.isEmpty_iff] at pass
  obtain ⟨binds, records, read, invariants, mods, own, functions, complete, headers, calls, states, _, contexts, certs⟩ := pass
  simp only [incompleteFindings, List.append_eq_nil_iff, List.map_eq_nil_iff] at complete
  obtain ⟨⟨⟨flow, missing⟩, formed⟩, steps⟩ := complete
  refine ⟨unlessHeld_nil read, List.map_eq_nil_iff.mp invariants, unlessHeld_nil binds, ?_, moduleFindings_nil mods,
    unlessHeld_nil own, ?_, ⟨flow, missing, formed, steps⟩,
    headersAccepted (List.isEmpty_iff.mpr (List.map_eq_nil_iff.mp headers)), ?_, stateFindings_nil states,
    List.map_eq_nil_iff.mp contexts, ?_⟩
  · exact fun r h => recordFindings_nil (List.flatMap_eq_nil_iff.mp records r h)
  · exact fun f h => Option.map_eq_none_iff.mp (List.filterMap_eq_nil_iff.mp functions f h)
  · exact List.filterMap_eq_nil_iff.mpr fun x h => Option.map_eq_none_iff.mp (List.filterMap_eq_nil_iff.mp calls x h)
  · exact fun l h => Option.map_eq_none_iff.mp (List.filterMap_eq_nil_iff.mp certs l h)

end ReadProgram

end Kernel
