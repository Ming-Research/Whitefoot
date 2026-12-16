import Whitefoot.TypeProof.Closure
import Whitefoot.TypeProof.Generated
import Whitefoot.TypeProof.WrittenUses

/-! # Checking the instances of one entry (L3, piece 14.4)

Keep the original program for typing, requests and inspection. Only discovery
sees the program with its entry list cleared. All parts use the same full
arguments up to the point at which a visit key is compared.
-/

namespace Kernel
open Modules (Params DeclRef Inst Site)
namespace L3

/-- Evidence for one entry, including an actual view. ClosureKeys alone
only constrains encoders for which a view already exists. -/
structure EntryCase where
  pr : Params
  l3 : L3Params
  p : Modules.Program
  r : DeclRef
  modules : ∃ sel u, ModulesPass pr l3 sel p u
  entry : Entry pr l3 p r
  enc : Encoding
  faithful : EncodingFaithful enc
  view : ViewOf enc pr l3 p

abbrev EntryCase.reaches (e : EntryCase) := Reachable e.pr e.l3 e.p e.r
abbrev EntryCase.requests (e : EntryCase) := Requested e.pr e.l3 e.p
abbrev EntryCase.typed (e : EntryCase) := e.p.typed e.pr e.l3
abbrev EntryCase.checks (e : EntryCase) (visit : NominalVisits) :=
  entryChecks visit e.pr e.l3 e.p

end L3
open L3

/-- Part 2 includes pending signatures and all introduced interfaces.
The external results supply the integer receiver for the range conclusion.
Check each request before grouping by key. -/
def EntryConstChecks : Prop :=
  ∀ e : EntryCase, ExternalResults e.pr e.l3 e.p → ∀ i, e.reaches i →
    (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc → CheckedConsts sc (constants i.args)) ∧
    ∀ d, e.requests i d → CheckedConsts d.scope (constants d.args)

/-- Part 3 reads the key and checks the exact function questions,
including the case in which the function has no scope. -/
def EntryFunctionChecks : Prop :=
  ∀ e : EntryCase, ∀ i, e.reaches i → FunctionReadback e.enc e.pr e.l3 e.p i

namespace L3

def FunctionsChecked (e : EntryCase) : Prop :=
  ∀ enc, EncodingFaithful enc → ViewOf enc e.pr e.l3 e.p →
    ∀ i, e.reaches i → CheckedAt enc e.pr e.l3 e.p i

theorem functionsChecked_of_parts (consts : EntryConstChecks) (functions : EntryFunctionChecks)
    (e : EntryCase) (inputs : ExternalResults e.pr e.l3 e.p) : FunctionsChecked e := by
  intro enc faithful view i reach
  exact ⟨functions { e with enc, faithful, view } i reach, (consts e inputs i reach).1⟩

/-! ## Constant values on a successful entry -/

/-- Include the constants inside type and function arguments. -/
def LiteralSubterms (xs : List Argument) : Prop :=
  ∀ x ∈ xs, ∀ c, Subterm x (.constant c) → ∃ n, c = .lit n

private theorem literalConsts_of_subterms {xs : List Argument} (h : LiteralSubterms xs) :
    LiteralConsts (constants xs) := by
  intro c hc
  unfold constants at hc
  obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp hc
  cases x <;> simp at eq
  subst c
  exact h _ hx _ (.self _)

/-- The two local consequences of successful argument propagation.
A call extends the path. A nominal request keeps its caller. -/
def LiteralSteps (e : EntryCase) : Prop :=
  EntrySuccess e.enc e.pr e.l3 e.p e.r →
    ∀ i, e.reaches i → LiteralSubterms i.args →
      (∀ j, Calls e.pr e.l3 e.p i j → LiteralSubterms j.args) ∧
      ∀ d, e.requests i d → LiteralSubterms d.args

private theorem alongCalls (e : EntryCase) (steps : LiteralSteps e)
    (success : EntrySuccess e.enc e.pr e.l3 e.p e.r) {i j : Instance}
    (path : Walk (Calls e.pr e.l3 e.p) i j) :
    e.reaches i → LiteralSubterms i.args → LiteralSubterms j.args := by
  induction path with
  | refl => exact fun _ h => h
  | next i j _ call _ ih =>
    intro reach lits
    have nextReach := GeneratedProof.joinWalk reach (.next i j j call (.refl j))
    exact ih nextReach ((steps success i reach lits).1 j call)

/-- Local silence alone gives no value to a residual caller name.
At a successful entry the root has no inputs, and each actual path
supplies literal inputs to every scope, independently of the schedule. -/
theorem successfulEntryConsts (consts : EntryConstChecks) (functions : EntryFunctionChecks)
    (e : EntryCase) (inputs : ExternalResults e.pr e.l3 e.p)
    (steps : LiteralSteps e) (success : EntrySuccess e.enc e.pr e.l3 e.p e.r) :
    ∀ i, e.reaches i →
      LiteralSubterms i.args ∧ LiteralConsts (constants i.args) ∧
      (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc → ConstSuccess sc (constants i.args)) ∧
      ∀ d, e.requests i d →
        LiteralSubterms d.args ∧ LiteralConsts (constants d.args) ∧ ConstSuccess d.scope (constants d.args) := by
  intro i reach
  have empty : LiteralSubterms (root e.r).args := by
    intro x h
    cases h
  have literals := alongCalls e steps success (i := root e.r) reach (.refl _) empty
  have literalInputs := literalConsts_of_subterms literals
  obtain ⟨fn, nominal⟩ := consts e inputs i reach
  obtain ⟨ok, fields⟩ := success i reach
  refine ⟨literals, literalInputs, ?_, ?_⟩
  · intro sc selected
    have eq := ((functions e i reach).2 sc selected).2
    have silent := eq.symm.trans ok
    unfold questionsAt at silent
    exact (fn sc selected).1 literalInputs (List.append_eq_nil_iff.mp silent).1
  · intro d request
    have args := (steps success i reach literals).2 d request
    have cs := literalConsts_of_subterms args
    have silent := fields d request
    unfold nominalFaults at silent
    exact ⟨args, cs, (nominal d request).1 cs (List.append_eq_nil_iff.mp silent).1⟩

/-! ## Expansion and discovery -/

abbrev FullReader := NameScope → Point → Site → List Modules.TyW → Option (List Argument)

/-- Existence on a derivable input and soundness of each returned list.
The existing uniqueness proof then identifies the whole ordered list. -/
def ReadsArguments (read : FullReader) : Prop :=
  (∀ sc pt s ws xs, read sc pt s ws = some xs → Expands sc pt s ws xs) ∧
  ∀ sc pt s ws xs, Expands sc pt s ws xs → ∃ ys, read sc pt s ws = some ys

theorem ReadsArguments.exactly {read : FullReader} (h : ReadsArguments read)
    (sc : NameScope) (pt : Point) (s : Site) (ws : List Modules.TyW) (xs : List Argument) :
    read sc pt s ws = some xs ↔ Expands sc pt s ws xs := by
  refine ⟨h.1 sc pt s ws xs, ?_⟩
  intro exp
  obtain ⟨ys, eq⟩ := h.2 sc pt s ws xs exp
  exact (expands_functional (h.1 sc pt s ws ys eq) exp) ▸ eq

/-- The three sources of a request at a function, before field descent.
Keep the original site even for a nominal inside a callback argument. -/
def DirectRequest (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance)
    (d : NominalDemand) : Prop :=
  (∃ sc, boundaryScope pr l3 p i.fn = some sc ∧
    Demands pr l3 p (.function i.fn i.args) d ∧ d.request = sc.d.site) ∨
  (∃ a, Inferred pr l3 p i d.request a ∧ Demands pr l3 p a d) ∨
  ∃ sc a b, Defined pr l3 p i.fn sc ∧ Use sc d.request a ∧
    substitute i.args a = some b ∧ Demands pr l3 p b d

def FieldRequest (pr : Params) (l3 : L3Params) (p : Modules.Program) (parent d : NominalDemand) : Prop :=
  ∃ s a b, Use parent.scope s a ∧ substitute parent.args a = some b ∧
    Demands pr l3 p b d ∧ d.request = parent.request

/-- Recover exactly the constructors of Requested, without a transitive
enumeration in the one-step reader. -/
theorem requested_iff {pr : Params} {l3 : L3Params} {p : Modules.Program} {i : Instance} {d : NominalDemand} :
    Requested pr l3 p i d ↔ DirectRequest pr l3 p i d ∨
      ∃ parent, Requested pr l3 p i parent ∧ FieldRequest pr l3 p parent d := by
  constructor
  · intro h
    cases h with
    | argument sc d hs hd eq => exact .inl (.inl ⟨sc, hs, hd, eq⟩)
    | inferred s a d hi hd eq => exact .inl (.inr (.inl ⟨a, eq.symm ▸ hi, hd⟩))
    | written sc s a b d hs hu sub hd eq =>
      exact .inl (.inr (.inr ⟨sc, a, b, hs, eq.symm ▸ hu, sub, hd⟩))
    | nested parent s a b d hp hu sub hd eq => exact .inr ⟨parent, hp, s, a, b, hu, sub, hd, eq⟩
  · rintro (direct | ⟨parent, hp, s, a, b, hu, sub, hd, eq⟩)
    · rcases direct with ⟨sc, hs, hd, eq⟩ | ⟨a, hi, hd⟩ | ⟨sc, a, b, hs, hu, sub, hd⟩
      · exact .argument sc d hs hd eq
      · exact .inferred d.request a d hi hd rfl
      · exact .written sc d.request a b d hs hu sub hd rfl
    · exact .nested parent s a b d hp hu sub hd eq

structure RequestOps where
  calls : Params → L3Params → Modules.Program → Instance → List (Site × Instance)
  direct : Params → L3Params → Modules.Program → Instance → List NominalDemand
  fields : NominalDemand → List NominalDemand

/-- Discovery runs on the original records with the entry list hidden.
Transport each witness, including the inherited request site, back to
the original program. An output must carry the discovery scope. -/
def Enumerates (ops : RequestOps) (e : EntryCase) : Prop :=
  ∀ q, q = e.p ∨ q = Modules.withEntries e.p [] →
  ∀ i, e.reaches i →
    (∀ s j, ((s, j) ∈ ops.calls e.pr e.l3 q i ↔ Requests e.pr e.l3 q i j s) ∧
      (Requests e.pr e.l3 q i j s ↔ Requests e.pr e.l3 e.p i j s)) ∧
    (∀ d, (d ∈ ops.direct e.pr e.l3 q i ↔ DirectRequest e.pr e.l3 q i d) ∧
      (DirectRequest e.pr e.l3 q i d ↔ d.scope.p = q ∧ DirectRequest e.pr e.l3 e.p i (d.inProgram e.p))) ∧
    (∀ parent, e.requests i parent → ∀ d,
      (d ∈ ops.fields (parent.inProgram q) ↔ FieldRequest e.pr e.l3 q (parent.inProgram q) d) ∧
      (FieldRequest e.pr e.l3 q (parent.inProgram q) d ↔
        d.scope.p = q ∧ FieldRequest e.pr e.l3 e.p parent (d.inProgram e.p))) ∧
    ∀ d, Requested e.pr e.l3 q i d ↔ d.scope.p = q ∧ e.requests i (d.inProgram e.p)

/-! ## Recovering the requesting functions and covering the erased keys -/

abbrev ClosureRows := List (Inst × Option Nat)
abbrev RowReader := Params → L3Params → Modules.Program → ClosureRows → Nat → Option Instance

def CompleteRows (e : EntryCase) (vs : ClosureRows) : Prop :=
  BreadthFirst (Modules.succsOf e.pr e.typed) e.r vs ∧ ClosureKeys e.pr e.l3 e.p e.r vs

def recovered (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (k : Nat) :=
  rows e.pr e.l3 (Modules.withEntries e.p []) vs k

/-- One view relates the executable representatives to the whole closure.
The same encoder must work along every parent path. Other views may
permute two callees with different callbacks at the same call site. -/
def Recovers (rows : RowReader) (e : EntryCase) (vs : ClosureRows) : Prop :=
  ∃ enc, EncodingFaithful enc ∧ ViewOf enc e.pr e.l3 e.p ∧
  ∀ (k : Nat) key parent, vs[k]? = some (key, parent) →
    ∃ i, recovered rows e vs k = some i ∧ e.reaches i ∧ key = enc.pack i ∧
      (parent = none → i = root e.r) ∧
      ∀ j, parent = some j → ∃ caller s, recovered rows e vs j = some caller ∧
        Requests e.pr e.l3 e.p caller i s

abbrev Visits := List (Nat × NominalDemand)

def erasedKeys (ds : Visits) := (visitKeys ds).map Argument.erase

/-- Keep the index and the full demand fixed. Each faithful view supplies
its own reachable requester at that index, independently of the reader. -/
def VisitSources (e : EntryCase) (vs : ClosureRows) (ds : Visits) : Prop :=
  ∀ k d, (k, d) ∈ ds → RequestAt e.pr e.l3 e.p e.r vs k d

/-- A schedule only seeds from the recovered representatives. Field
closure asks for children of retained representatives, not identical
lists of full children for all requests that share a key. -/
structure VisitClosure (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (ds : Visits) : Prop where
  seeds : ∀ (k : Nat) row, vs[k]? = some row → ∀ i, recovered rows e vs k = some i →
    ∀ d, DirectRequest e.pr e.l3 e.p i d → d.term.erase ∈ erasedKeys ds
  fields : ∀ k parent, (k, parent) ∈ ds → ∀ d, FieldRequest e.pr e.l3 e.p parent d →
    d.term.erase ∈ erasedKeys ds

def SameFaults (e : EntryCase) : Prop :=
  let inv := Inventory.ofProgram e.pr e.l3 e.p
  ∀ i j, e.reaches i → e.reaches j → ∀ d d', e.requests i d → e.requests j d' →
    d.term.erase = d'.term.erase → nominalFaults inv d = nominalFaults inv d'

/-- The two walks have separate completion flags. Only termination needs
a bound on the set of required nominal instances. -/
def ScheduleAt (visit : NominalVisits) (rows : RowReader) (e : EntryCase) (fuel : Nat) : Prop :=
  let vs := Modules.closure e.pr fuel e.typed e.r
  let schedule := fun n => (e.checks visit).schedule n e.typed vs
  (FiniteSet (Needed e.pr e.l3 e.p e.r) → ∃ n, ∀ more, n ≤ more → (schedule more).2 = true) ∧
  ((schedule fuel).2 = true →
    let run := Modules.runEntry e.pr fuel (e.checks visit) e.typed e.r
    (∀ more, fuel ≤ more → schedule more = schedule fuel) ∧
    (erasedKeys (inspectedNominals run)).Nodup ∧
    VisitSources e vs (inspectedNominals run) ∧
    VisitClosure rows e vs (inspectedNominals run))

end L3

/-- Part 4 returns every ordered argument, including function arguments
inside nominal applications. -/
def FullArgumentsRead : Prop :=
  ∃ read : FullReader, ReadsArguments read

/-- Part 5 builds the three enumerators from that reader. -/
def EntryRequestsEnumerated : Prop :=
  ∃ build : FullReader → RequestOps, ∀ read, ReadsArguments read → ∀ e, Enumerates (build read) e

/-- Part 6 follows the recorded parent links using the enumerated calls.
The reader uses one encoder across programs. Its correctness proof
obtains that encoder's view from the original program's inputs. -/
def EntryRowsRecovered : Prop :=
  ∃ liftRows : RequestOps → RowReader, ∀ ops, (∀ e, Enumerates ops e) →
    ∀ e : EntryCase, ExternalResults e.pr e.l3 e.p →
      ∀ vs, CompleteRows e vs → Recovers (liftRows ops) e vs

/-- Part 7 uses closure keys in the recovery view and requires only a
reachable source for each retained demand. The template faults are
compared before the requesting call is attached. -/
def ErasedRequestsCovered : Prop :=
  ∀ e, SameFaults e ∧
    ∀ rows vs, CompleteRows e vs → Recovers rows e vs →
      ∀ ds, VisitClosure rows e vs ds →
        (∀ k d, (k, d) ∈ ds → ∃ i, e.reaches i ∧ e.requests i d) →
        ∀ a, Needed e.pr e.l3 e.p e.r a → a.erase ∈ erasedKeys ds

/-- Part 8 fixes one schedule for the supplied operations. Recovery at
this entry suffices to establish provenance in every view for the actual
inspections, even on failed entries. -/
def EntryVisitsScheduled : Prop :=
  ∃ schedule : RequestOps → RowReader → NominalVisits, ∀ ops rows,
    (∀ e, Enumerates ops e) → ∀ e : EntryCase, (∀ vs, CompleteRows e vs → Recovers rows e vs) →
    ∀ fuel, Modules.closureEnds e.pr fuel e.typed e.r = true →
      CompleteRows e (Modules.closure e.pr fuel e.typed e.r) → ScheduleAt (schedule ops rows) rows e fuel

/-- Part 9 reads the reports of the very run whose coverage was proved. -/
def EntryReportsExact : Prop :=
  ∀ (visit : NominalVisits) (e : EntryCase) (fuel : Nat),
    let checks := e.checks visit
    let vs := Modules.closure e.pr fuel e.typed e.r
    let run := Modules.runEntry e.pr fuel checks e.typed e.r
    Modules.closureEnds e.pr fuel e.typed e.r = true → CompleteRows e vs →
    (checks.schedule fuel e.typed vs).2 = true → FunctionsChecked e →
    CheckedNominals e.pr e.l3 e.p e.r run → SameFaults e →
    CheckedReports e.pr e.l3 e.p run ∧
    ∀ enc, EncodingFaithful enc → ViewOf enc e.pr e.l3 e.p →
      (run.reports = [] ↔ EntrySuccess enc e.pr e.l3 e.p e.r)

namespace L3

private theorem checkedNominals_of_parts (consts : EntryConstChecks)
    (erased : ErasedRequestsCovered) (rows : RowReader) (e : EntryCase)
    (inputs : ExternalResults e.pr e.l3 e.p)
    (run : Modules.EntryRun NominalDemand) (complete : CompleteRows e run.functions)
    (lifted : Recovers rows e run.functions)
    (unique : (erasedKeys (inspectedNominals run)).Nodup)
    (sources : VisitSources e run.functions (inspectedNominals run))
    (closed : VisitClosure rows e run.functions (inspectedNominals run)) :
    CheckedNominals e.pr e.l3 e.p e.r run := by
  have genuine : ∀ k d, (k, d) ∈ inspectedNominals run → ∃ i, e.reaches i ∧ e.requests i d := by
    intro k d mem
    obtain ⟨i, _, reach, request⟩ := sources k d mem e.enc e.faithful e.view
    exact ⟨i, reach, request⟩
  refine ⟨unique, ?_, ?_⟩
  · intro key
    constructor
    · intro mem
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      obtain ⟨⟨k, d⟩, hd, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, reach, request⟩ := genuine k d hd
      exact ⟨d.term, ⟨i, d, reach, request, rfl⟩, eq.symm⟩
    · rintro ⟨a, needed, rfl⟩
      exact (erased e).2 rows run.functions complete lifted _ closed genuine a needed
  · intro k d mem
    obtain ⟨i, reach, request⟩ := genuine k d mem
    have full := (e.view e.r e.entry i reach).2.2.2.1 d request
    exact ⟨sources k d mem, full, (consts e inputs i reach).2 d request⟩

/-- Assemble a single entry without choosing a new encoder or schedule. -/
theorem visitsAt_of_parts (consts : EntryConstChecks) (functions : EntryFunctionChecks)
    (erased : ErasedRequestsCovered) (reports : EntryReportsExact)
    (visit : NominalVisits) (rows : RowReader) (e : EntryCase)
    (inputs : ExternalResults e.pr e.l3 e.p)
    (recover : ∀ vs, CompleteRows e vs → Recovers rows e vs)
    (schedule : ∀ fuel, Modules.closureEnds e.pr fuel e.typed e.r = true →
      CompleteRows e (Modules.closure e.pr fuel e.typed e.r) → ScheduleAt visit rows e fuel) :
    VisitsAt visit e.pr e.l3 e.p e.r := by
  dsimp only [VisitsAt]
  have checked := functionsChecked_of_parts consts functions e inputs
  refine ⟨checked, ?_⟩
  intro fuel ended order keys
  let vs := Modules.closure e.pr fuel e.typed e.r
  have complete : CompleteRows e vs := ⟨order, keys⟩
  obtain ⟨bound, finished⟩ := schedule fuel ended complete
  refine ⟨bound, ?_⟩
  intro done
  obtain ⟨stable, unique, sources, closed⟩ := finished done
  let run := Modules.runEntry e.pr fuel (e.checks visit) e.typed e.r
  have nominals := checkedNominals_of_parts consts erased rows e inputs run complete
    (recover vs complete) unique sources closed
  exact ⟨stable, nominals, reports visit e fuel ended complete done checked nominals (erased e).1⟩

end L3

/-- Choose the executable operations once. The view producer is applied
only after the original program has supplied its typing evidence. -/
theorem entryChecksExact_of_parts (views : ViewSources)
    (consts : EntryConstChecks) (functions : EntryFunctionChecks)
    (expansion : FullArgumentsRead) (enumeration : EntryRequestsEnumerated)
    (recovery : EntryRowsRecovered) (erased : ErasedRequestsCovered)
    (scheduling : EntryVisitsScheduled) (reports : EntryReportsExact) : EntryChecksExact := by
  obtain ⟨read, reads⟩ := expansion
  obtain ⟨build, enumerates⟩ := enumeration
  obtain ⟨liftRows, recovers⟩ := recovery
  obtain ⟨schedule, schedules⟩ := scheduling
  let ops := build read
  let rows := liftRows ops
  have sources := enumerates read reads
  refine ⟨schedule ops rows, ?_⟩
  intro pr l3 sel p u passed inputs r entry
  obtain ⟨enc, faithful, view⟩ := views
  let e : EntryCase := ⟨pr, l3, p, r, ⟨sel, u, passed⟩, entry, enc, faithful, view pr l3 sel p u passed inputs⟩
  have lifted := recovers ops sources e inputs
  exact visitsAt_of_parts consts functions erased reports _ rows e inputs lifted (schedules ops rows sources e lifted)

end Kernel
