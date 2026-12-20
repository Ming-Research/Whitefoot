import Whitefoot.StateSourceCode
import Std.Data.HashMap
import Fixtures.FragmentRelations
import Whitefoot.IntervalTheory

/-!
# The fragment's states over part L2's rows, by part L8's rules

The library's symbolic code of a source (`Whitefoot/StateSourceCode.lean`),
instantiated for the older model's fragment, so that `Runs.lean` can decide
STATE-1 at every arrival of the runs of its cases. What the library reads of
typing, declarations and relations comes from the fragment's readers:
`FnInfo`'s types, `exprTy`, and `fnRelations` for each function's contract,
its loops' header invariants and its invariant statements. The declared
functions are the source's functions of one result and the host function
`std::process::exit_status`.

The setting extends part L7's `fragmentSetting` with what chapter 11 reads:
the ranges of the fragment's integer types, the provisional rows'
(`Provisional.lean`) values as the rows' Result values, the exact `+` and
`-` rows' result facts, the comparison rows, the truth rows, and the stand-in
theory step and derivation of `Whitefoot/IntervalTheory.lean`. The fragment has one
strand and no references, so no version here is written through a reference
or by a call's effect row, and no header has a binder; `Runs.lean` reports
such kinds as zero.
-/

namespace Fixture

open Kernel

/-! ## The setting -/

/-- An integer type's least and greatest value. -/
def srcRange : Whitefoot.Ty → Option (Int × Int)
  | .int t =>
    if t.signed then some (-((2 : Int) ^ (t.bits - 1)), (2 : Int) ^ (t.bits - 1) - 1)
    else some (0, (2 : Int) ^ t.bits - 1)
  | _ => none

private def integerTyped (t : Whitefoot.IntTy) : Owned → Bool
  | .int b s z =>
    b == t.bits && s == t.signed &&
      match srcRange (.int t) with
      | some (lo, hi) => decide (lo ≤ z) && decide (z ≤ hi)
      | none => false
  | _ => false

/-- An array has the declared length and a value of its element type in every slot. -/
def srcTyped : Owned → Whitefoot.Ty → Bool
  | w, .int t => integerTyped t w
  | .agg false k .nil, .bool => decide (k ≤ 1)
  | .unit, .unit => true
  | w, .array t n => w.arraySlots.any fun ps =>
    ps.length == n && ps.toList.all fun p => p.any (integerTyped t)
  | _, .named _ => true
  | _, _ => false

/-- An array's `len` is its length, a constant measure. -/
def srcMeasureFacts : Whitefoot.Ty → String → Term → Term → List Rel
  | .array _ n, "len", _, res => [.cmp .eq res (.lit 64 false n)]
  | _, _, _, _ => []

/-- An operation row's Result value at machine values: the provisional row
of the name and type arguments `rowKeyOf` joined. -/
def rowApply (r : String) (ws : List Owned) : Option Owned :=
  let (row, targs) := rowKeyParts r
  (operation row targs ws).toOption

/-- What chapter 11 reads of the fragment, beside part L7's `fragmentSetting`. -/
def sourceStateSetting : StateSetting :=
  { toRelSetting := fragmentSetting
    truth := Whitefoot.Ty.bool
    typed := srcTyped
    range := srcRange
    rowCmp := cmpOfRow
    rowTruth := truthOfRow
    rowFacts := exactRowFacts
    apply := rowApply
    measureFacts := srcMeasureFacts
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun _ => []
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := IntervalTheory.contra fragmentSetting
    theorySup := IntervalTheory.sup fragmentSetting }

abbrev SrcState := State sourceStateSetting

/-- The stand-in derivation. -/
def srcDerives : SrcState → Obligation → Bool := IntervalTheory.derives sourceStateSetting

/-! ## What the library's code reads of the fragment -/

/-- The type of a literal's value. -/
def litTy : Owned → Option Whitefoot.Ty
  | .int bits signed _ => some (oldInt bits signed)
  | .unit => some .unit
  | _ => none

/-- Each single-result function of the source with its result's type. -/
def resultsOf (fis : List FnInfo) : List (String × Whitefoot.Ty) :=
  fis.filterMap fun fi =>
    match fi.results with
    | [(_, ty)] => some (fi.fn.name, ty)
    | _ => none

/-- A function's contract as a call reads it: its requirements and its
postconditions with their measures read, a routed postcondition left out. -/
def contractOf (fi : FnInfo) (ws : List Written) : Contract :=
  { params := fi.fn.params, result := fi.fn.results.headD "",
    requires := (ws.filter fun w => w.place == PlaceKind.requirement).filterMap (·.resolved),
    ensures := (ws.filter fun w => w.place == PlaceKind.postcondition).filterMap fun w =>
      w.resolved.map fun s => ({ route := none, body := s } : Ensures) }

/-- A loop's header invariants, their measures read. -/
def headerInvs (rels : List Written) (q : SPos) : List HeaderInvariant :=
  (rels.filter fun w => w.place == PlaceKind.headerInvariant && w.pos == q).filterMap fun w =>
    w.resolved.map fun st =>
      match st with
      | .rel r => HeaderInvariant.rel w.name r
      | .range c => .range c

/-- An invariant statement as a local invariant, its measures read. -/
def localInv (rels : List Written) (pos : SPos) : Option LocalInvariant :=
  (rels.find? fun w => w.place == PlaceKind.localInvariant && w.pos == pos).bind fun w =>
    match w.resolved with
    | some (.rel r) => some { name := w.name, rel := r, certificate := none }
    | _ => none

/-- What the library's symbolic code reads of a fragment source, each
function's relations read once: its entry, its declared functions, typing
by `FnInfo`'s binding types and `exprTy`, and its relations. The fragment has
no references and no shared objects. -/
def sourceParams (src : Source) (fis : List FnInfo) : SourceStateParams sourceStateSetting :=
  let rels : List (String × FnInfo × List Written) := fis.map fun fi => (fi.fn.name, fi, fnRelations fi)
  let relsOf := fun (f : SourceFn) => ((rels.lookup f.name).map (·.2)).getD []
  let entry := fun (f : SourceFn) => (rels.lookup f.name).map fun (fi, ws) =>
    ({ fn := fi.fn.name, params := fi.params.map (fun (x, ty) => (x, ty, false)), contract := contractOf fi ws,
       ctx := {} } : EntrySig sourceStateSetting)
  let statusTy := Whitefoot.Ty.named ["std", "process", "ExitStatus"]
  let exitStatus : DeclaredFn sourceStateSetting :=
    { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
      resultTy := statusTy, ctx := { params := [("code", Whitefoot.Ty.int .u8)], results := [("result", statusTy)] } }
  let declared := fun (name : String) =>
    if name == "std::process::exit_status" then some exitStatus
    else
      (rels.lookup name).bind fun (fi, ws) =>
        match fi.results with
        | [(_, ty)] =>
          some ({ params := fi.fn.params, contract := contractOf fi ws, resultTy := ty,
                  ctx := { params := fi.params, results := fi.results } } : DeclaredFn sourceStateSetting)
        | _ => none
  { entry, declared, litTy,
    exprTy := fun f pos e => (rels.lookup f.name).bind fun (fi, _) => exprTy src (resultsOf fis) (fi.scopeTys pos) e,
    refOf := fun _ => none,
    stateOf := fun _ => none,
    headerInvariants := fun f q => headerInvs (relsOf f) q,
    localInvariant := fun f pos => localInv (relsOf f) pos }

/-- The symbolic code of a source, its functions read by `fnInfos`. -/
def srcCode (src : Source) (fis : List FnInfo) : SrcCode sourceStateSetting :=
  Kernel.srcCode params (sourceParams src fis) src

instance : Hashable SourcePt := ⟨fun p => hash (SPt.of p)⟩

/-- Every point's state, by part L8's rules with the stand-in derivation. -/
def srcStates (c : SrcCode sourceStateSetting) : Std.HashMap SPt SrcState :=
  (statesOf c srcDerives).foldl (fun m (q, st) => m.insert q st) {}

/-- The transfer that made a version, as the report names it: a function's
entry, a binding's coming to exist, a write, a write through a reference, a
join, a loop's header, or a call, whose result a binding or a write takes.
A write of a whole root gives the version whose content is the value written,
as a binding does [STATE-3], so the library's edges name a `set`'s versions
`written` and a `let`'s `version`. -/
def kindOf {σ : StateSetting} (st : State σ) (ver : String) : String :=
  match st.node? ver with
  | some ⟨_, .ver k, _⟩ =>
    match k with
    | .base => "entry"
    | .value x =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => if ver.endsWith " written" then "write" else "binding"
    | .write _ _ (.value x) | .slots _ _ _ (.value x) =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => "write"
    | .write _ _ .effect | .slots _ _ _ .effect | .region .. => "call"
    | .write _ _ _ | .slots .. => "write"
    | .cond .. => "write through a reference"
    | .joined _ _ => "join"
    | .header .. => "header"
  | _ => "none"

/-- The kinds `kindOf` names, in a report's order. -/
def kinds : List String := ["entry", "binding", "write", "write through a reference", "join", "header", "call"]

end Fixture
