import Whitefoot.StateSourceCode
import Std.Data.HashMap
import Fixtures.FragmentRelations
import Whitefoot.ObligationProblem.Derives

/-!
# The fragment's states over part L2's rows, by part L8's rules

The library's symbolic code of a source (`Whitefoot/StateSourceCode.lean`),
instantiated for the fragment reader's fragment, so that `Runs.lean` can decide
STATE-1 at every arrival of the runs of its cases. What the library reads of
typing, declarations and relations comes from the fragment's readers:
`FnInfo`'s types, `exprTy`, and `fnRelations` for each function's contract,
its loops' header invariants and its invariant statements. The declared
functions are the source's functions and the host function
`std::process::exit_status`. What a call of a function of several results
gives has a struct type with the results as its fields (`callTy`).

The setting extends part L7's `fragmentSetting` with what chapter 11 reads:
the ranges of the fragment's integer types, the provisional rows'
(`Provisional.lean`) values as the rows' Result values, the exact `+` and
`-` rows' result facts, the comparison rows, the truth rows, and the one
derivation's theory step (`Whitefoot/ObligationProblem/Theory.lean`). The fragment's cases have
one strand and no references, so none of their versions is written through a reference
or by a call's effect row, and none of their headers has a binder; `Runs.lean` reports
such kinds as zero. The setting has references, to a run of elements among
them, for the programs of `DeclaredPlaces.lean` and `PartEdges.lean`, and
handles of shared objects for `LeavingAtomic.lean`.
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

/-- An array has the declared length and a value of its element type in every
slot; a run a value of it in every part; a `Shared` is a handle; a declared struct or enum a value of its type for each field of the
struct or of the variant its tag names. `fuel` bounds the nesting. -/
def srcTypedIn (d : TypeDecls) : Nat → Owned → Whitefoot.Ty → Bool
  | 0, _, _ => false
  | fuel + 1, w, ty =>
    let holds := fun (fs : List (String × Whitefoot.Ty)) =>
      (partsOf w).length == fs.length &&
        ((partsOf w).zip fs).all fun (p, _, t) => p.any fun x => srcTypedIn d fuel x t
    match w, ty with
    | w, .int t => integerTyped t w
    | .agg false k .nil, .bool => decide (k ≤ 1)
    | .unit, .unit => true
    | w, .array t n => w.arraySlots.any fun ps =>
      ps.length == n && ps.toList.all fun p => p.any (integerTyped t)
    | w, .named ("[]" :: p) =>
      match w with
      | .agg false 0 ps => ps.toList.all fun x => x.any fun x => srcTypedIn d fuel x (namedType p)
      | _ => false
    | w, .named ("Array" :: n :: e :: p) => w.arraySlots.any fun ps =>
      some ps.length == n.toNat? && ps.toList.all fun x => x.any fun x => srcTypedIn d fuel x (namedType (e :: p))
    | .handle _, .named ["Shared", e] => (List.lookup e intTyNames).isSome
    | _, .named ["Shared", _] => false
    | w, .named [n] =>
      match d.structs.lookup n, d.enums.lookup n with
      | some fs, _ => tagOf w == some 0 && holds fs
      | none, some vs => ((tagOf w).bind fun k => vs[k]?).any fun (_, fs) => holds fs
      | none, none => true
    | _, .named _ => true
    | _, _ => false

/-- A value of a type of the fragment or one a source declares. -/
def srcTyped (w : Owned) (ty : Whitefoot.Ty) (d : TypeDecls := {}) : Bool := srcTypedIn d 16 w ty

/-- An array's `len` is its length, a constant measure. -/
def srcMeasureFacts : Whitefoot.Ty → String → Term → Term → List Rel
  | .array _ n, "len", _, res => [.cmp .eq res (.lit 64 false n)]
  | ty, "len", _, res => ((namedArray ty).map fun (n, _) => Rel.cmp .eq res (.lit 64 false n)).toList
  | _, _, _, _ => []

/-- An operation row's Result value at machine values: the provisional row
of the name and type arguments `rowKeyOf` joined. -/
def rowApply (r : String) (ws : List Owned) : Option Owned :=
  let (row, targs) := rowKeyParts r
  (operation row targs ws).toOption

/-- The cells by which a run of an array's elements is formed [REF-4]: the
elements in the order of their offsets, one slot each. -/
def arrayCells : TypeCells Whitefoot.Ty where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem := elementTy
  window _ := false
  subscript _ := directSubscript
  rangeKind ty := (elementTy ty).map fun _ => .contiguous
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive ty := match ty with
    | .int _ => true
    | _ => false
  scalar _ v := v.isInt 64 false
  releaseAction _ := false
  word := .int .u64

theorem arrayCells_lawful : LawfulCells arrayCells :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ => ⟨fun _ h => h, fun _ _ _ _ h => h⟩, fun _ _ => rfl,
    fun _ h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h Bool.false_ne_true, fun _ _ => ⟨rfl, rfl⟩, rfl,
    fun _ h => absurd h Bool.false_ne_true, fun _ => rfl⟩

/-- What chapter 11 reads of the fragment and of the types a source declares,
beside part L7's `fragmentSettingOf`. -/
def sourceStateSettingOf (d : TypeDecls) : StateSetting :=
  { toRelSetting := fragmentSettingOf d
    truth := Whitefoot.Ty.bool
    rangeCells := some arrayCells
    typed := fun w ty => srcTyped w ty d
    range := srcRange
    rowCmp := cmpOfRow
    rowTruth := truthOfRow
    rowFacts := exactRowFacts
    commutes := exactRowCommutes
    apply := rowApply
    measureFacts := srcMeasureFacts
    constBounds := fun _ => none
    rowPaths := fun f x => (((d.reads.lookup f).getD []).filter (·.1 == x)).map fun (_, p, m) =>
      { path := p.map SStep.field, selection := (m.map SRowSelection.measure).getD .whole }
    rowWrites := fun f => ((d.writes.lookup f).getD []).map fun (x, p) => (x, { path := p.map SStep.field })
    component := fun f => [f]
    carriedClause := fun (k : Nat) => ((d.invariants[k]?).map (·.2)).getD ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := ObligationProblem.contra (fragmentSettingOf d)
    theorySup := ObligationProblem.sup (fragmentSettingOf d)
    partSteps := d.partSteps
    -- The nesting `srcTyped` admits.
    partDepth := 16 }

instance (d : TypeDecls) : DecidableEq (sourceStateSettingOf d).Ty := inferInstanceAs (DecidableEq Whitefoot.Ty)

/-- The setting of the fragment's cases. -/
abbrev sourceStateSetting : StateSetting := sourceStateSettingOf {}

abbrev SrcState := State sourceStateSetting

/-- The one derivation. -/
def srcDerives {d : TypeDecls} : State (sourceStateSettingOf d) → Obligation → Bool :=
  ObligationProblem.derives

/-! ## What the library's code reads of the fragment -/

/-- The type of a literal's value. -/
def litTy : Owned → Option Whitefoot.Ty
  | .int bits signed _ => some (oldInt bits signed)
  | .unit => some .unit
  | _ => none

/-- Each function of the source with the type of what a call of it gives. -/
def resultsOf (fis : List FnInfo) : List (String × Whitefoot.Ty) :=
  fis.filterMap fun fi => (callTy fi.fn.name fi.results).map (fi.fn.name, ·)

/-- The name a contract gives what a call returns: the function's one
result's, or for a list a name no source writes. -/
def resultName (fi : FnInfo) : String :=
  match fi.fn.results with
  | [r] => r
  | _ => "(results)"

/-- A function's contract as a call reads it: its requirements and its
postconditions with their measures read, a routed postcondition left out. A
postcondition of a function of several results reads each as a field of what
the call returns. -/
def contractOf (fi : FnInfo) (ws : List Written) : Contract :=
  let inList : List (String × Term) := match fi.fn.results with
    | [] | [_] => []
    | rs => rs.map fun r => (r, .field (.name (resultName fi)) r)
  { params := fi.fn.params, result := resultName fi,
    requires := (ws.filter fun w => w.place == PlaceKind.requirement).filterMap (·.resolved),
    ensures := (ws.filter fun w => w.place == PlaceKind.postcondition).filterMap fun w =>
      w.resolved.map fun s => ({ route := none, body := s.substMany inList } : Ensures) }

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

/-- A loop's separation certificate, its measures read: its two names and the
loop's binder are `u64`s, and another name has its type in scope at the loop. -/
def separationOf (fi : FnInfo) (pos : SPos) (d : TypeDecls) : Option SeparationCertificate := do
  let s ← stmtAt fi.fn.body pos
  let c ← RelRead.separation s.stmt
  let counted := [c.lower, c.higher] ++ bindsIn s.stmt 0
  let tyOf : String → Option Whitefoot.Ty := fun x =>
    if counted.contains x then some (Whitefoot.Ty.int .u64) else (fi.scopeTys pos).lookup x
  let read := Term.measures (fragmentSettingOf d) tyOf
  return { c with steps := c.steps.map fun
    | .cmp op a b => .cmp op (read a) (read b)
    | .named n args => .named n (args.map read)
    | .scaled m op a b => .scaled m op (read a) (read b) }

/-- What the library's symbolic code reads of a fragment source, each
function's relations read once: its entry, its declared functions, typing
by `FnInfo`'s binding types and `exprTy`, and its relations. The fragment's
cases have no shared objects and no references. -/
def sourceParams (src : Source) (fis : List FnInfo) (d : TypeDecls := {}) :
    SourceStateParams (sourceStateSettingOf d) :=
  let rels : List (String × FnInfo × List Written) := fis.map fun fi => (fi.fn.name, fi, fnRelations fi)
  let relsOf := fun (f : SourceFn) => ((rels.lookup f.name).map (·.2)).getD []
  let entry := fun (f : SourceFn) => (rels.lookup f.name).map fun (fi, ws) =>
    ({ fn := fi.fn.name, params := fi.params.map (fun (x, ty) => (x, ty, (referentTy ty).isSome)), contract := contractOf fi ws,
       ranges := fi.params.filterMap fun (x, ty) => ((referentTy ty).bind runElement).map fun _ => (x, .contiguous),
       ctx := {} } : EntrySig (sourceStateSettingOf d))
  let statusTy := Whitefoot.Ty.named ["std", "process", "ExitStatus"]
  let exitStatus : DeclaredFn (sourceStateSettingOf d) :=
    { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
      resultTy := statusTy, ctx := { params := [("code", Whitefoot.Ty.int .u8)], results := [("result", statusTy)] } }
  let declared := fun (name : String) =>
    if name == "std::process::exit_status" then some exitStatus
    else
      (rels.lookup name).bind fun (fi, ws) => (callTy fi.fn.name fi.results).map fun ty =>
        ({ params := fi.fn.params, contract := contractOf fi ws, resultTy := ty,
           ctx := { params := fi.params, results := [(resultName fi, ty)] } } : DeclaredFn (sourceStateSettingOf d))
  { entry, declared, litTy,
    exprTy := fun f pos e => (rels.lookup f.name).bind fun (fi, _) => exprTy src (resultsOf fis) (fi.scopeTys pos) e d,
    refOf := refTy,
    stateOf := sharedState,
    headerInvariants := fun f q => headerInvs (relsOf f) q,
    localInvariant := fun f pos => localInv (relsOf f) pos,
    separation := fun f pos => (rels.lookup f.name).bind fun (fi, _) => separationOf fi pos d,
    rowReading := fun st r args =>
      if (rowKeyParts r).1 == "array_filled" then some .always
      else (readOccurrence kernelTy? st r args).map (.occurrence (Inventory.of []) []) }

/-- The symbolic code of a source, its functions read by `fnInfos`. -/
def srcCode (src : Source) (fis : List FnInfo) (d : TypeDecls := {}) : SrcCode (sourceStateSettingOf d) :=
  Kernel.srcCode params (sourceParams src fis d) src

/-- What fails of the headers' summaries in the final states [REF-1]: each
holder of a header whose reference, in the entering input or a next-header
input that is not contradictory, has no location, or one that would change
the header's. A function whose headers' summaries did not
settle is reported too. -/
def summaryGaps {σ : StateSetting} (c : SrcCode σ) (states : SPt → Option (State σ)) : List String :=
  let headers := c.table.filterMap fun (q, i) => match i with
    | .header e acts h => some (q, (e, acts), h)
    | _ => none
  c.unsettled.map (s!"{·}: its headers' summaries do not settle") ++ headers.flatMap fun (q, entering, h) =>
    let inputs := (entering :: (c.nexts.lookup q).getD []).filterMap fun (p, acts) =>
      (states p).map (·.applyAll acts)
    (inputs.filter fun st => !basisContradictory σ st).flatMap fun st =>
      h.summaries.filterMap fun (r, ls) =>
        let given := (st.rootVer r).toList.flatMap st.locations
        if !given.isEmpty && given.foldl joinLoc ls == ls then none
        else some s!"{q.fn} at {q.pos}: the header does not describe an input's {r}"

/-- A path with every subscript standing for any offset [STATE-5]. -/
def anyOffsets (p : SPath) : SPath :=
  p.map fun | .index _ => .index "*" | s => s

/-- Whether the listed place `c` takes in the place `d`: `d` is at or below
`c`, or is the same measure's word. Below a known prefix any value may have
`c`'s own path. -/
def takesIn (c d : ChangedPlace) : Bool :=
  let own := fun (p : SPath) (e : ChangedPlace) =>
    let p := anyOffsets p
    let q := anyOffsets e.path
    if c.word.isNone then p.isPrefixOf q else p == q && c.word == e.word
  match c.above, d.above with
  | none, none => own c.path d
  | none, some R => c.word.isNone && (anyOffsets c.path).isPrefixOf (anyOffsets R)
  | some R, none => (anyOffsets R).isPrefixOf (anyOffsets d.path) &&
      (List.range (d.path.length + 1)).any fun k => R.length ≤ k && own c.path { d with path := d.path.drop k }
  | some R, some R' => (anyOffsets R).isPrefixOf (anyOffsets R') && own c.path { d with above := none }

/-- The versions between a root's version `start` at a next-header input and
the entering one `stop`, followed through the nodes `newer` than the entering
state's, and what each writes that no place of `listed` takes in. `places`
gives the places a row's entry has below a reference value. A row that keeps
places of its window writes the whole window and then puts back what the row
gives, so its own writes are passed over for the places it changes. -/
def unlistedWrites {σ : StateSetting} (newer : List (SNode σ)) (listed : List ChangedPlace)
    (places : String → String → RowRegion → Option (List ChangedPlace)) (start stop : String) : List String :=
  let covered := fun (what : String) (cs : Option (List ChangedPlace)) =>
    match cs with
    | none => [s!"{what} at an unknown place"]
    | some cs => (cs.filter fun d => !listed.any (takesIn · d)).map fun d => s!"{what} at {repr d}"
  let keeps := fun (c : TableCall) => σ.rowChanges c.callee != σ.rowWrites c.callee
  let (reached, _, out) := newer.foldl (fun (acc : List String × List TableTarget × List String) n =>
    let (reached, over, out) := acc
    if !reached.contains n.name then acc else
    match n.kind with
    | .ver (.write old p _) => (old :: reached, over, out ++ covered s!"{n.name}: a write" (some [{ path := p }]))
    | .ver (.slots old src p _) =>
      (old :: reached, over, out ++ covered s!"{n.name}: a write through a reference" (places src.root src.ref { path := p }))
    | .ver (.region old before src row) =>
      (old :: reached, over, if over.any (fun t => t.src == src && t.before == before) then out
        else out ++ covered s!"{n.name}: a call's write" (places src.root src.ref row))
    | .ver (.stored old c _ t) =>
      if keeps c then
        (old :: reached, t :: over, out ++ (σ.rowChanges c.callee).flatMap fun (_, row) =>
          covered s!"{n.name}: a row's change" (places t.src.root t.src.ref row))
      else (old :: reached, over, out)
    | .ver (.cond _ _ a b) => (a :: b :: reached, over, out)
    | .ver (.joined _ ins) => (ins ++ reached, over, out)
    | .ver (.header e cs _) => (e :: reached, over, out ++ covered s!"{n.name}: an inner loop" (some cs))
    | .ver (.value _) => (reached, over, out ++ [s!"{n.name}: a new value"])
    | _ => (reached, over, out ++ [s!"{n.name}: another version"])) ([start], [], [])
  out ++ ((reached.filter fun x => x != stop && !newer.any (·.name == x)).map fun x =>
    s!"the older version {x} is not {stop}")

/-- What each next-header input's versions write that the header does not
list [STATE-5], for every root the header does not list whole. -/
def writeGaps {σ : StateSetting} (c : SrcCode σ) (states : SPt → Option (State σ)) : List String :=
  let headers := c.table.filterMap fun (q, i) => match i with
    | .header e acts h => some (q, (e, acts), h)
    | _ => none
  headers.flatMap fun (q, (e, acts), h) =>
    match (states e).map (·.applyAll acts) with
    | none => []
    | some entering =>
      ((c.nexts.lookup q).getD []).flatMap fun (p, acts) =>
        match (states p).map (·.applyAll acts) with
        | none => []
        | some st =>
          let newer := st.nodes.take (st.nodes.length - entering.nodes.length)
          let places := fun (root ref : String) (row : RowRegion) =>
            let ls := (st.locations ref).filter (·.root == root)
            if ls.isEmpty then none else ls.mapM fun l => (l.changed row).map (·.2)
          entering.roots.flatMap fun (r, stop) =>
            let listed := (h.writes.filter (·.1 == r)).map (·.2)
            if listed.any (·.whole) || h.summaries.any (·.1 == r) || (h.counted.map (·.root)) == some r then [] else
            match st.rootVer r with
            | none => []
            | some start => (unlistedWrites newer listed places start stop).map fun why =>
              let kind := if entering.known.any (·.1 == r) then "parameter" else "binding"
              s!"{q.fn} at {q.pos}: the header does not list for the {kind} {r} what the input from {p.pos} has, {why}"

instance : Hashable SourcePt := ⟨fun p => hash (SPt.of p)⟩

/-- Every point's state, by part L8's rules with the one derivation. -/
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
      | some ⟨_, .val .own, _⟩ | some ⟨_, .val (.handed _), _⟩ => "call"
      | _ => if ver.endsWith " written" then "write" else "binding"
    | .write _ _ (.value x) | .slots _ _ _ (.value x) =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ | some ⟨_, .val (.handed _), _⟩ => "call"
      | _ => "write"
    | .write _ _ .effect | .slots _ _ _ .effect | .region .. | .stored .. => "call"
    | .write _ _ _ | .slots .. => "write"
    | .cond .. => "write through a reference"
    | .joined _ _ => "join"
    | .header .. => "header"
  | _ => "none"

/-- The kinds `kindOf` names, in a report's order. -/
def kinds : List String := ["entry", "binding", "write", "write through a reference", "join", "header", "call"]

end Fixture
