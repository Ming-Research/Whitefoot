import Fixtures.ArrivalMoments
import Fixtures.BodyReturns
import Fixtures.SelectedRuns
import Fixtures.SuppliedCallStates
import Fixtures.States
import Whitefoot.StateTypesProof
import Whitefoot.WriteBackStatements

/-!
# Where an update writes its call's result

`CallsWriteBack` (`Whitefoot/EntryReturnStatements.lean`) says that after the
call of an in-place update the act that writes the result writes at the place
the machine saved before the call (`WritesBackAt`), and that the result has the
type there (`Act.WritesTyped`). The programs here are run, and both are checked
at the return of each update: of a binding, of a field behind a reference of
the same function, and of one behind a reference parameter.

In the runs, `regions` records whether the target's root is no parameter's
referent, where the condition asks nothing. The separate indexed parameter
examples prove and refute `TargetRegions` with a nonempty row.

In the last programs the callee appends to the window the target is an element
of. Its row writes the window's `len` and `next`, which are no prefix of the
element [OP-12], and the path is read again in a store whose window has another
length. The state accepts the append both with a read of the whole window
and with the two writes alone. In both cases it can forward the length.
-/

namespace ReturnedWrites

open Kernel Fixture DeclaredPlaces StatementInstances
open ArrivalMoments (tracedOf tracedParams recorded)
open SelectedRuns (referentThereB)

/-- What is seen of an update whose callee returned.

- `place`: the act writes at the place the machine saved, by the path from the
  binding or by the one target the reference has there.
- `valid`: the reference the act writes through is valid and leads to storage
  of its type. A binding asks nothing.
- `typed`: `Act.WritesTyped`.
- `regions`: the target's root is no reference parameter's referent. -/
structure Update where
  pos : SPos
  place : Bool
  valid : Bool
  typed : Bool
  regions : Bool
  deriving BEq, Repr

/-- `WritesBackAt` and `Act.WritesTyped`, decided but for the regions. -/
def updateAt {σ : StateSetting} [DecidableEq σ.Ty] (pos : SPos) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (q : Place) : Act σ → Option Update
  | .write root path (.value x) _ => some {
      pos, valid := true, regions := true
      place := (referentBinding root).isNone && decide (placeUnder σ st v root path = some q)
      typed := (st.versionType root path).all fun ty => decide (st.tyOf (st.canon x) = some ty) }
  | .through ref path (.value x) _ =>
    let ty := (st.tyOf (st.canon ref)).bind σ.referent
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => some {
        pos, regions := (st.formal? t.root).isNone
        place := decide (throughPlace σ st v a.store ref t path = some q)
        valid := referenceValid st a v ref && resolvesB st v a ref &&
          match contentIn (evalAll σ v st) (st.canon ref), ty with
          | some h, some rty => referentThereB σ a.store rty h
          | _, _ => false
        typed := (ty.bind (pathTy σ · path)).all fun ty => decide (st.tyOf (st.canon x) = some ty) }
    | _ => some { pos, place := false, valid := false, typed := false, regions := false }
  | _ => none

/-- The updates of a run whose callee returned, from the checks `ks` of its
machines. `called` is the place the row of a frame saves for a call of a source
function, `ends` what the callee of an activation returned and the machine
after its last row, and `saved` changes the place saved. -/
def updatesIn {σ : StateSetting} [DecidableEq σ.Ty] (F : FactsSpec σ) (history : HistoryOf σ) (ks : List FactsCarry)
    (called : Machine SourcePt → Frame SourcePt → Option Place)
    (ends : ActId → List FactsCarry → Option (List Owned × Machine SourcePt)) (saved : Place → Place) : List Update :=
  let read := fun (k : FactsCarry) (g : Frame SourcePt) => arrivalRead σ F.hist F.referent (some k.records) [] g k.prev
  let valued := fun (k : FactsCarry) (g : Frame SourcePt) =>
    witnessValuation F.src (read k g) g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
  ks.zipIdx.filterMap fun (k, i) => do
    let g ← atPoint k.prev
    let q ← called k.prev g
    let later := ks.drop (i + 1)
    let (rs, atEnd) ← ends g.act later
    let (next, f) ← later.findSome? fun k' => do
      let f ← atPoint k'.prev
      guard (f.act == g.act)
      return (k', f)
    let .continuation _ before info (act :: _) := SymCode.into F.sym
        ((List.range 6).foldl (fun q _ => match SymCode.into F.sym q with
          | .step r _ => if r.tag == "" then q else r
          | _ => q) (SPt.of f.point)) | none
    let st0 ← stateAt F.sym F.derives (SPt.of g.point)
    let a := read k g
    let (a1, v1) ← takeActsWith history (valued next f) st0 before a (valued k g)
    let st := st0.applyAll before
    let store ← ((callPlaces σ st info v1 a1.store).map (·.2)).foldlM (fun s p => s.put p (atEnd.store.get? p)) a1.store
    let a2 := { a1 with store, history := F.hist atEnd.trace }
    let v2 := placed ((renewed st v1 (valued next f)).supply [(info.result, some (.owned (packResults rs)))]) a2
    updateAt g.point.pos (callContinuation σ st info) a2 v2 (saved q) act

/-- The updates of the run of a program of the fragment. -/
def updates (text : String) (saved : Place → Place := id) : List Update :=
  (treeOf text).toList.flatMap fun tree =>
    let src := readSource tree
    let code : SourceCode := { source := src, params := DeclaredPlaces.params }
    let F : FactsSpec (tracedOf (typeDeclsOf tree)) :=
      { src, sym := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) src, derives := ObligationProblem.derives
        hist := fun t => t, referent := referentBinding }
    updatesIn F recorded (RowActsInstances.Destructuring.carried code F)
      (fun m g => do
        let strand ← m.strand? []
        let .ok _ _ (.call _ _ [q] _) := execRow strand.reach (Code.rowAt code g.point g.act) m.store [] | none
        return q)
      (fun act later => (BodyReturns.calleeEnd code act later).map (·.2)) saved

/-! ## The programs -/

/-- `set t = f(move t)`. -/
def binding : String := BodyReturns.moved

private def holderDecl := BodyReturns.tokenDecl ++ "nocopy struct Holder {\n  count: u64;\n  token: Token;\n}\n\n"

/-- `set r^.a = f(move r^.a)`, `r` being a reference of `main`. -/
def reference : String := program holderDecl ["  let made = Token(number: 1_u64, mark: 2_u64);",
  "  let p = Holder(count: 8_u64, token: move made);", "  let r = &p;",
  "  set r^.token = bump(old: move r^.token);", "  let n = p.count;"]

/-- The same in a function that is passed the reference. -/
def parameter : String := program (holderDecl ++
    "fn edit(r: &Holder) -> made: u64 writes(r.token) {\n  set r^.token = bump(old: move r^.token);\n" ++
    "  return 1_u64;\n}\n\n")
  ["  let made = Token(number: 1_u64, mark: 2_u64);", "  let p = Holder(count: 8_u64, token: move made);",
   "  let n = edit(r: &p);"]

/-- A row that saved the first field of the target's binding instead. -/
def beside (q : Place) : Place := { q with path := [0] }

#eval StartedArguments.expect "the runs"
  ([binding, reference, parameter].flatMap (problems "updated")) []
#eval StartedArguments.expect "an update of a binding" (updates binding)
  [{ pos := [2], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "an update through a reference" (updates reference)
  [{ pos := [3], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "an update through a parameter" (updates parameter)
  [{ pos := [0], place := true, valid := true, typed := true, regions := false }]

-- The machine's write is elsewhere: only the place is refused.
#eval StartedArguments.expect "a write beside the target"
  ([binding, reference, parameter].map fun t => (updates t beside).map fun u => (u.place, u.valid, u.typed))
  [[(false, true, true)], [(false, true, true)], [(false, true, true)]]

end ReturnedWrites

/-! ## A parameter's region after its index was rebound -/

namespace ReturnedWrites.Indexed

open Kernel StateProbe

def observedParameter : FormalReads :=
  { parameter := "p", capture := "&p", mode := none, params := ["p", "i"], byValue := ["i"],
    result := "result", reads := [], writes := [{ path := [.index "i"] }],
    requirements := [], postconditions := [] }

def returned : State stSetting :=
  { nodes := [⟨"v", .ver .base, RelProbe.T.arr RelProbe.u64⟩, ⟨entryVerName "i", .ver .base, RelProbe.u64⟩],
    roots := [("p^", "v")], known := [("p^", observedParameter)] }

def rebound (supplied : Bool) : ArrivalAt stSetting :=
  let args : List (String × Held) :=
    [("p", .ref (pl "xs") []), ("xs", .owned (.fullArray [RelProbe.u 2, RelProbe.u 3]))]
  { arrive (("i", o 1) :: args) with entry := storeOf (if supplied then ("i", o 0) :: args else args) }

def paths (a : ArrivalAt stSetting) : List ObservationPath :=
  observedParameter.regions stSetting
    (frozenIndex returned a.entry (a.inputs observedParameter) observedParameter) false

-- The selected index distinguishes the two bindings even though both are in bounds.
example : paths (rebound true) = [[.index 0]] := rfl

theorem selects_entry : TargetRegions returned (rebound true) "p^" := by
  intro old root d formal ty typed path mem
  have same : ("p^", old) = ("p^", "v") := List.mem_singleton.mp root
  cases (Prod.mk.inj same).2
  change some observedParameter = some d at formal
  cases formal
  change some (RelProbe.T.arr RelProbe.u64) = some ty at typed
  cases typed
  change path ∈ [[ObservationStep.index 0]] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact fun _ _ => trivial

-- Reading the current binding instead would make the missing position appear valid.
theorem missing_entry : ¬ TargetRegions returned (rebound false) "p^" := by
  intro selects
  have bad := selects "v" List.mem_cons_self observedParameter rfl _ rfl [.missing] List.mem_cons_self
  exact bad

end ReturnedWrites.Indexed

/-! ## A callee that changes the target's window -/

namespace ReturnedWrites.Appending

open Kernel Fixture CallForms CallFormsTesting SuppliedCallStates

private def u8 : Ty := .int 8 false

/-- `set v[0] = f(old: v[0], window: &v)`, where `f` appends to `v`. The window
and the target are named by `window` and `target`, after the lines `before`.
`reads` says whether the row of `f` also reads the window. -/
def appending (what window target : String) (before : List String := []) (reads : Bool := true) : Prog :=
  { what, env := ends 0 4
    text := FirstCaseCorners.textOf (["fn push_and_bump(old: u8, window: &Slots<u8, 2>) -> made: u8 " ++
          (if reads then "reads(window), " else "") ++ "writes(window.len), writes(window.next) contract {",
        "  requires window^.len < window^.cap;", "  ensures window^.len == entry(window)^.len + 1_u64;", "} {",
        "  place_back(window: window, value: 5_u8);", "  return old +wrap 1_u8;", "}", ""] ++
      mainOf (["  let v = slots_new::<u8, 2>();", "  place_back(window: &v, value: 3_u8);"] ++ before ++
        [s!"  set {target}[0_u64] = push_and_bump(old: {target}[0_u64], window: {window});", "  let x = v[0_u64];", exits "x"]))
    picks := [("place_back", [slots2, u8], []), ("slots_new", [u8], [.lit 2]), ("place_back", [slots2, u8], [])]
    parts := [("push_and_bump", [("window", { path := [], selection := .measure "len" }),
      ("window", { path := [], selection := .window "next" })])]
    reads := if reads then [("push_and_bump", [("window", { path := [] })])] else []
    tys := [("v", .owned slots2), ("old", .owned u8), ("x", .owned u8), ("window", .ref (.one slots2)), ("r", .ref (.one slots2))] }

def byBinding : Prog := appending "an update beside an append" "&v" "v"
def byReference : Prog := appending "an update through a reference beside an append" "r" "r^" ["  let r = &v;"]
def writesAlone : Prog := appending "an update beside an append that reads nothing" "&v" "v" (reads := false)

instance (p : Prog) : DecidableEq p.setting.Ty := inferInstanceAs (DecidableEq MT)

/-- The updates of the run of a linked program. -/
def updates (p : Prog) (saved : Place → Place := id) : List Update :=
  p.linked.toList.flatMap fun l =>
    let F := p.facts l (p.sym l)
    let history := ArrivalMoments.recordedWith (σ := p.setting) ValidityDigest.step
    updatesIn F history (p.carried_ l F.sym (p.run l))
      (fun m g => match rowOf l m [] g with
        | some (.ok _ _ (.call (.source _) _ [q] _)) => some q
        | _ => none)
      (fun act later => later.findSome? fun k => do
        let strand ← k.prev.strand? []
        let h :: below :: _ := strand.frames | none
        guard (below.act == act && strand.pending.isEmpty)
        match rowOf l k.prev [] h with
        | some (.ok store events (.ret rs)) => some (rs, k.prev.afterRow [] store events)
        | _ => none) saved

/-- A row that saved the next slot of the window, the one the callee fills. -/
def nextSlot (q : Place) : Place := { q with path := q.path.dropLast ++ [1] }

-- The states accept all three programs and cover each machine of their runs.
-- A row of the two writes alone gives the length the callee forwards.
#eval report "updates beside an append" [byBinding, byReference, writesAlone]
#eval StartedArguments.expect "an update beside an append" (updates byBinding)
  [{ pos := [2], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "an update through a reference beside an append" (updates byReference)
  [{ pos := [3], place := true, valid := true, typed := true, regions := true }]
#eval StartedArguments.expect "a write to the slot the callee filled"
  ([byBinding, byReference].map fun p => (updates p nextSlot).map fun u => (u.place, u.valid, u.typed))
  [[(false, true, true)], [(false, true, true)]]

end ReturnedWrites.Appending
