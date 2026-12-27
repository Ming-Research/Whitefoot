import Fixtures.SuppliedCallStates
import Whitefoot.SuppliedConditions

/-!
# What is refused of calls of library and host functions, and what they rest on (#2023)

The programs of `SuppliedCallStates.lean` are accepted. Here each has a variant
the states refuse, and each condition of `SuppliedConditions.lean` has an
instance that meets it and one that does not, read on the definitions a program
is linked with.
-/

namespace SuppliedCallConditions

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

private def u8 : Ty := .int 8 false
private def owned (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .owned t)

/-- Whether a program is refused, and each refusal is of this kind. -/
def refusedFor (p : Prog) (why : String) : List String :=
  let found := p.refused
  if !found.isEmpty && found.all fun r => (r.splitOn why).length > 1 then [] else [s!"{p.what}: refused for {found}"]

/-! ## Requirements at the call -/

-- `place_back` requires room, which a window of one slot has once.
#eval FirstCaseCorners.expectNone "a full window" (refusedFor (placing 2) "a requirement at")

private def smallDecl := ["fn small(x: u8) -> r: u8 pure contract {", "  requires x <= 5_u8;", "} {", "  return x;", "}", ""]

/-- A list of two results, one or both of them calls of `small`. -/
private def listing (what first second : String) (code : Int := 34) : Prog :=
  { what, env := ends 0 code
    text := FirstCaseCorners.textOf (smallDecl ++ ["fn pair(b: u8) -> (first: u8, second: u8) pure {",
        s!"  return {first}, {second};", "}", ""] ++
      mainOf ["  let (a, c) = pair(b: 4_u8);", "  let t = a *wrap 10_u8;", "  let s = t +wrap c;", exits "s"])
    own := [("pair results", record [("first", u8), ("second", u8)])], tys := owned ["x", "b", "a", "c", "t", "s"] u8 }

#eval report "calls in a result list" [
  listing "a call and a value" "small(x: 3_u8)" "b", listing "two calls of one function" "small(x: 3_u8)" "small(x: 4_u8)"]
#eval FirstCaseCorners.expectNone "an unmet requirement in a result list"
  (refusedFor (listing "the first call" "small(x: 9_u8)" "b") "a requirement at" ++
    refusedFor (listing "the second call" "small(x: 3_u8)" "small(x: 9_u8)") "a requirement at")

/-! ## One function at two types -/

-- With the declarations of the two instances exchanged, neither call is
-- formed: its argument is of another type.
#eval FirstCaseCorners.expectNone "exchanged declarations" <|
  match forms.find? (·.what == "one function at two types") with
  | some p => refusedFor { p with declaredAs := [("release#2", "release#3"), ("release#3", "release#2")] } "is not formed"
  | none => ["no such program"]

/-! ## Host calls -/

/-- Whether the state at a statement of `main` derives that a binding has a
value. -/
def derivesAt (p : Prog) (pos : SPos) (x : String) (n : Int) : Bool :=
  (p.linked.map fun l => ((Kernel.statesOf (p.sym l) p.derives).lookup { fn := "main", pos }).any fun st =>
    [Cmp.ge, .le].all fun op =>
      p.derives st (.holds .localInvariant 0 (.rel (.cmp op (.name x) (.lit 8 false n))) none)).getD false

def stirred : Prog :=
  { what := "a host call that does not wait and writes through a reference", env := ends 0 9 [codeV 4] [.owned (codeV 50)]
    text := FirstCaseCorners.textOf (mainOf ["  let x = 1_u8;", "  let y = 2_u8;",
      "  let a = std::probe::stir(left: &x, into: &y);", "  let t = x;", "  let u = y;", exits "9_u8"])
    tys := owned ["x", "y", "a", "t", "u"] u8 }

/-- What is wrong of the facts on both sides of a host call, the third
statement of `main`: it reads through `x` and writes through `y`. -/
private def factProblems (p : Prog) : List String :=
  FirstCaseCorners.problem (derivesAt p [2] "y" 2) s!"{p.what}: the value before the call is not derived" ++
    FirstCaseCorners.problem (derivesAt p [3] "x" 1) s!"{p.what}: the call loses a value it only reads" ++
    FirstCaseCorners.problem (!derivesAt p [3] "y" 2) s!"{p.what}: a value from before the call is derived of what it wrote"

#eval report "host calls" [stirred]
#eval FirstCaseCorners.expectNone "facts over a host call" <|
  factProblems stirred ++ ((forms.filter (·.what == "a waiting host call of three results")).flatMap factProblems)

-- The row consumes the ticket. The call of renew returns, and passes both
-- the ticket and the increment in its control.
private def movedArgument : Option Bool := do
  let p ← forms.find? (·.what == "in-place updates by host functions")
  let l ← p.linked
  (p.run l).findSome? fun m => (readyOf m).findSome? fun (s, f) => do
    let .ok store _ (.host fn args _ _ _ _) ← rowOf l m s f | none
    guard (fn == "std::probe::renew")
    let q := Place.binding f.act (binderName "t" [1])
    guard (m.store.get? q == some (.owned (ticketV 1)) && (store.get? q).isNone)
    let d ← p.declared l.src fn
    let ps : List (RootEntry p.setting.toRelSetting) :=
      (d.ctx.params.zip ((store.get? q).toList ++ [.owned (codeV 6)])).map fun ((x, ty), h) =>
        ⟨x, .binding f.act x, h, ty⟩
    return decide (HostValuesAgree ps args) && args == [ticketV 1, codeV 6]

#guard movedArgument == some true

-- Two plain writes followed by a range, as for read_at. Check the type
-- at every selected place, including the last one of a partial answer.
private def rangeWrites (n : Nat) (values : List Held) : Bool :=
  let base := Place.binding ([], 0) "bytes"
  let cells := (List.range n).map fun i => base.below [i]
  let a := Place.binding ([], 0) "a"
  let b := Place.binding ([], 0) "b"
  let ps : List (RootEntry stirred.setting.toRelSetting) :=
    [⟨"a", a.root, .ref a, .ref (.one u8)⟩, ⟨"b", b.root, .ref b, .ref (.one u8)⟩,
     ⟨"dest", base.root, .range base.run cells, .ref (.run false u8)⟩]
  let names := ["a", "b", "dest"]
  let places := names.flatMap (selectedBy ps)
  let types := ps.filterMap fun e => stirred.setting.referent e.ty
  places == [a, b] ++ cells && (values.zip types).all fun (v, ty) => typedHeld stirred.setting v ty

private def bytes (n : Nat) := List.replicate n (Held.owned (codeV 1))
#guard rangeWrites 0 (bytes 2)
#guard rangeWrites 3 (bytes 5)
#guard rangeWrites 3 (bytes 4)
#guard !rangeWrites 3 (bytes 4 ++ [.owned .unit])
#guard !rangeWrites 3 (bytes 3 ++ [.owned .unit])

private def leaving (after : List String) : Prog :=
  let nothing : Owned := .agg false 0 .nil
  { what := "a call that ends the execution", env := answering [(([], 0), nothing), (([], 1), nothing), (([], 2), .unit)]
    text := FirstCaseCorners.textOf (mainOf (["  let e = std::probe::exit();", "  let s = std::process::exit_status(code: 3_u8);",
      "  std::process::exit_now(exit: &e, status: move s);"] ++ after ++ [exits "0_u8"]) " waits")
    tys := [("e", .owned (.named (.host "std::process::ProcessExit") [] [] [])),
      ("s", .owned (.named (.host "std::process::ExitStatus") [] [] []))] ++ owned ["d"] u8 }

#eval report "the end of an execution" [leaving [], leaving ["  let d = 3_u8 - 2_u8;"]]
-- The row of `exit_now` takes both parameters, but the host receives
-- just the status. Compare with the actual arguments and with a missing status.
private def exitArguments (p : Prog) : Option (Bool × Bool) := do
  let l ← p.linked
  (p.run l).findSome? fun m => (readyOf m).findSome? fun (s, f) => do
    let .ok _ _ (.endExecution fn args _ _) ← rowOf l m s f | none
    let d ← p.declared l.src fn
    let [(x, tx), (y, ty)] := d.ctx.params | none
    let status ← m.store.get? (Place.binding f.act (binderName "s" [1]))
    let ps : List (RootEntry p.setting.toRelSetting) :=
      [⟨x, .binding f.act x, .ref (Place.binding f.act (binderName "e" [0])), tx⟩,
       ⟨y, .binding f.act y, status, ty⟩]
    return (decide (HostValuesAgree ps args), decide (HostValuesAgree ps []))

#guard exitArguments (leaving []) == some (true, false)

-- The statements after the call are judged though the run never reaches them.
#eval FirstCaseCorners.expectNone "an operation after the end" (refusedFor (leaving ["  let d = 2_u8 - 3_u8;"]) "refused")

/-! ## The state a close hands back -/

private def bound : String × Stated := ("m", .rel (.cmp .le (.field (.name "m") "inner") (.lit 8 false 9)))

/-- The caller adds to a field of the state the close hands back, a sum that
is in range by the invariant of the state's type alone. -/
private def metered (marker : String) (carried : Bool) : Prog :=
  { what := s!"a {marker}close of a state with{if carried then "" else " no"} invariant", env := ends 0 205
    text := FirstCaseCorners.textOf (["struct Meter {", "  inner: u8;", "}", ""] ++ mainOf ["  let made = Meter(inner: 5_u8);",
      "  let h = shared_new::<Meter>(value: made);", s!"  let r = {marker}shared_close::<Meter>(shared: move h);",
      "  let n = match r {", "    Some(value: v) => {", "      let t = v.inner + 200_u8;", "      give t;", "    }",
      "    None() => {", "      give 0_u8;", "    }", "  }", exits "n"] " waits")
    picks := [("shared_new", [ownTy "Meter"], []), ("shared_close", [ownTy "Meter"], [])]
    own := [("Meter", record [("inner", u8)])], carried := if carried then [(ownTy "Meter", bound)] else []
    tys := owned ["made", "v"] (ownTy "Meter") ++ owned ["h"] (shared (ownTy "Meter")) ++
      owned ["r"] (optional (ownTy "Meter")) ++ owned ["t", "n"] u8 }

#eval report "closed states" [metered "" true, metered "spawn " true]
#eval FirstCaseCorners.expectNone "a closed state with no invariant"
  (refusedFor (metered "" false) "refused" ++ refusedFor (metered "spawn " false) "refused")

/-! ## The two declarations (`DeclarationAgrees.contract`) -/

/-- What a caller reads of an instance has its declaration's contract, with
only the invariants of a closed state beside it. -/
theorem declared_contract {app : Specialization} {σ : StateSetting} {ty : MT → Option σ.Ty} {d : DeclaredFn σ}
    (h : app.declared σ ty = some d) :
    d.contract = app.contract.promising (if app.fn.name == "shared_close" then closedInvariants σ d.resultTy else []) := by
  simp only [Specialization.declared, bind, Option.bind, pure] at h
  split at h
  · cases h
  · split at h
    · split at h
      all_goals
        dsimp only at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h
          subst h
          simp_all [Contract.promising]
    · cases h

/-- So a contract with one more postcondition is another: the condition fails
where the caller reads one the trusted base does not speak of, and where the
trusted base speaks of the closed state's invariants itself. -/
theorem promising_more (c : Contract) (more : List Ensures) (e : Ensures) :
    (c.promising more).promising [e] ≠ c.promising more := by
  intro same
  have lengths := congrArg (·.ensures.length) same
  simp [Contract.promising] at lengths

-- The state's invariant is such a clause, so the second case is not empty.
#guard (metered "" true).linked.any fun l =>
  ((metered "" true).declared l.src "shared_close#1").any fun d => (closedInvariants (metered "" true).setting d.resultTy).length == 1
#guard ((metered "" true).spec? "shared_close#1").any (·.contract.ensures.isEmpty)

/-! ## What the definitions do -/

/-- The machine at whose entry a frame runs the definition of index `i`, and
that of its return, each with the frame. A frame that waits at the entry while
another strand steps is one run. -/
def definitionRuns (l : Linked) (ms : List (Machine SourcePt)) (i : Nat) :
    List ((Machine SourcePt × StrandId × Frame SourcePt) × (Machine SourcePt × Store × List Owned)) :=
  let at_ := ms.flatMap fun m => (readyOf m).filterMap fun (s, f) =>
    if f.point.fn == suppliedFn && f.point.pos == [i] then some (m, s, f) else none
  let entries := (at_.filter fun (_, _, f) => f.point.phase == 0).foldl (init := []) fun done x =>
    if done.any fun y => y.2.1 == x.2.1 && y.2.2.act == x.2.2.act then done else done ++ [x]
  entries.filterMap fun (m, s, f) =>
    (at_.findSome? fun (m', s', f') => if s' == s && f'.act == f.act then
      match rowOf l m' s' f' with
      | some (.ok store _ (.ret rs)) => some (m', store, rs)
      | _ => none
      else none).map fun last => ((m, s, f), last)

/-- What a definition's parameters hold at its entry. -/
def enteredWith (p : Prog) (l : Linked) (m : Machine SourcePt) (f : Frame SourcePt) (name : String) :
    List (RootEntry p.setting.toRelSetting) :=
  ((p.declared l.src name).map fun d => d.ctx.params.filterMap fun (x, ty) =>
    (m.store.get? (.binding f.act x)).map fun held =>
      ({ name := x, root := .binding f.act x, held, ty } : RootEntry p.setting.toRelSetting)).getD []

/-- The library case of `EntryComparedApart` on the linked machine. Even
with two empty windows, `append` writes both lengths. Both bindings of
each reference must agree, including in the control that aliases them. -/
private def appendEntry (source : String) : Option Bool := do
  let p : Prog := {
    what := "two window parameters"
    text := FirstCaseCorners.textOf (mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      s!"  append(destination: &a, source: &{source});", exits "0_u8"])
    picks := [("slots_new", [u8], [.lit 1]), ("slots_new", [u8], [.lit 1]), ("append", [slots1, slots1], [])]
    tys := owned ["a", "b"] slots1, env := ends 0 0 }
  let l ← p.linked
  let d ← p.declared l.src "append#2"
  let sig : EntrySig p.setting := {
    fn := "append#2", params := d.ctx.params.map fun (x, ty) => (x, ty, true)
    contract := d.contract, ctx := d.ctx }
  let (m, s, f) ← (p.run l).findSome? fun m =>
    ((readyOf m).find? fun (_, f) => f.point == suppliedPt 2).map fun (s, f) => (m, s, f)
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
  let roots := (entryFrame p.setting sig a).roots
  guard (roots.length == 2 && roots.all fun e => m.store.get? (.binding f.act (entryName e.name)) == some e.held)
  return comparedApart p.setting sig a.entry roots

#guard appendEntry "b" == some true
#guard appendEntry "a" == some false

/-- Whether each run of a definition does what its table row says
(`rowExecuted`), with its store at the return as `alter` gives it. -/
def rowFollowed (p : Prog) (i : Nat) (name : String) (alter : Store → Store := id) : Option (List Bool) := do
  let l ← p.linked
  let d ← p.declared l.src name
  return (definitionRuns l (p.run l) i).map fun ((m, _, f), (_, store, rs)) =>
    rowExecuted p.setting name (enteredWith p l m f name)
      { name := d.contract.result, root := .binding f.act d.contract.result, held := .owned (packResults rs), ty := d.resultTy }
      m.store (alter store)

private def windowPlace : Place := Place.binding ([], 0) (binderName "w" [0])

#guard rowFollowed (placing 1) 1 "place_back#1" == some [true]
-- A definition that places another value, and one that places none.
#guard rowFollowed (placing 1) 1 "place_back#1" (fun s =>
  (s.put (windowPlace.below (Layout.slotPath 0)) (some (.owned (codeV 8)))).getD s) == some [false]
#guard ((placing 1).linked.bind fun l => ((placing 1).run l).head?).any fun m =>
  rowFollowed (placing 1) 1 "place_back#1" (fun _ => m.store) == some [false]
-- The row gives a value at those operands, so the condition asks something.
#guard (placing 1).linked.any fun l => (definitionRuns l ((placing 1).run l) 1).any fun ((m, _, f), _) =>
  (storeGives (placing 1).setting "place_back" m.store (enteredWith (placing 1) l m f "place_back#1")).isSome

/-- Whether each close `metered` makes hands back the state its object held
(`ClosesHandBackState`): the value is that of the state of the object the
handle names, in a machine of the definition's run in which no strand holds the
object. It is none where the close gives no `Some`, of which the condition says
nothing. `alter` changes what the definition returns, and `stand` each machine
of its run. -/
private def handsBack (p : Prog) (alter : Owned → Owned := id) (stand : Machine SourcePt → Machine SourcePt := id) :
    Option (List (Option Bool)) := do
  let l ← p.linked
  let d ← p.declared l.src "shared_close#1"
  let ms := p.run l
  return (definitionRuns l ms 1).map fun ((m, s, f), (_, _, rs)) =>
    let runs := (ms.filter fun n => (readyOf n).any fun (s', f') => s' == s && f'.act == f.act).map stand
    (closedState? p.setting.toRelSetting d.resultTy (alter (packResults rs))).map fun w =>
      (enteredWith p l m f "shared_close#1").any fun e => match e.held with
        | .owned (.handle o) => runs.any fun n =>
          n.strands.all (fun y => !y.holding.contains o) &&
            (match n.store.get? { root := .state o, path := [] } with
              | some (.owned v) => v == w
              | _ => false)
        | _ => false

/-- The result with `Some` of another state. -/
private def anotherState : Owned → Owned
  | .agg b tag _ => .agg b tag (Parts.ofList [some (.agg false 0 (Parts.ofList [some (codeV 6)]))])
  | v => v

/-- The machine with every object held by every strand. -/
private def allHeld (m : Machine SourcePt) : Machine SourcePt :=
  { m with strands := m.strands.map fun y => { y with holding := m.objects.map (·.1) } }

#guard ["", "spawn "].all fun marker => handsBack (metered marker true) == some [some true]
-- A definition that hands back another value, and a state only read while a
-- strand holds the object.
#guard ["", "spawn "].all fun marker => handsBack (metered marker true) (alter := anotherState) == some [some false]
#guard ["", "spawn "].all fun marker => handsBack (metered marker true) (stand := allHeld) == some [some false]

/-- The targets of the calls in `main`, in the order of the text, each with
whether it closes a handle. -/
private def closing (p : Prog) : Option (List (String × Bool)) :=
  p.linked.map fun l => ((List.range p.text.length).filterMap (l.prm.target "main" ·)).map fun t => (t.name, t.closes)

-- The conditions on a close speak of its instance's name (`Reader.Closes`).
#guard ["", "spawn "].all fun marker => closing (metered marker true) ==
  some [("shared_new#0", false), ("shared_close#1", true), ("std::process::exit_status", false)]
#guard closing (placing 1) ==
  some [("slots_new#0", false), ("place_back#1", false), ("std::process::exit_status", false)]

/-! ## Frames inside a definition (`Reader.InSource`) -/

/-- The code without a state at one point. -/
private def without (p : Prog) (l : Linked) (q : SourcePt) : SrcCode p.setting :=
  let c := p.sym l
  { c with table := c.table.filter fun e => e.1 != SPt.of q }

private def beside : Prog :=
  { metered "spawn " true with
    what := "a close beside its caller"
    text := ((metered "spawn " true).text.replace "  let n = match r" "  let k = 1_u8;\n  let j = k;\n  let i = j;\n  let n = match r")
    tys := (metered "spawn " true).tys ++ owned ["k", "j", "i"] u8 }

#eval report "a definition beside its caller" [beside]

private def insideDefinition (m : Machine SourcePt) (other : StrandId → Bool) : Bool :=
  (readyOf m).any fun (s, f) => other s && f.point.fn == suppliedFn

#eval show IO Unit from do
  -- The run has frames in a definition with no state, which are not counted.
  let .some l := (placing 1).linked | throw (IO.userError "it does not link")
  let ms := (placing 1).run l
  let all := (((placing 1).carried_ l ((placing 1).sym l) ms).getLast?.map (·.problems)).getD []
  unless all.any fun q => !l.src.has q.point && q.text == "no state" do
    throw (IO.userError "no frame runs in a definition")
  -- A frame of the source with no state is counted, also at a machine in which
  -- another strand runs a definition.
  let .some l := beside.linked | throw (IO.userError "it does not link")
  let ms := beside.run l
  let points := (ms.filter (insideDefinition · (· != []))).flatMap fun m =>
    (readyOf m).filterMap fun (s, f) => if s == [] then some f.point else none
  let .some q := points.getLast? | throw (IO.userError "the caller is never ready while the definition runs")
  let found := (beside.carried_ l (without beside l q) ms).any fun k =>
    insideDefinition k.prev (· != []) && k.problems.any fun x => x.point == q && x.strand == [] && x.text == "no state"
  unless found do throw (IO.userError s!"no state at {q.pos} is not counted")

end SuppliedCallConditions
