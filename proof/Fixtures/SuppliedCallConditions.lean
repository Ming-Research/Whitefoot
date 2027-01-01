import Whitefoot.SourceRowsRealize
import Whitefoot.DescribeProof.LibraryHistory
import Whitefoot.DescribeProof.InstalledArguments
import Whitefoot.DescribeProof.OrdinarySupply
import Whitefoot.DescribeProof.Returns.WindowEvaluation
import Whitefoot.Prelude.Linked
import Fixtures.LinkedRegions
import Fixtures.SuppliedCallStates
import Whitefoot.SuppliedConditions
import Whitefoot.StateCallsAgree
import Whitefoot.StateTypesProof
import Fixtures.ComparedCalls

/-!
# What is refused of calls of library and host functions, and what they rest on (#2023)

The programs of `SuppliedCallStates.lean` are accepted. Here each has a variant
the states refuse, and each condition of `SuppliedConditions.lean` has an
instance that meets it and one that does not, read on the definitions a program
is linked with.
-/

namespace SuppliedCallConditions

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

/-- Freeze the original judgment for ordinary starts. In particular
the access and result conclusions use the original entry machine. -/
private def numberedSupply {C P : Type} [Code C P] [PointReading P] (σ : StateSetting) (hist : Array Event → σ.History)
    (declaration : String → Option (EntrySig σ × σ.Ty × List σ.Ty)) (l : PointLayout P) (c : C) (env : Env)
    (start : Machine P) : Prop :=
  ∀ (m₀ m : Machine P) (s₀ s : StrandId) (st₀ st : Strand P) (f₀ f : Frame P) (fn : String)
    (sig : EntrySig σ) (ty : σ.Ty) (written : List σ.Ty),
    RunningFrom c env start m₀ s₀ st₀ f₀ → l.entry fn = some f₀.point → l.supplied f₀.point = some fn →
    Reaches c env m₀ m → RunningFrom c env start m s st f → f.act = f₀.act → l.supplied f.point = some fn →
    declaration fn = some (sig, ty, written) →
    EntryMeets σ sig (arrivalRead σ hist referentBinding none s₀ f₀ m₀) →
    let params := (entryFrame σ sig (arrivalRead σ hist referentBinding none s₀ f₀ m₀)).roots
    (∀ why, stepStrand c env m s ≠ .stop (.stuck why)) ∧
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P),
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
      (∀ a ∈ RowEvent.accesses evs, PassedIn [] m.store f.act a.place →
        ∃ parts, comparisonParts σ sig m₀.store params = some parts ∧
          ∃ p ∈ parts, (a.writes = true → p.writes = true) ∧ p.place.covers a.place = true) ∧
      ∀ rs, ctl = .ret rs → ∃ v, rs = [v] ∧
        ResultMeets σ sig ty params (.binding f.act sig.contract.result) m₀.store store (hist m.trace) (.owned v)

example {R : Reader} (src : SourceProgram) (env : Env) (start : EntryStart) (formed : start.Formed) :
    SuppliedMeets (R.setting src) (R.history src) (R.declaration src) (R.layout src)
      (R.code src) env (R.startOf src start) ↔
    numberedSupply (R.setting src) (R.history src) (R.declaration src) (R.layout src)
      (R.code src) env (R.startOf src start) := by
  constructor
  · intro tracked m₀ m s₀ s x y f g fn sig ty written began entry first since runs eq point decl met
    have run := SuppliedRuns.of_number (R := R) (src := src) (start := start) (env := env)
      formed began entry first since runs eq point decl met
    exact tracked m₀ m s₀ s x y f g fn sig ty written began entry first since runs
      run.invocation point decl met
  · intro numbered m₀ m s₀ s x y f g fn sig ty written began entry first since runs invocation
    obtain ⟨_, _, _, same⟩ := invocation
    exact numbered m₀ m s₀ s x y f g fn sig ty written began entry first since runs same.number

-- A duplicate write can hide a preceding argument. Distinct names and
-- a fresh activation are both needed to recover the incoming list.
private def orderedCopies (a : ActId) : List (String × Held) :=
  [("destination", .ref (.binding a "left")), ("source", .ref (.binding a "right")),
   (entryName "destination", .ref (.binding a "left")), (entryName "source", .ref (.binding a "right"))]

#guard
  let xs := orderedCopies ([], 0)
  let act : ActId := ([], 1)
  let installed := fun args => DescribeProof.EntryRows.installedArgs (bindArgs {} act args) act
  installed xs == xs && installed xs.reverse != xs &&
    installed (("destination", .owned .unit) :: xs) == xs &&
    installed xs.tail != xs

example {m : Machine SourcePt} {u v : Store} {a : ActId} {args values : List (String × Held)}
    (h : DescribeProof.EntryRows.Bound m u a args) (k : DescribeProof.EntryRows.Bound m v a values) :
    args = values ∧ u = v :=
  h.unique_installation k

section
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m m₀ : Machine SourcePt} {prior before : List (Machine SourcePt)} {s s₀ : StrandId}
    {st st₀ : Strand SourcePt} {f f₀ : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {store : Store}
    {args : List (String × Held)}

example {u : Machine SourcePt} {past : List (Machine SourcePt)} {t : StrandId}
    {x : Strand SourcePt} {g : Frame SourcePt} {name : String} {other : EntrySig (R.setting src)}
    {result : (R.setting src).Ty} {writes : List (R.setting src).Ty} {initial : Store}
    {values : List (String × Held)}
    (h : LibraryRun R src env start (m :: prior) m s st f m₀ before s₀ st₀ f₀ fn sig ty written store args)
    (k : LibraryRun R src env start (m :: prior) m s st f u past t x g name other result writes initial values) :
    args = values ∧ store = initial ∧ fn = name := by
  obtain ⟨_, _, _, _, _, bindings, stored, called, _⟩ := h.same_call k
  exact ⟨bindings, stored, called⟩

end

section
variable {prm : RowParams} {src : Source} {caller : ActId} {scope : List (String × String)}
  {fuel : Nat} {t : CallTarget} {as : List Tree} {next entry : SourcePt}
  {r : StrandReach} {s u : Store} {events : List RowEvent} {args : List (String × Held)}
  {m : Machine SourcePt} {a : ActId}

example {dest : Place} (kind : t.kind = .supplied entry)
    (ran : execRow r (targetRow (fun q _ => q) prm src caller scope fuel t as dest (some next))
      s [] = .ok u events (.call entry args [dest] next))
    (bound : DescribeProof.EntryRows.Bound m u a args) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow r (withAtoms prm src caller scope fuel as fun vs => .finish (.goto vs))
        s [] = .ok u events (.goto hs) ∧
      DescribeProof.EntryRows.installedArgs m.store a =
        boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs) := by
  obtain ⟨hs, count, evaluated, _, control⟩ := targetRow_arguments kind ran
  exact ⟨hs, count, evaluated, bound.installed.trans (Control.call.inj control).2.1⟩

example {dest : Option Place} {walk : Option (Owned → List ObjId)} (kind : t.kind = .supplied entry)
    (ran : execRow r (startTargetRow (fun q _ => q) prm src caller scope fuel t as dest (some next))
      s [] = .ok u events (.start entry args dest next walk))
    (bound : DescribeProof.EntryRows.Bound m u a args) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow r (withAtoms prm src caller scope fuel as fun vs => .finish (.goto vs))
        s [] = .ok u events (.goto hs) ∧
      DescribeProof.EntryRows.installedArgs m.store a =
        boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs) := by
  obtain ⟨hs, count, evaluated, _, _, control⟩ := startTargetRow_arguments kind ran
  exact ⟨hs, count, evaluated, bound.installed.trans (Control.start.inj control).2.1⟩

end

private def u8 : Ty := .int 8 false
private def owned (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .owned t)

/-- Whether a program is refused, and each refusal is of this kind. -/
def refusedFor (p : Prog) (why : String) : List String :=
  let found := p.refused
  if !found.isEmpty && found.all fun r => (r.splitOn why).length > 1 then [] else [s!"{p.what}: refused for {found}"]

/-! ## The destination of a supplied control

The same result name in the caller is a different place. These are
controls for the row boundary, not additional linked definitions. -/

private def inputTo (a : ActId) : Control Nat := .input (resultPlace a) 1

private def releaseFrom (a : ActId) : Control Nat :=
  .scopeExit ["x"] [(Place.binding a "x", fun _ => [])] 1

example : PrivateControl ([], 1) 1 (inputTo ([], 1)) := .input
example : ¬ PrivateControl ([], 1) 1 (inputTo ([], 0)) := by
  intro h
  unfold inputTo resultPlace Place.binding at h
  cases h

example : PrivateControl ([], 1) 1 (releaseFrom ([], 1)) := by
  apply PrivateControl.exit
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨"x", rfl⟩

example : ¬ PrivateControl ([], 1) 1 (releaseFrom ([], 0)) := by
  intro h
  unfold releaseFrom at h
  cases h with
  | exit own =>
    obtain ⟨_, eq⟩ := own _ List.mem_cons_self
    cases eq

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

/-- Read the references of stir at its source point and compare the
selected targets with the control. Swapping two byte references preserves
the types but changes the written place. -/
private def stirTargets (swap : Bool) : Option Bool := do
  let l ← stirred.linked
  (stirred.run l).findSome? fun m => (readyOf m).findSome? fun (s, f) => do
    let .ok store _ (.host fn _ _ _ writes _) ← rowOf l m s f | none
    guard (fn == "std::probe::stir")
    let d ← stirred.declared l.src fn
    let x := Place.binding f.act (binderName "x" [0])
    let y := Place.binding f.act (binderName "y" [1])
    guard (store.get? x == some (.owned (codeV 1)) && store.get? y == some (.owned (codeV 2)))
    let places := if swap then [y, x] else [x, y]
    let params : List (RootEntry stirred.setting.toRelSetting) :=
      (d.ctx.params.zip places).map fun ((name, ty), q) => ⟨name, .binding f.act name, .ref q, ty⟩
    let targets ← hostTargets? stirred.setting params d.ctx.written
    return targets.map Prod.fst == writes && writes == [y] && hostWritesFit stirred.setting targets
      (stirred.env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)

#guard stirTargets false == some true
#guard stirTargets true == some false

/-- What is wrong of the facts on both sides of a host call, the third
statement of `main`: it reads through `x` and writes through `y`. -/
private def factProblems (p : Prog) : List String :=
  FirstCaseCorners.problem (derivesAt p [2] "y" 2) s!"{p.what}: the value before the call is not derived" ++
    FirstCaseCorners.problem (derivesAt p [3] "x" 1) s!"{p.what}: the call loses a value it only reads" ++
    FirstCaseCorners.problem (!derivesAt p [3] "y" 2) s!"{p.what}: a value from before the call is derived of what it wrote"

#eval report "host calls" [stirred]
#eval FirstCaseCorners.expectNone "facts over a host call" <|
  factProblems stirred ++ ((forms.filter (·.what == "a waiting host call of three results")).flatMap factProblems)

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
  simp only [Specialization.declared, declaredAt, bind, Option.bind, pure] at h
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
  let at_ := ms.zipIdx.flatMap fun (m, j) => (readyOf m).filterMap fun (s, f) => do
    guard (f.point.fn == suppliedFn && f.point.pos == [i])
    let st ← m.strand? s
    let depth := st.frames.tail.length
    let slot := FrameSlot.mk s depth f.act
    let birth ← slot.born? (m :: (ms.take j).reverse)
    return ((s, depth, f.act, birth), (m, s, f))
  let entries := (at_.filter fun (_, _, _, f) => f.point.phase == 0).foldl (init := []) fun done x =>
    if done.any fun y => y.1 == x.1 then done else done ++ [x]
  entries.filterMap fun (key, entry) =>
    (at_.findSome? fun (key', m', s', f') => if key' == key then
      match rowOf l m' s' f' with
      | some (.ok store _ (.ret rs)) => some (m', store, rs)
      | _ => none
      else none).map fun last => (entry, last)

/-- Read the moved handle from the start row, then look it up at the
child's birth. The two controls change just the child or the value. -/
private def startedArgument : Option (Bool × Bool × Bool) := do
  let p ← forms.find? (·.text == startedClose)
  let l ← p.linked
  let ms := p.run l
  let births := (ms.zip ms.tail).filterMap fun (m, n) => do
    let parent ← m.strand? []
    let caller ← parent.frames.head?
    let some (.ok _ _ (.start (.enter 1) [("shared", v)] _ _ _)) := rowOf l m [] caller | none
    let t := caller.origin ++ [(m.counts caller.origin).started]
    guard ((m.strand? t).isNone && (n.strand? t).isSome)
    return (m, n, t, v)
  let [(before, next, child, value)] := births | none
  let [((first, s, f), _)] := definitionRuns l ms 1 | none
  guard (s == child && f.act == (child, 0) && first.trace.size == next.trace.size)
  let .owned (.handle o) := value | none
  let matchesEntry := fun (t : StrandId) (v : Held) => Id.run do
    let some st := next.strand? t | return false
    let [frame] := st.frames | return false
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none t frame next
    return (before.strand? t).isNone && frame.point == f.point && frame.act == f.act &&
      (a.place "shared").bind next.store.get? == some v
  return (matchesEntry child value, matchesEntry [] value,
    matchesEntry child (.owned (.handle (o.1, o.2 + 1))))

#guard startedArgument == some (true, false, false)

/-- What a definition's parameters hold at its entry. -/
def enteredWith (p : Prog) (l : Linked) (m : Machine SourcePt) (f : Frame SourcePt) (name : String) :
    List (RootEntry p.setting.toRelSetting) :=
  ((p.declared l.src name).map fun d => d.ctx.params.filterMap fun (x, ty) =>
    (m.store.get? (.binding f.act x)).map fun held =>
      ({ name := x, root := .binding f.act x, held, ty } : RootEntry p.setting.toRelSetting)).getD []

/-- Match the actual launch vector with the new activation before
testing its empty comparison. Changing just the supplied binding
cannot be detected by an empty list of reference parts. -/
private def closeEntry (redirect : Bool) : Option Bool := do
  let p ← forms.find? (·.what == "a started close")
  let l ← p.linked
  let d ← p.declared l.src "shared_close#1"
  let sig := d.sig "shared_close#1"
  let ms := p.run l
  let (args, m, s, f) ← (ms.zip ms.tail).findSome? fun (before, after) =>
    (readyOf before).findSome? fun (parent, caller) => do
      let some (.ok _ _ (.start (.enter 1) args dest resume walk)) := rowOf l before parent caller | none
      let child := caller.origin ++ [(before.counts caller.origin).started]
      guard ((before.strand? child).isNone)
      let started ← after.strand? child
      let [g] := started.frames | none
      guard (g.point == suppliedPt 1 && g.act == (child, 0) && g.origin == child &&
        started.resultTo == dest && started.resultRelease.isSome == walk.isSome)
      let waiting ← after.strand? parent
      let saved ← waiting.frames.head?
      guard (saved.act == caller.act && saved.point == pointOf resume &&
        saved.children == caller.children ++ [child])
      guard (DescribeProof.EntryRows.installedArgs after.store g.act == args)
      return (args, after, child, g)
  let [((_, returned, first), _)] := definitionRuns l ms 1 | none
  guard (returned == s && first.act == f.act && first.point == f.point)
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
  let roots := (entryFrame p.setting sig a).roots
  let [("shared", .owned (.handle obj))] := args | none
  guard (!s.isEmpty && sig.params.length == 1 && sig.params.all fun q => !q.2.2)
  let expected := Held.owned (.handle (if redirect then (obj.1, obj.2 + 1) else obj))
  return (roots.map fun e => (e.name, e.held)) == [("shared", expected)] &&
    (entryRoots p.setting sig).known.isEmpty && comparedApart p.setting sig a.entry roots

#guard closeEntry false == some true
#guard closeEntry true == some false

private def appending (source : String) : Prog :=
  {
    what := "two window parameters"
    text := FirstCaseCorners.textOf (mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      s!"  append(destination: &a, source: &{source});", exits "0_u8"])
    picks := [("slots_new", [u8], [.lit 1]), ("slots_new", [u8], [.lit 1]), ("append", [slots1, slots1], [])]
    tys := owned ["a", "b"] slots1, env := ends 0 0 }

/-- Supply the formal's selected actual at the fixture boundary. The
two written names are different from the names on the actual. -/
private def joining (source : String) : Prog :=
  { appending source with
    text := FirstCaseCorners.textOf (mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      s!"  join(to: &a, from: &{source});", exits "0_u8"])
    typed := fun prm => { prm with callee := fun src path =>
      if path == ["join"] then .external "append" else prm.callee src path } }

#guard (joining "b").linked.isSome
#guard (joining "a").linked.isSome

/-- Check the two categories independently. In particular a write
must not be copied into the list of reads. -/
private def declaredRegions (p : Prog) (name : String) : Option Bool := do
  let app ← p.spec? name
  return app.fn.boundary.regionsRead p.setting name

#guard declaredRegions (placing 1) "place_back#1" == some true
#guard declaredRegions (appending "b") "append#2" == some true

/-- The library case of `EntryComparedApart` on the linked machine. Even
with two empty windows, `append` writes both lengths. Both bindings of
each reference must agree, including in the control that aliases them. -/
private def appendEntry (source : String) : Option Bool := do
  let p := appending source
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

section LinkedComparisons

local instance : DecidableEq Ty := Ty.decEq
local instance : TypeSys Ty := L3.typeSys (Inventory.of []) (fun _ _ _ => [])

open ComparedCalls (frame pairsApart aroundHolds belowHolds positionsHold argumentsApart_of)
open StateProof.ComparedCalls (chosen comparedApart_of_apart)

/-- All fields of `CallViewsAgree` that a declaration and a boundary have, with
the kind of each parameter. -/
def windowDeclaration (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) : Bool :=
  decide (∀ a ∈ b.params, a.overRun p.setting MT.owned = (sig.ranges.lookup a.name).isSome) &&
    decide (sig.params.map (·.1) = b.params.map (·.name)) &&
    decide (∀ q ∈ sig.params, ∀ a ∈ b.params, q.1 = a.name → q.2.2 = (a.mode != .owned)) &&
    decide (∀ q ∈ sig.params, ∀ a ∈ b.params, q.1 = a.name →
      (if q.2.2 then p.setting.referent q.2.1 else some q.2.1 : Option MT) = some (MT.owned a.type)) &&
    decide ((p.rows (· == .reads) sig.fn).map (fun w => (w.1, w.2.rowTokens)) =
      (b.rowEntries .reads).map fun e => (e.1, some e.2)) &&
    decide ((p.setting.rowWrites sig.fn).map (fun w => (w.1, w.2.rowTokens)) =
      (b.rowEntries .writes).map fun e => (e.1, some e.2)) &&
    b.regionsRead p.setting sig.fn &&
    decide (∀ a ∈ b.params, sig.captures a.name = true → a.mode = .rangeRef) &&
    decide (∀ a ∈ b.params, a.mode ≠ .owned → ∀ path ∈ sig.contractPaths a.name,
      ∃ compared ∈ b.contractPaths a.name, comparedAlong compared path = true)

/-- Equal lists of entries have equal entries at each parameter. -/
private theorem entries_at {α : Type} {f : α → Option (List String)} {xs : List (String × α)}
    {ys : List (String × List String)} (same : xs.map (fun w => (w.1, f w.2)) = ys.map fun e => (e.1, some e.2))
    (x : String) :
    (xs.filterMap fun (r, w) => if r == x then some w else none).map f =
      (ys.filter (·.1 == x)).map fun e => some e.2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases same
  | cons a as ih =>
    cases ys with
    | nil => cases same
    | cons b bs =>
      obtain ⟨r, w⟩ := a
      obtain ⟨r', t⟩ := b
      obtain ⟨here, rest⟩ := List.cons.inj same
      obtain ⟨name, tokens⟩ : r = r' ∧ f w = some t := Prod.mk.inj here
      subst name
      have later := ih rest
      cases hit : r == x <;>
        simp only [List.filterMap_cons, List.filter_cons, hit, List.map_cons, tokens, later, ↓reduceIte,
          Bool.false_eq_true]

theorem windowDeclaration_sound {p : Prog} {sig : EntrySig p.setting} {b : Boundary Ty RelClause}
    (h : windowDeclaration p sig b = true) :
    CallViewsAgree sig.fn sig MT.owned b ∧
      ∀ a ∈ b.params, a.overRun p.setting MT.owned = (sig.ranges.lookup a.name).isSome := by
  simp only [windowDeclaration, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ranges, names⟩, modes⟩, types⟩, reads⟩, writes⟩, regions⟩, captured⟩, clauses⟩ := h
  refine ⟨⟨names, modes, types, fun x => ?_, writes, regions, captured, clauses⟩, ranges⟩
  exact entries_at reads x

def callerView (p : Prog) : Realization Ty Nat where
  site _ := some ("main", 0)
  entry _ := none
  states _ _ := LinkedRegions.view p.input
  val _ _ _ := 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1

def judged (r : Realization Ty Nat) (m : Machine Nat) (site : CallSite) (b : Boundary Ty RelClause)
    (args : List (String × Held)) : Bool :=
  pairsApart false r m site b && aroundHolds r m site b && belowHolds r m site b && positionsHold r m site b args

private def regionCheck (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) : Bool :=
  sig.params.all fun (x, _, ref) => !ref ||
    (decide (∃ a ∈ b.params, a.name = x ∧ a.type = slots1) &&
      LinkedRegions.checks p.input 1 b (formalReads p.setting sig x))

private theorem regions_of_check {p : Prog} {sig : EntrySig p.setting} {b : Boundary Ty RelClause}
    (decl : windowDeclaration p sig b = true) (regions : regionCheck p sig b = true) :
    SuppliedRegions sig MT.owned b ((callerView p).states "main" 0) := by
  obtain ⟨views, modes⟩ := windowDeclaration_sound decl
  refine ⟨views, modes, ?_⟩
  intro x ty mem
  have ok := List.all_eq_true.mp regions (x, ty, true) mem
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a, ha, name, same⟩ := ok.1
  refine ⟨slots1, ⟨a, ha, name, same⟩, ?_, LinkedRegions.listed p.input 1 ⟨rfl, rfl, fun _ => rfl⟩ ok.2⟩
  rw [← same]
  exact views.types (x, ty, true) mem a ha name.symm

private theorem entry_of_judgment {p : Prog} {sig : EntrySig p.setting} {b : Boundary Ty RelClause}
    {m : Machine Nat} {site : CallSite} {args : List (String × Held)} {s : Store}
    {roots : List (RootEntry p.setting.toRelSetting)}
    (decl : windowDeclaration p sig b = true) (regions : regionCheck p sig b = true)
    (ok : judged (callerView p) m site b args = true)
    (paths : (comparisonParts p.setting sig s roots).any (chosen (callerView p) m frame "main" 0 site b) = true) :
    SuppliedRegions sig MT.owned b ((callerView p).states "main" 0) ∧ comparedApart p.setting sig s roots = true :=
  ⟨regions_of_check decl regions, comparedApart_of_apart (σ := p.setting) (sig := sig)
    (argumentsApart_of (r := callerView p) (m := m) (s := site) (b := b) (args := args) ok) paths⟩

/-- Construct evidence about the extracted invocation. The guard on a positive
case requires this constructor to succeed with that same store and those roots. -/
private def certify (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause)
    (m : Machine Nat) (site : CallSite) (args : List (String × Held)) (s : Store)
    (roots : List (RootEntry p.setting.toRelSetting)) :
    Option (PLift (SuppliedRegions sig MT.owned b ((callerView p).states "main" 0) ∧
      comparedApart p.setting sig s roots = true)) :=
  if hd : windowDeclaration p sig b = true then
    if hr : regionCheck p sig b = true then
      if hj : judged (callerView p) m site b args = true then
        if hc : (comparisonParts p.setting sig s roots).any (chosen (callerView p) m frame "main" 0 site b) = true then
          some ⟨entry_of_judgment (p := p) (sig := sig) (s := s) (roots := roots) hd hr hj hc⟩
        else none
      else none
    else none
  else none

private def refArg (x : String) (i : Nat) : CallArg := .ref [⟨.binding (binderName x [i]), []⟩]

/-- Match a call only with its immediate successor. Check the whole
binding list and the suspended caller even for a first-row return. -/
private def linkedEntry (l : Linked) (idx : Nat) (before next : Machine SourcePt) :
    Option (List (String × Held) × StrandId × Frame SourcePt) :=
  (readyOf before).findSome? fun (s, caller) => do
    guard (caller.act == frame.act)
    let some (.ok _ _ (.call (.enter i) args dests resume)) := rowOf l before s caller | none
    guard (i == idx)
    let st ← next.strand? s
    let f :: saved :: _ := st.frames | none
    guard (f.point == suppliedPt idx && f.act == (caller.origin, (before.counts caller.origin).acts) &&
      f.origin == caller.origin && f.dests == dests && saved.act == caller.act && saved.point == pointOf resume)
    guard (DescribeProof.EntryRows.installedArgs next.store f.act == args)
    return (args, s, f)

/-- Use the store of the very row calling this instance, and the
bindings installed by it. The fixture valuation and targets are constant,
so only the store and activation are needed from the caller. -/
private def linkedComparison (p : Prog) (idx : Nat) (site : CallSite) : Option (Bool × Bool × Bool × Bool) := do
  let l ← p.linked
  let d ← p.declared l.src site.callee
  let sig := d.sig site.callee
  let b := (← p.spec? site.callee).fn.boundary
  let ms := p.run l
  let (before, m, args, s, f) ← (ms.zip ms.tail).findSome? fun (prev, next) => do
    let (args, s, f) ← linkedEntry l idx prev next
    return (prev.store, next, args, s, f)
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f m
  let roots := (entryFrame p.setting sig a).roots
  let actual := roots.map fun e => (e.name, e.held)
  let copies := (roots.filter fun e => e.held.sel?.isSome).map fun e => (entryName e.name, e.held)
  guard (args == actual ++ copies)
  guard (roots.length == sig.params.length && roots.all fun e =>
    args.contains (e.name, e.held) && (e.held.sel?.isNone ||
      (args.contains (entryName e.name, e.held) && m.store.get? (.binding f.act (entryName e.name)) == some e.held)))
  let input : Machine Nat := { store := before }
  let parts ← comparisonParts p.setting sig a.entry roots
  guard (parts.any (·.contractRead) && parts.any (·.writes))
  guard (regionCheck p sig b)
  let proof := certify p sig b input site args a.entry roots
  guard (proof.isSome == judged (callerView p) input site b args)
  return (windowDeclaration p sig b, judged (callerView p) input site b args,
    chosen (callerView p) input frame "main" 0 site b parts, comparedApart p.setting sig a.entry roots)

#guard linkedComparison (placing 1) 1
  { callee := "place_back#1", args := [refArg "w" 0, .byValue false none [] "7"] } == some (true, true, true, true)
#guard linkedComparison (appending "b") 2
  { callee := "append#2", args := [refArg "a" 0, refArg "b" 1] } == some (true, true, true, true)
#guard linkedComparison (appending "a") 2
  { callee := "append#2", args := [refArg "a" 0, refArg "a" 0] } == some (true, false, true, false)

-- These checks are at append's installed boundary. The formal
-- comparison through join has its own proof in BoundAppend.
#guard linkedComparison (joining "b") 2
  { callee := "append#2", args := [refArg "a" 0, refArg "b" 1] } == some (true, true, true, true)
#guard linkedComparison (joining "a") 2
  { callee := "append#2", args := [refArg "a" 0, refArg "a" 0] } == some (true, false, true, false)

/-- Two calls to one instance. The empty windows have equal contents,
so compare addresses and entry copies independently of the results. -/
private def repeatedAppend (record : Bool) : Option Bool := do
  let p := joining "b"
  let text := FirstCaseCorners.textOf (mainOf [
    "  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
    "  join(to: &a, from: &b);", "  append(destination: &b, source: &a);", exits "0_u8"])
  let resolve := fun order => CallForms.link text p.picks [] p.env (typed := p.typed) (order := some order)
  guard ((resolve [0, 1, 2]).isNone && (resolve [0, 1, 2, 1]).isNone &&
    (resolve [0, 1, 2, 3]).isNone && (resolve [0, 1, 2, 2, 2]).isNone)
  let l ← resolve [0, 1, 2, 2]
  let ms := (FirstCaseCorners.picked l.code p.env 4000 (Machine.start l.code record)).map machineOf
  guard (ms.all fun m => m.record == record && (record || m.trace.isEmpty))
  let entries := (ms.zip ms.tail).filterMap fun (m, n) => do
    let (args, _, f) ← linkedEntry l 2 m n
    return (m, n, args, f)
  let [(m₁, n₁, xs, f₁), (m₂, n₂, ys, f₂)] := entries | none
  let [((_, _, r₁), (_, _, vs)), ((_, _, r₂), (_, _, ws))] := definitionRuns l ms 2 | none
  guard (f₁.point == f₂.point && f₁.act != f₂.act && r₁.act == f₁.act && r₂.act == f₂.act)
  guard (vs.length == 1 && vs == ws)
  guard ((linkedEntry l 2 m₁ n₂).isNone && (linkedEntry l 2 m₂ n₁).isNone)
  let [("destination", a), ("source", b), _, _] := xs | none
  guard (a.targets == some [Place.binding frame.act (binderName "a" [0])] &&
    b.targets == some [Place.binding frame.act (binderName "b" [1])])
  let expected := fun (x y : Held) => [("destination", x), ("source", y),
    (entryName "destination", x), (entryName "source", y)]
  return xs == expected a b && ys == expected b a

#guard repeatedAppend true == some true
#guard repeatedAppend false == some true

end LinkedComparisons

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

/-- The selected instance writes the append slot. Losing the operation
classification widens it to every free slot. -/
private def appendSelection (forget : Bool) : Option RowRegion := do
  let σ := (placing 1).setting
  let [(_, _), ("window", part)] := σ.rowWrites "place_back#1" | none
  return if !forget && (σ.rowOp "place_back#1").isSome then part else part.reached

#guard appendSelection false == some { path := [], selection := .window "next" }
#guard appendSelection true == some { path := [], selection := .window "free" }

#guard rowFollowed (placing 1) 1 "place_back#1" == some [true]
-- A definition that places another value, and one that places none.
#guard rowFollowed (placing 1) 1 "place_back#1" (fun s =>
  (s.put (windowPlace.below (Layout.slotPath 0)) (some (.owned (codeV 8)))).getD s) == some [false]
#guard ((placing 1).linked.bind fun l => ((placing 1).run l).head?).any fun m =>
  rowFollowed (placing 1) 1 "place_back#1" (fun _ => m.store) == some [false]
-- The row gives a value at those operands, so the condition asks something.
#guard (placing 1).linked.any fun l => (definitionRuns l ((placing 1).run l) 1).any fun ((m, _, f), _) =>
  (storeGives (placing 1).setting "place_back" m.store (enteredWith (placing 1) l m f "place_back#1")).isSome

/-- Keep the exact entry, exit and return of one linked execution.
Change only the evaluator, either failing it or dropping its output. -/
private def appendEvidence : Option (List (Bool × Bool)) := do
  let p := placing 1
  let name := "place_back#1"
  let l ← p.linked
  let d ← p.declared l.src name
  let [((m, _, f), (_, store, rs))] := definitionRuns l (p.run l) 1 | none
  let params := enteredWith p l m f name
  guard (p.setting.rowOp name == some "place_back" && (windowPlaces params).length == 1)
  let check := fun (eval : String → List (p.setting.Ty × Owned) → Option (List Owned × Owned)) =>
    let σ := { p.setting with rowStored := eval }
    let followed := rowExecuted σ name params
      { name := d.contract.result, root := .binding f.act d.contract.result,
        held := .owned (packResults rs), ty := d.resultTy } m.store store
    (followed, DescribeProof.Returns.completeWindows σ "place_back" m.store params)
  return [check p.setting.rowStored, check (fun _ _ => none),
    check (fun op os => (p.setting.rowStored op os).map fun out => ([], out.2))]

#guard appendEvidence == some [(true, true), (true, false), (true, false)]

/-! ## Actual entries and returns (#2176) -/

private def placingVariable : Prog :=
  { placing 1 with
    text := FirstCaseCorners.textOf (mainOf ["  let w = slots_new::<u8, 1>();", "  let x = 7_u8;",
      "  place_back(window: &w, value: x);", exits "3_u8"])
    tys := owned ["w"] slots1 ++ owned ["x"] u8 }

/-- Synthetic cut sequence, using the actual place_back row. Keeping
an entry ready for two cuts must count once. After a pop the identical
activation number can carry a different window and entry copy. -/
private def reusedWindow : Option Bool := do
  let l ← placingVariable.linked
  let ms := placingVariable.run l
  let [((m, _, f), _)] := definitionRuns l ms 1 | none
  let initial ← ms.head?
  let other := Place.binding ([], 0) "other"
  let param := Root.binding f.act "window"
  let saved := Root.binding f.act (entryName "window")
  let v ← m.store.get? windowPlace
  let store := ((m.store.setRoot other.root (some v)).setRoot param (some (.ref other))).setRoot
    saved (some (.ref other))
  let again := { m with store }
  let [((a, _, first), (_, out, _)), ((b, _, second), (_, out', _))] :=
    definitionRuns l [m, m, initial, again] 1 | none
  let read := fun (st : Store) (q : Place) => st.get? (q.below (Layout.slotPath 0))
  return first.act == second.act && a.store.root? saved == some (.ref windowPlace) &&
    b.store.root? saved == some (.ref other) && read out windowPlace == some (.owned (codeV 7)) &&
    read out' other == some (.owned (codeV 7)) && out'.get? windowPlace == some v

#guard reusedWindow == some true

/-- The entry checks for the single-place references and owned arguments
here. These signatures have no invariant requirements. Keep the reference
check separate from the requirement, which itself reads the reference. -/
private def entryChecks (p : Prog) (fn : String) (full ended : Bool) : Option (Bool × Bool × Bool) := do
  let l ← p.linked
  let d ← p.declared l.src fn
  let [((m, s, f), (_, last, _))] := definitionRuns l (p.run l) 1 | none
  let sig : EntrySig p.setting := {
    fn, params := d.ctx.params.map fun (x, ty) => (x, ty, MT.isRef ty)
    contract := d.contract, ctx := d.ctx }
  guard (invariantPositions p.setting.toRelSetting sig.ctx).isEmpty
  let store ← if full then m.store.put windowPlace (last.get? windowPlace) else some m.store
  let trace := if ended then m.trace.push ⟨s, .scopeEnd [windowPlace.root], s, false⟩ else m.trace
  let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding none s f { m with store, trace }
  let frame := entryFrame p.setting sig a
  let typed := sig.params.all fun (x, ty, ref) => (a.place x).any fun at_ => (store.get? at_).any fun v =>
    typedHeld p.setting v ty && (if ref then
      (a.place (referentName x)).any fun q => (p.setting.referent ty).any fun rt =>
        captureTyped p.setting rt none store q v
    else match v with | .owned _ => true | _ => false)
  guard (typed && comparedApart p.setting sig store frame.roots)
  let valid := sig.params.all fun (x, _, ref) => !ref || (a.place x).any fun q => p.setting.refValid a.history q.root
  let requires := sig.contract.requires.all fun
    | .rel r => evalRel p.setting.toRelSetting frame r == some true
    | _ => false
  return (valid, requires, s != [])

#guard entryChecks placingVariable "place_back#1" false false == some (true, true, false)
#guard entryChecks placingVariable "place_back#1" true false == some (true, false, false)
#guard (entryChecks placingVariable "place_back#1" false true).any fun r => !r.1
#guard entryChecks (metered "spawn " true) "shared_close#1" false false == some (true, true, true)

/-- Check the five fields of PreservesRef on the actual event. -/
private def eventFits (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Bool :=
  match e.kind with
  | .refBind q .. => decide (q ≠ r)
  | .scopeEnd rs => rs.all fun x => decide (x ≠ r) && (ts ++ base.places).all fun q => decide (q.root ≠ x)
  | .atomicEnd o => (ts ++ base.places).all fun q => decide (q.root ≠ .state o)
  | .access a =>
    (if a.kind ≠ .read then
      (ts.all fun q => decide (machineRel.properPrefix a.place q = false)) &&
      base.places.all fun q => decide (a.place.covers q = false)
    else true) &&
    (if a.kind = .consume ∧ a.updateTarget = false then ts.all fun q => decide (a.place.covers q = false)
     else true)
  | _ => true

private theorem eventFits_sound {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (ok : eventFits r ts base e = true) : CallWrites.PreservesRef r ts base e := by
  constructor
  · intro q us b kind
    simpa [eventFits, kind] using ok
  · intro rs kind
    simpa only [eventFits, kind, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using ok
  · intro o kind
    simpa only [eventFits, kind, List.all_eq_true, decide_eq_true_eq] using ok
  · intro a kind writes
    simp only [eventFits, kind, Bool.and_eq_true] at ok
    simpa only [ite_eq_left writes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using ok.1
  · intro a kind takes mark
    simp only [eventFits, kind, Bool.and_eq_true] at ok
    simpa only [ite_eq_left (And.intro takes mark), List.all_eq_true, decide_eq_true_eq] using ok.2

private def eventsFit (t t' : History) (r : Root) (h : Held) : Bool :=
  let added := t'.toList.drop t.size
  decide (t' = t ++ added.toArray) && added.all (eventFits r (h.targets.getD []) h.support)

theorem eventsFit_sound {t t' : History} {r : Root} {h : Held} (ok : eventsFit t t' r h = true) :
    ParameterEvents t t' r h := by
  simp only [eventsFit, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨trace, all⟩ := ok
  refine ⟨t'.toList.drop t.size, trace, ?_⟩
  intro ts targets e he
  rw [targets] at all
  exact eventFits_sound (List.all_eq_true.mp all e he)

/-- Compare each intermediate binding with the entry binding. The altered
run executes a write of another reference in the definition's activation. -/
private def keptReference (p : Prog) (i : Nat) (fn x : String) (rebind : Bool) : Option Bool := do
  let l ← p.linked
  let d ← p.declared l.src fn
  let ms := p.run l
  let [((m, s, f), (n, store, rs))] := definitionRuns l ms i | none
  let (_, k) ← (readyOf n).find? fun (t, g) => t == s && g.act == f.act
  let .ok _ events (.ret _) ← rowOf l n s k | none
  let last := n.afterRow s store events
  let r := Root.binding f.act x
  let saved := Root.binding f.act (entryName x)
  let h ← m.store.root? r
  let .ref q _ := h | none
  let ty ← d.ctx.params.lookup x
  let rt ← p.setting.referent ty
  guard (refValid m.trace r && refValid m.trace saved && captureTyped p.setting rt none m.store q h)
  let kept := fun (t : History) (root : Root) =>
    decide (lastBind t root = lastBind m.trace root) && refValid t root
  if rebind then
    let st ← m.strand? s
    let row : Row SourcePt := .write (.binding f.act x) (.ref (.binding f.act "value")) (.finish (.goto f.point))
    let .ok changed evs _ := execRow st.reach row m.store [] | none
    let changedTrace := (m.afterRow s changed evs).trace
    guard ((changedTrace.toList.drop m.trace.size).any fun e => match e.kind with
      | .refBind root .. => root == r && !eventFits r [q] h.support e
      | _ => false)
    guard (!eventsFit m.trace changedTrace r h)
    return kept changedTrace r
  let owner ← m.strand? s
  let slot := FrameSlot.mk s owner.frames.tail.length f.act
  let inside := (ms.dropWhile fun a => !slot.live a).takeWhile fun a => slot.live a
  guard ((inside.zip inside.tail).all fun (a, b) =>
    eventsFit a.trace b.trace r h && eventsFit a.trace b.trace saved h)
  guard (eventsFit n.trace last.trace saved h)
  let frame := returnFrame p.setting (enteredWith p l m f fn)
    ⟨d.contract.result, .binding f.act d.contract.result, .owned (packResults rs), d.resultTy⟩
    m.store store (ValidityDigest.ofTrace last.trace)
  let posts := d.contract.ensures.all fun e => match e.atResult d.contract.result with
    | (.rel rel, none) => evalRel p.setting.toRelSetting frame rel == some true
    | _ => false
  return !inside.isEmpty && inside.all (fun a => kept a.trace r && kept a.trace saved) &&
    refValid n.trace r && kept last.trace saved && captureTyped p.setting rt none store q h &&
    !d.contract.ensures.isEmpty && posts

#guard keptReference placingVariable 1 "place_back#1" "window" false == some true
#guard keptReference placingVariable 1 "place_back#1" "window" true == some false

private def inserting : Prog := {
  what := "insert an empty byte key"
  text := FirstCaseCorners.textOf (mainOf ["  let keys = key_set_new(capacity: 1_u64);",
    "  let bytes = slots_new::<u8, 1>();", "  let i = key_set_insert(keys: &keys, key: &bytes[0_u64..0_u64]);",
    exits "3_u8"])
  picks := [("key_set_new", [], []), ("slots_new", [u8], [.lit 1]), ("key_set_insert", [], [])]
  tys := owned ["bytes"] slots1 ++ owned ["keys"] (Ty.prelude "KeySet") ++ owned ["i"] (.int 64 false)
  env := ends 0 3 }

#guard keptReference inserting 2 "key_set_insert#2" "keys" false == some true

/-- The input instruction and the returning row are different steps.
The second input would give a different byte count. -/
private def keySetReport (bytes : Nat) : Option Bool := do
  let report := Held.owned (.int 64 false (Int.ofNat bytes))
  let given : StrandId → Nat → Held := fun _ k =>
    if k == 0 then report else .owned (.int 64 false 99)
  let inputs := { inserting.env.inputs with inputValue := given }
  let p := { inserting with env := { inserting.env with inputs } }
  let l ← p.linked
  let [((before, s, f), (after, out, values))] := definitionRuns l (p.run l) 0 | none
  let some (.ok _ [] (.input dest (.resume 0))) := rowOf l before s f | none
  guard (dest == resultPlace f.act && (before.counts f.origin).inputs == 0 &&
    (after.counts f.origin).inputs == 1)
  let st ← after.strand? s
  let g ← st.frames.head?
  guard (g.act == f.act && g.point == resumePt 0 && after.store.get? dest == some report)
  let some (.ok _ [.access take none, .access read none] (.ret [v])) := rowOf l after s g | none
  return take.kind == .consume && take.place == dest && (out.get? dest).isNone &&
    read.kind == .read && read.place == Place.binding f.act "capacity" &&
    values == [v] && v == KeySet.owned { capacity := 1, bytes }

#guard keySetReport 0 == some true
#guard keySetReport 17 == some true

/-- A repeated call of the same definition must use the next report
even when the two requests and all their parameter names agree. -/
private def consecutiveReports (record : Bool) : Option Bool := do
  let given : StrandId → Nat → Held := fun _ k =>
    if k == 0 then .owned (.int 64 false 17) else .owned (.int 64 false 31)
  let inputs := { inserting.env.inputs with inputValue := given }
  let env := { inserting.env with inputs }
  let text := FirstCaseCorners.textOf (mainOf [
    "  let left = key_set_new(capacity: 1_u64);",
    "  let right = key_set_new(capacity: 1_u64);", exits "3_u8"])
  let l ← CallForms.link text [("key_set_new", [], [])] [] env (order := some [0, 0])
  let ms := (FirstCaseCorners.picked l.code env 4000 (Machine.start l.code record)).map machineOf
  let [((m, _, f), (u, _, [x])), ((n, _, g), (v, _, [y]))] := definitionRuns l ms 0 | none
  guard (f.origin == g.origin && f.act != g.act && (m.counts f.origin).inputs == 0 &&
    (u.counts f.origin).inputs == 1 && (n.counts g.origin).inputs == 1 && (v.counts g.origin).inputs == 2)
  guard (u.store.get? (resultPlace f.act) == some (inputs.inputValue f.origin 0) &&
    v.store.get? (resultPlace g.act) == some (inputs.inputValue g.origin 1))
  return x == KeySet.owned { capacity := 1, bytes := 17 } &&
    y == KeySet.owned { capacity := 1, bytes := 31 } && (record || v.trace.isEmpty)

#guard consecutiveReports true == some true
#guard consecutiveReports false == some true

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

/-- Evaluate the routed invariant separately from the handback check.
Changing the meter to six preserves its bound but changes the value.
Ten violates the bound. None selects no clause. -/
private def closeBound (marker : String) (alter : Owned → Owned) : Option (Bool × Bool) := do
  let p := metered marker true
  let l ← p.linked
  let d ← p.declared l.src "shared_close#1"
  let [((_, _, f), (n, store, rs))] := definitionRuns l (p.run l) 1 | none
  let [e] := closedInvariants p.setting d.resultTy | none
  let x := d.contract.result
  let (.rel clause, some variant) := e.atResult x | none
  let frame := returnFrame p.setting [] ⟨x, .binding f.act x, .owned (alter (packResults rs)), d.resultTy⟩
    n.store store (ValidityDigest.ofTrace n.trace)
  let selected ← evalRel p.setting.toRelSetting frame (.isV (.name x) false variant)
  return (selected, !selected || evalRel p.setting.toRelSetting frame clause == some true)

private def badMeter : Owned → Owned
  | .agg b tag _ => .agg b tag (Parts.ofList [some (.agg false 0 (Parts.ofList [some (codeV 10)]))])
  | v => v

#guard ["", "spawn "].all fun marker => closeBound marker id == some (true, true)
#guard ["", "spawn "].all fun marker => closeBound marker anotherState == some (true, true)
#guard ["", "spawn "].all fun marker => closeBound marker badMeter == some (true, false)
#guard ["", "spawn "].all fun marker => closeBound marker (fun _ => .agg false 0 .nil) == some (false, true)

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
