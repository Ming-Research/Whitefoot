import Fixtures.SelectedReferencesTesting
import Whitefoot.DescribeProof.RootKeys.Runs
import Whitefoot.RowActsStatements

/-!
# The key sets of a reference whose root the source knows, along real runs

`KeepsRootKeys` (`Whitefoot/RowActsStatements/Evaluation.lean`) says that a binding whose root the
source knows (`referentAt`) holds a reference with the key sets the root is reached
under (`rootKeys`). It is decided here at each point the runs of whole programs pass, of
every such binding the state has: copies of a parameter, of a run and of a parameter
that is assigned, copies made in an arm, in a loop and around a call, and an atomic
statement's binding.

No program the fixtures lower selects a reference by a key set, so a run is entered with
one: the references a function is passed get a key set as its activation begins
(`entering`), and the rows carry it on from there. Each program says which bindings are
compared, and whether under a key set, and which references have no root the source
knows. A binding that holds a reference without the key set, or with one more, is found.
-/

namespace RootKeys

open Kernel Fixture DeclaredPlaces ArrivalMoments SelectedReferences

/-! ## A run entered under a key set -/

/-- A place no program here names, for a key set. -/
def chosen : Place := Place.binding ([], 0) "chosen"

def withKeys (ks : List Place) : Held → Held
  | .ref p _ => .ref p ks
  | .range b es _ => .range b es ks
  | h => h

/-- Whether a store has a root of the activation. -/
def begun (s : Store) (act : ActId) : Bool :=
  s.roots.any fun (r, _) => match r with
    | .binding a _ => a == act
    | _ => false

/-- The machine `next` after `m`, where an activation of a function of `fns` that begins
in it holds each reference it is passed under a key set. -/
def entered (fns : List String) (m next : Machine SourcePt) : Machine SourcePt :=
  match (next.strands.filterMap (·.frames.head?)).find? fun f => fns.contains f.point.fn && !begun m.store f.act with
  | none => next
  | some f =>
    { next with store := { next.store with roots := next.store.roots.map fun (r, h) => match r with
        | .binding a _ => (r, if a == f.act then withKeys [chosen] h else h)
        | _ => (r, h) } }

/-- The machines of a run of a program, in which the functions `fns` are entered under a
key set. -/
def entering (fns : List String) (code : SourceCode) : List (Machine SourcePt) :=
  go 900 (Machine.start code)
where
  go : Nat → Machine SourcePt → List (Machine SourcePt)
    | 0, m => [m]
    | n + 1, m =>
      match m.ended with
      | some _ => [m]
      | none =>
        match pick code {} m with
        | some next => m :: go n (entered fns m next)
        | none => [m]

/-! ## The comparison -/

/-- A binding of a function and the root the source knows for it, by their names. -/
structure Known where
  fn : String
  binding : String
  root : String
  /-- Whether the root is reached under a key set. -/
  keyed : Bool
  deriving BEq, Repr

structure Told where
  /-- The bindings compared. -/
  known : List Known := []
  /-- Those of them that hold other key sets. -/
  other : List (String × String) := []
  /-- The bindings that hold a reference and have no root the source knows. -/
  unknown : List (String × String) := []
  deriving BEq, Repr

/-- A root's name without the position that tells it from others of the name. -/
def bare (r : String) : String :=
  (r.takeWhile (· != '@')).toString ++ (if r.endsWith "^" && r.contains '@' then "^" else "")

/-- The order of pairs of names. -/
def before (a b : String × String) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

def Told.sorted (t : Told) : Told :=
  { known := t.known.eraseDups.mergeSort fun a b => before (a.fn, a.binding) (b.fn, b.binding)
    other := t.other.eraseDups.mergeSort before
    unknown := t.unknown.eraseDups.mergeSort before }

/-- What the bindings hold at each point where the run executes a row next, each taken
as `alter` gives it. -/
def told (r : Followed) (alter : String → Held → Held) : Except String Told := do
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := StatementInstances.atPoint k.prev | return ({} : Told)
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let a := r.read k f
    let held := st.roots.filterMap fun (b, _) => do
      let p ← a.place b
      guard ((tracedOf r.d).refValid a.history p.root)
      let h ← a.store.get? p
      guard h.targets.isSome
      return (b, alter (bare b) h)
    return held.foldl (init := ({} : Told)) fun t (b, h) =>
      match referentAt fn f.point.pos b with
      | none => { t with unknown := (fn.name, bare b) :: t.unknown }
      | some root =>
        if !formalValid st a root then t else
        let ks := rootKeys st a root
        { t with
          known := { fn := fn.name, binding := bare b, root := bare root, keyed := !ks.isEmpty } :: t.known
          other := if h.selectors == ks then t.other else (fn.name, bare b) :: t.other }
  let all := found.foldl (init := ({} : Told)) fun t u =>
    { known := u.known ++ t.known, other := u.other ++ t.other, unknown := u.unknown ++ t.unknown }
  return all.sorted

/-- What the run of a program tells, its functions `fns` entered under a key set. -/
def along (fns : List String) (text : String) (prm : RowParams := DeclaredPlaces.params)
    (alter : String → Held → Held := fun _ h => h) : Except String Told := do
  told (← followRun prm text (entering fns)) alter

/-- Fails the build unless a run compares the bindings `known`, all of them with the key
sets of their roots, and has the references `unknown` besides. -/
def expectTold (what : String) (known : List Known) (unknown : List (String × String))
    (found : Except String Told) : IO Unit :=
  expectRun what (· == { known, unknown }) found

private def two := ["  let n = 2_u64;", "  let k = 6_u64;"]

private def take := "fn take(slot: &u64) -> made: u64 reads(slot) {\n  let e = slot^;\n  return e;\n}\n\n"

/-- `f(p: &u64)`, called with a reference to `n`. -/
private def one (decls : String) (body : List String) : String :=
  program (decls ++ "fn f(p: &u64) -> made: u64 reads(p) {\n" ++ "".intercalate (body.map (· ++ "\n")) ++
    "  return 3_u64;\n}\n\n") (two ++ ["  let e = f(p: &n);", "  let g = e;"])

private def ofP (keyed : Bool) (names : List String) : List Known :=
  names.map fun x => { fn := "f", binding := x, root := "p^", keyed }

/-! ## Copies of a parameter -/

/-- Copies of the binding and borrows through it, one after another. -/
def copies : String := one "" ["  let a = &p^;", "  let b = a;", "  let c = &b^;", "  let d = c^;"]

#eval expectTold "copies" (ofP true ["a", "b", "c", "p"]) [] (along ["f"] copies)
#eval expectTold "copies under no key set" (ofP false ["a", "b", "c", "p"]) [] (along [] copies)

/-- A binding that holds the reference without its key set, and one that holds it with
one more, are the ones that differ. -/
def found (x : String) (alter : Held → Held) : Except String Told :=
  along ["f"] copies DeclaredPlaces.params fun b h => if b == x then alter h else h

#eval expectRun "a key set dropped" (fun t => t.known == ofP true ["a", "b", "c", "p"] && t.other == [("f", "b")])
  (found "b" (withKeys []))
#eval expectRun "a key set added" (fun t => t.known == ofP true ["a", "b", "c", "p"] && t.other == [("f", "c")])
  (found "c" (withKeys [chosen, chosen]))
#eval expectRun "a key set where the root has none" (fun t => t.other == [("f", "a")])
  (along [] copies DeclaredPlaces.params fun b h => if b == "a" then withKeys [chosen] h else h)

/-- Copies of a run. -/
def run : String := program ("fn f(part: &[u64]) -> made: u64 reads(part) {\n  let q = part;\n  let t = q;\n" ++
    "  let e = part^.len;\n  return e;\n}\n\n")
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let e = f(part: &v[0_u64..3_u64]);", "  let g = e;"]

#eval expectTold "run" (["part", "q", "t"].map fun x => { fn := "f", binding := x, root := "part^", keyed := true }) []
  (along ["f"] run)

/-- A parameter that is assigned another reference, copied before and after. -/
def assigned : String := program ("fn f(p: &u64, last: &u64) -> made: u64 reads(p), reads(last) {\n  let a = p;\n" ++
    "  let b = last;\n  set p = last;\n  let c = p;\n  let d = last;\n  let e = c^;\n  return e;\n}\n\n")
  (two ++ ["  let e = f(p: &n, last: &k);", "  let g = e;"])

#eval expectTold "assigned" (["b", "d", "last"].map fun x => { fn := "f", binding := x, root := "last^", keyed := true })
  [("f", "a"), ("f", "c"), ("f", "p")] (along ["f"] assigned)

/-! ## Arms, loops and calls -/

/-- Arms that leave the reference as it was, with a copy made in one. -/
def branch : String := one "" ["  let a = p;", "  let z = a^;", "  if z == 2_u64 {", "    let x = a;", "    let y = x^;",
  "  } else {", "    let y = 4_u64;", "  }", "  let b = a;", "  let d = b^;"]

#eval expectTold "branch" (ofP true ["a", "b", "p", "x"]) [] (along ["f"] branch)

/-- Both arms assign the same reference. Even then the source fixes no root for
the assigned binding or its copy. -/
def rebound : String := one "" ["  let n = 4_u64;", "  let r = &n;", "  let z = p^;", "  if z == 2_u64 {",
  "    set r = p;", "  } else {", "    set r = p;", "  }", "  let c = r;", "  let d = c^;"]

#eval expectTold "rebound" (ofP true ["p"]) [("f", "c"), ("f", "r")] (along ["f"] rebound)

/-- A copy bound before a loop and used in it, and copies made in it. -/
def looped : String := one "" ["  let a = p;", "  for (i in 0_u64..2_u64) {", "    let b = a;", "    let c = &p^;",
  "    let d = b^;", "    let e = a^;", "  }", "  let h = a;", "  let g = h^;"]

#eval expectTold "looped" (ofP true ["a", "b", "c", "h", "p"]) [] (along ["f"] looped)

/-- Check a single row on every visit, keeping repetitions that the
summary of a whole run removes. A skipped visit changes the result. -/
def visits (text : String) (enteredFns : List String) (fn : String) (pos : SPos) :
    Except String (List Told) := do
  let r ← followRun DeclaredPlaces.params text (entering enteredFns)
  let rows := r.carries.filter fun k =>
    (StatementInstances.atPoint k.prev).any fun f => f.point == { fn, pos }
  rows.mapM fun k => told { r with carries := [k] } fun _ h => h

#eval expectRun "both declarations of b and c"
  (· == List.replicate 2 { known := ofP true ["a", "b", "c", "p"] })
  (visits looped ["f"] "f" [1, 0, 2])

/-- The call returns before the read of the local, whose root has no keys. -/
def localCall : String := program take
  ["  let n = 2_u64;", "  let a = &n;", "  let e = take(slot: a);", "  let z = a^;"]

#eval expectRun "reference to a local after a call"
  (· == [{ known := [{ fn := "main", binding := "a", root := "n", keyed := false }] }])
  (visits localCall [] "main" [3])

/-- A call between the binding of a reference and its use. Its callee is passed the
reference with the key set. The result of a call is no reference, and neither it nor a
copy of it has a root the source knows (`rootsAt`). -/
def called : String := one take ["  let a = p;", "  let e = take(slot: a);", "  let g = e;", "  let b = a;",
  "  let d = b^;"]

#eval expectTold "called" (ofP true ["a", "b", "p"] ++ [{ fn := "take", binding := "slot", root := "slot^", keyed := true }]) []
  (along ["f"] called)

/-- The root the source knows for each binding in scope at a function's last statement. -/
def rootsAt (text fn : String) (names : List String) : Option (List (Option String)) := do
  let f ← (readSource (← treeOf text)).fn? fn
  let pos := [f.body.length - 1]
  names.mapM fun x => ((scopeAt f pos).lookup x).map (referentAt f pos)

#guard rootsAt called "f" ["a", "e", "g", "b"] == some [some "p^", none, none, some "p^"]

/-- The binder of a pattern refers to a part of what the reference selects. -/
def matched : String := program (choiceDecl ++ "fn f(p: &Choice) -> made: u64 reads(p) {\n  let r = p;\n  match r^ {\n" ++
    "    Missing() => {\n    }\n    Taken(amount: a, spare: b) => {\n      let c = a;\n      let d = c^;\n    }\n  }\n" ++
    "  return 3_u64;\n}\n\n")
  ["  let m = choose(count: 6_u64);", "  let e = f(p: &m);", "  let g = e;"]

#eval expectTold "matched" (ofP true ["p", "r"]) [("f", "a"), ("f", "b"), ("f", "c")] (along ["f"] matched)

/-- The binding of an atomic statement and a copy of it. -/
def atomic : String := waiting "" ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
  "  atomic value = &cell {", "    let w = value;", "    let u = w^;", "  }", "  let e = p^;"]

#eval expectTold "atomic" [{ fn := "main", binding := "p", root := "a", keyed := false },
    { fn := "main", binding := "value", root := "value^", keyed := false },
    { fn := "main", binding := "w", root := "value^", keyed := false }] [("main", "value")]
  (along [] atomic atomicParams)

#eval expectRun "a key set on a reference to a local" (fun t => t.other == [("main", "p")])
  (along [] atomic atomicParams fun b h => if b == "p" then withKeys [chosen] h else h)

/-- The state is read through its binding on entry. The block then points
that binding at a parameter with a key set. -/
def reassigned (condition : String) : String :=
  waiting ("fn f(cell: Shared<u64>, slot: &u64, flag: Bool) -> made: u64 reads(slot) waits {\n" ++
    "  atomic value = &cell" ++ condition ++ " {\n    set value^ = 1_u64;\n    set value = slot;\n  }\n" ++
    "  return 3_u64;\n}\n\n")
    ["  let a = 1_u64;", "  let cell = shared_new::<u64>(value: 3_u64);",
     "  let handle = shared_share::<u64>(shared: &cell);", "  let yes = True();",
     "  let x = f(cell: move handle, slot: &a, flag: yes);", "  let y = x;"]

/-- At both phases of completion the version and the live binding are still
present. No reading of this row may send the binding back to the opened state.
The guard must still be able to read the binding at the start. -/
def bindingAtEnd (condition : String) : Except String (List (Nat × List (String × Bool))) := do
  let prm := LeavingAtomic.withVariants [("f", "cell"), ("main", binderName "cell" [1])]
  let r ← followRun prm (reassigned condition) (entering ["f"])
  let derives : State (tracedOf r.d) → Obligation → Bool := ObligationProblem.derives
  let states := statesOf r.sym derives
  unless r.src.fns.all referencesCopied && (stateRejections r.params r.src r.sym derives).isEmpty &&
      (incompleteFlow prm r.src r.sym states).isEmpty && (missingCalls prm r.params r.src r.sym).isEmpty &&
      (unformedCalls r.sym states).isEmpty && (unformedSteps r.sym derives states).isEmpty &&
      (callRejections r.sym derives).isEmpty do
    throw "the symbolic code or its use of references was refused"
  let edges := r.sym.transfers derives
  let phases ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := StatementInstances.atPoint k.prev | return []
    let pt := SPt.of f.point
    if pt.fn != "f" || pt.pos != [0] then return []
    let some fn := r.src.fn? pt.fn | .error "missing function"
    let b := binderName "value" (pt.pos ++ [0])
    let roots := (rowReads r.prm r.params r.src fn f.point).filterMap fun (_, rd, _, _, _) => rd.referent b
    if pt.phase == 0 then
      unless condition.isEmpty || roots == [referentName b] do throw "missing guard reading"
      return [(pt.phase, [])]
    let st ← r.stateOf f
    let a := r.read k f
    let some p := a.place b | .error "missing binding"
    let some h := a.store.get? p | .error "missing reference"
    unless edges.any (·.1 == pt) && (st.rootVer b).isSome && (tracedOf r.d).refValid a.history p.root &&
        h.selectors == [chosen] do throw "missing edge, version or live reference with its key set"
    return [(pt.phase, roots.map fun root => (root, formalValid st a root && h.selectors == rootKeys st a root))]
  return phases.flatten

#eval expectRun "reassigned at completion" (· == [(0, []), (7, []), (8, [])]) (bindingAtEnd "")
#eval expectRun "reassigned after guard" (· == [(0, []), (7, []), (8, [])]) (bindingAtEnd " when flag")

end RootKeys

#print axioms Kernel.DescribeProof.RootKeys.rootKeysKept
