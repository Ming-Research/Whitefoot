import Fixtures.ArrivalMoments
import Fixtures.LeavingAtomic

/-!
# The target each live reference selects, along real runs

`ReferencesSelect` (`Whitefoot/DescribeStatements.lean`) says of each arrival a
run's edges pass that a live reference, and the version a root with a valid
binding has, selects one target, which resolves to the place the reference holds
(`SelectedSource`). Here the acts of every edge the runs of these programs take
are taken one by one, and at each arrival both clauses of the statement are
decided of every reference node and root they speak of.

A wider statement is decided beside it, which counts as live every reference no
root holds at the edge's source, also one a later act of the edge has ended. A
block whose last statement puts a reference to its own binding into an outer one
forms it and ends it on one edge (`blockEnd`), and there the wider one is false.

The runs with references to a run of slots are in `SelectedRuns.lean`. What
`LiveReference` asks of the reference that an act takes a part of
(`Act.parent?`) is not decided: a part of an ended one counts as live here.
-/

namespace SelectedReferences

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments

/-- The references at an arrival of which the statement is false: the name,
with whether a valid binding holds it (`true`) or none holds it at the edge's
source (`false`). -/
def unselected {σ : StateSetting} [DecidableEq σ.Ty] (source st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    List (String × Held × Bool) :=
  let memo := evalAll σ v st
  st.nodes.filterMap fun n => do
    let ref := n.name
    guard (st.canon ref == ref)
    let h ← contentIn memo ref
    let ty ← (st.tyOf ref).bind σ.referent
    guard (st.readsTarget ref)
    let valid := heldReferenceValid st a v ref
    guard (valid || !source.has ref)
    let selects := match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) with
      | [t] => targetAt σ st v a.store t h ty
      | _ => false
    guard !selects
    return (ref, h, valid)

/-- The version each root with a valid binding has at an arrival, with whether
it selects one target, which resolves to the place it holds. A control has `seen`
put another reference in the place of the one it holds. -/
def versions {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (seen : Held → Held := fun h => h) : List (String × String × Bool) :=
  let memo := evalAll σ v st
  st.roots.filterMap fun (root, ver) => do
    let ty ← (st.tyOf ver).bind σ.referent
    guard (st.readsTarget ver)
    let p ← a.place root
    guard (σ.refValid a.history p.root)
    let h ← contentIn memo ver
    let selects := match (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
      | [t] => targetAt σ st v a.store t (seen h) ty
      | _ => false
    return (root, ver, selects)

/-- A reference that selects no target it holds after some acts of an edge. -/
structure Failure where
  edge : String
  taken : Nat
  ref : String
  /-- Whether it is live: a valid binding holds it, an act of the edge gave it its
  name and none since ended it (`LiveReference`), or it is the version of a root
  whose binding is valid. -/
  live : Bool
  /-- Whether every path to the point gives it a known place (`placesKnown`). The
  statement speaks of a live reference with a known place. -/
  known : Bool
  deriving BEq, Repr

def Failure.text (f : Failure) : String :=
  s!"{f.edge}, after {f.taken}: {f.ref}, {if f.live then "live" else "ended"}{if f.known then "" else ", place unknown"}"

/-- The run of a program with what the check of facts carries at each machine. -/
structure Followed where
  d : TypeDecls
  prm : RowParams
  params : SourceStateParams (tracedOf d)
  src : Source
  sym : SrcCode (tracedOf d)
  carries : List FactsCarry

/-- The arrival a frame reads at a machine. -/
def Followed.read (r : Followed) (k : FactsCarry) (f : Frame SourcePt) : ArrivalAt (tracedOf r.d) :=
  arrivalRead (tracedOf r.d) (fun t => t) referentBinding (some k.records) [] f k.prev

def Followed.value (r : Followed) (k : FactsCarry) (f : Frame SourcePt) : SValuation :=
  witnessValuation r.src (r.read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })

def Followed.stateOf (r : Followed) (f : Frame SourcePt) : Except String (State (tracedOf r.d)) :=
  match stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d)) (SPt.of f.point) with
  | some st => .ok st
  | none => .error s!"no state at {f.point.fn} {f.point.pos} {f.point.phase}"

def followRun (prm : RowParams) (text : String) : Except String Followed :=
  match treeOf text with
  | none => .error "the text derives no tree"
  | some tree =>
    let σ := tracedOf (typeDeclsOf tree)
    let src := readSource tree
    let code : SourceCode := { source := src, params := prm }
    let sym : SrcCode σ := Kernel.srcCode prm (tracedParams tree) src
    let derives : State σ → Obligation → Bool := ObligationProblem.derives
    let F : FactsSpec σ := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    let ks : List FactsCarry := match machines code with
      | [] => []
      | m :: rest => (rest.foldl (init := [factsStart F m]) fun ks m =>
          match ks with
          | k :: _ =>
            let arrivals := stepArrivals k.prev m
            factsFrom F k.records (withReturns code sym k arrivals) k.problems arrivals m :: ks
          | [] => []).reverse
    let ended := (ks.getLast?.bind (·.prev.ended)).bind statusOf
    if ended != some 0 then .error s!"the run ends with {ended}" else
    .ok { d := typeDeclsOf tree, prm, params := tracedParams tree, src, sym, carries := ks }

/-- An edge a run takes: the state at its source and its acts, and after each
number of them the state, the arrival and the valuation there. -/
structure Passed (σ : StateSetting) where
  edge : String
  source : State σ
  acts : List (Act σ)
  passed : List (Nat × State σ × ArrivalAt σ × SValuation)

/-- The edges the run of a program's `main` takes in activation after activation. -/
def Followed.edges (r : Followed) : Except String (List (Passed (tracedOf r.d))) := do
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List (Passed (tracedOf r.d))) from do
    let some f := atPoint k.prev | return []
    let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}"
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function at {at_}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) =>
      e.dst == g.point
    edges.mapM fun (e : SymEdge (tracedOf r.d)) => do
      let edge := s!"{at_} to {g.point.pos} {g.point.phase}"
      let passed ← (List.range (e.acts.length + 1)).mapM fun n =>
        match takeActsWith recorded (r.value k' g) st (e.acts.take n) (r.read k f) (r.value k f) with
        | none =>
          let act := match (e.acts.take n).getLast? with
            | some (.read _ root _) => s!"the read of {root}"
            | some (.slice name len ref mode lo hi ty x) =>
              match takeActsWith recorded (r.value k' g) st (e.acts.take (n - 1)) (r.read k f) (r.value k f) with
              | some (b, w) =>
                let now := st.applyAll (e.acts.take (n - 1))
                let act : Act (tracedOf r.d) := .slice name len ref mode lo hi ty x
                let u := w.supply (supplied now act (r.value k' g))
                let memo := evalAll _ u now
                let memo' := evalAll _ u (now.perform act)
                let run := (tracedOf r.d).rangeCells.bind fun tc =>
                  runPartOf tc b.store ((now.tyOf (now.canon ref)).bind (tracedOf r.d).referent) mode (contentIn memo)
                    (now.canon ref) (now.canon lo) (now.canon hi)
                let new := ((now.perform act).nodes.map fun (n : SNode (tracedOf r.d)) => n.name).filter fun (x : String) => !now.has x
                s!"the slice {name} of {ref}, {now.canon ref}: nodes {newNodesB now u act}, valid {referenceValid now b u ref}, " ++
                s!"content {isRun (contentIn memo (now.canon ref))}, run {isRun run}, own {isRun (u.own name)}, same {sameHeld (u.own name) run}, " ++
                s!"later {isRun ((r.value k' g).own name)}, has {now.has name}, " ++
                s!"lo {(contentIn memo (now.canon lo)).isSome}, hi {(contentIn memo (now.canon hi)).isSome}, " ++
                s!"new {new.map fun x => (x, (contentIn memo' x).isSome)}, " ++
                s!"at {sliceAt _ now u b name ref mode lo hi ty (now.canonTerm x)}"
              | none => "a slice after an act not taken"
            | some (.formRange name len root path ty sel x) =>
              match takeActsWith recorded (r.value k' g) st (e.acts.take (n - 1)) (r.read k f) (r.value k f) with
              | some (b, w) =>
                let now := st.applyAll (e.acts.take (n - 1))
                let act : Act (tracedOf r.d) := .formRange name len root path ty sel x
                let u := w.supply (supplied now act (r.value k' g))
                let memo := evalAll _ u now
                s!"the run {name} of {root}, {repr path}, {repr sel}: nodes {newNodesB now u act}, " ++
                s!"run {isRun (u.own name)}, at {rangeAt _ now u b name root path ty sel (now.canonTerm x)}, " ++
                s!"slots {takesSlotsB (now.versionType root path) (some ty) (u.own name)}, " ++
                s!"parent {(sel.canonical now.canon).parent?.map fun (y : String) => isRun (contentIn memo y)}"
              | none => "a run after an act not taken"
            | _ => "an act of another kind"
          Except.error s!"{edge}: {act} is not taken, act {n} of {e.acts.length}"
        | some (b, w) => .ok (n, st.applyAll (e.acts.take n), b, w)
      return ({ edge, source := st, acts := e.acts, passed } : Passed (tracedOf r.d))
  return found.flatten

/-- What fails along the run of a program's `main` in activation after
activation: the edge, how many of its acts are taken, and the references, those
the wider statement alone speaks of among them. A control has `seen` as `versions`
has it. -/
def failures (prm : RowParams) (text : String) (seen : Held → Held := fun h => h) : Except String (List Failure) := do
  let r ← followRun prm text
  let edges ← r.edges
  return edges.flatMap fun e =>
    let steps := e.passed.zip e.acts
    e.passed.flatMap fun (n, now, b, w) =>
      let values := (unselected e.source now b w).map fun ((ref, h, valid) : String × Held × Bool) =>
        let before := steps.take n
        let given := (before.find? fun ((_, was, _, _), act) =>
          !was.has ref && (was.perform act).has ref).any fun (_, act) => act.givesReference
        let ended := before.any fun ((_, was, c, u), act) => was.has ref && (act.ends was u c).any h.endedBy
        ({ edge := e.edge, taken := n, ref, live := valid || (given && !ended), known := now.placesKnown ref } : Failure)
      let roots := (versions now b w seen).filterMap fun ((root, ver, selects) : String × String × Bool) =>
        if now.placesKnown ver && !selects then
          some ({ edge := e.edge, taken := n, ref := s!"{ver} of {root}", live := true, known := true } : Failure) else none
      values ++ roots

/-! ## The version a reference variable holds now -/

/-- What a reference variable's current version is at an arrival. -/
structure Bound where
  root : String
  /-- Whether `referenceValid` counts the version itself as held. -/
  counted : Bool
  /-- Whether every path to the point gives it a known place (`placesKnown`). -/
  known : Bool
  /-- Whether it selects one target, which resolves to the place it holds. -/
  selects : Bool
  deriving BEq, Repr

/-- The reference variables whose binding is valid and whose current version
reads a target. -/
def bound {σ : StateSetting} [DecidableEq σ.Ty] (st : State σ) (a : ArrivalAt σ) (v : SValuation) :
    List Bound :=
  (versions st a v).map fun (root, ver, selects) =>
    { root, counted := referenceValid st a v ver, known := st.placesKnown ver, selects }

/-- `bound` at each point where the run's `main` executes a row next. -/
def boundAlong (prm : RowParams) (text : String) : Except String (List Bound) := do
  let r ← followRun prm text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    return bound st (r.read k f) (r.value k f)
  return found.flatten

/-! ## The end of another passage's call -/

/-- At each arrival after a call that ran a body, for each such arrival at the
same point: whether the activation came to both calls with one history, as
`CallEnded` asks of the call whose end the arrival after it takes, and how many
references a valid binding holds have no selected target there, with the history
of the other arrival put in place of its own. -/
def acrossCalls (prm : RowParams) (text : String) : Except String (List (Bool × Nat)) := do
  let r ← followRun prm text
  let after := r.carries.zipIdx.filterMap fun ((k, i) : FactsCarry × Nat) => do
    let f ← atPoint k.prev
    let k1 ← r.carries[i + 1]?
    let inner ← atPoint k1.prev
    guard (inner.act != f.act)
    (r.carries.drop (i + 1)).findSome? fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (i, f.point, k', g) else none
  let came := fun (i : Nat) => (r.carries[i]?.bind fun k => (atPoint k.prev).map fun f => (r.read k f).history.size)
  let found ← after.mapM fun (i, call, k, g) => do
    let st ← r.stateOf g
    return (after.filter fun (_, call', _, _) => call' == call).map fun (j, _, k', g') =>
      (came j == came i, (unselected st st { r.read k g with history := (r.read k' g').history } (r.value k g)).length)
  return found.flatten

/-- A block whose last statement puts a reference to a binding of the block
into `p`: one edge forms the reference and ends the binding. -/
def blockEnd : String := program "" ["  let a = 1_u64;", "  let p = &a;", "  if a == 1_u64 {",
  "    let t = 3_u64;", "    set p = &t;", "  }", "  let e = a;"]

/-- A program whose `main` waits. -/
def waiting (decls : String) (body : List String) : String :=
  decls ++ "fn main() -> status: std::process::ExitStatus pure waits {\n" ++ "".intercalate (body.map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- An atomic block that puts a reference into its state into `p`, which
outlives the statement. -/
def stateOutlived : String := waiting "" ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
  "  atomic value = &cell {", "    set p = &value^;", "    set value^ = 5_u64;", "  }", "  let e = a;", "  let z = e;"]

/-- A call whose later argument moves the binding an earlier one refers to,
which acceptance refuses, and one whose later argument moves another. -/
def argumentEnded (moved : String) : String := program (purseDecl ++
  "fn take(slot: &u64, purse: Purse) -> made: u64 reads(slot) {\n  let Purse(count: c, token: t) = move purse;\n" ++
  "  let Token(number: n, mark: m) = move t;\n  return n;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let o = make_purse(first: 7_u64);",
   s!"  let x = take(slot: &s.count, purse: move {moved});", "  let y = x;"]

/-- A reference put in place on both arms of a conditional, read after it, and
one a loop rebinds, read in it and after it. -/
def rebound : String := program (pairDecl ++ "fn bump(slot: &u64) -> made: u64 writes(slot) {\n" ++
    "  set slot^ = 9_u64;\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let k = 7_u64;", "  let p = &k;", "  if k == 7_u64 {",
   "    set p = &s.left;", "  } else {", "    set p = &s.right;", "  }", "  let a = p^;", "  let q = &s.right;",
   "  for (i in 0_u64..2_u64) {", "    let b = q^;", "    set q = &s.left;", "    let c = bump(slot: q);", "  }",
   "  let d = q^;", "  set p^ = d;", "  let e = p^;"]

/-- A loop that ends the target of `r` in its second passage alone, before a
call. In the first program `r` is bound once and the value it refers into moves
away; in the second the passage puts a reference to its own binding into `r`. -/
def movedLater : String := program (pairDecl ++ "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  for (i in 0_u64..2_u64) {",
   "    if i == 1_u64 {", "      let q = move s;", "    }", "    let c = four();",
   "    set s = Pair(left: 3_u64, right: 4_u64);", "  }", "  let e = 1_u64;"]

def reboundLater : String := program "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"
  ["  let k = 1_u64;", "  let r = &k;", "  for (i in 0_u64..2_u64) {", "    if i == 1_u64 {", "      let t = 3_u64;",
   "      set r = &t;", "    }", "    let c = four();", "  }", "  let e = k;"]

/-- A copy of `p` after two arms that bind it: to parts of one binding that
outlives them, and in one of them to a binding of that arm. -/
def copied : String := program pairDecl ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let k = 7_u64;", "  let p = &k;",
  "  if k == 7_u64 {", "    set p = &s.left;", "  } else {", "    set p = &s.right;", "  }", "  let q = p;", "  let e = q^;"]

def copiedEnded : String := program "" ["  let a = 1_u64;", "  let p = &a;", "  if a == 1_u64 {",
  "    let t = 3_u64;", "    set p = &t;", "  }", "  let q = p;", "  let e = a;"]

/-- A copy of `r` in a loop, after a conditional that binds it again in the
second passage alone. -/
def copiedLater : String := program "" ["  let k = 1_u64;", "  let j = 2_u64;", "  let r = &k;",
  "  for (i in 0_u64..2_u64) {", "    if i == 1_u64 {", "      set r = &j;", "    }", "    let q = r;", "    let c = q^;", "  }",
  "  let e = k;"]

/-- A copy of `r` in a loop, after a conditional that puts a reference to a
binding of its own into it and is not taken. The condition is of a call's
result, so the state keeps both ways, and it has the target of the arm not taken
alone. -/
def copiedUnknown : String := program "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"
  ["  let k = 1_u64;", "  let r = &k;", "  let z = four();", "  for (i in 0_u64..2_u64) {", "    if z == 5_u64 {",
   "      let t = 3_u64;", "      set r = &t;", "    }", "    let q = r;", "  }", "  let e = k;"]

/-- Fails the build unless what `found` is of a program is as expected. -/
def expect (what : String) (ok : List Failure → Bool) (found : Except String (List Failure)) : IO Unit :=
  match found with
  | .error e => throw (IO.userError s!"{what}: {e}")
  | .ok fs => if ok fs then pure () else throw (IO.userError s!"{what}: {fs.map Failure.text}")

/-- Only ended references, which the wider statement alone speaks of, one at
least. -/
def endedOnly (fs : List Failure) : Bool := !fs.isEmpty && fs.all fun f => !f.live

/-- Fails the build unless the first act that a program's run does not take is
the read of `root` on the edge `edge`. -/
def expectStuckRead (what edge root : String) (found : Except String (List Failure)) : IO Unit :=
  match found with
  | .error e =>
    if e.startsWith s!"{edge}: the read of {root} is not taken" then pure () else throw (IO.userError s!"{what}: {e}")
  | .ok fs => throw (IO.userError s!"{what}: every act is taken, {fs.map Failure.text}")

def atomicParams : RowParams := LeavingAtomic.withVariants [("main", binderName "cell" [2])]

/-! ## A reference formed and ended on one edge -/

#eval expect "blockEnd" endedOnly (failures DeclaredPlaces.params blockEnd)
#eval expect "looped" endedOnly (failures DeclaredPlaces.params looped)
#eval expect "between" endedOnly (failures DeclaredPlaces.params between)
-- An argument moved after a reference into it is formed.
#eval expect "argumentEnded s" endedOnly (failures DeclaredPlaces.params (argumentEnded "s"))

/-! ## A reference into the state of an atomic statement that has completed

The completion ends it (`ArrivalAt.leaving`), so `p` is valid no more once the
state's root has left. -/

#eval expect "stateOutlived" (·.isEmpty) (failures atomicParams stateOutlived)

/-! ## Runs in which every live reference selects its target -/

#eval expect "argumentEnded o" (·.isEmpty) (failures DeclaredPlaces.params (argumentEnded "o"))
#eval expect "rebound" (·.isEmpty) (failures DeclaredPlaces.params rebound)
#eval expect "stepped" (·.isEmpty) (failures DeclaredPlaces.params stepped)
#eval expect "released" (·.isEmpty) (failures (releasing ["b", "c"]) released)
#eval expect "parted" (·.isEmpty) (failures DeclaredPlaces.params parted)
#eval expect "propagated" (·.isEmpty) (failures (releasing ["b", "c"]) propagated)

/-! ## A copy of a reference

A read copies the reference the root's place holds, so it is taken where the
root's binding is valid alone (`holderValid`). The copy of one that has ended
would be valid in its own binding, and the state has no target it selects. -/

#eval expect "copied" (·.isEmpty) (failures DeclaredPlaces.params copied)
#eval expect "copiedLater" (·.isEmpty) (failures DeclaredPlaces.params copiedLater)
-- The copy is live and selects no target, but its place is not known.
#eval expect "copiedUnknown" (fun fs => fs.any (·.live) && fs.all fun f => !(f.live && f.known))
  (failures DeclaredPlaces.params copiedUnknown)
-- The edge of `let q = p;` stops at the read of `p`, after the block that ended it.
#eval expectStuckRead "copiedEnded" "main [3] 0 to [4] 0" "p@[1]" (failures DeclaredPlaces.params copiedEnded)

/-! ## The version a reference variable holds now

No binding holds the version itself, so `referenceValid` never counts it, and the
statement speaks of it apart. A version
selects its target where every path gives it a known place. In `reboundLater` it
does not: the state after the conditional has only the target of the arm that
binds `r` again, while in the first passage `r` is valid and refers to `k`. -/

def expectRun {α : Type} [Repr α] (what : String) (ok : α → Bool) (found : Except String α) : IO Unit :=
  match found with
  | .error e => throw (IO.userError s!"{what}: {e}")
  | .ok x => if ok x then pure () else throw (IO.userError s!"{what}: {repr x}")

#eval expectRun "bound rebound" (fun bs => !bs.isEmpty && bs.all fun b => !b.counted && b.known && b.selects)
  (boundAlong DeclaredPlaces.params rebound)
#eval expectRun "bound reboundLater"
  (fun bs => (bs.any fun b => !b.selects) && bs.all fun b => !b.counted && b.known == b.selects)
  (boundAlong DeclaredPlaces.params reboundLater)

/-! ## The end of another passage's call

With the end of the first passage's call the second passage counts `r` as valid,
which refers into a value that has moved away. With its own it does not. The
activation came to the two calls with different histories. -/

#eval expectRun "across movedLater" (· == [(true, 0), (false, 0), (false, 1), (true, 0)])
  (acrossCalls DeclaredPlaces.params movedLater)

end SelectedReferences
