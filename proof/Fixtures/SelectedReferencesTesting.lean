import Fixtures.AtomicArrivals

/-!
# More runs in which references are bound, copied and ended

Programs beside those of `SelectedReferences.lean` and `AtomicArrivals.lean`,
judged by what the specification says of them.

- A reference into an atomic statement's state ends as the statement completes,
  its state being a root that leaves scope when the block ends by any edge
  [SHARE-2, REF-2]. That holds for a block left by a `return` or a failed
  propagation too, and for a callee's statement. A reference elsewhere, one a
  statement on another object leaves alone among them, stays valid, and so does
  one of a strand that waits for the same object.
- A function given a reference to the whole state ends its scopes and returns
  inside the statement, which completes nothing.
- A payload reference outlives the arm that bound it and ends as its enum is
  replaced; a move, a write of a proper prefix and the end of the root's scope end
  a reference [REF-2], and a reference that has ended is not used, a copy of it
  into a variable, an argument or a delivered value among the uses.
- What a call leaves at each place its row writes is what its callee's end held.
- What one strand does makes no reference of another valid [REF-2].
-/

namespace SelectedReferencesTesting

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

def expectNothing (what : String) (found : List String) : IO Unit := expectRun what (·.isEmpty) (.ok found)

/-! ## The trace's validity, event by event [REF-2, SHARE-2] -/

private def main_ : StrandId := []
private def other : StrandId := [0]
private def cell : ObjId := ([], 0)
private def cell2 : ObjId := ([], 1)
private def inState (o : ObjId) (path : Path) : Place := { root := .state o, path }
private def local_ : Place := .binding ([], 0) "k"
private def var (s : StrandId) (n : Nat) : Root := .binding (s, n) "p"
private def event (s : StrandId) (kind : EvKind) : Event := ⟨s, kind, s, false⟩
private def binds (r : Root) (h : Held) : EvKind := .refBind r (h.targets.getD []) h.support

/-- Whether `p` of activation `n` of strand `s`, bound to `h` there, is valid
after these events. -/
private def validAfterwards (s : StrandId) (n : Nat) (h : Held) (after : List (StrandId × EvKind)) : Bool :=
  refValid ((event s (binds (var s n) h) :: after.map fun (t, k) => event t k).toArray) (var s n)

private def holding : List Held :=
  [.ref (inState cell []), .ref (inState cell [1, 0]),
   -- A run with elements, and one with none, which its base alone names.
   .range (inState cell []).run [inState cell [2]], .range (inState cell [1]).run [],
   -- An entry elsewhere that a key set in the state selects.
   .ref local_ [inState cell [1]]]

#guard holding.all fun h => validAfterwards main_ 0 h []
#guard holding.all fun h => !validAfterwards main_ 0 h [(main_, .atomicEnd cell)]
-- One of a callee that the strand runs inside the statement.
#guard holding.all fun h => !validAfterwards main_ 3 h [(main_, .atomicEnd cell)]
-- Another object's statement, and another strand's on this object.
#guard holding.all fun h => validAfterwards main_ 0 h [(main_, .atomicEnd cell2)]
#guard holding.all fun h => validAfterwards main_ 0 h [(other, .atomicEnd cell)]
#guard holding.all fun h => validAfterwards other 0 h [(main_, .atomicEnd cell)]
#guard holding.all fun h => !validAfterwards other 0 h [(main_, .atomicEnd cell), (other, .atomicEnd cell)]
-- No event but the forming of it again makes one valid.
#guard holding.all fun h => !validAfterwards main_ 0 h [(main_, .atomicEnd cell), (other, .atomicEnd cell2)]
#guard holding.all fun h =>
  validAfterwards main_ 0 h [(main_, .atomicEnd cell), (main_, binds (var main_ 0) (.ref local_))]
-- A completion before the binding is of an earlier statement.
#guard holding.all fun h => refValid #[event main_ (.atomicEnd cell), event main_ (binds (var main_ 0) h)] (var main_ 0)
#guard validAfterwards main_ 0 (.ref local_) [(main_, .atomicEnd cell)]

-- The acts end the same ones (`historyLeft`) as the state's root leaves.
#guard (holding ++ ([.ref local_, .ref (inState cell2 []), .range local_.run []] : List Held)).all fun h =>
  h.endedBy (.scopeEnd [.state cell]) == !validAfterwards main_ 0 h [(main_, .atomicEnd cell)]

/-! ## Programs, along their runs -/

/-- What is wrong along the run of a program: an act not taken, a live reference
that does not select its target, and an arrival that counts other references
valid than the trace of its moment. -/
def wrong (prm : RowParams) (text : String) : List String :=
  (match failures prm text with
    | .error e => [e]
    | .ok fs => (fs.filter (·.live)).map Failure.text) ++
  (stepsOf prm text).filterMap fun
    | .error e => some e
    | .ok s => if s.seen.all (·.moment) && s.leaving.all (·.1) then none else some s!"{s.text}: another validity"

/-- The reference variables whose binding is valid each time a run stands at a
point, by their names in the source. -/
def validAtPoint (prm : RowParams) (text fn : String) (pos : SPos) : Except String (List (List String)) := do
  let r ← followRun prm text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    if f.point != { fn, pos } then return [] else
    let st ← r.stateOf f
    return [(versions st (r.read k f) (r.value k f)).map fun (root, _, _) => (root.takeWhile (· != '@')).toString]
  return found.flatten

def expectValid (what : String) (prm : RowParams) (text fn : String) (pos : SPos) (want : List (List String)) :
    IO Unit :=
  expectRun s!"{what}, valid at {fn} {pos}"
    (fun got => got.length == want.length && (got.zip want).all fun (g, w) => g.length == w.length && w.all g.contains)
    (validAtPoint prm text fn pos)

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ "".intercalate (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def handles (hs : List (String × String)) : RowParams := LeavingAtomic.withVariants hs

/-! ### Atomic statements -/

/-- A callee given the whole state, which binds, ends a block and rebinds its
own references, then writes the state through one. -/
private def bumpDecl : String := fnText "bump(slot: &u64) -> made: u64 writes(slot)"
  ["let k = 1_u64;", "let r = &k;", "if k == 1_u64 {", "  let t = 3_u64;", "  set r = &t;", "}", "set r = slot;",
   "set r^ = 9_u64;", "return 4_u64;"]

private def calledInside : String := waiting bumpDecl
  ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);", "  atomic value = &cell {",
   "    set p = &value^;", "    let got = bump(slot: &value^);", "    let again = bump(slot: p);", "    let d = p^;",
   "    set value^ = d;", "  }", "  let e = a;", "  let z = e;"]

#eval expectNothing "calledInside" (wrong atomicParams calledInside)
-- Inside the block both returns leave `p` valid; the completion ends it.
#eval expectValid "calledInside" atomicParams calledInside "main" [3, 0, 3] [["p", "value"]]
#eval expectValid "calledInside" atomicParams calledInside "main" [4] [[]]

/-- Two objects: `p` is to a local throughout, `q` into the first state. -/
private def twoObjects : String := waiting ""
  ["  let a = 1_u64;", "  let p = &a;", "  let q = &a;", "  let one = shared_new::<u64>(value: 3_u64);",
   "  let two = shared_new::<u64>(value: 4_u64);", "  atomic value = &one {", "    set q = &value^;", "    set value^ = p^;",
   "  }", "  atomic value = &two {", "    set value^ = p^;", "  }", "  let e = p^;", "  let z = e;"]

private def twoParams : RowParams := handles [("main", binderName "one" [3]), ("main", binderName "two" [4])]

#eval expectNothing "twoObjects" (wrong twoParams twoObjects)
#eval expectValid "twoObjects" twoParams twoObjects "main" [6] [["p"]]
#eval expectValid "twoObjects" twoParams twoObjects "main" [7] [["p"]]

/-- A statement each passage of a loop runs, after which the first passage alone
binds `p` again. -/
private def loopedAtomic : String := waiting ""
  ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);", "  for (i in 0_u64..2_u64) {",
   "    atomic value = &cell {", "      set p = &value^;", "      set value^ = i;", "    }", "    if i == 0_u64 {",
   "      set p = &a;", "    }", "    let c = 1_u64;", "  }", "  let e = a;"]

#eval expectNothing "loopedAtomic" (wrong atomicParams loopedAtomic)
#eval expectValid "loopedAtomic" atomicParams loopedAtomic "main" [3, 0, 2] [["p"], []]

/-- A callee's statement, left by a `return` where the state is 3 and by its end
otherwise. The callee's `p` is into the state, and `slot` to the caller's local. -/
private def returned (state : Nat) : String := waiting (fnText
    "early(cell: Shared<u64>, slot: &u64) -> made: u64 reads(slot) waits"
    ["let p = slot;", "atomic value = &cell {", "  set p = &value^;", "  if value^ == 3_u64 {", "    return p^;", "  }",
     "  set value^ = 1_u64;", "}", "set p = slot;", "return p^;"])
  ["  let a = 1_u64;", s!"  let cell = shared_new::<u64>(value: {state}_u64);",
   "  let handle = shared_share::<u64>(shared: &cell);", "  let q = &a;", "  let x = early(cell: move handle, slot: q);",
   "  let y = q^;", "  let e = y;"]

private def returnedParams : RowParams := handles [("early", "cell"), ("main", binderName "cell" [1])]

#eval expectNothing "returned from the block" (wrong returnedParams (returned 3))
#eval expectNothing "returned after the block" (wrong returnedParams (returned 4))
#eval expectValid "returned after the block" returnedParams (returned 4) "early" [2] [["slot"]]
#eval expectValid "returned after the block" returnedParams (returned 4) "early" [3] [["slot", "p"]]
#eval expectValid "returned from the block" returnedParams (returned 3) "main" [5] [["q"]]

/-- A failure propagated out of the block, from 0, and none, from 4. -/
private def propagatedOut (n : Nat) : String := waiting (sumDecl ++
    fnText "checked(n: u64) -> made: Sum pure"
      ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}", "return Ok(value: n);"] ++
    fnText "tried(cell: Shared<u64>, n: u64) -> made: Sum pure waits"
      ["let given = checked(n: n);", "let k = 1_u64;", "let p = &k;", "atomic value = &cell {", "  set p = &value^;",
       "  let inner = propagate given;", "  set value^ = inner;", "}", "return Ok(value: k);"])
  ["  let cell = shared_new::<u64>(value: 3_u64);", "  let handle = shared_share::<u64>(shared: &cell);",
   s!"  let made = tried(cell: move handle, n: {n}_u64);", "  let e = 1_u64;"]

private def triedParams : RowParams := handles [("tried", "cell"), ("main", binderName "cell" [0])]

#eval expectNothing "propagated out of the block" (wrong triedParams (propagatedOut 0))
#eval expectNothing "no failure in the block" (wrong triedParams (propagatedOut 4))
#eval expectValid "no failure in the block" triedParams (propagatedOut 4) "tried" [4] [[]]

/-! ### Joins, arms, calls and loops -/

/-- A reference a conditional delivers, its first arm a copy of one. -/
private def delivered (n : Nat) : String := program pairDecl
  ["  let s = Pair(left: 1_u64, right: 2_u64);", s!"  let a = {n}_u64;", "  let p = &s.left;", "  let q = if a == 1_u64 {",
   "    give p;", "  } else {", "    give &s.right;", "  }", "  let b = q^;", "  set q^ = 5_u64;", "  let e = b;"]

#eval expectNothing "delivered, a copy" (wrong DeclaredPlaces.params (delivered 1))
#eval expectNothing "delivered, one formed" (wrong DeclaredPlaces.params (delivered 2))
#eval expectValid "delivered" DeclaredPlaces.params (delivered 2) "main" [6] [["p", "q"]]

/-- A payload reference that outlives its arm, until its enum is replaced. -/
private def payload : String := program choiceDecl
  ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  let p = &k;", "  let r = &m;", "  match r^ {",
   "    Missing() => {", "    }", "    Taken(amount: x, spare: y) => {", "      set p = x;", "      set k = y^;", "    }",
   "  }", "  let b = k;", "  let n = choose(count: 3_u64);", "  set m = n;", "  let e = b;"]

#eval expectNothing "payload" (wrong DeclaredPlaces.params payload)
#eval expectValid "payload" DeclaredPlaces.params payload "main" [5] [["p", "r"]]
#eval expectValid "payload" DeclaredPlaces.params payload "main" [8] [["r"]]

/-- A recursion that passes a copy of its parameter on and rebinds the
parameter, first to a local and then back. -/
private def recursive : String := program (pairDecl ++
    fnText "down(slot: &u64, n: u64) -> made: u64 writes(slot)"
      ["if n == 0_u64 {", "  set slot^ = 7_u64;", "  return 1_u64;", "}", "let r = slot;", "let x = down(slot: r, n: 0_u64);",
       "let k = 2_u64;", "set slot = &k;", "let y = slot^;", "set slot = r;", "set slot^ = y;", "return x;"])
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let p = &s.left;", "  let x = down(slot: p, n: 1_u64);", "  let y = p^;",
   "  let e = y;"]

#eval expectNothing "recursive" (wrong DeclaredPlaces.params recursive)
#eval expectValid "recursive" DeclaredPlaces.params recursive "main" [4] [["p"]]

/-- A loop left by a `break` that takes `p` out bound to what outlives it, after
the body bound it to what does not. -/
private def broken : String := program ""
  ["  let k = 1_u64;", "  let p = &k;", "  loop {", "    let t = 3_u64;", "    set p = &t;", "    if k == 2_u64 {",
   "      set p = &k;", "      break;", "    }", "    set k = 2_u64;", "  }", "  let q = p;", "  let e = q^;"]

#eval expectNothing "broken" (wrong DeclaredPlaces.params broken)
-- A backedge brings the header a location in the body, so `p` is not valid there,
-- in the first passage either [REF-1]: its version reads no target.
#eval expectValid "broken" DeclaredPlaces.params broken "main" [2, 0, 0] [[], []]
#eval expectValid "broken" DeclaredPlaces.params broken "main" [4] [["p", "q"]]

/-! ### Uses of a reference that has ended [REF-2] -/

private def endedByBlock (use : List String) : String := program (fnText "same(slot: &u64) -> made: u64 reads(slot)"
    ["return slot^;"])
  (["  let a = 1_u64;", "  let p = &a;", "  let q = &a;", "  if a == 1_u64 {", "    let t = 3_u64;", "    set p = &t;", "  }"] ++
    use ++ ["  let e = a;"])

#eval expectStuckRead "set from an ended reference" "main [4] 0 to [5] 0" "p@[1]"
  (failures DeclaredPlaces.params (endedByBlock ["  set q = p;"]))
#eval expectStuckRead "an ended reference as an argument" "main [4] 0 to [5] 0" "p@[1]"
  (failures DeclaredPlaces.params (endedByBlock ["  let x = same(slot: p);"]))
#eval expectStuckRead "an ended reference delivered" "main [4, 0, 0] 0 to [5] 0" "p@[1]"
  (failures DeclaredPlaces.params (endedByBlock
    ["  let x = if a == 1_u64 {", "    give p;", "  } else {", "    give &a;", "  }"]))
-- Formed again, it is used.
#eval expectNothing "formed again" (wrong DeclaredPlaces.params (endedByBlock ["  set p = &a;", "  let x = p;", "  let y = x^;"]))

#eval expectStuckRead "a copy after the owner moved" "main [3] 0 to [4] 0" "r@[1]"
  (failures DeclaredPlaces.params (program purseDecl
    ["  let s = make_purse(first: 6_u64);", "  let r = &s.count;", "  let t = move s;", "  let q = r;", "  let e = 1_u64;"]))
#eval expectStuckRead "a copy after the owner was replaced" "main [3] 0 to [4] 0" "r@[1]"
  (failures DeclaredPlaces.params (program pairDecl
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  set s = Pair(left: 3_u64, right: 4_u64);",
     "  let q = r;", "  let e = 1_u64;"]))
-- A write at its own path ends nothing.
#eval expectNothing "a copy after a write of the target" (wrong DeclaredPlaces.params (program pairDecl
    ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let r = &s.left;", "  set s.left = 3_u64;", "  let q = r;",
     "  let e = q^;"]))
#eval expectStuckRead "a copy after the statement completed" "main [4] 0 to [5] 0" "p@[1]"
  (failures atomicParams (waiting "" ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
    "  atomic value = &cell {", "    set p = &value^;", "  }", "  let q = p;", "  let e = a;"]))

/-! ## What a call leaves at the places it writes

`CallEnded` and `StoreKept.written` ask that each of them holds after the call
what the machine in which it ended holds there. -/

/-- Of each call of a run that ran a body: how many places its row writes, how
many of them it changed, and whether the store it left is the callee's end's at
each. -/
def leftByCalls (prm : RowParams) (text : String) : Except String (List (Nat × Nat × Bool)) := do
  let r ← followRun prm text
  let code : SourceCode := { source := r.src, params := prm }
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) => do
    let some f := atPoint k.prev | return []
    let some h1 := (r.carries[i + 1]?).bind fun (k1 : FactsCarry) => atPoint k1.prev | return []
    if h1.act == f.act || h1.act.2 < f.act.2 then return [] else
    let later := r.carries.drop (i + 1)
    let some (k', g) := later.findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let some (n, h) := (later.filterMap fun (n : FactsCarry) =>
      (atPoint n.prev).bind fun h => if h.act == h1.act then some (n, h) else none).getLast? | .error "no last row"
    let some strand := n.prev.strand? [] | .error "no strand"
    let .ok atEnd _ _ := execRow strand.reach (Code.rowAt code h.point h.act) n.prev.store [] | .error "the last row stops"
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error "no function"
    let some (e, c) := (symEdgesOf r.prm r.params r.src fn f.point).findSome? (fun (e : SymEdge (tracedOf r.d)) =>
      e.call.map fun c => (e, c)) | .error "no edge with the call"
    let some (b, w) := takeActsWith recorded (r.value k' g) st e.acts (r.read k f) (r.value k f)
      | .error "an act before the call is not taken"
    let places := (callPlaces (tracedOf r.d) (st.applyAll e.acts) c.info w b.store).map (·.2)
    return [(places.length, (places.filter fun p => !sameHeld (b.store.get? p) (atEnd.get? p)).length,
      places.all fun p => sameHeld (k'.prev.store.get? p) (atEnd.get? p))]
  return found.flatten

#eval expectRun "written stepped" (· == [(1, 1, true)]) (leftByCalls DeclaredPlaces.params stepped)
-- Each passage calls `bump` on `s.left`, which the second finds as the first left it.
#eval expectRun "written rebound" (· == [(1, 1, true), (1, 0, true)]) (leftByCalls DeclaredPlaces.params rebound)
-- The first call of `down` holds the second.
#eval expectRun "written recursive" (· == [(1, 1, true), (1, 1, true)]) (leftByCalls DeclaredPlaces.params recursive)
-- The state of an atomic statement, by its binding and by a reference.
#eval expectRun "written calledInside" (· == [(1, 1, true), (1, 0, true)]) (leftByCalls atomicParams calledInside)

/-! ## Two strands [REF-2, SHARE-3] -/

/-- Two contexts that each put a reference into one object's state into a `p` of
their own. The started one waits until the state is not 3. -/
private def contended : String := waiting (fnText "take(cell: Shared<u64>) -> made: u64 pure waits"
    ["let a = 1_u64;", "let p = &a;", "atomic value = &cell when value^ != 3_u64 {", "  set p = &value^;",
     "  set value^ = 9_u64;", "}", "let b = a;", "return b;"])
  ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);",
   "  let handle = shared_share::<u64>(shared: &cell);", "  let r = spawn take(cell: move handle);", "  atomic value = &cell {",
   "    set p = &value^;", "    set value^ = 5_u64;", "  }", "  let e = a;", "  let z = e;", "  let y = r;"]

private def contendedParams : RowParams := handles [("take", "cell"), ("main", binderName "cell" [2])]

/-- The machines of a run in which the first strand of `order` that can take a
step does. -/
private def turns (code : SourceCode) (order : List StrandId) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => m :: ((order.findSome? (stepBy code ({} : Env).unordered m)).map (turns code order n)).getD []

/-- Whether two frames of a strand are of one activation at one point. -/
private def standsAt (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Bool :=
  (m.strand? s).any fun st => st.frames.head?.any fun g => g.act == f.act && g.point == f.point

private def isWaiting (m : Machine SourcePt) (s : StrandId) : Bool :=
  (m.strand? s).any fun st => match st.mode with
    | .atomic .. => true
    | _ => false

/-- What a run of `contended` comes to under one order of its strands: the
references that a later machine counts as valid though the one at which the
strand began to stand at its point did not (`ValidFrom`), how many later machines
were compared, how many of them with a strand waiting at its guard, and how many
of these have a valid reference among the state's roots. -/
private def contendedRun (order : List StrandId) : Except String (List String × Nat × Nat × Nat) := do
  let some tree := treeOf contended | .error "the text derives no tree"
  let src := readSource tree
  let code : SourceCode := { source := src, params := contendedParams }
  let sym := Kernel.srcCode contendedParams (tracedParams tree) src
  let ms := turns code order 400 (Machine.start code)
  if (ms.getLast?.bind (·.ended)).bind resultStatus != some 0 then .error "the run does not end with status 0" else
  let found ← ms.zipIdx.mapM fun ((m, i) : Machine SourcePt × Nat) => (readyOf m).mapM fun (s, f) => do
    let some st := stateAt sym (ObligationProblem.derives (σ := tracedOf (typeDeclsOf tree))) (SPt.of f.point)
      | .error s!"no state at {f.point.fn} {f.point.pos} {f.point.phase}"
    let valid := fun (n : Machine SourcePt) => (st.roots.map (·.1)).filter fun x => refValid n.trace (.binding f.act x)
    let later := (ms.drop (i + 1)).takeWhile fun n => standsAt n s f
    let waits := later.filter (isWaiting · s)
    return (later.flatMap fun n => ((valid n).filter fun x => !(valid m).contains x).map fun x =>
        s!"{x} at {f.point.fn} {f.point.pos} {f.point.phase}",
      later.length, waits.length, (waits.filter fun n => !(valid n).isEmpty).length)
  let all := found.flatten
  return (all.flatMap (·.1), (all.map (·.2.1)).sum, (all.map (·.2.2.1)).sum, (all.map (·.2.2.2)).sum)

#eval expectRun "contended, main first" (fun (bad, compared, _) => bad.isEmpty && compared > 0) (contendedRun [[], [0]])
-- The started context comes to its guard first, and waits there with `p` valid.
#eval expectRun "contended, the started context first"
  (fun (bad, _, waits, valid) => bad.isEmpty && waits > 0 && valid == waits) (contendedRun [[0], []])

/-- After `main` completes its statement while the other context waits for the
same object: whether each of these is so in every such machine, and how many
there are. `main`'s `p` has ended, and the waiting context's binding of its
statement, which refers to the state, has not. -/
private def completedWhileWaiting : Except String (Nat × Bool × Bool) := do
  let some tree := treeOf contended | .error "the text derives no tree"
  let code : SourceCode := { source := readSource tree, params := contendedParams }
  let ms := (turns code [[0], []] 400 (Machine.start code)).filter fun m => isWaiting m [0] &&
    m.trace.any fun e => e.strand == [] && (e.kind matches .atomicEnd _)
  return (ms.length,
    ms.all fun m => !refValid m.trace (.binding ([], 0) (binderName "p" [1])),
    ms.all fun m => m.strands.all fun st => st.id != [0] || st.frames.all fun f =>
      refValid m.trace (.binding f.act (binderName "value" [2, 0])) &&
        refValid m.trace (.binding f.act (binderName "p" [1])))

#eval expectRun "completed while another waits" (fun (n, mine, theirs) => n > 0 && mine && theirs) completedWhileWaiting

end SelectedReferencesTesting
