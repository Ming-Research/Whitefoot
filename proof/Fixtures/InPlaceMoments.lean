import Fixtures.InPlaceEnds
import Fixtures.RowActsInstances
import Fixtures.EntryReturnInstances
import Fixtures.SelectedRuns

/-!
# The moment at which a call made in place has ended

A row that makes a call in place reads the operands, computes the result and
goes on [CALL-6, SET-1]. `CalledInPlace` is the moment between: the store and the
records of the call's own evaluation. Three statements are of it.

- `ArgumentsGiven` says that the acts before the call lead to an arrival with
  that store, and that the operation gives the result once.
- `CallEnds` says that the call ended there, and not after the rest of the row.
- `OnEdge` says that the acts after the call go on from there (`EdgeFrom`).

Each run here is taken apart at every row that makes such a call, under the
valuation of its own arrival. The controls change the operation's result, and
put the end of the call after the whole row.
-/

namespace InPlaceMoments

open Kernel Fixture DeclaredPlaces StatementInstances

/-- What is seen of a call made in place at a row of a run.

- `evaluated`: the acts before the call lead to the store of the call's own
  evaluation.
- `given`: the operation gives the row's result at the operands those acts give.
- `first`: the accesses of the evaluation are the first of the row's, which makes
  `more` records after it.
- `reads`: each root an act after the call reads, with whether its reference is
  valid after the evaluation, and after the whole row.
- `referents`: for a read of a live reference, whether the selected target
  and the value there agree, then the two checks with a wrong place and a wrong value.
- `left`: how many acts after the call are not taken from the evaluation's end,
  on the way the row went.
- `leaves`: the acts taken leave at each root what the activation goes on with. -/
structure Moment where
  evaluated : Bool
  given : Bool
  first : Bool
  more : Nat
  reads : List (String × Bool × Bool)
  referents : List (String × Bool × Bool × Bool)
  left : Option Nat
  leaves : Bool
  deriving BEq, Repr

/-- Where a root's place holds a reference, whether its binding is valid after a
trace. -/
def holder (s : Store) (t : Array Event) (act : ActId) (r : String) : Bool :=
  (s.get? (Place.binding act r)).all fun h => h.targets.isNone || Kernel.refValid t (.binding act r)

/-- An act that reads a root is taken only where the reference it holds is valid:
of an arrival whose history is a trace's, `holder` says so. -/
theorem read_holds {R : Reader} {src : SourceProgram} (reads : ReadsTrace (R.setting src) (R.history src))
    {st : State (R.setting src)} {v : SValuation} {a a' : ArrivalAt (R.setting src)} {name r : String} {path : SPath}
    {act : ActId} {t : Array Event} (place : a.place r = some (Place.binding act r)) (history : a.history = R.history src t)
    (taken : ActTaken (R.setting src) st v a a' (.read name r path)) : holder a.store t act r = true := by
  have valid : holderValid a r = true := taken.2.2.2.1
  unfold holderValid at valid
  rw [place, history] at valid
  unfold holder
  rw [← (reads t (.binding act r)).1]
  exact valid

section Run

variable {σ : StateSetting}

/-- The evaluation of the call a row begins with: its store, its records and its
result, with the type arguments it is written with. -/
def evaluated (code : SourceCode) (sp : SourceStateParams σ) (m : Machine SourcePt) (strand : Strand SourcePt)
    (f : Frame SourcePt) : Option (Store × List RowEvent × Owned × List String) := do
  let fn ← code.source.fn? f.point.fn
  let (stmt, scope, fuel) ← statementRead code.params code.source fn f.point
  let e ← (rowExprs stmt).head?
  let dc ← declaredCall? code.params sp code.source f.point.fn e
  guard !dc.endsRow
  match execRow strand.reach (withExpr (Q := SourcePt) code.params code.source f.readAct scope fuel e
      fun h => .finish (.endExecution "" [] h)) m.store [] with
  | .ok store own (.endExecution _ _ (.owned r)) =>
    return (store, own, r, (e.kids.head?.map fun c => callTargs c.kids).getD [])
  | _ => none

/-- The points from which the code goes on to `q` by points of its own alone,
which have a tag, each with the acts of those steps. At a join there is one for
each edge into it. -/
def waysTo (c : SrcCode σ) : Nat → SPt → List (SPt × List (Act σ))
  | 0, q => [(q, [])]
  | n + 1, q =>
    let on := fun (r : SPt) (acts : List (Act σ)) => (waysTo c n r).map fun (p, before) => (p, before ++ acts)
    match SymCode.into c q with
    | .step r acts | .invariant r acts _ _ => if r.tag == "" then [(q, [])] else on r acts
    | .join _ _ inputs => inputs.flatMap fun (r, acts) => if r.tag == "" then [] else on r acts
    | _ => [(q, [])]

variable [DecidableEq σ.Ty]

/-- The acts taken from an arrival, as far as they are, with how many are left. -/
def takenFar (later : SValuation) (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (v : SValuation) :
    Option (Nat × ArrivalAt σ × State σ) :=
  (List.range (acts.length + 1)).findSome? fun left =>
    let first := acts.take (acts.length - left)
    (takeActs later st first a v).map fun x => (left, x.1, st.applyAll first)

/-- Check `TypesReferentsOnEdge` at a subscript read after the operation.
Use the prefix that has run, even where the fixture cannot take the write.
The setting keeps no history, so check validity against the evaluation's trace. -/
private def atReads (later : SValuation) (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ)
    (v : SValuation) (history : Array Event) : List (String × Bool × Bool × Bool) :=
  acts.zipIdx.filterMap fun (act, i) => do
    let .read _ root _ := act | none
    let (b, w) ← takeActs later st (acts.take i) a v
    let now := st.applyAll (acts.take i)
    guard (coversB now b w)
    let ver ← now.rootVer root
    guard (now.placesKnown ver)
    let p ← b.place root
    guard (Kernel.refValid history p.root)
    let ty ← (now.tyOf ver).bind σ.referent
    let memo := evalAll σ w now
    let h ← contentIn memo ver
    let .ref q _ := h | none
    let [t] := (now.targetsOf now.nodes.length ver).filter (RefTarget.selected w memo) | none
    let wrong ← b.store.put q (some (.owned .unit))
    return (root, targetAt σ now w b.store t h ty && SelectedRuns.referentThereB σ b.store ty h,
      targetAt σ now w b.store t (SelectedRuns.elsewhere h) ty, SelectedRuns.referentThereB σ wrong ty h)

/-- Each call made in place along a run of `main`, by the point of its row.
`change` changes the result the operation is taken to have given. -/
def seenOf (code : SourceCode) (sp : SourceStateParams σ) (F : FactsSpec σ) (change : Owned → Owned) :
    List ((String × SPos) × Moment) :=
  let ks := (RowActsInstances.Destructuring.carried code F).filter fun k => (atPoint k.prev).isSome
  let read := fun (k : FactsCarry) (f : Frame SourcePt) => arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
  let value := fun (k : FactsCarry) (f : Frame SourcePt) =>
    witnessValuation F.src (read k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
  (ks.zip ks.tail).filterMap fun (k, k') => do
    let f ← atPoint k.prev
    let f' ← atPoint k'.prev
    let strand ← k.prev.strand? []
    let (store, own, r, targs) ← evaluated code sp k.prev strand f
    let .ok last events _ := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
    -- The points the row can lead to: the one the run goes on at, or an end of its activation.
    let targets := if f'.act == f.act then [SPt.of f'.point] else F.sym.exits.map (·.point)
    let ways := (targets.flatMap (waysTo F.sym 6)).filterMap fun (first, acts) =>
      match SymCode.into F.sym first with
      | .continuation p before info after => if p == SPt.of f.point then some (before, info, after ++ acts) else none
      | _ => none
    -- An activation that goes on does so when its strand has made the releases the row left.
    let last := if f'.act == f.act then k'.prev.store else last
    let [(before, info, after)] := ways | none
    let st ← stateAt F.sym F.derives (SPt.of f.point)
    let trace := fun (es : List RowEvent) => (k.prev.emit [] (es.map RowEvent.toEvKind)).trace
    let r := change r
    let there := takeActs (value k' f') st before (read k f) (value k f)
    let roots := after.filterMap fun
      | .read _ root _ => some root
      | _ => none
    let continued := there.bind fun x =>
      let u := (renewed (st.applyAll before) x.2 (value k' f')).supply [(info.result, some (.owned r))]
      let next := callContinuation σ (st.applyAll before) info
      if coversB next x.1 u then some (next, x.1, placed u x.1) else none
    let far := continued.bind fun (next, a, u) => takenFar (value k' f') next after a u
    return ((f.point.fn, f.point.pos), {
      evaluated := there.any fun x => EntryReturnInstances.sameStore x.1.store store
      given := info.values.map (·.1) == info.ctx.params.map (·.1) &&
        there.any fun x => (argsOf (st.applyAll before) x.2 info).any fun ws =>
          match code.params.operation info.callee targs ws with
          | .ok w => sameHeld (some (.owned w)) (some (.owned r))
          | _ => false
      first := decide (RowEvent.accesses own = (RowEvent.accesses events).take (RowEvent.accesses own).length)
      more := events.length - own.length
      reads := roots.map fun root => (root, holder store (trace own) f.act root, holder store (trace events) f.act root)
      referents := continued.toList.flatMap fun (next, a, u) => atReads (value k' f') next after a u (trace own)
      left := far.map (·.1)
      leaves := far.any fun (_, b, st) => st.roots.all fun z => (b.place z.1).all fun p =>
        sameHeld (b.store.get? p) (last.get? p) })

end Run

def seen (text : String) (change : Owned → Owned := id) : List ((String × SPos) × Moment) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let sp := InPlaceResults.reading tree
    let src := readSource tree
    let F : FactsSpec σ :=
      { src, sym := Kernel.srcCode InPlaceResults.params sp src, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    seenOf { source := src, params := InPlaceResults.params } sp F change

/-- Whether a call is as the three statements say. -/
def Moment.agrees (x : Moment) : Bool :=
  x.evaluated && x.given && x.first && x.reads.all (·.2.1) && x.left == some 0 && x.leaves

/-- Change the result before comparing it with the operation's answer.
Flipping a tag need not preserve the payload type. -/
def other : Owned → Owned
  | .int bits signed z => .int bits signed (z + 1)
  | .agg k t ps => .agg k (1 - t) ps
  | w => w

def expect {α : Type} [BEq α] [Repr α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw (IO.userError s!"{what}: found {repr got}")

/-! ## Every form of a statement that makes one call in place -/

#eval expect "a call in each program" (InPlaceResults.programs.filterMap fun x =>
  let found := seen x.2
  if found.length == 1 && found.all (·.2.agrees) then none else some (x.1, found)) []

-- With another result the operation did not give it. An act after the call that
-- goes by the result, or puts it at a root, then leaves what the row did not.
#eval expect "a call with another result" (InPlaceResults.programs.filterMap fun x =>
  let found := seen x.2 other
  if found.length == 1 && found.all (!·.2.given) && (InPlaceResults.unread.contains x.1 || found.all fun y => !(y.2.left == some 0 && y.2.leaves)) then none
  else some (x.1, found)) []

/-! ## A write that ends what an act before it read through -/

-- The subscript of the target is read after the call. Its binding is valid where
-- the call ended, and not after the row, whose write ends it. So each act before
-- the write is taken from the one end, and the read is not from the other
-- (`read_holds`). The fixture's setting reads no history, so it does not take the
-- write, which has to end the reference (`historyAfter`): the write is left, and
-- the leave of the payload at the end of its arm.
#eval expect "an element" ((seen InPlaceEnds.element).map fun x => (x.1, x.2.evaluated && x.2.given && x.2.first, x.2.reads, x.2.left))
  [(("main", [3, 0, 0]), true, [(InPlaceEnds.payload 3, true, false)], some 2)]
#eval expect "a payload used as the target subscript after a call"
  ((seen InPlaceEnds.element).flatMap (·.2.referents)) [(InPlaceEnds.payload 3, true, false, false)]
#eval expect "a target that reads nothing"
  ((seen InPlaceEnds.whole).map fun x => (x.1, x.2.evaluated && x.2.given && x.2.first, x.2.reads, x.2.left))
  [(("main", [2, 0, 0]), true, [], some 2)]

/-! ## A return of what the call gave -/

-- The row does nothing after the call, so the machine in which the call ended is
-- the one after the row, which `EndReads` reads the result in.
#eval expect "a returned call" ((seen (InPlaceResults.returned [])).map fun x => (x.1, x.2.agrees, x.2.more)) [(("total", [0]), true, 0)]

private def successors {σ : StateSetting} (code : SourceCode) (facts : FactsSpec σ)
    (fn : String) (pos : SPos) (phase : Nat) : List (FactsCarry × FactsCarry) :=
  let ks := (RowActsInstances.Destructuring.carried code facts).filter fun k => (atPoint k.prev).isSome
  (ks.zip ks.tail).filter fun (k, _) =>
    (atPoint k.prev).any fun f => f.point.fn == fn && f.point.pos == pos && f.point.phase == phase

/-- At the direct exit the continuation is empty. Take the separate
failure step from the recorded call point and compare its named value
twice, keeping the operation, its arm and the exit valuation fixed. -/
private def directFailure : Option (Bool × Bool) := do
  let text ← InPlaceResults.programs.lookup "failure"
  let tree ← treeOf text
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  let [(k, later)] := successors code facts "attempt" [0] 0 | none
  let f ← atPoint k.prev
  let g ← atPoint later.prev
  let strand ← k.prev.strand? []
  let (store, own, result, _) ← evaluated code sp k.prev strand f
  let .ok last events (.ret [returned]) := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  guard (EntryReturnInstances.sameStore store last && decide (RowEvent.accesses own = RowEvent.accesses events))
  let .ok (false, failed) := prm.outcome src result | none
  guard (sameHeld (some (.owned failed)) (some (.owned returned)))
  let [exit] := facts.sym.exits.filter (fun x => { x.point with tag := "" } == SPt.of f.point) | none
  let .step q suffix := SymCode.into facts.sym exit.point | none
  let .continuation p before info [] := SymCode.into facts.sym q | none
  guard (p == SPt.of f.point && suffix.length == 5 && info.callee == "+checked")
  let st ← stateAt facts.sym facts.derives p
  let measured ← stateAt facts.sym facts.derives q
  let final ← stateAt facts.sym facts.derives exit.point
  let a := arrivalRead σ facts.hist facts.referent (some k.records) [] f k.prev
  let v := witnessValuation src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
  let z := arrivalRead σ facts.hist facts.referent (some later.records) [] g later.prev
  let w := witnessValuation src z g.act g.point ((later.wits.lookup g.act).getD { last := g.point })
  let (b, args) ← takeActs w st before a v
  guard (EntryReturnInstances.sameStore b.store store)
  let u := (renewed (st.applyAll before) args w).supply [(info.result, some (.owned result))]
  guard (coversB measured b u)
  let (_, out) ← takeActs w measured suffix b (placed u b)
  let got := contentIn (evalAll σ out final) (final.canon exit.value)
  let wrong := okValue (.int 64 false 0)
  guard (σ.typed returned (.named ["Sum"]) && σ.typed wrong (.named ["Sum"]))
  return (sameHeld got (some (.owned returned)), sameHeld got (some (.owned wrong)))

#eval expect "propagated failure at exit, only returned value changed"
  directFailure (some (true, false))

/-- Keep the call and its result fixed. Only the selected block may
receive the payload, and changing just its binder loses agreement. -/
private def matchedChecks (binds : Bool) : Option (Bool × Bool × Bool × Bool) := do
  let text ← if binds then InPlaceResults.programs.lookup "scrutinee"
    else some (InPlaceResults.scrutinee InPlaceResults.most)
  let tree ← treeOf text
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  let [(k, later)] := successors code facts "main" [1] 0 | none
  let f ← atPoint k.prev
  let g ← atPoint later.prev
  let strand ← k.prev.strand? []
  let (before, own, result, _) ← evaluated code sp k.prev strand f
  let payload := Owned.int 64 false 3
  let expected := if binds then okValue payload else errValue (tagValue 0)
  guard (sameHeld (some (.owned result)) (some (.owned expected)))
  let .ok after events (.goto dst) := execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  guard (g.act == f.act && g.point == dst && g.point.fn == "main")
  let fn ← src.fn? f.point.fn
  let (stmt, _, _) ← statementRead prm src fn f.point
  let .ok arm := selectArm prm src (armsOf stmt) result | none
  let other := if binds then 1 else 0
  guard (arm == (if binds then 0 else 1) && (armsOf stmt).length == 2)
  let st ← stateAt facts.sym facts.derives (SPt.of g.point)
  let a := arrivalRead σ facts.hist facts.referent (some later.records) [] g later.prev
  let v := witnessValuation src a g.act g.point ((later.wits.lookup g.act).getD { last := g.point })
  let root := binderName "v" (f.point.pos ++ [0])
  if !binds then
    -- The failed operation selected Err(..). No binder was written.
    guard (EntryReturnInstances.sameStore before after && decide (RowEvent.accesses own = RowEvent.accesses events))
    guard ((a.store.get? (Place.binding g.act root)).isNone)
    let .ok wrong := selectArm prm src (armsOf stmt) (okValue payload) | none
    return (inBlock (f.point.pos ++ [arm]) dst.pos, inBlock (f.point.pos ++ [other]) dst.pos,
      coversB st a v, inBlock (f.point.pos ++ [wrong]) dst.pos)
  let p := Place.binding g.act root
  guard (sameHeld (a.store.get? p) (some (.owned payload)))
  let changed := { a with store := a.store.setRoot p.root (some (.owned (.int 64 false 4))) }
  return (inBlock (f.point.pos ++ [arm]) dst.pos, inBlock (f.point.pos ++ [other]) dst.pos,
    coversB st a v, coversB st changed v)

#eval expect "match result, wrong arm and changed payload" (matchedChecks true) (some (true, false, true, false))

#eval expect "overflow enters the bare arm without a write, Ok selects the other arm"
  (matchedChecks false) (some (true, false, true, false))

/-- A chained value_if is a separate row. Follow its true arm to
the give and compare the result at the enclosing initializer. -/
private def chainedChecks : Option (Bool × Bool × Bool × Bool) := do
  let text := program "" [
    "  let x = if below(a: 4_u64, b: 1_u64) {",
    "    give 1_u64;",
    "  } else if below(a: 4_u64, b: 5_u64) {",
    "    give wrapped(a: 4_u64, b: 2_u64);",
    "  } else {",
    "    give 3_u64;",
    "  }",
    "  let y = x;"]
  let tree ← treeOf text
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  let [(first, second)] := successors code facts "main" [0] 0 | none
  let f ← atPoint first.prev
  let g ← atPoint second.prev
  let firstStrand ← first.prev.strand? []
  let (_, _, .bool false, _) ← evaluated code sp first.prev firstStrand f | none
  let fn ← src.fn? "main"
  let (stmt, _, _) ← statementRead prm src fn g.point
  guard (g.act == f.act && g.point.phase == 0 && stmt.prod == "value_if")
  let [(_, giveRow)] := successors code facts "main" g.point.pos 0 | none
  let strand ← second.prev.strand? []
  let (_, _, .bool true, _) ← evaluated code sp second.prev strand g | none
  let .ok _ _ (.goto dst) := execRow strand.reach (Code.rowAt code g.point g.act) second.prev.store [] | none
  let giving ← atPoint giveRow.prev
  guard (giving.act == g.act && giving.point == dst && dst.phase == 0)
  let [(_, later)] := successors code facts "main" dst.pos 0 | none
  let giveStrand ← giveRow.prev.strand? []
  let (_, _, result, _) ← evaluated code sp giveRow.prev giveStrand giving
  guard (sameHeld (some (.owned result)) (some (.owned (.int 64 false 6))))
  let last ← atPoint later.prev
  guard (last.act == f.act && last.point.pos == [1] && last.point.phase == 0)
  let st ← stateAt facts.sym facts.derives (SPt.of last.point)
  let a := arrivalRead σ facts.hist facts.referent (some later.records) [] last later.prev
  let v := witnessValuation src a last.act last.point ((later.wits.lookup last.act).getD { last := last.point })
  let p := Place.binding last.act (binderName "x" f.point.pos)
  guard (sameHeld (a.store.get? p) (some (.owned result)))
  let wrong := { a with store := a.store.setRoot p.root (some (.owned (.int 64 false 3))) }
  return (inBlock (g.point.pos ++ [0]) dst.pos, inBlock (g.point.pos ++ [1]) dst.pos,
    coversB st a v, coversB st wrong v)

#eval expect "chained operation condition, opposite arm and wrong give result"
  chainedChecks (some (true, false, true, false))

/-- The second row of a statement that moved a field. Its call takes the held
field, which is gone at the next arrival. Without the held value the row
stops, and there the binding of the result alone is changed. -/
private def movedChecks : Option (Bool × Bool × Bool × Bool × Bool) := do
  let tree ← treeOf InPlaceResults.movedPart
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  let [(k, later)] := successors code facts "main" [1] afterPartMove | none
  let f ← atPoint k.prev
  let g ← atPoint later.prev
  guard (g.act == f.act && g.point.pos == [2] && g.point.phase == 0)
  let strand ← k.prev.strand? []
  let before ← stateAt facts.sym facts.derives (SPt.of f.point)
  let st ← stateAt facts.sym facts.derives (SPt.of g.point)
  let [held] := (before.roots.map (·.1)).filter (fun x => (st.roots.lookup x).isNone) | none
  let operand := Place.binding f.act held
  let run := fun (s : Store) => execRow strand.reach (Code.rowAt code f.point f.act) s []
  -- The edge ends the scope of the held value.
  let .ok _ _ (.scopeExit [ended] [] dst) := run k.prev.store | none
  guard (g.point == dst && ended == held)
  let stops := match run (k.prev.store.setRoot operand.root none) with
    | .stuck _ => true
    | .ok .. => false
  let a := arrivalRead σ facts.hist facts.referent (some later.records) [] g later.prev
  let v := witnessValuation src a g.act g.point ((later.wits.lookup g.act).getD { last := g.point })
  let x := Place.binding g.act (binderName "x" [1])
  guard (sameHeld (a.store.get? x) (some (.owned (.int 64 false 3))))
  let changed := { a with store := a.store.setRoot x.root (some (.owned (.int 64 false 4))) }
  return (sameHeld (k.prev.store.get? operand) (some (.owned (.int 64 false 1))), (a.store.get? operand).isSome, stops,
    coversB st a v, coversB st changed v)

#eval expect "a moved field taken by the call, without it and with another result"
  movedChecks (some (true, false, true, true, false))

/-- The last statement updates n twice. At each backedge compare the
same valuation with the actual store and with the previous n restored. -/
private def loopChecks : Option (List (Bool × Bool)) := do
  let tree ← treeOf (program "" ["  let n = 0_u64;", "  loop {", "    if n == 2_u64 {", "      break;",
    "    }", "    set n = wrapped(a: n, b: 1_u64);", "  }", "  let done = n;"])
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  (successors code facts "main" [1, 0, 1] 0).mapM fun (k, later) => do
    let f ← atPoint k.prev
    let g ← atPoint later.prev
    guard (f.act == g.act && g.point.pos == [1, 0, 0])
    let strand ← k.prev.strand? []
    let (_, _, value, _) ← evaluated code sp k.prev strand f
    let p := Place.binding f.act (binderName "n" [0])
    let old ← k.prev.store.get? p
    let st ← stateAt facts.sym facts.derives (SPt.of g.point)
    let a := arrivalRead σ facts.hist facts.referent (some later.records) [] g later.prev
    guard (sameHeld (a.store.get? p) (some (.owned value)))
    let v := witnessValuation src a g.act g.point ((later.wits.lookup g.act).getD { last := g.point })
    let changed := { a with store := a.store.setRoot p.root (some old) }
    return (versionsFollow σ st v a, versionsFollow σ st v changed)

#eval expect "operation at the backedge, stale n" loopChecks (some [(true, false), (true, false)])

/-- Hold the operation, control and valuation fixed. Check presence as
well as agreement, since an absent slot satisfies `slotsAgree`. -/
private def slotChecks (text fn : String) (pos : SPos) (phase : Nat) (expected : Owned)
    (route : Control SourcePt → SourcePt → Bool)
    (changes : List (String × Whitefoot.Ty × Owned × Owned)) :
    Option (List (Bool × Bool × Bool × Bool)) := do
  let tree ← treeOf text
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let src := readSource tree
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let facts : FactsSpec σ :=
    { src, sym := Kernel.srcCode prm sp src, derives := srcDerives, hist := fun _ => ()
      referent := referentBinding }
  let (k, later) ← (successors code facts fn pos phase).head?
  let f ← atPoint k.prev
  let strand ← k.prev.strand? []
  let (_, _, result, _) ← evaluated code sp k.prev strand f
  guard (sameHeld (some (.owned result)) (some (.owned expected)))
  let .ok _ _ ctl :=
    execRow strand.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  let g ← atPoint later.prev
  guard (g.act == f.act && route ctl g.point)
  let st ← stateAt facts.sym facts.derives (SPt.of g.point)
  let a := arrivalRead σ facts.hist facts.referent (some later.records) [] g later.prev
  let v := witnessValuation src a g.act g.point ((later.wits.lookup g.act).getD { last := g.point })
  let slots := hiddenSlots prm sp src facts.sym (Code.rowAt code g.point g.act) g.point g.act
  changes.mapM fun (name, ty, original, replacement) => do
    guard (σ.typed original ty && σ.typed replacement ty)
    let p := Place.binding g.act name
    let target := slots.filter fun x => x.1 == name
    let others := slots.filter fun x => x.1 != name
    guard (!target.isEmpty)
    guard (sameHeld (a.store.get? p) (some (.owned original)))
    let changed := { a with store := a.store.setRoot p.root (some (.owned replacement)) }
    guard (slotsAgree σ st v changed g.act others && !slotsAgree σ st v changed g.act target)
    return (coversB st a v, coversB st changed v,
      slotsAgree σ st v a g.act slots, slotsAgree σ st v changed g.act slots)

private def delayed (exampleName fn : String) (ty : Whitefoot.Ty) (expected replacement : Owned) :
    Option (Bool × Bool × Bool × Bool) := do
  let text ← InPlaceResults.programs.lookup exampleName
  let route := fun (ctl : Control SourcePt) (pt : SourcePt) => match ctl with
    | .scopeExit _ releases next => !releases.isEmpty && pt == next && next.phase == 4
    | _ => false
  let [check] ← slotChecks text fn [1] 0 expected route [(hiddenName "ret0" [1], ty, expected, replacement)] | none
  return check

#eval expect "return after cleanup, only ret0 changed"
  (delayed "returned, with a release" "total" (.int .u64) (.int 64 false 5) (.int 64 false 6))
  (some (true, true, true, false))
#eval expect "propagated failure after cleanup, only ret0 changed"
  (delayed "failure, with a release" "attempt" (.named ["Sum"]) (errValue (tagValue 0)) (okValue (.int 64 false 0)))
  (some (true, true, true, false))

private def listProgram (firstItem : String) : String :=
  program ("fn first(n: u64) -> r: u64 pure {\n  return n;\n}\n\n" ++
    "fn both(n: u64) -> (x: u64, y: u64) pure {\n  return " ++ firstItem ++
    ", wrapped(a: n, b: 1_u64);\n}\n\n") ["  let (a, b) = both(n: 4_u64);"]

private def stagedProgram := listProgram "first(n: n)"

-- An operation alone does not split a return list into stages.
private def staged (text : String) : Option Bool := do
  let tree ← treeOf text
  let src := readSource tree
  let fn ← src.fn? "both"
  let stmt ← stmtAt fn.body [0]
  return (listStage? InPlaceResults.params src fn.name stmt.stmt 0).isSome

#guard staged (listProgram "n") == some false
#guard staged stagedProgram == some true

-- Check the old input on the machine too. An empty trace would also
-- lack phase 22, so require the original return row to have run.
private def unstagedPhases : Option (List Nat) := do
  let tree ← treeOf (listProgram "n")
  let code : SourceCode := { source := readSource tree, params := InPlaceResults.params }
  let frames := (DeclaredPlaces.machines code).filterMap atPoint
  let caller ← frames.find? fun f => f.point.fn == "both" && f.point.pos == [0] && f.point.phase == 0
  let same := frames.filter fun f => f.point.fn == "both" && f.act == caller.act && f.point.pos == [0]
  return same.map fun f => f.point.phase

#guard unstagedPhases.any (fun phases => phases.contains 0 && !(phases.contains (afterListed 2 0)))

-- The first call runs a body. Only the second stage evaluates an operation
-- in place, and its edge must give the witness that same operation.
private def listed : Option (List (String × Option String)) := do
  let tree ← treeOf stagedProgram
  let src := readSource tree
  let fn ← src.fn? "both"
  let sp := InPlaceResults.reading tree
  let prm := InPlaceResults.params
  let code : SourceCode := { source := src, params := prm }
  let frames := (DeclaredPlaces.machines code).filterMap atPoint
  let caller ← frames.find? fun f => f.point.fn == "both" && f.point.pos == [0] && f.point.phase == 0
  guard (frames.any fun f => f.point.fn == "first" && f.act != caller.act)
  guard (frames.any fun f => f.point.fn == "both" && f.act == caller.act && f.point.phase == afterListed 2 0)
  [0, afterListed 2 0].mapM fun phase => do
    let pt : SourcePt := { fn := fn.name, pos := [0], phase }
    let (stmt, _, _) ← statementRead prm src fn pt
    let e ← (rowExprs stmt).head?
    let dc ← declaredCall? prm sp src fn.name e
    let [edge] := symEdgesOf prm sp src fn pt | none
    return (dc.callee, (edge.arrive none).applied.map fun a => a.2.1)

#guard listed == some [("first", none), ("+wrap", some "+wrap")]

-- Both programs have a tuple binding. A body can deliver two
-- results to it, but an operation has no tuple-delivery row.
private def tupleSource (text : String) : Option (String × Bool × Bool) := do
  let tree ← treeOf text
  let src := readSource tree
  let fn ← src.fn? "main"
  let prm := InPlaceResults.params
  let sp := InPlaceResults.reading tree
  let code : SourceCode := { source := src, params := prm }
  let m := Machine.start code
  let f ← atPoint m
  guard (f.point.fn == fn.name && f.point.pos == [0] && f.point.phase == 0)
  let strand ← m.strand? []
  let (stmt, _, _) ← statementRead prm src fn f.point
  guard ((formOf stmt).any (·.2 == "tuple"))
  let e ← (rowExprs stmt).head?
  let dc ← declaredCall? prm sp src fn.name e
  let row := execRow strand.reach (Code.rowAt code f.point f.act) m.store []
  match row with
  | .ok _ _ (.call _ _ [_, _] _) => return (dc.callee, dc.endsRow, true)
  | .stuck "a result list bound from no function" => return (dc.callee, dc.endsRow, false)
  | _ => none

#guard tupleSource stagedProgram == some ("both", true, true)
#guard tupleSource (program "" ["  let (a, b) = wrapped(a: 4_u64, b: 1_u64);"]) ==
  some ("+wrap", false, false)

-- In the last stage the two substitutions are independent. Both must
-- leave ordinary coverage intact and fail the hidden-slot comparison.
private def listedChecks : Option (List (Bool × Bool × Bool × Bool)) :=
  let text := stagedProgram
  let route := fun (ctl : Control SourcePt) (pt : SourcePt) => match ctl with
    | .goto next => pt == next && pt.phase == afterListed 2 1
    | _ => false
  slotChecks text "both" [0] (afterListed 2 0) (.int 64 false 5) route
    [("#list0", .int .u64, .int 64 false 4, .int 64 false 6),
     ("#list1", .int .u64, .int 64 false 5, .int 64 false 6)]

#eval expect "last operation, changed earlier slot then changed result slot" listedChecks
  (some [(true, true, true, false), (true, true, true, false)])

end InPlaceMoments
