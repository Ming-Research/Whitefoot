import Fixtures.HeaderPlaces

/-!
# A loop's passages and the stretches of a run between them

`IterationKeeps` (`Whitefoot/HeaderStatements.lean`) speaks of a next input of a loop's
header and of a stretch of the run since a visit of that header which meets no other
visit (`Reader.Since`). Each program here runs, and at each arrival of `main` one
valuation is chosen, the run's own. For each two visits of one header this checks

- whether what lies between them is such a stretch: every arrival is in the loop's
  body and none is at the header,
- that the valuations chosen at the two agree on the state on entering the loop, also
  where both have another value for a name that an arm not taken left,
- what the loop keeps: the parts it does not list as written, the counter's next value
  and the input each earlier join took.

A visit is read at the machine's first point after the header, where the store is the
one at the header and the counter's next root is no more, so `BinderHolds` is not read
here. Of the parts kept this compares the contents of the two visits.

The controls: another value for such a name at one visit alone, another content for a
root the header does not list, and a visit two iterations back.
-/

namespace LoopStretches

open Kernel Fixture DeclaredPlaces StatementInstances SelectedReferences ArrivalMoments

section
variable {σ : StateSetting}

/-- A loop of a function: its header, what the header is given and the state on entering. -/
structure Loop (σ : StateSetting) where
  header : SPt
  info : HeaderInfo
  entering : State σ

/-- An arrival of the loops' function, with the header it comes through, if any. -/
structure Passage (σ : StateSetting) where
  point : SPt
  visits : Option SPt
  state : State σ
  read : ArrivalAt σ
  value : SValuation

/-- The header a machine point's state comes from with no machine point between. -/
def headerBefore (c : SrcCode σ) : Nat → SPt → Option SPt
  | 0, _ => none
  | n + 1, p =>
    let back := fun (d : SPt) =>
      if d.tag == "header" then some d else if d.tag == "" then none else headerBefore c n d
    match SymCode.into c p with
    | .step d _ => back d
    | .invariant d _ _ _ => back d
    | _ => none

/-- Whether the visits `i` and `j` of a header are the ends of a stretch in the loop's
body that meets the header at no other arrival. -/
def stretch (ps : List (Passage σ)) (q : SPt) (i j : Nat) : Bool :=
  ((ps.drop (i + 1)).take (j - i - 1)).all fun p =>
    q.pos.isPrefixOf p.point.pos && p.visits != some q && !(p.point.pos == q.pos && p.point.phase == 0)

/-- `NextBinder` of two visits. -/
def nextB (l : Loop σ) (a a' : ArrivalAt σ) : Bool :=
  l.info.counted.all fun b =>
    match a.place b.root with
    | none => false
    | some p =>
      match a.store.get? p, a'.store.get? p,
          ((l.entering.names.lookup b.upper).bind a.place).bind a.store.get? with
      | some (.owned (.int _ _ z)), some (.owned (.int _ _ z')), some (.owned (.int _ _ zu)) =>
        z' == z + 1 && decide (z < zu) && l.info.writes.all fun w =>
          some w.1 != l.entering.names.lookup b.lower && some w.1 != l.entering.names.lookup b.upper
      | _, _, _ => false

/-- What two visits hold of a formal's referent: as many contents, unless the loop
replaces its binding or the state observes nothing of it (`UnwrittenKept`), and an
equal observation of the earlier content with the listed places taken from the later. -/
def formalB (l : Loop σ) (a a' : ArrivalAt σ) (r ver : String) (d : FormalReads) : Bool :=
  match a.capture d, l.entering.tyOf ver with
  | some ref, some ty =>
    let seen := observedEach l.entering d (a.inputs d) a.entry ty
    let before := captureContents a.store ref
    let after := captureContents a'.store ref
    let pats := (l.info.writes.filter (·.1 == r)).map (·.2)
    let patched := match before, after with
      | some o, some o' => some (headerOverlay σ (l.entering.projectionOf r).isSome o o' ty pats)
      | _, _ => if l.info.replacesBinding r then after else before
    (before.isSome == after.isSome || l.info.replacesBinding r || (seen after).isEmpty) &&
      decide (seen patched = seen after)
  | _, _ => false

/-- `UnwrittenKept` of two visits, and the content of each root as the header's list has
it: the earlier one with the listed places taken from the later. -/
def unwrittenB (l : Loop σ) (a a' : ArrivalAt σ) : Bool :=
  (l.entering.roots.map (·.1) ++ l.info.counted.toList.map (·.root)).all (fun r => a'.place r == a.place r) &&
  a.entry.roots.length == a'.entry.roots.length &&
  a.entry.roots.all (fun (x, h) => sameHeld (some h) (a'.entry.root? x)) &&
  constantsKept σ.toRelSetting a.store a'.store &&
  l.entering.roots.all fun (r, ver) =>
    match a.place r with
    | none => true
    | some p => match l.entering.formal? r with
    | some d => formalB l a a' r ver d
    | none =>
      match a.store.get? p, a'.store.get? p, l.entering.tyOf ver with
      | some (.owned o), some (.owned o'), some ty =>
        sameHeld (some (.owned (headerOverlay σ (l.entering.projectionOf r).isSome o o' ty
          ((l.info.writes.filter (·.1 == r)).map (·.2))))) (some (.owned o'))
      | x, y, _ => sameHeld x y || l.info.replacesBinding r

/-- `TookKept` of two visits, over the joins the code has. -/
def tookB (joins : List String) (l : Loop σ) (a a' : ArrivalAt σ) : Bool :=
  (joins.filter l.entering.namesJoin).all fun j => a'.took j == a.took j

/-- A valuation with another value for one name. -/
def altered (v : SValuation) (x : String) : SValuation :=
  { v with own := fun y => if y == x then some (.owned (.int 64 false 77)) else v.own y }

/-- The arrival with another number in one root the header does not list, if there is
such a root. -/
def disturbed (l : Loop σ) (a : ArrivalAt σ) : Option (ArrivalAt σ) :=
  (l.entering.roots.findSome? fun (r, _) =>
    if l.info.writes.any (·.1 == r) || l.info.summaries.any (·.1 == r) then none else
    (a.place r).bind fun p => match p.path, a.store.get? p with
      | [], some (.owned (.int ..)) => some p.root
      | _, _ => none).map fun root =>
    { a with store := { a.store with roots := a.store.roots.map fun (x, h) =>
        if x == root then (x, .owned (.int 64 false 77)) else (x, h) } }

variable [DecidableEq σ.Ty]

/-- The names on entering the loop that may have another value at both visits. -/
def freeNames (l : Loop σ) (p p' : Passage σ) : List String :=
  ((l.entering.nodes.filter fun n => decide (n.kind = .val .own)).map (·.name)).filter fun x =>
    coversB p.state p.read (altered p.value x) && coversB p'.state p'.read (altered p'.value x) &&
      !keepsB l.entering (placed p.value p.read) (placed (altered p.value x) p.read)

end

/-- Two visits of a header, the second `apart` visits after the first. -/
structure Between where
  loop : SPos
  apart : Nat
  stretch : Bool
  /-- Whether both states cover their arrivals under the valuations chosen there. -/
  covered : Bool
  /-- Whether the two valuations agree on the state on entering the loop. -/
  linked : Bool
  /-- The names free at both visits. -/
  free : List String
  /-- Whether the valuations still agree with one other value for a free name in both. -/
  freeLinked : Bool
  /-- Whether they agree for some free name with that value at the first visit alone. -/
  oneSided : Bool
  unwritten : Bool
  next : Bool
  took : Bool
  /-- Whether another content of an unlisted root passes, where there is such a root. -/
  disturbedPasses : Option Bool
  deriving Repr

def loopsOf (r : Followed) (fn : String := "main") : List (Loop (tracedOf r.d)) :=
  r.sym.table.filterMap fun (q, i) => match i with
    | .header e eacts h =>
      if q.fn != fn then none else
      (stateAt r.sym (ObligationProblem.derives (σ := tracedOf r.d)) e).map fun st =>
        { header := q, info := h, entering := st.applyAll eacts }
    | _ => none

def passagesOf (r : Followed) (fn : String := "main") : Except String (List (Passage (tracedOf r.d))) := do
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    if f.point.fn != fn then return []
    let st ← r.stateOf f
    let p := SPt.of f.point
    return [({ point := p, visits := headerBefore r.sym r.sym.table.length p, state := st, read := r.read k f,
               value := r.value k f } : Passage (tracedOf r.d))]
  return found.flatten

/-- Each two visits of each header of a function the run calls once, or of `main`. -/
def visitsAlong (prm : RowParams) (text : String) (fn : String := "main") : Except String (List Between) := do
  let r ← followRun prm text
  let ps ← passagesOf r fn
  let joins := r.sym.joins.map (·.2)
  return (loopsOf r fn).flatMap fun l =>
    let visits := (ps.zipIdx.filter fun (p, _) => p.visits == some l.header).zipIdx
    visits.flatMap fun ((p, i), n) => (visits.drop (n + 1)).map fun ((p', j), n') =>
      let u := placed p.value p.read
      let v := placed p'.value p'.read
      let free := freeNames l p p'
      { loop := l.header.pos, apart := n' - n, stretch := stretch ps l.header i j
        covered := coversB p.state p.read p.value && coversB p'.state p'.read p'.value
        linked := keepsB l.entering u v, free
        freeLinked := free.all fun x =>
          keepsB l.entering (placed (altered p.value x) p.read) (placed (altered p'.value x) p'.read)
        oneSided := free.any fun x => keepsB l.entering (placed (altered p.value x) p.read) v
        unwritten := unwrittenB l p.read p'.read, next := nextB l p.read p'.read
        took := tookB joins l p.read p'.read
        disturbedPasses := (disturbed l p'.read).map (unwrittenB l p.read) }

/-- What `IterationKeeps` says of one stretch. -/
def Between.kept (b : Between) : Bool :=
  b.covered && b.linked && b.freeLinked && b.unwritten && b.next && b.took

/-- The stretches of the loop at a position, all of them kept, `count` in number, and a
root the header does not list whose content is held to be the same. -/
def keptAt (pos : SPos) (count : Nat) (bs : List Between) : Bool :=
  let here := bs.filter fun b => b.loop == pos && b.stretch
  here.length == count && here.all fun b => b.apart == 1 && b.kept && b.disturbedPasses == some false

/-- The visits two apart: there are some, and each has the header between. -/
def twoBack (pos : SPos) (bs : List Between) : List Between := bs.filter fun b => b.loop == pos && b.apart == 2

def fourDecl : String := "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"

/-! ## A loop in a loop, after an arm the run does not take -/

def nested : String := program fourDecl
  ["  let k = 1_u64;", "  let z = four();", "  if z == 4_u64 {", "    set k = 2_u64;", "  } else {", "    set k = four();",
   "  }", "  for (i in 0_u64..2_u64) {", "    let b = k;", "    for (j in 0_u64..2_u64) {", "      let c = b;", "    }", "  }",
   "  let e = k;"]

-- Two back edges of the outer loop, and two of the inner one in each of its iterations.
#eval expectRun "nested" (fun bs => keptAt [3] 2 bs && keptAt [3, 0, 1] 4 bs)
  (visitsAlong DeclaredPlaces.params nested)

-- The skipped arm's value is free at both ends of each stretch of either loop, and
-- another value at one end alone is not linked.
#eval expectRun "nested, one end" (fun bs => (bs.filter (·.stretch)).all fun b => !b.free.isEmpty && !b.oneSided)
  (visitsAlong DeclaredPlaces.params nested)

-- Two iterations back is no stretch, and the counter is not the next one.
#eval expectRun "nested, two back" (fun bs => [[3], [3, 0, 1]].all fun pos =>
    !(twoBack pos bs).isEmpty && (twoBack pos bs).all fun b => !b.stretch && !b.next)
  (visitsAlong DeclaredPlaces.params nested)

/-! ## An atomic statement in the body -/

#eval expectRun "atomic" (keptAt [3] 3) (visitsAlong atomicParams HeaderPlaces.opening)

#eval expectRun "atomic, two back" (fun bs => !(twoBack [3] bs).isEmpty && (twoBack [3] bs).all fun b =>
    !b.stretch && !b.next)
  (visitsAlong atomicParams HeaderPlaces.opening)

/-! ## The counter among the places a header lists

The update is a step to the next header. Where every path of the body leaves the loop
the update is not reached, and the header lists no change of the counter. -/

/-- Whether the header of the loop at a position lists the counter whole. -/
def listsCounter (text : String) (pos : SPos) : Option Bool :=
  (treeOf text).bind fun tree =>
    match SymCode.into (symOf tree) { fn := "main", pos, tag := "header" } with
    | .header _ _ h => h.counted.map fun b => h.writes.contains (b.root, { path := [] })
    | _ => none

#guard listsCounter nested [3] == some true && listsCounter nested [3, 0, 1] == some true
#guard listsCounter (program "" ["  let k = 1_u64;", "  for (i in 0_u64..2_u64) {", "    set k = i;", "    break;", "  }",
  "  let e = k;"]) [1] == some false

/-! ## A call in the body, whose result the loop writes -/

def calling : String := program fourDecl
  ["  let k = 1_u64;", "  let m = 5_u64;", "  for (i in 0_u64..3_u64) {", "    set k = four();", "  }", "  let e = k;",
   "  let g = m;"]

#eval expectRun "calling" (keptAt [2] 3) (visitsAlong DeclaredPlaces.params calling)

#eval expectRun "calling, two back" (fun bs => !(twoBack [2] bs).isEmpty && (twoBack [2] bs).all fun b =>
    !b.stretch && !b.next)
  (visitsAlong DeclaredPlaces.params calling)

/-! ## A loop with no counter, left by `break` -/

def uncounted : String := program ""
  ["  let x = 0_u64;", "  let m = 5_u64;", "  loop {", "    if x == 0_u64 {", "      set x = 1_u64;", "    } else {",
   "      if x == 1_u64 {", "        set x = 2_u64;", "      } else {", "        break;", "      }", "    }", "  }",
   "  let g = m;"]

#eval expectRun "uncounted" (keptAt [2] 2) (visitsAlong DeclaredPlaces.params uncounted)

-- With no counter `NextBinder` says nothing of two iterations back. The header between
-- the two visits does.
#eval expectRun "uncounted, two back" (fun bs => !(twoBack [2] bs).isEmpty && (twoBack [2] bs).all fun b =>
    !b.stretch && b.next)
  (visitsAlong DeclaredPlaces.params uncounted)

/-- The inner update still adds one, but the outer guard alone cannot justify it
[GRAM-13, for_stmt]. Keep both versions of the input to check each position
in the list of back edges. -/
def missingInnerBound : Option (List Bool) := do
  let tree ← treeOf nested
  let σ := tracedOf (typeDeclsOf tree)
  let c : SrcCode σ := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) (readSource tree)
  let inputs := headerInputs c (stateAt c ObligationProblem.derives)
  let some (_, _, h, entering, input) := inputs.find? (fun x => x.1.pos == [3, 0, 1]) | none
  let b ← h.counted
  let weak := { input with facts := input.facts.filter fun f => match f.stated with
    | .rel (.cmp .lt (.name x) _) => x != b.value
    | _ => true }
  guard (weak.facts.length < input.facts.length)
  guard (weak.facts.any fun f => f.plain && match f.stated with
    | .rel (.cmp .lt ..) => true
    | _ => false)
  return [[input], [weak, input], [input, weak]].map (h.keptByNexts entering)

#eval show IO Unit from do
  let results := missingInnerBound
  unless results == some [true, false, false] do
    throw (IO.userError s!"inner bound (intact, missing first, missing last): {repr results}")

/-- Both arms reach the write. Only the first outer iteration leaves the
inner loop by continue, without incrementing j [GRAM-13, continue_stmt].
The second iteration runs both inner updates. -/
def skipInnerUpdate : String := program ""
  ["  let k = 1_u64;", "  let m = 5_u64;", "  let n = 6_u64;", "  for @outer (i in 0_u64..2_u64) {",
   "    for (j in 0_u64..2_u64) {", "      let w = &k;", "      if j == 1_u64 {", "        set w = &n;",
   "      }", "      set w^ = i;", "      if i == 0_u64 {", "        continue @outer;", "      }",
   "    }", "  }", "  let e = k;", "  let g = m;", "  let f = n;"]

#eval expectRun "skipInnerUpdate" (fun bs => keptAt [3] 2 bs && keptAt [3, 0, 0] 2 bs)
  (visitsAlong DeclaredPlaces.params skipInnerUpdate)

/-- The write through w reaches exactly k and n among the outer bindings.
In particular it cannot change i, even on the edge to the outer update. -/
def innerTargets : Option (List Bool) := do
  let tree ← treeOf skipInnerUpdate
  let σ := tracedOf (typeDeclsOf tree)
  let c : SrcCode σ := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) (readSource tree)
  let inputs := headerInputs c (stateAt c ObligationProblem.derives)
  let some (_, _, outer, entering, next) := inputs.find? (fun x => x.1.pos == [3]) | none
  let some (_, _, inner, _, _) := inputs.find? (fun x => x.1.pos == [3, 0, 0]) | none
  let b ← outer.counted
  return [(inner.placesOf (binderName "k" [0])).any ChangedPlace.whole,
    (inner.placesOf (binderName "n" [2])).any ChangedPlace.whole,
    (inner.placesOf (binderName "m" [1])).isEmpty, (inner.placesOf b.root).isEmpty,
    outer.keptByNexts entering [next]]

#eval show IO Unit from do
  let results := innerTargets
  unless results == some [true, true, true, true, true] do
    throw (IO.userError s!"inner writes k, n, spares m, i, outer input kept: {repr results}")

end LoopStretches
