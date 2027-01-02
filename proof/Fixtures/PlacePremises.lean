import Fixtures.HeldSubscripts
import Fixtures.SelectedReferences
import Fixtures.StoreWays
import Whitefoot.DescribeProof.Expressions.PlaceCuts

/-!
# What the premises of the step for places say, along real runs

Each premise of `places_next` (`DescribeProof/Expressions/PlacePremises.lean`) concludes
something of a state, an arrival and a valuation at a cut among the acts of a place or
after them. Here the acts of every edge that a program's run passes are taken one by one,
and at each cut every conclusion that speaks of the next act, or of the roots there, is
decided. Each has to be asked somewhere and to hold wherever it is asked.

The controls change one thing at every cut: references have ended, bindings are emptied,
versions have values of another type, references name other places, the state or the source
does not say that a reference refers to a run. Each conclusion fails
somewhere under one of them, so none holds of whatever state there is.

The last program moves a part out of the binding its subscripts read, so its second row
walks `&v[move #held0..move #held1][move #held2]`. The last subscript is taken after the
run is formed, and what was so of the run where it was formed still holds.

No program here refers to a number of selected entries. `Fixtures/EntriesBorrow.lean`
decides `TargetsNumbers` at references to one.
-/

namespace PlacePremises

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences DescribeProof

variable {d : TypeDecls}

/-! ## The cuts -/

/-- The inputs and result at the continuation of the row's range step. -/
structure Observed where
  base : Held
  lo : Held
  hi : Held
  result : Held

/-- A row observation includes the exact store left by its operands. -/
inductive Observation where
  | formed (result : Observed) (store : Store)
  | length (word : Held) (store : Store)

/-- Visit sibling operands left to right, but finish the places inside
an endpoint before recording the enclosing range. As in `Tree.own`,
a nested statement has its own row. -/
private def operandPlaces : Nat → Tree → List Tree
  | 0, _ | _, .leaf _ => []
  | fuel + 1, .node prod kids =>
    let nested := fun (k : Tree) => k.prod == "stmt" ||
      ((prod == "if_stmt" || prod == "value_if") && (k.prod == "if_stmt" || k.prod == "value_if"))
    let inside := kids.flatMap fun k => if nested k then [] else operandPlaces fuel k
    if prod == "place" then inside ++ [.node prod kids] else inside

/-- Replay the place expressions in source order. Use the store after the
endpoints for the next occurrence. A temporary's count consumes the result
of the formation, without evaluating its endpoints a second time. -/
def observe (r : Followed) (f : Frame SourcePt) (fn : SourceFn) (store : Store) :
    Option (List Observation) := do
  let rows := rowReads r.prm r.params r.src fn f.point
  let second := f.point.phase == afterPartMove
  if !second && (f.point.phase != 0 || rows.length > 1) then return []
  let (s, rd, fuel, _, _) ← rows[if second then 1 else 0]?
  let mut now := store
  let mut events : List Observation := []
  for p in operandPlaces ((s.tokens.length + 1) * 128) s do
    let mut last : Option Held := none
    for part in runsWithin p do
      let run ← runBorrow? part
      let row : Row Observed :=
        withPlace r.prm r.src f.act rd.names fuel (run.holder.getD run.base) fun q =>
        withRunBase run.holder.isSome q fun base =>
        withAtom r.prm r.src f.act rd.names fuel run.lo fun lo =>
        withAtom r.prm r.src f.act rd.names fuel run.hi fun hi =>
        withRun (r.prm.subscript r.src run.step) base lo hi fun result =>
          .finish (.goto { base, lo, hi, result })
      let .ok after _ (.goto seen) := execRow {} row now [] | none
      events := events ++ [Observation.formed seen after]
      now := after
      last := some seen.result
    if let some (base, .elements) := measured? r.prm r.src p then
      let row : Row Held ← match runBorrow? base with
        | some _ => do
          let h ← last
          pure (withCount (fun word => .finish (.goto word)) h)
        | none => pure (withAtom r.prm r.src f.act rd.names fuel (.node "atom" [p])
            fun h => .finish (.goto h))
      let .ok after _ (.goto word) := execRow {} row now [] | none
      events := events ++ [Observation.length word after]
      now := after
  return events

/-- The arrival before an act of an edge. -/
structure Cut (d : TypeDecls) where
  st : State (tracedOf d)
  act : Act (tracedOf d)
  a : ArrivalAt (tracedOf d)
  v : SValuation
  /-- The valuation with the names the act makes. -/
  next : SValuation
  readingAct : Option ActId := none
  seen : Option Observed := none
  countWord : Option Held := none
  occurrence : Option (ActId × Nat × SourcePt × Nat) := none
  /-- The references the source says refer to the whole of a root, with the root, where the
  state has them at that version still (`State.refersWhole`). -/
  whole : List (String × String)
  /-- The other references the source says a place of, with the place. -/
  within : List (String × ReferentPlace)
  /-- Whether a held value was taken after a run was formed on this edge. -/
  taken : Bool

/-- Whether the act takes the value of a held operand. -/
def takesHeld : Act (tracedOf d) → Bool
  | .write root [] .consumed _ => root.startsWith "#held"
  | _ => false

def formsRun : Act (tracedOf d) → Bool
  | .formRange .. | .slice .. => true
  | _ => false

/-- The cuts before the acts of an edge, and the first act that is not taken, by its place.
Use `takeAct` also for the prefix and final act of each formation. -/
def cutsOf (later : SValuation) (known : List (String × ReferentPlace)) :
    Nat → State (tracedOf d) → List (Act (tracedOf d)) → ArrivalAt (tracedOf d) → SValuation → Bool → Bool →
      List (Cut d) × Option Nat
  | _, _, [], _, _, _, _ => ([], none)
  | n, st, act :: acts, a, v, formed, taken =>
    let next := v.supply (supplied st act later)
    let after := match act with
      | .constant .. | .measureAt .. | .measureThrough .. => some a
      | _ => takeAct recorded later st next a act
    match after with
    | none => ([], some n)
    | some b =>
      let (cuts, stop) := cutsOf later known (n + 1) (st.perform act) acts b (placed next b) (formed || formsRun act)
        (taken || (formed && takesHeld act))
      let whole := (known.filter fun x => x.2.path.isEmpty && !x.2.run && (st.rootVer x.1).any (st.refersWhole · x.2.root)).map
        fun x => (x.1, x.2.root)
      let within := known.filter fun x => !(x.2.path.isEmpty && !x.2.run)
      ({ st, act, a, v, next, whole, within, taken } :: cuts, stop)

/-- The final interval follows the endpoint givers, with at most the
projection of the storage from a reference between them and the interval.
`cutsOf` has checked the taking of that projection. -/
def formationPrefix (before : List (Cut d)) (last : Cut d) : Bool := Id.run do
  -- The outer lower endpoint can precede an entire inner slice.
  -- Identify both givers in the row prefix by their unique names.
  let some (lo, hi, parent) := last.act.interval? | return false
  let some name := mainName last.act | return false
  for x in [lo, hi] do
    if (before.filter fun c => mainName c.act == some x).length != 1 then return false
  let start := before.dropWhile fun c => mainName c.act != some lo
  let upper := start.dropWhile fun c => mainName c.act != some hi
  if start.isEmpty || upper.isEmpty || lo == hi then return false
  let rest := upper.tail.dropWhile fun c => takesHeld c.act
  match rest with
  | [] => return parent != some ("%" ++ name ++ " base")
  | [c] =>
    let .refPart x .. := c.act | return false
    return x == "%" ++ name ++ " base" && parent == some x && !Formed.rooting c.act &&
      c.st.roots == last.st.roots
  | _ => return false

/-- Pair only events of the same kind, at the same cut. Neither an unused
observation nor an extra act is a match. The visit distinguishes loop passes. -/
def pairRow (f : Frame SourcePt) (visit : Nat) (cuts : List (Cut d)) (events : List Observation) :
    Option (List (Cut d)) := do
  let mut result : List (Cut d) := []
  let mut index : Nat := 0
  for c in cuts do
    let site := some (f.act, visit, f.point, index)
    if formsRun c.act then
      let some (.formed seen store) := events[index]? | none
      guard (formationPrefix result c && store.roots == c.a.store.roots && store.acts == c.a.store.acts)
      result := result ++ [{ c with seen := some seen, occurrence := site, readingAct := some f.readAct }]
      index := index + 1
    else if let .lengthOf .. := c.act then
      let some (.length word store) := events[index]? | none
      guard (store.roots == c.a.store.roots && store.acts == c.a.store.acts)
      result := result ++ [{ c with countWord := some word, occurrence := site }]
      index := index + 1
    else
      result := result ++ [c]
  guard (index == events.length)
  return result

/-- A required visit is specified by its source statement, phase and
number of successive range operations. Read the activation and global
visit number from the machine trace before looking at symbolic edges. -/
structure RangeVisit where
  fn : String
  pos : SPos
  phase : Nat := 0
  count : Nat := 1

def requiredSites (r : Followed) (visits : List RangeVisit) :
    Except String (List (ActId × Nat × SourcePt × Nat)) := do
  let mut sites : List (ActId × Nat × SourcePt × Nat) := []
  let mut remaining := visits
  for (k, i) in r.carries.zipIdx do
    let some f := atPoint k.prev | continue
    let p := f.point
    let here := fun (v : RangeVisit) => v.fn == p.fn && v.pos == p.pos && v.phase == p.phase
    unless visits.any here do continue
    let spec :: rest := remaining | throw s!"extra visit at {repr p}"
    unless here spec do throw s!"out-of-order visit at {repr p}"
    remaining := rest
    for j in List.range spec.count do
      sites := sites ++ [(f.act, i, p, j)]
  unless remaining.isEmpty do throw "missing machine visit"
  return sites

/-- The cuts along the run of a program's `main`, and the acts not taken. -/
def cutsAtVisits (text : String) (visits : Option (List RangeVisit)) :
    Except String ((d : TypeDecls) × List (Cut d) × List String) := do
  let r ← followRun DeclaredPlaces.params text
  let expected ← visits.mapM (requiredSites r)
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List (List (Cut r.d) × List String)) from do
    let some f := atPoint k.prev | return []
    let st ← r.stateOf f
    let some fn := r.src.fn? f.point.fn | .error s!"no function {f.point.fn}"
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let known := (bindingRoots fn).filterMap fun x => (referentPlaceAt fn f.point.pos x).map (x, ·)
    let edges := (symEdgesOf r.prm r.params r.src fn f.point).filter fun (e : SymEdge (tracedOf r.d)) => e.dst == g.point
    let some seen := observe r f fn (r.read k f).store | throw s!"cannot replay {f.point.fn} {f.point.pos}"
    if !seen.isEmpty && edges.length != 1 then throw s!"missing edge at {f.point.fn} {f.point.pos}"
    return edges.map fun (e : SymEdge (tracedOf r.d)) =>
      let (cuts, stop) := cutsOf (r.value k' g) known 0 st e.acts (r.read k f) (r.value k f) false false
      let site := s!"{f.point.fn} {f.point.pos} phase {f.point.phase} visit {i}"
      let errors := (stop.map fun n => s!"{site}, act {n} of {e.acts.length}").toList
      match pairRow f i cuts seen with
      | none => (cuts, s!"unmatched range at {site}" :: errors)
      | some paired =>
        let bad := match seen with
          | [] => false
          | first :: rest =>
            (pairRow f i cuts rest).isSome || (pairRow f i cuts seen.dropLast).isSome ||
            (pairRow f i cuts (first :: seen)).isSome ||
            (pairRow f i ([] : List (Cut r.d)) seen).isSome ||
            match seen with
            | [.formed .., .length ..] => (pairRow f i cuts seen.reverse).isSome
            | _ => false
        (paired, if bad then s!"altered replay matched at {site}" :: errors else errors)
  let cuts := found.flatten.flatMap (·.1)
  if let some required := expected then
    let actual := cuts.filterMap (·.occurrence)
    unless actual == required do throw s!"wrong range occurrences: {repr actual}, expected {repr required}"
  return ⟨r.d, cuts, found.flatten.flatMap (·.2)⟩

def cutsAlong (text : String) := cutsAtVisits text none

/-! ## What the act goes to -/

namespace Cut

def memo (c : Cut d) : List (String × Option Held) := evalAll (tracedOf d) c.v c.st

/-- The reference the next act goes through, or reads the length of. -/
def ref? (c : Cut d) : Option String :=
  match c.act with
  | .lengthOf _ ref | .slice _ _ ref .. => some ref
  | act => match act.place? with
    | some ⟨.through ref, _⟩ => some ref
    | _ => none

/-- The parameter's referent the next act goes to, with what the parameter reads. -/
def formal? (c : Cut d) : Option (String × SPath × FormalReads) :=
  match c.act.place? with
  | some ⟨.root r, path⟩ => (c.st.formal? r).map (r, path, ·)
  | _ => none

def path (c : Cut d) : SPath := (c.act.place?.map (·.path)).getD []

def held? (c : Cut d) : Option Held := c.ref?.bind fun ref => contentIn c.memo (c.st.canon ref)

def refers? (c : Cut d) : Option (tracedOf d).Ty :=
  c.ref?.bind fun ref => (c.st.tyOf (c.st.canon ref)).bind (tracedOf d).referent

/-- The one target the reference selects. -/
def target? (c : Cut d) : Option RefTarget :=
  c.ref?.bind fun ref =>
    match (c.st.targetsOf c.st.nodes.length ref).filter (RefTarget.selected c.v c.memo) with
    | [t] => some t
    | _ => none

/-- `ReferentThere`, decided. -/
def there (c : Cut d) (ty : (tracedOf d).Ty) (h : Held) : Bool :=
  (captureContents c.a.store h).any fun w =>
    match h with
    | .ref .. => typedHeld (tracedOf d) (.owned w) ty
    | .range b es _ => decide es.Nodup && es.all (b.covers ·) && ((tracedOf d).element ty).any fun el =>
        es.all fun p => (ownedAt c.a.store p).any fun w => typedHeld (tracedOf d) (.owned w) el
    | _ => false

/-- `VersionTyped`, decided of a value with at most eight parts. -/
def versionTyped (c : Cut d) (root : String) : Bool :=
  match c.st.rootVer root with
  | none => true
  | some ver => (c.st.tyOf ver).all fun ty =>
    if (c.st.projectionOf root).isSome then ((tracedOf d).element ty).any fun el => (contentValue c.memo ver).any fun w =>
      (List.range 8).all fun i => (w.at? [i]).all fun x => (tracedOf d).typed x el
    else (contentValue c.memo ver).all fun w => (tracedOf d).typed w ty

/-- Of each place the path `path` starts with that holds an owned value: whether `same` says
that the two ways lead there. -/
def atOwned (c : Cut d) (path : SPath) (walk : SPath → Option Place) (same : SPath → Place → Bool) : Bool :=
  (List.range (path.length + 1)).all fun n =>
    match walk (path.take n) with
    | some p => !(ownedAt c.a.store p).isSome || same (path.take n) p
    | none => true

/-- The place or the elements two references name. -/
def samePlaces : Held → Held → Bool
  | .ref p _, .ref q _ => p == q
  | .range _ es _, .range _ es' _ => es == es'
  | _, _ => false

/-- Compare two present runs. -/
def sameRun (actual : Option Held) (expected : Held) : Bool :=
  isRun actual && sameHeld actual (some expected)

def rebase : Held → Held
  | .range b es ks => .range (Place.run (b.toPlace.below [7])) es ks
  | h => h

/-- A changed base alone escapes an element-only comparison. -/
private def sample := Held.range (Place.run (Place.binding ([], 0) "v")) [Place.binding ([], 0) "x"] []

#guard samePlaces sample (rebase sample)
#guard !sameRun (some sample) (rebase sample)

/-- A parent range is identified by its complete capture at the cut. -/
def parentAgrees (c : Cut d) (parent : Option String) (base : Held) : Bool :=
  match base with
  | .range .. => parent.any fun p => c.st.startsInRun (.through p) &&
      sameRun (contentIn c.memo (c.st.canon p)) base
  | _ => true

/-- Compare the final interval and its value with the execution of this occurrence. -/
def namesRun (c : Cut d) : Bool := Id.run do
  let some seen := c.seen | return false
  let some name := mainName c.act | return false
  let some (lo, hi, parent) := c.act.interval? | return false
  let after := c.st.perform c.act
  let made := contentIn (evalAll (tracedOf d) c.next after) (after.canon name)
  return lo == name ++ " lower" && hi == name ++ " upper" &&
    sameHeld (contentIn c.memo (c.st.canon lo)) (some seen.lo) &&
    sameHeld (contentIn c.memo (c.st.canon hi)) (some seen.hi) &&
    c.parentAgrees parent seen.base && after.roots == c.st.roots && sameRun made seen.result

/-! ## The conclusions -/

/-- What each premise says at a cut, by its name. None where it asks nothing there. -/
def says (c : Cut d) : List (String × Option Bool) :=
  let σ := tracedOf d
  let memo := c.memo
  let through := match c.act with
    | .lengthOf .. => none
    | _ => c.ref?
  -- What a reference variable holds, where its binding is valid.
  let holds := fun (x : String) => do
    guard ((c.a.place x).any fun q => σ.refValid c.a.history q.root)
    contentIn memo (← c.st.rootVer x)
  let wholes := c.whole.filterMap fun (x, root) => (holds x).map (root, ·)
  [("live.valid", through.map (referenceValid c.st c.a c.v ·)),
   ("live.refers", through.map fun _ => c.refers?.isSome),
   ("live.typed", through.map fun _ => match c.held?, c.refers? with
      | some h, some ty => c.there ty h
      | _, _ => false),
   ("live.selected", through.map fun _ => match c.held?, c.refers?, c.target? with
      | some h, some ty, some t => targetAt σ c.st c.v c.a.store t h ty && decide (InputsKept c.st t.cond)
      | _, _, _ => false),
   ("live.passed", c.formal?.map fun (r, _, d) => match c.a.capture d, (c.st.rootVer r).bind c.st.tyOf with
      | some h, some ty => c.there ty h
      | _, _ => false),
   ("alike.root", c.formal?.map fun (r, path, _) =>
      c.atOwned path (formalPlace σ c.st c.v c.a r) fun front p => placeUnder σ c.st c.v r front == some p),
   ("alike.through", do
      let t ← c.target?
      guard (t.capture == .plain && (c.st.formal? t.root).isSome)
      return c.atOwned c.path (fun front => c.held?.bind fun h => c.refers?.bind fun ty =>
        selectedPlace σ c.a.store (contentIndex memo) ty h (front.canonical c.st.canon))
        fun front _ => leadsAlike σ c.st c.v c.a t.root (t.path ++ front)),
   ("alike.address", do
      let t ← c.target?
      let ref ← through
      guard (t.capture != .plain && !c.path.isEmpty)
      return c.atOwned c.path (fun front => c.held?.bind fun h => c.refers?.bind fun ty =>
        selectedPlace σ c.a.store (contentIndex memo) ty h (front.canonical c.st.canon))
        fun front p => (rangeAddress σ c.st c.v (c.st.rangeSource t.root (t.capture.source (c.st.canon ref)))
          (t.capture.below ++ front.canonical c.st.canon)).map Prod.fst == some p),
   ("known", if wholes.isEmpty then none else some (wholes.all fun (root, h) =>
        match c.st.formal? root with
        | none => (c.a.place root).any fun q => samePlaces h (.ref q)
        | some d => (c.a.capture d).any (samePlaces h))),
   ("captures", let formals := c.st.roots.filterMap fun r => c.st.formal? r.1
      if formals.isEmpty then none else some (formals.all fun d => decide (c.a.capture d = contentIn memo d.capture))),
   ("parameters.valid", c.formal?.map fun (r, _, _) => formalValid c.st c.a r),
   ("parameters.typed", c.formal?.map fun (r, _, _) => c.versionTyped r),
   ("targets", do
      let t ← c.target?
      guard (c.st.formal? t.root).isSome
      return c.versionTyped t.root),
   ("within", do
      let t ← c.target?
      let ref ← through
      guard (t.capture != .plain)
      return heldWithin σ c.st c.v t (t.capture.source (c.st.canon ref))),
   ("held.run", do
      let ref ← c.ref?
      guard (isRun c.held?)
      return (c.st.targetsOf c.st.nodes.length ref).any (·.capture.isRun)),
   ("held.known", let runs := wholes.filter fun (_, h) => isRun (some h)
      if runs.isEmpty then none else some (runs.all fun (root, h) => c.st.startsInRun (.root root) &&
        runElements c.st memo (.root root) == match h with
          | .range _ es _ => some es
          | _ => none)),
   ("held.place", let runs := c.within.filter fun (x, _) => isRun (holds x)
      if runs.isEmpty then none else some (runs.all fun (_, p) => p.run)),
   ("runs", if formsRun c.act then some c.namesRun else none),
   ("parent", match c.act.interval?, c.seen with
      | some (_, _, parent), some obs => if isRun (some obs.base) then some (c.parentAgrees parent obs.base) else none
      | _, _ => none),
   ("valid", match c.act with
      | .lengthOf _ ref => some (referenceValid c.st c.a c.v ref)
      | _ => none),
   ("counted", match c.act, c.held? with
      | .lengthOf .., some (.range _ es _) => some (decide (es.length < 2 ^ 64))
      | _, _ => none),
   ("there", match c.act with
      | .measureAt _ r _ _ => if (c.st.formal? r).isSome then none else
          some ((c.a.place r).any fun p => (ownedAt c.a.store p).isSome)
      | _ => none)]

/-! ## The controls -/

/-- What each reference a name of its own has names, changed. -/
def references (f : Held → Held) (c : Cut d) : Cut d :=
  let change := fun (v : SValuation) => { v with own := fun x => (v.own x).map f }
  { c with v := change c.v, next := change c.next }

/-- The state with no word on what its references refer to: each is a value of its own, which
is the one it had. -/
def untold (c : Cut d) : Cut d :=
  let given := fun (x : String) => match contentIn c.memo x with
    | some (.owned _) => none
    | h => h
  let alone := fun (n : SNode (tracedOf d)) => match n.kind with
    | .val _ => if (given n.name).isSome then { n with kind := .val .own } else n
    | .ver _ => n
  { c with st := { c.st with nodes := c.st.nodes.map alone }, v := { c.v with own := fun x => (given x).or (c.v.own x) } }

def altered : List (String × (Cut d → Cut d)) := [
  ("ended", fun c => { c with a := { c.a with history := (#[] : History) } }),
  ("emptied", fun c => { c with a := { c.a with store := { c.a.store with roots := [] } } }),
  ("retyped", fun c => { c with v := { c.v with base := fun _ => some (.int 8 false 0) } }),
  ("moved", references fun h => match h with
    | .ref p ks => .ref (p.below [7]) ks
    | .range b es ks => .range (Place.run (b.toPlace.below [7])) (es.map (·.below [7])) ks
    | _ => h),
  ("unpassed", fun c => { c with a := { c.a with entry := { c.a.entry with roots := [] } } }),
  ("untold", untold),
  ("single", fun c => { c with within := c.within.map fun (x, p) => (x, { p with run := false }) }),
  ("rebased", fun c => { c with seen := c.seen.map fun o => { o with result := rebase o.result } }),
  ("wrong parent", fun c => { c with seen := c.seen.map fun o => { o with base := rebase o.base } }),
  ("shortened", fun c => { c with seen := c.seen.map fun o => { o with result := match o.result with
    | .range b es ks => .range b es.tail ks
    | h => h } })]

end Cut

/-! ## The programs -/

/-- A run a parameter is given and one of a local array, a part of each, an element of a
part and a field below a parameter, each bound to a variable and used through it. -/
def passed : String := program (pairDecl ++
  "fn work(part: &[u64], pair: &Pair) -> made: u64 writes(part), reads(pair) {\n" ++
  "  set part^[0_u64] = 9_u64;\n  let s = &part^[1_u64..4_u64];\n  let x = &s^[1_u64];\n  let e = x^;\n" ++
  "  let n = s^.len;\n  let t = &s^[1_u64..3_u64];\n  let f = t^[0_u64];\n  let q = pair;\n  let r = &pair^.left;\n" ++
  "  let g = r^;\n  let h = q^.right;\n  let k = part^[2_u64];\n  return h;\n}\n\n")
  ["  let v = array_filled::<u64, 4>(value: 2_u64);", "  let p = make_pair(first: 5_u64);",
   "  let e = work(part: &v[0_u64..4_u64], pair: &p);", "  let w = &v[1_u64..4_u64];", "  let u = &w^[2_u64];",
   "  let h = u^;", "  let a = v[1_u64..3_u64][0_u64];", "  let b = v[1_u64..4_u64].len;", "  let c = v.len;",
   "  let d = c;"]

/-- A part of an array below an element whose root the acts do not know. -/
def below : String := program
  "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 2_u64);", "  let r = Row(used: 2_u64, cells: v);",
   "  let rows = array_filled::<Row, 2>(value: r);", "  let run = &rows[0_u64..2_u64];", "  let x = &run^[1_u64];",
   "  let c = &x^.cells[1_u64..3_u64];", "  let e = c^[0_u64];", "  let f = e;"]

/-- The subscript of a run, beside a part moved out of the binding it is read from. -/
def beside : String := HeldSubscripts.text "at: &u64" "at: &v[s.lo..s.hi][s.index]"

/-! ## What is found -/

/-- For each premise, at how many cuts it is asked and at how many it fails. -/
def counts (cuts : List (Cut d)) : List (String × Nat × Nat) :=
  let all := cuts.flatMap Cut.says
  ((all.map (·.1)).eraseDups).map fun what =>
    let asked := (all.filter (·.1 == what)).filterMap (·.2)
    (what, asked.length, (asked.filter (!·)).length)

/-- The acts not taken and the premises that fail in some program, those no program asks,
and the controls that leave a premise as it was: the last name of each pair is an
alteration of `Cut.altered` under which the first fails. -/
def mistakes (texts : List String) (controls : List (String × String)) : Except String (List String) := do
  let runs ← texts.mapM cutsAlong
  let table := fun (f : (d : TypeDecls) → Cut d → Cut d) =>
    runs.flatMap fun r => counts (r.2.1.map (f r.1))
  let total := fun (rows : List (String × Nat × Nat)) (what : String) =>
    (rows.filter (·.1 == what)).foldl (fun x y => (x.1 + y.2.1, x.2 + y.2.2)) (0, 0)
  let asWas := table fun _ c => c
  let changed := (controls.map (·.2)).eraseDups.map fun how =>
    (how, table fun _ c => ((Cut.altered.lookup how).map (· c)).getD c)
  let found := controls.flatMap fun (what, how) =>
    let (asked, failed) := total asWas what
    let after := total ((changed.lookup how).getD []) what
    (if asked == 0 then [s!"{what} is asked nowhere"] else []) ++
      (if failed == 0 then [] else [s!"{what} fails at {failed} of {asked}"]) ++
      if after.2 == 0 then [s!"{what} holds where {how}"] else []
  let missing := runs.zipIdx.filterMap fun (r, i) =>
    if r.2.1.any (fun c => formsRun c.act) then none else some s!"no formation in program {i}"
  return runs.flatMap (·.2.2) ++ missing ++ found

def controls : List (String × String) := [
  ("live.valid", "ended"), ("live.typed", "emptied"), ("live.selected", "moved"), ("live.passed", "emptied"),
  ("alike.root", "retyped"), ("alike.through", "unpassed"), ("alike.address", "retyped"), ("known", "moved"),
  ("captures", "moved"), ("parameters.valid", "ended"), ("parameters.typed", "retyped"), ("targets", "retyped"),
  ("within", "moved"), ("held.run", "untold"), ("held.known", "untold"), ("held.place", "single"),
  ("runs", "shortened"), ("runs", "rebased"), ("parent", "wrong parent"), ("valid", "ended"), ("there", "emptied")]

#eval expectRun "the premises" (· == []) (mistakes [passed, below] controls)

/-- The premises no alteration of a whole run speaks of hold along the same runs. -/
def unaltered (texts : List String) : Except String (List (String × Nat)) := do
  let runs ← texts.mapM cutsAlong
  return ["live.refers", "counted"].flatMap fun what =>
    (runs.map fun r => ((counts r.2.1).lookup what).getD (0, 0)).filterMap fun x =>
      if x.1 != 0 && x.2 == 0 then none else some (what, x.2)

#eval expectRun "the other premises" (· == []) (unaltered [passed])

/-! ## A subscript taken after its run is formed -/

#guard HeldSubscripts.rowsOf beside ==
  some [("v [ move #held0 .. move #held1 ] [ move #held2 ]", "v [ s . lo .. s . hi ] [ s . index ]")]

/-- What the premises say of the reference to the run where a held value was taken since,
and under the controls, one with the run the place starts in taken for another. The reference
then has no content in the state, so nothing says there that it is a run. -/
def sinceTaken (text : String) : Except String (List (String × List (Option Bool))) := do
  let ⟨_, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let some c := cuts.find? fun c => c.taken && c.ref?.isSome | throw "no act through a run after a held value is taken"
  let of := fun (c : Cut _) => ["live.selected", "within", "held.run"].map fun what => (c.says.lookup what).join
  return ("as it was", of c) :: ["emptied", "moved"].filterMap fun how => (Cut.altered.lookup how).map fun f => (how, of (f c))

#eval expectRun "a subscript taken after its run is formed"
  (· == [("as it was", [some true, some true, some true]), ("emptied", [some false, some true, some true]),
    ("moved", [some false, some false, none])]) (sinceTaken beside)

/-- Take the spots just after the formation and again after consuming the
offset. Removing either list breaks the route independently. -/
def spotChecks (text : String) : Except String (List Bool) := do
  let ⟨d, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let some c := cuts.find? fun c => c.taken && c.ref?.isSome | throw "no use"
  let some ref := c.ref? | throw "no reference"
  let some t := c.target? | throw "no selected target"
  let some ty := c.refers? | throw "no type"
  let some h := c.held? | throw "no range"
  let _ :: first :: _ := cuts.dropWhile fun k => !(formsRun k.act && mainName k.act == some ref)
    | throw "no formation"
  let σ := tracedOf d
  let points := h.typedPlaces ty
  let starts := rootSpots σ first.st first.v first.a t.root
  let ends := rootSpots σ c.st c.v c.a t.root
  let check := fun (xs ys : List (Place × σ.Ty)) => points.all fun x =>
    xs.any fun u => ledB σ first.a.store u.1 u.2 x.1 x.2 &&
      ys.any fun y => ledB σ c.a.store y.1 y.2 u.1 u.2
  return [!points.isEmpty, (first.st.rootVer t.root).bind first.st.tyOf |>.isSome,
    (first.st.targetsOf first.st.nodes.length ref).filter (RefTarget.selected first.v first.memo) == [t],
    decide (contentIn first.memo (first.st.canon ref) = some h), check starts ends, check [] ends,
    check starts [], (c.st.holdersOf ref).isEmpty, resolvesB c.st c.v c.a ref,
    resolvesB c.st c.v { c.a with store := { c.a.store with roots := [] } } ref]

#eval expectRun "a typed path from the run's formation through the consumed offset"
  (· == [true, true, true, true, true, false, false, true, true, false]) (spotChecks beside)

end PlacePremises

/-! ## The other controls -/

namespace PlacePremises.Controls

open Kernel RelProbe StateProbe StateCounter DescribeProof FormsProof

/-- Only a type of references refers to something. -/
example : (cx.referent (T.ref u64)).isSome = true ∧ cx.referent u64 = none := ⟨rfl, rfl⟩

/-- A run with more elements than a `u64` counts. -/
theorem uncounted : ¬ (Held.range (Place.run (pl "obj")) (List.replicate (2 ^ 64) (pl "obj")) []).counted := by
  show ¬ (List.replicate (2 ^ 64) (pl "obj")).length < 2 ^ 64
  rw [List.length_replicate]
  exact Nat.lt_irrefl _

/-- Parameters whose steps with a measure are no part. -/
def measuresApart : RowParams :=
  { DeclaredPlaces.params with
    step := fun src s => if (DeclaredPlaces.params.measure src s).isSome then none else DeclaredPlaces.params.step src s }

theorem measures_apart (src : Source) : MeasuredSteps measuresApart src := by
  intro s how measured
  have measured : DeclaredPlaces.params.measure src s = some how := measured
  show (if (DeclaredPlaces.params.measure src s).isSome = true then none else DeclaredPlaces.params.step src s) = none
  rw [measured]
  rfl

theorem measures_mixed (src : Source) :
    ¬ MeasuredSteps { DeclaredPlaces.params with measure := fun _ _ => some (.word [Layout.len]), step := fun _ _ => some 0 } src :=
  fun apart => absurd (apart (.node "step" []) (.word [Layout.len]) rfl) (fun none_ => by cases none_)

/-- A setting that types every value as each type. -/
def loose : StateSetting := { cx with typed := fun _ _ => true }

/-- Its negative numbers count nothing. -/
theorem counts_nothing : ¬ CountWords loose := fun words =>
  absurd (words.counts (-1) (u64 : T) rfl) (by decide)

-- Each part of an array lies inside it.
#guard [0, 1].all fun i => (arrV [1, 2]).partAt (cx.toRelSetting.slotPath (T.arr u64) i)

/-! ### Where a payload step's variant is settled

The variant is known from the arm. Between it and the use only operands' acts may lie. -/

def branch : ActPath := ⟨.root "op", [.payload "Branch" "t"]⟩

/-- What is left of the acts after the last that can say the variant, and whether each act
left is an operand's. -/
def leftOf (acts : List (Act cx)) : Nat × Bool :=
  let rest := acts.drop (branch.settled 0 acts).length
  (rest.length, rest.all fun act => !Formed.rooting act && leavesStore act)

def arm : Act cx := .arm "op" [] 0 "site"

#guard leftOf [arm, .read "i" "x" []] == (1, true)
-- A write between them may give the enum another variant.
#guard leftOf [arm, .write "op" [] (.value "z") "op1"] == (1, false)

/-- What `PayloadsSettled` asks of the acts between the place's own and the one that takes it. -/
def quietBetween (between : List (Act cx)) : Bool := between.all fun act => !act.opensPayload branch.base

/-- Its conclusion that the variant is settled by the end of the place's own acts. `settled`
is a prefix of the acts it is given, so its length says where it ends. -/
def settledBy (upTo between : List (Act cx)) : Bool :=
  (branch.settled 0 (upTo ++ between)).length <= upTo.length

-- An endpoint's read may lie between, as where a run is formed below the payload.
#guard quietBetween [.read "i" "x" []] && settledBy [arm] [.read "i" "x" []]
-- An arm between opens the payload, and the variant is then settled only after the place.
#guard !quietBetween [arm] && !settledBy [] [arm] && !settledBy [.read "i" "x" []] [arm]

/-! ### An ended parameter

The version of a parameter's referent is asked for only where an act goes to it. Here `x^`
has a value of no type, as once `x` has ended, and the acts read `r^` alone. -/

def ended : SValuation :=
  { StoreWays.values [] with base := fun y => if y == "entry x^" then some (u 7) else (StoreWays.values []).base y }

/-- The parameters' referents the acts go to. -/
def asked (acts : List (Act StoreWays.σ)) : List String :=
  acts.filterMap fun act => act.place?.bind fun p => match p.base with
    | .root r => (StoreWays.start.formal? r).map fun _ => r
    | _ => none

/-- `VersionTyped` of a referent with no projection, decided. -/
def typedAt (v : SValuation) (root : String) : Bool :=
  ((StoreWays.start.rootVer root).bind fun ver => (StoreWays.start.tyOf ver).map fun ty =>
    (contentValue (evalAll StoreWays.σ v StoreWays.start) ver).all fun w => StoreWays.σ.typed w ty).getD false

def readsOther : List (Act StoreWays.σ) := [.lit "i" (u 0) u64, .read "e" "r^" [.index "i"]]

#guard asked readsOther == ["r^"] && (asked readsOther).all (typedAt ended)
#guard !typedAt ended "x^" && typedAt (StoreWays.values []) "x^"
#guard asked [.read "e" "x^" []] == ["x^"]

end PlacePremises.Controls

namespace PlacePremises.Trial

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences DescribeProof

def field := program stockDecl [
  "  let s = make_stock(first: 7_u64);", "  let q = &s.shelf;",
  "  let n = q^.items[1_u64..3_u64].len;"]

def parameter := program (stockDecl ++
  "fn part(w: &Stock) -> result: u64 reads(w) {\n  let q = &w^.shelf;\n" ++
  "  let n = q^.items[1_u64..3_u64].len;\n  return n;\n}\n\n")
  ["  let s = make_stock(first: 7_u64);", "  let k = part(w: &s);"]

def changed (loop : Bool) := program "" ([
  "  let v = array_filled::<u64, 4>(value: 1_u64);", "  let r = &v[0_u64..3_u64];"] ++
  if loop then ["  for (i in 0_u64..2_u64) {", "    let m = r^[1_u64..2_u64].len;",
    "    set r = &v[1_u64..4_u64];", "  }"]
  else ["  if v.len == 4_u64 {", "    set r = &v[1_u64..4_u64];", "  }",
    "  let m = r^[1_u64..2_u64].len;"])

def emptyPart := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let r = &v[1_u64..3_u64];", "  let n = r^[2_u64..2_u64].len;"]

def copyField := program stockDecl ["  let s = make_stock(first: 7_u64);",
  "  let q = &s.shelf;", "  let t = q;", "  let n = t^.items[1_u64..3_u64].len;"]

/-- The source of a slice is selected before formation. Compare its
root and path, and the current version, even when no slot is selected. -/
def rightTarget {d : TypeDecls} (c : Cut d) (t : RefTarget) : Bool := Id.run do
  let some version := c.st.rootVer t.root | return false
  if version != t.ver || (c.st.tyOf version).isNone || t.projection != c.st.projectionOf t.root then return false
  match c.act with
  | .formRange _ _ root path _ sel _ =>
    return root == t.root && path.canonical c.st.canon == t.path && sel.canonical c.st.canon == t.capture
  | .slice _ _ ref mode lo hi .. =>
    let [parent] := (c.st.targetsOf c.st.nodes.length ref).filter (RefTarget.selected c.v c.memo) | return false
    return parent.root == t.root && parent.path == t.path &&
      t.capture == .interval mode (c.st.canon lo) (c.st.canon hi) (some (c.st.canon ref))
  | _ => return false

def trial (src : String) (visits : Option (List RangeVisit) := none) : Except String (List String) := do
  let ⟨d, cuts, stops⟩ ← cutsAtVisits src visits
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let σ := tracedOf d
  let mut kinds := []
  for c in cuts do
    if formsRun c.act then
      let some ref := mainName c.act | throw "missing name"
      let st := c.st.perform c.act
      let memo := evalAll σ c.next st
      let some ty := (st.tyOf (st.canon ref)).bind σ.referent | throw "missing referent type"
      let some h := contentIn memo (st.canon ref) | throw "missing capture"
      let [t] := (st.targetsOf st.nodes.length ref).filter (RefTarget.selected c.next memo)
        | throw "no unique selected target"
      unless rightTarget c t && !rightTarget c { t with root := t.root ++ "?" } &&
          !rightTarget c { t with ver := t.ver ++ "?" } do throw s!"wrong target at {ref}"
      let .interval mode lo hi parent := t.capture | throw "missing interval"
      let wrongParent := if parent.isSome then none else some ref
      if rightTarget c { t with capture := .interval mode lo hi wrongParent } then
        throw s!"wrong parent matched at {ref}"
      let some observed := c.seen | throw "missing machine formation"
      let altered := fun o => ({ c with seen := some o } : Cut d).namesRun
      if altered { observed with lo := .owned (.int 64 false (-1)) } ||
          altered { observed with hi := .owned (.int 64 false (-1)) } then
        throw s!"wrong endpoint matched at {ref}"
      if let .range .. := observed.base then
        if altered { observed with base := Cut.rebase observed.base } then
          throw s!"wrong parent base matched at {ref}"
      let points := h.typedPlaces ty
      let starts := rootSpots σ st c.next c.a t.root
      let .range base slots keys := h | throw "not a range"
      -- The acts give the root and the path here, which lead to the place the run starts in.
      if let .formRange .. := c.act then
        let some at_ := c.next.place t.root | throw s!"no root at {ref}"
        let steps : Option Path := if t.path.isEmpty then some [] else do
          let w ← contentValue memo t.ver
          let whole ← st.tyOf t.ver
          (walkPath σ (contentIndex memo) w whole t.path).map (·.1)
        unless steps.any (fun q => base.toPlace == at_.below q && base.toPlace != at_.below (q ++ [0])) do
          throw s!"the run at {ref} starts elsewhere"
      let extent := contentIn memo (ref ++ " length")
      let matchesSize := fun (n : Nat) => sameHeld extent (some (.owned (.int 64 false (Int.ofNat n))))
      unless matchesSize slots.length && !matchesSize (slots.length + 1) do throw s!"wrong extent at {ref}"
      let agrees := fun result => ({ c with seen := c.seen.map fun o => { o with result } } : Cut d).namesRun
      if !base.keyed && agrees (.range (base.advance 1) slots keys) then
        throw s!"wrong start offset matched at {ref}"
      unless c.namesRun && !agrees (Cut.rebase h) && !agrees (.range base slots (base.toPlace :: keys)) &&
          points.length == slots.length && ((st.rootVer t.root).bind st.tyOf).isSome &&
          points.all (fun x => starts.any fun u => ledB σ c.a.store u.1 u.2 x.1 x.2) do
        throw s!"missing path at {ref}"
      if let p :: ps := slots then
        if agrees (.range base (p.below [7] :: ps) keys) then throw "wrong slot matched"
      unless c.act.formedIn c.st do throw s!"formation at {ref}"
      let route := match c.act with
        | .formRange _ _ _ path _ (.interval _ _ _ parent) _ =>
          if parent.isSome then "parent" else s!"path {path.length}"
        | .slice _ _ x .. => if x == "%" ++ ref ++ " base" then "projected" else "slice"
        | _ => "unexpected"
      kinds := kinds ++ [s!"{route} size {slots.length}"]
    if let .lengthOf name _ := c.act then
      let st := c.st.perform c.act
      let actual := contentIn (evalAll σ c.next st) (st.canon name)
      let some (.owned (.int 64 false z)) := c.countWord | throw "missing row length"
      unless (c.says.lookup "counted").join == some true && sameHeld actual c.countWord &&
          !sameHeld actual (some (.owned (.int 64 false (z + 1)))) &&
          typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) do throw "wrong count"
      kinds := kinds ++ [s!"length {z}"]
    if takesHeld c.act then
      if let .write root .. := c.act then
        let some x := ["#held0", "#held1", "#held2", "#held3"].find? (fun x => root == binderName x [4])
          | throw s!"unexpected held binding {root}"
        kinds := kinds ++ [x]
  return kinds

def passedTrace := ["path 0 size 4", "parent size 3", "length 3", "parent size 2",
  "path 0 size 3", "path 0 size 2", "path 0 size 3", "length 3"]

#eval expectRun "passed ranges" (· == passedTrace) (trial passed (some [
  { fn := "main", pos := [2] }, { fn := "work", pos := [1] }, { fn := "work", pos := [4] },
  { fn := "work", pos := [5] }, { fn := "main", pos := [3] }, { fn := "main", pos := [6] },
  { fn := "main", pos := [7], count := 2 }]))
#eval expectRun "projected range" (· == ["path 0 size 2", "projected size 2"]) (trial below
  (some [{ fn := "main", pos := [3] }, { fn := "main", pos := [5] }]))
/-- Keep the indirect base of `below`. The two projections are either
siblings in the same expression or one computes the other's endpoint. -/
private def twoParts (expr : String) : String :=
  below.replace "let c = &x^.cells[1_u64..3_u64];" ("let c = " ++ expr ++ ";") |>.replace
    "let e = c^[0_u64];" "let e = c;"

private def siblings := twoParts "x^.cells[0_u64..1_u64].len == x^.cells[1_u64..3_u64].len"
private def endpoint := twoParts "x^.cells[0_u64..x^.cells[1_u64..3_u64].len].len"

private def bothSites : List RangeVisit :=
  [{ fn := "main", pos := [3] }, { fn := "main", pos := [5], count := 4 }]

/-- Hold the valuation and placement fixed. A missing placement would
also give an empty lookup, so compare the binding itself first. -/
private def projectionLookup {d : TypeDecls} (c : Cut d) (ref : String) : Bool := Id.run do
  let some act := c.readingAct | return false
  let p := Place.binding act ref
  if c.a.place ref != some p then return false
  let x := c.st.canon ref
  let some (.ref ..) := contentIn (evalAll (tracedOf d) c.v c.st) x | return false
  if !(c.st.holdersOf ref).isEmpty || !c.st.temporaryReference x then return false
  let word : Held := .owned (.int 64 false 17)
  let some changed := c.a.store.put p (some word) | return false
  let other := Place.binding act (ref ++ " other")
  let some elsewhere := c.a.store.put other (some word) | return false
  let lookup := fun (a : ArrivalAt (tracedOf d)) => (a.place ref).bind a.store.get?
  let comparesLookup := fun (store : Store) =>
    let copy := { c.a with store }
    (lookup c.a).isNone && !(lookup copy).isNone && sameHeld (lookup copy) (some word)
  let copy := { c.a with store := changed }
  return comparesLookup changed && !comparesLookup c.a.store && !comparesLookup elsewhere &&
    !heldReferenceValid c.st c.a c.v ref && !heldReferenceValid c.st copy c.v ref &&
    referenceValid c.st c.a c.v ref && !referenceValid c.st copy c.v ref

private def projectionNames (text : String) : Except String (List (String × String)) := do
  let ⟨_, cuts, stops⟩ ← cutsAtVisits text (some bothSites)
  unless stops.isEmpty do throw s!"untaken projections: {stops}"
  let mut names := []
  for c in cuts do
    if let .slice name _ ref .. := c.act then
      unless projectionLookup c ref do throw s!"wrong projected binding at {ref}"
      names := names ++ [(name, ref)]
  return names

private def separateBases : List (String × String) → Bool
  | [(a, x), (b, y)] => x != y && x == "%" ++ a ++ " base" && y == "%" ++ b ++ " base"
  | _ => false

#eval expectRun "two projected lengths in one row"
  (· == ["path 0 size 2", "projected size 1", "length 1", "projected size 2", "length 2"])
  (trial siblings (some bothSites))
#eval expectRun "a projected length as the upper endpoint"
  (· == ["path 0 size 2", "projected size 2", "length 2", "projected size 2", "length 2"])
  (trial endpoint (some bothSites))
#eval expectRun "separate reserved bases in one row" separateBases (projectionNames siblings)
#eval expectRun "separate reserved bases in a nested expression" separateBases (projectionNames endpoint)

-- The last held value is the part the call takes, after the place is complete.
#eval expectRun "held offsets" (· == ["#held0", "#held1", "path 0 size 2", "#held2", "#held3"]) (trial beside
  (some [{ fn := "main", pos := [4], phase := afterPartMove }]))
#eval expectRun "empty range" (· == ["path 0 size 2", "parent size 0", "length 0"]) (trial emptyPart
  (some [{ fn := "main", pos := [1] }, { fn := "main", pos := [2], count := 2 }]))

/-! ### Parts of an empty run

No element shows where an empty run lies. Its base is compared alone, after a copy, a second
binding in a branch or a loop, and a call. -/

def emptyParent := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let a = &v[1_u64..1_u64];", "  let b = &a^[0_u64..0_u64];", "  let n = b^[0_u64..0_u64].len;"]

def emptyCopy := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let a = &v[1_u64..1_u64];", "  let c = a;", "  let b = &c^[0_u64..0_u64];", "  let n = b^.len;"]

def emptyField := program stockDecl ["  let s = make_stock(first: 7_u64);", "  let q = &s.shelf;",
  "  let a = &q^.items[1_u64..1_u64];", "  let b = &a^[0_u64..0_u64];", "  let n = b^.len;"]

def emptyPassed := program
  "fn part(p: &[u64]) -> made: u64 reads(p) {\n  let b = &p^[0_u64..0_u64];\n  let n = b^.len;\n  return n;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let k = part(p: &v[1_u64..1_u64]);"]

def emptyChanged (loop : Bool) := program "" ([
  "  let v = array_filled::<u64, 4>(value: 1_u64);", "  let r = &v[1_u64..1_u64];"] ++
  if loop then ["  for (i in 0_u64..2_u64) {", "    let m = r^[0_u64..0_u64].len;",
    "    set r = &v[2_u64..2_u64];", "  }"]
  else ["  if v.len == 4_u64 {", "    set r = &v[2_u64..2_u64];", "  }",
    "  let m = r^[0_u64..0_u64].len;"])

def straight (at_ : List (Nat × Nat)) : Option (List RangeVisit) :=
  some (at_.map fun (i, count) => { fn := "main", pos := [i], count })

#eval expectRun "part of an empty run" (· == ["path 0 size 0", "parent size 0", "parent size 0", "length 0"])
  (trial emptyParent (straight [(1, 1), (2, 1), (3, 2)]))
#eval expectRun "part of a copied empty run" (· == ["path 0 size 0", "parent size 0", "length 0"])
  (trial emptyCopy (straight [(1, 1), (3, 1), (4, 1)]))
#eval expectRun "part of an empty run of a field" (· == ["path 2 size 0", "parent size 0", "length 0"])
  (trial emptyField (straight [(2, 1), (3, 1), (4, 1)]))
#eval expectRun "part of a passed empty run" (· == ["path 0 size 0", "parent size 0", "length 0"])
  (trial emptyPassed (some [{ fn := "main", pos := [1] }, { fn := "part", pos := [0] }, { fn := "part", pos := [1] }]))
#eval expectRun "part of an empty run bound again in a branch"
  (· == ["path 0 size 0", "path 0 size 0", "slice size 0", "length 0"]) (trial (emptyChanged false))
#eval expectRun "part of an empty run bound again in a loop"
  (· == ["path 0 size 0", "slice size 0", "length 0", "path 0 size 0", "slice size 0", "length 0", "path 0 size 0"])
  (trial (emptyChanged true))

/-- Replacing a parameter and then overwriting the replacement's owner
leaves a copy referring to the original array. The slice has no projection. -/
def copiedArray := program ("struct Boxed {\n  cells: Array<u64, 3>;\n}\n\n" ++
  "fn sample(p: &Array<u64, 3>) -> n: u64 reads(p) {\n" ++
  "  let a = &p^;\n  let c = array_filled::<u64, 3>(value: 5_u64);\n" ++
  "  let z = Boxed(cells: c);\n  set p = &z.cells;\n  set z = Boxed(cells: c);\n" ++
  "  let b = a^[1_u64..3_u64].len;\n  return b;\n}\n\n")
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let x = sample(p: &v);"]

def sliceSnapshots (text : String) : Except String (List (String × Bool × Bool × Bool)) := do
  let ⟨d, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let reports ← cuts.mapM fun c => do
    let .slice name _ ref .. := c.act | return none
    if ref == "%" ++ name ++ " base" then return none
    let some t := c.target? | throw "slice has no selected parent"
    let some ver := c.st.rootVer t.root | throw "slice has no current version"
    let current := contentValue c.memo ver
    let initial := contentValue c.memo (entryVerName t.root)
    let some formal := c.st.formal? t.root | throw "slice root is not a formal"
    let some (.ref p _) := c.a.capture formal | throw "no array at entry"
    unless p.path.isEmpty do throw "projected entry instead of whole array"
    let some (.owned (.agg heap tag parts)) := c.a.store.get? p | throw "array missing"
    let changed := c.a.store.setRoot p.root (some (.owned (.agg heap (tag + 1) parts)))
    let after := c.st.perform c.act
    let made := contentIn (evalAll (tracedOf d) c.next after) (after.canon name)
    let some (.range _ (_ :: _) _) := made | throw "no selected element"
    let agrees := fun a => runInVersion (tracedOf d) c.st c.v a t.root made
    unless agrees c.a && !agrees { c.a with store := changed } do
      throw "slice did not distinguish a change of the array tag alone"
    return some (t.root, formalValid c.st c.a t.root, current.isSome && decide (current = initial),
      agrees c.a)
  return reports.filterMap id

#eval expectRun "copied array snapshots" (· == [("p^", false, true, true)]) (sliceSnapshots copiedArray)

def consecutive := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let n = v[1_u64..3_u64][2_u64..2_u64].len;"]

def nested : Option (List String × List String) := do
  let tree ← treeOf consecutive
  let src := readSource tree
  let fn ← src.fn? "main"
  let code : SourceCode := { source := src, params := DeclaredPlaces.params }
  let (m, f) ← (machines code).findSome? fun m => do
    let f ← atPoint m
    guard (f.point.pos == [1] && f.point.phase == 0)
    return (m, f)
  let acts := (symEdgesOf DeclaredPlaces.params (tracedParams tree) src fn f.point).flatMap (·.acts)
  let kinds := acts.filterMap fun
    | .formRange .. => some "root"
    | .slice .. => some "slice"
    | .lengthOf .. => some "length"
    | _ => none
  match execRow {} (Code.rowAt code f.point f.act) m.store [] with
  | .stuck why => return (kinds, [why])
  | .ok .. => return (kinds, ["completed row"])

/-- The statements with a range whose endpoints the state does not show to lie in
the base. The setting reads no row of a statement and no contract, so what it says
of the other judgments tells nothing of these programs. -/
def refusedRanges (text : String) : Option (List (String × SPos)) := do
  let tree ← treeOf text
  let code := Kernel.srcCode DeclaredPlaces.params (tracedParams tree) (readSource tree)
  let sites := rangeRejections code ObligationProblem.derives
  return (sites.map fun site => (site.point.fn, site.point.pos)).eraseDups

def symbolicChecks (text : String) : List String := Id.run do
  let some tree := treeOf text | return ["no tree"]
  let src := readSource tree
  let sp := tracedParams tree
  let code := Kernel.srcCode DeclaredPlaces.params sp src
  let derives : State (tracedOf (typeDeclsOf tree)) → Obligation → Bool := ObligationProblem.derives
  let states := statesOf code derives
  let mut issues : List String := []
  unless (incompleteFlow DeclaredPlaces.params src code states).isEmpty do issues := issues ++ ["incomplete"]
  unless (missingCalls DeclaredPlaces.params sp src code).isEmpty do issues := issues ++ ["missing call"]
  unless (unformedCalls code states).isEmpty do issues := issues ++ ["unformed call"]
  unless (unformedSteps code derives states).isEmpty do issues := issues ++ ["unformed step"]
  unless (callRejections code derives).isEmpty do issues := issues ++ ["rejected call"]
  if let some site := (rangeRejections code derives).head? then
    issues := issues ++ [s!"range at {repr site.point}"]
  if let some site := (stateRejections sp src code derives).head? then
    issues := issues ++ [s!"state at {repr site.point}"]
  return issues

#eval [("passed", passed), ("below", below), ("beside", beside), ("empty", emptyPart),
  ("consecutive", consecutive), ("local", field), ("formal", parameter), ("copy", copyField),
  ("branch", changed false), ("loop", changed true), ("array", copiedArray), ("empty parent", emptyParent),
  ("empty copy", emptyCopy), ("empty field", emptyField), ("empty passed", emptyPassed),
  ("empty branch", emptyChanged false), ("empty loop", emptyChanged true)].map fun (label, src) =>
    (label, symbolicChecks src)

/- `work` does not require four elements of `part`, and the header of the loop keeps
no length of the run `r` is bound to. Every other range is shown to lie in its base. -/
#eval expectRun "ranges not shown to lie in their base" (· == [("passed", some [("work", [1])]), ("below", some []),
  ("beside", some []), ("empty", some []), ("consecutive", some []), ("local", some []), ("formal", some []),
  ("copy", some []), ("branch", some []), ("loop", some [("main", [2, 0, 0])]), ("array", some [])])
  (.ok ([("passed", passed), ("below", below), ("beside", beside), ("empty", emptyPart), ("consecutive", consecutive),
    ("local", field), ("formal", parameter), ("copy", copyField), ("branch", changed false), ("loop", changed true),
    ("array", copiedArray)].map fun (label, src) => (label, refusedRanges src)))

/- Two fields lead from `s` to the array, and `1..3` takes two elements. -/
#eval expectRun "a field's range" (· == ["path 2 size 2", "length 2"]) (trial field)
#eval expectRun "a field's range below a parameter" (· == ["path 2 size 2", "length 2"]) (trial parameter)
#eval expectRun "a field's range through a copy" (· == ["path 2 size 2", "length 2"]) (trial copyField)
/- `0..3` and then `1..4` are bound, and `1..2` is taken of the second. -/
#eval expectRun "a reference bound in a branch" (· == ["path 0 size 3", "path 0 size 3", "slice size 1", "length 1"])
  (trial (changed false))
/- Each of the two rounds takes `1..2` of what is bound and binds `1..4`. -/
#eval expectRun "a reference bound in a loop" (· == ["path 0 size 3", "slice size 1", "length 1", "path 0 size 3",
  "slice size 1", "length 1", "path 0 size 3"]) (trial (changed true))
/- A known stop of the model: the acts form both ranges and take the length, and the
machine has no step for a range taken of a range that no reference holds. The typing
judgment is to exclude that stop (`stuckOwner`). -/
#eval expectRun "consecutive ranges"
  (· == some (["root", "root", "length"], ["a run of elements outside a borrow"])) (.ok nested)

end PlacePremises.Trial
