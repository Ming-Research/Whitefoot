import Whitefoot.SiteReading
import Whitefoot.SiteHeld
import Whitefoot.MergedStates
import Whitefoot.SideSymbols
import Whitefoot.Permission
import Whitefoot.RelRead

/-!
# What the judges of a source's overlap sites answer (PAR-1 to PAR-3)

[PAR-1] asks whether two places of two members are disjoint wherever both
accesses are made, from what holds at the launch and what each member
establishes by itself up to its access. This file forms the state that says so
(`pairMerged`) and answers from it, by the one derivation, the questions
OWN-7's judgment asks (`siteAnswers`).

The state is the launch's with each member's whole state where its access is
made, the values and versions a member has of its own under names of the member's
side (`mergeSide`), so what each establishes, the conditions of the branches its
access lies in among it, takes part, and so does what the operation table says
of a row's result (`resultRels`). The iterations of a loop have two values of
its binder, one below the other. Which of the two is lower a certificate says,
by its names' order [PAR-3]; without one each order is asked, and the answer is
yes when both give it [PAR-2].

Where that state is contradictory, no two members make both accesses, and there
is nothing to be apart (`neverBoth`): two iterations that write one place each
under its own condition may be told apart by the conditions alone [PAR-1].

Steps below two ranges are compared only where the ranges are one [OWN-7], that
is where their ends are values that [STATE-3] makes one with no proof. Each
value gets a number for that (`valueNumber`), and corresponding offsets with the
same number share a symbol (`sameOffsets`).

`separate` is OWN-7's `judgeLoc` with these answers, or that the two accesses are
never both made, so that the premise of part L12's race statement that says so
(`SeparatesAsOwn7`) holds of it by its definition, for every source.

A certificate's steps are judged by part L10's `StepJudge.at` in the same
state of its loop, where its two names read the two binders. It holds besides
the products of a shared value and the binder that the loop's body forms, at
each of the two iterations [PRF-1], and the instances of the range facts that its
steps name, as the launch holds them [PRF-2]. The verdict on a certificate
(`CertifiedAt.verdict`) does not ask that the iteration proves its other
obligations: what rests on one it does not prove is withheld from the two.
-/

namespace Kernel

/-! ## The state two members are compared in -/

/-- The symbols of the first member's place and of the second's, apart but where
`same` gives, for an offset of the second's, one of the first's that is the same
value. -/
def siteSide (same : List (Option Nat)) (second : Bool) : Sym → Sym
  | .at n =>
    if second then
      match same[n]? with
      | some (some i) => .at (2 * i)
      | _ => .at (2 * n + 1)
    else .at (2 * n)
  | .header l h r p e => .header (2 * l + if second then 1 else 0) h r p e

/-- The prefix of the names one member's own values have. -/
def sideTag (second : Bool) : String := if second then "%second " else "%first "

/-- The two members two places are compared for, by the paths that lead to the
accesses: `outer` are the members their site lies in, and each path begins with
the site's own member and goes on through the members inside it. `withheld` is
what an iteration does not know where it does not prove each obligation of its
own. -/
structure SitePair where
  f : SourceFn
  outer : List SoloMember
  first : List SoloMember
  second : List SoloMember
  withheld : Withheld := {}

namespace SitePair

variable (prm : RowParams) (src : Source) (s : SitePair)

/-- The path of one of the two. -/
def path (second : Bool) : List SoloMember := if second then s.second else s.first

/-- The states of the points of one of the two members, run by itself. -/
def states (second : Bool) : List (SPt × State (siteStateSetting src)) :=
  let c := withheldCode prm src s.f (s.outer ++ s.path second) s.withheld
  statesOf c (siteDerivationFor src c)

/-- The point whose state both are launched in, the code that has it, and the
binder's value and version there, which each iteration has its own of. -/
def launch : Option (State (siteStateSetting src) × Option (String × String)) :=
  match s.first.head? with
  | some (.statement first _) =>
    let c := soloCode prm src s.f s.outer
    ((statesOf c (siteDerivationFor src c)).lookup { fn := s.f.name, pos := first }).map (·, none)
  | some (.iteration q) =>
    let c := soloCode prm src s.f (s.outer ++ [.iteration q])
    let header : SPt := { fn := s.f.name, pos := q, tag := "header" }
    match (statesOf c (siteDerivationFor src c)).lookup header, c.table.lookup header with
    | some st, some (.header _ _ h) => h.counted.map fun b => (st, some (b.value, b.ver))
    | _, _ => none
  | none => none

/-- Whether a name is one the launch gives both members: any its state has but
the binder's value and version, which each iteration has its own of. -/
def shares {σ : StateSetting} (launch : State σ × Option (String × String)) (x : String) : Bool :=
  launch.1.has x && !(launch.2.any fun (v, ver) => x == v || x == ver)

/-- The binding that names offset `i` of a place of one of the two. -/
def offsetName (second : Bool) (i : Nat) : String := s!"{sideTag second}offset {i}"

/-- The state of two members, each at one of its points, and the names their
values have in it. -/
structure Merged (σ : StateSetting) where
  state : State σ
  names : Bool → String → Option String
  /-- The binder's value at the launch, where the members are iterations. -/
  binder : Option String

/-- What the operation table says of each row's result that a state has: each by
its name, with whether the relations are all of it (`resultRels`). -/
abbrev Results := List (String × List Rel × Bool)

/-- Publish a row's extra comparisons on the same paths as the type facts
`applyRow` published when it made the value. A join keeps nodes even from
discarded inputs. Only the surviving facts carry the choices of all enclosing
joins. Add the comparisons before `mergeSide` so it renames those choices too. -/
def addResults {σ : StateSetting} (results : Results) (here : State σ) : State σ :=
  results.foldl (init := here) fun st (n, rels, _) =>
    if rels.isEmpty then st
    else
      let paths := here.facts.filter fun f => f.source == .type && f.id == s!"{n}:type0"
      paths.zipIdx.foldl (init := st) fun st (f, k) =>
        rels.zipIdx.foldl (init := st) fun st (r, i) =>
          st.addFact s!"{n} result {k} {i}" f.cond (.rel r) .row f.route

/-- The state of the launch `launch` with the states `a` of the first member and
`b` of the second (`mergeSide`), and what the operation table says of the results
each has (`results`). -/
def merge {σ : StateSetting} (launch : State σ × Option (String × String)) (results : Bool → Results)
    (a b : State σ) : Merged σ :=
  let own := match launch.2 with
    | some (v, ver) => [v, ver]
    | none => []
  let (st, first) := mergeSide launch.1 own (sideTag false) launch.1 (addResults (results false) a)
  let (st, second) := mergeSide launch.1 own (sideTag true) st (addResults (results true) b)
  { state := st, names := fun side => if side then second else first, binder := launch.2.map (·.1) }

/-- The state of two iterations with their order: `lower` says that the second's
binder is the lower. Two statements of a run have none. -/
def Merged.ordered {σ : StateSetting} (m : Merged σ) (lower : Bool) : State σ :=
  match m.binder with
  | none => m.state
  | some v =>
    let side := fun (second : Bool) => Term.name (sideTag second ++ v)
    m.state.addFact "%order" [] (.rel (.cmp .lt (side lower) (side (!lower)))) .header

end SitePair

/-! ## What a certificate names -/

/-- A counted loop with a separation certificate: its function, its position,
the members it lies in and its header's two names. `withheld` is what its
iteration does not know, where some obligation of it is not proved
(`CertifiedAt.alone`). -/
structure CertifiedAt where
  f : SourceFn
  loop : SPos
  outer : List SoloMember := []
  withheld : Withheld := {}

namespace CertifiedAt

variable (l : CertifiedAt)

/-- The clause the loop's header writes. -/
def clause : Option Tree := (stmtAt l.f.body l.loop).bind fun s => s.stmt.kids.find? (·.prod == "apart_clause")

/-- The certificate it writes, or none where it does not read. -/
def certificate : Option SeparationCertificate :=
  (stmtAt l.f.body l.loop).bind fun s => RelRead.separation s.stmt

/-- The two names the certificate gives the lower and the higher iteration. -/
def names : Option (String × String) := l.certificate.map fun c => (c.lower, c.higher)

/-- The proof steps the certificate writes. -/
def steps : Option (List ProofUse) := l.certificate.map (·.steps)

/-- Where the certificate stands, a text of its own for each. -/
def location : String := s!"{l.f.name} {l.loop}{if l.outer.isEmpty then "" else s!" in {reprStr l.outer}"}"

/-- Its iteration, as a member. -/
def path : List SoloMember := l.outer ++ [.iteration l.loop]

/-- Two of its iterations. -/
def pair : SitePair :=
  { f := l.f, outer := l.outer, first := [.iteration l.loop], second := [.iteration l.loop], withheld := l.withheld }

variable (prm : RowParams) (src : Source)

/-- State on the edge from the counted test into the body. Take just its
binder act, before any local proof on the edge or any scope exit. The first
statement need not have a machine point [PRF-1]. -/
def begins (states : List (SPt × State (siteStateSetting src))) : Option (State (siteStateSetting src)) := do
  let test : SourcePt := { fn := l.f.name, pos := l.loop, phase := 2 }
  let st ← states.lookup (SPt.of test)
  let act ← (symEdgesOf prm (siteStateParams src prm) src l.f test).findSome? fun e =>
    e.acts.find? fun
      | .binder _ _ true _ => true
      | _ => false
  return (st.perform act).readMeasures

/-- The products the body forms of the binder and a value the launch has, with
the domain derived where the body begins [PRF-1]: each as the row's name and
its operands, true for the binder. -/
def products : List (String × List (String × Bool)) :=
  let s := l.pair
  match s.launch prm src with
  | some (st, some (binder, ver)) =>
    let states := s.states prm src false
    let begins := l.begins prm src states
    let shared := SitePair.shares (st, some (binder, ver))
    ((states.filter fun x => (SoloMember.iteration l.loop).holds l.f.name x.1).flatMap fun (_, here) =>
      here.nodes.filterMap fun n =>
        match n.kind with
        | .val (.row r args) =>
          let args := args.map here.canon
          if (rowKeyParts r).1 == "*" && args.contains binder && args.all (fun x => x == binder || shared x) &&
              begins.any fun b => (judgeRowAct (siteStateParams src prm) (siteDerives src) b r args).isEmpty then
            some (r, args.map fun x => (x, x == binder))
          else none
        | _ => none).eraseDups
  | _ => []

/-- The range clauses a step of the certificate may name, in the order [PRF-2]
looks them up in: the invariants of each loop whose body encloses the certified
one, the innermost first, and then the function's requirements, each with the name
of the fact the state has of it. The certified loop's own are not among them. -/
def ranges : List (RangeClause × String) :=
  ((enclosing l.loop).flatMap fun q => ((siteHeaderInvariants prm src l.f q).filterMap id).zipIdx.filterMap fun
    | (.range c, k) => some (c, s!"L{q} invariant {k}")
    | _ => none) ++
  ((((siteStateParams src prm).entry l.f).map (·.contract.requires)).getD []).zipIdx.filterMap fun
    | (.range c, k) => some (c, s!"entry requirement {k}")
    | _ => none

/-- A range fact as a state holds it without a condition, by its name, each read
the one of the version at which it does [STATE-3], with the values it reads. -/
def heldRange {σ : StateSetting} (st : State σ) (name fact : String) : Option (RangeClause × List String) :=
  (st.facts.find? fun g => g.id == fact && g.plain).bind fun g =>
    match g.stated with
    | .range c =>
      let xs := (Stated.range c).names
      if c.name == name && xs.all st.isVal then some (c, xs) else none
    | _ => none

/-- The name of product `i` at one of the two iterations. -/
def productName (second : Bool) (i : Nat) : String := s!"{sideTag second}product {i}"

/-- A copy of an element can still read an offset whose binding has
changed. Save the value under its own name in each consuming state. -/
def copiedOffsets {σ : StateSetting} (st : State σ) (captured : List LaunchRange) : List String :=
  if captured.any (fun h => h.origin.lifted.subscripts != 0) then
    st.nodes.flatMap fun n => match n.kind with
      | .val (.read _ path) => path.subscripts.filter fun x => (st.litIndex x).isNone && st.isVal x
      | _ => []
  else []

/-- A state of two iterations with the certificate's names reading their
binders, the first name the lower, each of the body's `products`
(`CertifiedAt.products`) at both, and each value a range fact that a step may name
reads (`heldName`) [PAR-3, PRF-1]. -/
def named (captured : List LaunchRange) (products : List (String × List (String × Bool))) (binder : String)
    (st : State (siteStateSetting src)) : Option (State (siteStateSetting src)) := do
  let (a, b) ← l.names
  let ty ← st.tyOf (sideTag false ++ binder)
  let st := [false, true].foldl (init := st) fun st second =>
    products.zipIdx.foldl (init := st) fun st ((r, args), i) =>
      let name := productName second i
      let at_ := fun (x : String × Bool) => if x.2 then sideTag second ++ x.1 else x.1
      boundTo (st.applyRow (name ++ " value") r (args.map at_) ty) name (name ++ " value")
  let read := (l.ranges prm src).flatMap fun (c, fact) => ((heldRange st c.name fact).map (·.2)).getD []
  let read := read ++ captured.flatMap (·.fact.stated.names)
  let read := read ++ copiedOffsets st captured
  let st := read.eraseDups.foldl (init := st) fun st v => boundTo st (heldName v) v
  let st := boundTo (boundTo st a (sideTag false ++ binder)) b (sideTag true ++ binder)
  if captured.all (fun h => h.present st) then some st else none

end CertifiedAt

/-! ## What the comparison reads of a member -/

/-- A member, by what the states of its points depend on: its function, the
members its site lies in, the path that leads through it to its accesses, and what
it withholds. -/
structure SoloKey where
  fn : String
  outer : List SoloMember
  path : List SoloMember
  withheld : Withheld
  deriving DecidableEq

/-- What the comparison of two members reads of one of them, each part formed
where it is first asked for: the launch, the states of its points, what the
operation table says of the results each of those has, and, for an iteration, the
products its body forms (`CertifiedAt.products`). -/
structure SoloReads (src : Source) where
  prm : RowParams
  launch : Thunk (Option (State (siteStateSetting src) × Option (String × String)))
  captured : Thunk (Option (List LaunchRange))
  states : Thunk (List (SPt × State (siteStateSetting src)))
  results : List (SPt × Thunk SitePair.Results)
  products : Thunk (List (String × List (String × Bool)))

/-- What the operation table says of the results that the state at `pt` of
`states` has. -/
def resultsAt {src : Source} (states : List (SPt × State (siteStateSetting src))) (pt : SPt) : SitePair.Results :=
  match states.lookup pt with
  | some here => here.nodes.filterMap fun n =>
    match n.kind with
    | .val (.row ..) => some (n.name, resultRels states n)
    | _ => none
  | none => []

/-- What is read of a member of the function `f`. -/
def SoloKey.of (prm : RowParams) (src : Source) (k : SoloKey) (f : SourceFn) : SoloReads src :=
  let s : SitePair := { f, outer := k.outer, first := k.path, second := k.path, withheld := k.withheld }
  let states : Thunk (List (SPt × State (siteStateSetting src))) := .mk fun _ => s.states prm src false
  let launch := Thunk.mk fun _ => s.launch prm src
  { prm, launch
    captured := .mk fun _ => do
      let some (.iteration loop) := k.path.head? | return []
      let l : CertifiedAt := { f, loop, outer := k.outer, withheld := k.withheld }
      if !(l.steps.getD []).any (fun | .named _ (_ :: _) => true | _ => false) then return []
      let (st, _) ← launch.get
      LaunchRange.atLaunch src f (soloCode prm src f l.path) st
    states
    results := ((fnPositions f).map fun p => ({ fn := f.name, pos := p } : SPt)).map fun pt =>
      (pt, .mk fun _ => resultsAt states.get pt)
    products := .mk fun _ =>
      match k.path.head? with
      | some (.iteration loop) =>
        ({ f, loop, outer := k.outer, withheld := k.withheld } : CertifiedAt).products prm src
      | _ => [] }

/-- What is read of each member, or none of one in no function of the source. -/
abbrev SoloReader (src : Source) := SoloKey → Option (SoloReads src)

/-- The reading of a source. -/
def memberReads (prm : RowParams) (src : Source) : SoloReader src := fun k =>
  (src.fn? k.fn).map (k.of prm src)

/-- What is read of some members, each formed once. -/
abbrev ReadTable (src : Source) := List (SoloKey × Option (SoloReads src))

/-- The table of the members `ks`. -/
def readTable (prm : RowParams) (src : Source) (ks : List SoloKey) : ReadTable src :=
  ks.eraseDups.map fun k => (k, memberReads prm src k)

/-- What is read of a member, from the table where it is there. -/
def ReadTable.look (prm : RowParams) (src : Source) (t : ReadTable src) (k : SoloKey) : Option (SoloReads src) :=
  match t.find? (·.1 == k) with
  | some (_, r) => r
  | none => memberReads prm src k

/-- A table changes nothing of what is read. -/
theorem ReadTable.look_readTable (prm : RowParams) (src : Source) (ks : List SoloKey) :
    ReadTable.look prm src (readTable prm src ks) = memberReads prm src := by
  funext k
  unfold ReadTable.look
  split
  · rename_i k' r found
    have here := List.find?_some found
    have same : k' = k := eq_of_beq here
    obtain ⟨k'', _, made⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj made
    rw [same]
  · rfl

/-- One of the two members of a pair. -/
def SitePair.key (s : SitePair) (second : Bool) : SoloKey :=
  { fn := s.f.name, outer := s.outer, path := s.path second, withheld := s.withheld }

/-- The member a place is of. -/
def SitePlace.key (p : SitePlace) : SoloKey :=
  { fn := p.fn, outer := p.path.take p.depth, path := p.path.drop p.depth, withheld := p.withheld }

/-- The results that the state at a point has, as they are read of its member. -/
def SoloReads.resultsOf {src : Source} (r : SoloReads src) (pt : SPt) : SitePair.Results :=
  ((r.results.lookup pt).map (·.get)).getD []

/-! ## The questions about two places

`R` gives what is read of a member (`memberReads`). -/

/-- The value an offset has in the states of a member's points: a captured one
where the reference was formed. Of one a loop's header gives a target nothing is
known there. -/
def SiteOffset.value? {σ : StateSetting} (fn : String) (states : List (SPt × State σ)) : SiteOffset → Option String
  | .lit _ | .header .. => none
  | .value r p | .captured r p _ => (states.lookup { fn, pos := p }).bind fun st => (st.rootVer r).bind st.valueOf

/-- The point where an access of a place is made: the beginning of its
statement. -/
def SitePlace.point (p : SitePlace) : SPt := { fn := p.fn, pos := p.here }

/-- The two members of a site that two places are of. -/
def sitePairOf (src : Source) (p q : SitePlace) : Option SitePair :=
  if p.fn == q.fn && p.depth == q.depth then
    (src.fn? p.fn).map fun f =>
      { f, outer := p.path.take p.depth, first := p.path.drop p.depth, second := q.path.drop q.depth,
        withheld := p.withheld }
  else none

/-! ## Offsets that are one value -/

/-- What a numbering of values has so far: the number, if one, of each value of
the state read now, and what makes each numbered value the one it is, by its
number. That speaks of other values by their numbers, so it stays as short as
what is written. -/
structure Numbering where
  known : List (String × Option Nat) := []
  made : List (List String) := []

/-- The number of the values that `made` describes: the one it has, or the
next. -/
def numberOf (made : List String) : StateM Numbering (Option Nat) :=
  modifyGet fun s =>
    match s.made.idxOf? made with
    | some n => (some n, s)
    | none => (some s.made.length, { s with made := s.made ++ [made] })

/-- The number of a value of a state, which each value of another member that is
one with it has too, with no proof [STATE-3]: a literal, one row's result at
numbered operands, in either order where the row takes them so, the read of a
version the launch has along a numbered path, a value the launch has (`shared`),
or the value of a join whose every remaining input passes one. A value that each member has
its own of, as a binder and what any other join gives are, has none, nor has one
made of such a value. A version has the number of what it holds, where it is
written whole. The launch may have two
results of one row at two literals that are equal, so what a value is made of
comes before the launch's name for it. Each value is gone through once, however
many others it is an operand of. -/
def valueNumber {σ : StateSetting} (shared : String → Bool) (here : State σ) :
    Nat → String → StateM Numbering (Option Nat)
  | 0, _ => pure none
  | fuel + 1, x => do
    let x := here.canon x
    if let some known := (← get).known.lookup x then return known
    let given : StateM Numbering (Option Nat) := if shared x then numberOf ["launch", x] else pure none
    let kind : Option NodeKind := (here.node? x).map fun n => n.kind
    let found ← match kind with
      | some (.val (.lit (.int bits signed n))) =>
        numberOf ["literal", toString bits, toString signed, toString n]
      | some (.val (.row r args)) => do
        let ks ← args.mapM (valueNumber shared here fuel)
        match ks.mapM id with
        | some ns =>
          let ns := if σ.commutes r then ns.mergeSort fun a b => decide (a ≤ b) else ns
          numberOf ("row" :: r :: ns.map toString)
        | none => given
      | some (.val (.read ver path)) => do
        let step : SStep → StateM Numbering (Option (List String)) := fun
          | .field f => pure (some ["field", f])
          | .payload v f => pure (some ["payload", v, f])
          | .index i => do
            let k ← valueNumber shared here fuel i
            return k.map fun n => ["index", toString n]
        let steps ← path.mapM step
        match steps.mapM id with
        | some ks =>
          if shared ver then numberOf ("read" :: ver :: ks.flatten)
          else if path.isEmpty then valueNumber shared here fuel ver
          else given
        | none => given
      | some (.ver (.value y)) | some (.ver (.write _ [] (.value y))) => valueNumber shared here fuel y
      | some (.ver (.joined j inputs)) => do
        let remaining := ((here.joins.find? (·.2.1 == j)).map (·.2.2)).getD (List.range inputs.length)
        match (← (remaining.filterMap (inputs[·]?)).mapM (valueNumber shared here fuel)).eraseDups with
        | [k] => pure k
        | _ => pure none
      | some (.ver _) => if shared x then numberOf ["read", x] else pure none
      | _ => given
    modify fun s => { s with known := (x, found) :: s.known }
    return found

/-- What the launch gives the member a place is of (`SitePair.shares`), and
the states of that member's points; none for a place whose offsets are all
literals, which are read in no state. -/
def SitePlace.states {src : Source} (R : SoloReader src) (p : SitePlace) :
    Option ((String → Bool) × List (SPt × State (siteStateSetting src))) := do
  guard (p.offsets.any (· matches .value .. | .captured ..))
  let r ← R p.key
  return (SitePair.shares (← r.launch.get), r.states.get)

/-- What `f` says of the value of an offset of a place, in the state the
offset is evaluated in, of `states` (`SitePlace.states`). -/
def SiteOffset.valueWith {A : Type} {σ : StateSetting} (states : Option ((String → Bool) × List (SPt × State σ)))
    (p : SitePlace) (f : (String → Bool) → State σ → Nat → String → A) (o : SiteOffset) : Option A := do
  let (shared, states) ← states
  let at_ ← match o with
    | .value _ q | .captured _ q _ => some q
    | .lit _ | .header .. => none
  let here ← states.lookup { fn := p.fn, pos := at_ }
  return f shared here (here.nodes.length + 1) (← o.value? p.fn states)

/-- The number of each offset of a place (`valueNumber`), each in the state it is
evaluated in. -/
def SitePlace.numbers {src : Source} (R : SoloReader src) (p : SitePlace) :
    StateM Numbering (List (Option Nat)) :=
  let states := p.states R
  p.offsets.mapM fun
    | .lit n => numberOf ["literal", toString 64, toString false, toString (n : Int)]
    | .header loop holder root i => numberOf ["header", toString loop, holder, reprStr root, toString i]
    | o => do
      modify fun s => { s with known := [] }
      (o.valueWith states p valueNumber).getD (pure none)

/-- The steps a place has below its current target. -/
def SitePlace.suffix (p : SitePlace) : List (StepR String) := (p.current.map (·.steps)).getD []

/-- Whether a place goes through a range. -/
def SitePlace.ranged (p : SitePlace) : Bool := (p.place.steps ++ p.suffix).any selectsRun

/-- Match each numbered offset of the second place to the same value in the
first. Prefer the corresponding position. A transparent prefix consumes the
same number of offsets on both sides, so even when nested ranges repeat an
endpoint, their corresponding steps then have identical symbols [OWN-7].
Other matches can still share a term in the separation queries. -/
def sameOffsets {src : Source} (R : SoloReader src) (p q : SitePlace) : List (Option Nat) :=
  if p.ranged && q.ranged then
    let both : StateM Numbering (List (Option Nat) × List (Option Nat)) := do
      let ps ← p.numbers R
      return (ps, ← q.numbers R)
    let (ps, qs) := Id.run (StateT.run' both {})
    qs.zipIdx.map fun (k, i) => k.bind fun n =>
      if ps[i]? == some (some n) then some i else ps.findIdx? (· == some n)
  else []

/-- A state with each offset of a place named (`SitePair.offsetName`), or none
where one has no value, or where a captured one's is none the launch's state
has. `names` gives the name in the state of a value that `states` have at the
points of the place's member. A literal needs no name. -/
def nameOffsets {σ : StateSetting} (u64 : σ.Ty) (launch : State σ) (names : String → Option String) (second : Bool)
    (states : List (SPt × State σ)) (p : SitePlace) (st : State σ) : Option (State σ) :=
  p.offsets.zipIdx.foldlM (init := st) fun st (o, i) =>
    match o with
    | .lit _ => some st
    | .header loop holder root n =>
      let v := s!"%header {loop} {holder} {reprStr root} {n}"
      let st := if st.isVal v then st else st.addValue v .own u64
      some (boundTo st (SitePair.offsetName second i) v)
    | _ => ((o.value? p.fn states).bind names).bind fun v =>
      if (o.isRead || launch.has v) && st.isVal v then some (boundTo st (SitePair.offsetName second i) v) else none

/-- The term of a symbol of one of two places. -/
def offsetTerm (p q : SitePlace) : Sym → Option Term
  | .at n =>
    let second := n % 2 == 1
    ((if second then q else p).offsets[n / 2]?).map fun
      | .lit k => .lit 64 false k
      | _ => .name (SitePair.offsetName second (n / 2))
  | .header .. => none

/-- The relation a question about captured values asks. A question about a
length or a variant is none: this file resolves no place that asks one. One
about two roots is answered by the row (`answered`). -/
def questionRel (p q : SitePlace) : Query String → Option Rel
  | .ne a b => pair .ne a b
  | .lt a b => pair .lt a b
  | .le a b => pair .le a b
  | _ => none
where
  pair (op : Cmp) (a b : Sym) : Option Rel :=
    match offsetTerm p q a, offsetTerm p q b with
    | some s, some t => some (.cmp op s t)
    | _, _ => none

/-- The answer to a question about two places, `holds` judging the relation it
asks: two reference parameters are apart by the row of their function. -/
def answered (src : Source) (p q : SitePlace) (holds : Rel → Bool) : Query String → Bool
  | .apart _ _ => rowSeparates src p q
  | x => (questionRel p q x).any holds

/-- The state both of two accesses are made in, but for the order of two
iterations: each member's own where its access is, with each offset named, and,
under a certificate, what it names (`CertifiedAt.named`). An offset has the value
its member read where it was evaluated, whatever the binding holds since. -/
def pairMerged {src : Source} (R : SoloReader src) (certified : Bool) (p q : SitePlace) :
    Option (SitePair.Merged (siteStateSetting src)) := do
  let s ← sitePairOf src p q
  let first ← R (s.key false)
  let second ← R (s.key true)
  let launch ← first.launch.get
  let m := SitePair.merge launch (fun side => if side then second.resultsOf q.point else first.resultsOf p.point)
    (← first.states.get.lookup p.point) (← second.states.get.lookup q.point)
  let st ← nameOffsets (MT.owned (.int 64 false)) launch.1 (m.names false) false first.states.get p m.state
  let st ← nameOffsets (MT.owned (.int 64 false)) launch.1 (m.names true) true second.states.get q st
  match certified, m.binder, s.first.head? with
  | true, some v, some (.iteration loop) =>
    let l : CertifiedAt := { f := s.f, loop, outer := s.outer, withheld := s.withheld }
    let reads ← R (l.pair.key false)
    let captured ← reads.captured.get
    (l.named reads.prm src captured reads.products.get v st).map ({ m with state := · })
  | _, _, _ => some { m with state := st }

/-- The orders of two iterations the questions about two places are asked in:
the certificate's, the first being the lower, or each. -/
def ordersOf (ask : Option (List Stated)) : List Bool :=
  match ask with
  | some _ => [false]
  | none => [false, true]

/-- The states of two places, one for each order asked. They are formed once for
all the questions about the two, and not at all where none is asked. -/
def pairStates {src : Source} (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace) :
    Thunk (List (Option (State (siteStateSetting src)))) :=
  .mk fun _ =>
    let m := pairMerged R ask.isSome p q
    (ordersOf ask).map fun lower => m.map (·.ordered lower)

/-- The answer to a question about two places where `holds` judges the relation
it asks in each of their states. -/
def answersIn (src : Source) (p q : SitePlace) (states : Thunk (List (Option (State (siteStateSetting src)))))
    (holds : State (siteStateSetting src) → Rel → Bool) : Query String → Bool :=
  answered src p q fun r => states.get.all fun st => st.any (holds · r)

-- spec PAR-1 05ed2fa8ed9332c8
/-- What the one derivation answers to a question OWN-7's judgment asks of two
places of two members, the certificate's relations among the premises where one
is given. -/
def siteAnswers {src : Source} (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace) :
    Query String → Bool :=
  answersIn src p q (pairStates R ask p q) fun st r => siteDerives src st (.entails (ask.getD []) (.rel r))

/-- Whether an access is made by the statement of a run that is its site's own
member, and not by one inside it: nothing the member establishes comes before it,
so its state there is the launch's. -/
def SitePlace.direct (p : SitePlace) : Bool :=
  match p.path.drop p.depth with
  | [.statement _ here] => here == p.here
  | _ => false

/-- Whether no two members make both of two accesses: `holds` judges, in each of
their states, the relation that no state makes true [PAR-1]. Two members that
begin with their accesses make both. -/
def neverBoth (src : Source) (p q : SitePlace) (states : Thunk (List (Option (State (siteStateSetting src)))))
    (holds : State (siteStateSetting src) → Rel → Bool) : Bool :=
  !(p.direct && q.direct) && states.get.all fun st => st.any (holds · falsumRel)

/-- `neverBoth` as the one derivation answers it, the certificate's relations
among the premises where one is given. -/
def siteNever {src : Source} (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace) : Bool :=
  neverBoth src p q (pairStates R ask p q) fun st r => siteDerives src st (.entails (ask.getD []) (.rel r))

/-! ## Separation -/

/-- Arrays and runs select logical slot `i` [TYPE-12]. Their ranges keep
the source's kind even when the same offsets select them [REF-4]. -/
def siteCells : TypeCells String where
  copy := fun _ => false
  dropStatus := fun _ => .unavailable
  fields := fun _ => []
  variants := fun _ => []
  elem := fun t => (siteRangeKind t).map fun _ => "element"
  window := fun _ => false
  subscript := fun _ => directSubscript
  rangeKind := siteRangeKind
  pageSize := fun _ => 0
  segmentExtent := fun _ _ _ => none
  segmented := fun _ => false
  handle := fun _ => false
  primitive := fun t => (siteRangeKind t).isNone
  scalar := fun _ v => v.isInt 64 false
  releaseAction := fun _ => false
  word := "u64"
  size _ := none
  noValue _ := false

/-- The location a view's place names: a path, or what a loop's header says of
a current target. Which of its projections crossed a measure is not said, since
no place of this reading selects one. -/
def SitePlace.loc (p : SitePlace) : Loc String :=
  match p.current with
  | none => .path p.place
  | some t => .cover p.place (0, targetName t.loop t.holder) t.steps false

/-- OWN-7's judgment of two places of two members by answers to its questions,
each side's symbols its own but for the offsets that are one value
(`sameOffsets`). -/
def separatedBy (same : List (Option Nat)) (answers : Query String → Bool) (p q : SitePlace) : Bool :=
  judgeLoc siteCells answers (p.loc.mapSyms (siteSide same false)) (q.loc.mapSyms (siteSide same true)) == .disjoint

/-- The substituted effect row still names the argument [PAR-1]. A
projection used to identify a cell must never separate two declared accesses. -/
def SitePlace.declared (p : SitePlace) : SitePlace :=
  match p.argument with
  | none => p
  | some (q, os) => { p with place := q, offsets := os, argument := none }

/-- Require separation of the declared arguments as well as their selected parts. -/
def declaredApart (apart : SitePlace → SitePlace → Bool) (p q : SitePlace) : Bool :=
  (p.argument.isNone && q.argument.isNone) || apart p.declared q.declared

/-- Whether the one derivation separates two places [OWN-7, PAR-1], or finds
that no two members make both accesses, with the relations of a certificate where
one is given [PAR-3]. The states of the two are formed once for both questions. -/
def siteSeparate {src : Source} (R : SoloReader src) (ask : Option (List Stated)) (p q : SitePlace) : Derived :=
  let states := pairStates R ask p q
  let holds := fun (st : State (siteStateSetting src)) (r : Rel) => siteDerives src st (.entails (ask.getD []) (.rel r))
  let apart := fun (x y : SitePlace) => separatedBy (sameOffsets R x y) (answersIn src x y states holds) x y
  if (apart p q && declaredApart apart p q) || neverBoth src p q states holds then
    .proved
  else .unproved

/-- The same by the basis alone [DER-3], which [PAR-3] asks of a certificate's
pairs without its relations. -/
def siteBasis {src : Source} (R : SoloReader src) (p q : SitePlace) : Bool :=
  let states := pairStates R (some []) p q
  let holds := fun (st : State (siteStateSetting src)) (r : Rel) => basisDecides st (.rel r)
  let apart := fun (x y : SitePlace) => separatedBy (sameOffsets R x y) (answersIn src x y states holds) x y
  (apart p q && declaredApart apart p q) || neverBoth src p q states holds

/-! ## Certificates -/

namespace CertifiedAt

variable (l : CertifiedAt) (prm : RowParams) (src : Source)

/-- The state the certificate's steps are judged in: the loop's after its
endpoints, at two iterations where each begins, with its binder in the range, the
first the lower, with what the certificate
names (`named`) [PAR-3, PRF-1]. -/
def stateWith (r : SoloReads src) : Option (State (siteStateSetting src)) := do
  let launch ← r.launch.get
  let (binder, _) ← launch.2
  let begins ← l.begins prm src r.states.get
  let results := resultsAt r.states.get { fn := l.f.name, pos := l.loop, phase := 2 }
  let captured ← r.captured.get
  l.named prm src captured r.products.get binder ((SitePair.merge launch (fun _ => results) begins begins).ordered false)

def state : Option (State (siteStateSetting src)) :=
  l.stateWith prm src ((l.pair.key false).of prm src l.f)

/-- What the certificate's place gives its steps: the bindings live at the
loop and its two names, of the binder's type, and the range clauses a step may
name there. -/
def scope : Scope (siteStateSetting src).toRelSetting :=
  let tys := siteBindings src l.f prm
  let live : List (String × MT) := (scopeAt l.f l.loop).filterMap fun (x, r) => (tys.lookup r).map (x, ·)
  let named : List (String × MT) := match l.names, tys.lookup (hiddenName "lower" l.loop) with
    | some (a, b), some t => [(a, t), (b, t)]
    | _, _ => []
  { ctx := { live := named ++ live, pending := pendingAt l.f l.loop }
    requires := (((siteStateParams src prm).entry l.f).map (·.contract.requires)).getD []
    headers := (enclosing l.loop).flatMap fun q => (siteHeaderInvariants prm src l.f q).filterMap id }

/-- What part L10 reads at a certificate of a source: the products of `state`,
one value two names of it read, the declarations of the first value's type
and the instances of range facts held at their captured versions. -/
def settingWith (r : SoloReads src) : CertSetting (siteStateSetting src).toRelSetting
    (stateDerivation (siteStateSetting src) (siteDerives src)) where
  basis := fun st s => basisDecides st s
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => [false, true].flatMap fun second => r.products.get.zipIdx.filterMap fun ((_, args), i) =>
    match args.map (fun (x, isBinder) => Term.name (if isBinder then sideTag second ++ x else x)) with
    | [x, y] => some (x, y, .name (productName second i))
    | _ => none
  same := fun (st : State (siteStateSetting src)) s t => sameValue st s t
  declared := (SiteTypes.read src).declared
  held := fun (st : State (siteStateSetting src)) fact vals =>
    match fact with
    | .range c => do
      let (_, id) ← (l.ranges prm src).find? (·.1.name == c.name)
      let (c, xs) ← heldRange st c.name id
      match (Stated.range c).substMany (xs.map fun x => (x, .name (heldName x))) with
      | .range c => (NamedFact.range c).instanceAt? vals
      | .rel _ => none
    | .typeRange binder c => do
      let v :: args := vals | none
      let t ← typeOf (siteStateSetting src).toRelSetting ((l.scope prm src).ctx.rootTy .localInvariant []) v
      let candidates ← r.captured.get
      candidates.findSome? fun h => h.instanceOf st t binder c v args
    | .typeRel .. => none

def setting := l.settingWith prm src ((l.pair.key false).of prm src l.f)

/-- An inactive invariant of a concrete type states nothing [REL-3].
Determine this after formation, so both lookups and arity still apply.
This does not change whether the enclosing function is judged as written. -/
def inactiveStep (d : SiteTypes) (sc : Scope (siteStateSetting src).toRelSetting) (s : FormedStep) : Bool :=
  match s.named with
  | some (fact, v :: _) =>
    (typeOf (siteStateSetting src).toRelSetting (sc.ctx.rootTy .localInvariant []) v).any fun t =>
      match fact with
      | .typeRel n b r => d.inactive t (.rel n b r)
      | .typeRange b c => d.inactive t (.range b c)
      | .range _ => false
  | _ => false

/-- The judgment of the certificate's steps, where its state forms. -/
def judge (R : SoloReader src := memberReads prm src) : Option StepJudge := do
  let r ← R (l.pair.key false)
  let st ← l.stateWith prm src r
  let sc := l.scope prm src
  let d := SiteTypes.read src
  let j := StepJudge.at (l.settingWith prm src r) sc st
  let form := fun steps => (j.form steps).map fun ss => ss.filter fun s => !inactiveStep src d sc s
  return { j with form }

end CertifiedAt

/-- A certificate's steps judged to form and state nothing, for a loop that is
not among the source's. -/
def noSteps : StepJudge where
  form := fun _ => .ok []
  derive := fun _ => .ok []

/-- The certified loops of a source, each outside any site. -/
def certifiedOf (src : Source) : List CertifiedAt :=
  src.fns.flatMap fun f => (fnPositions f).filterMap fun p =>
    let l : CertifiedAt := { f, loop := p }
    if l.clause.isSome then some l else none

/-! ## The judges -/

/-- What the judgment reads of a source for its members, those whose
obligations are not proved listed (`unproved`), and its certified loops.
Overlap comes from `siteSeparate`, whose questions the one derivation answers;
a certificate's from the same with its relations, and its basis from the basis
alone. A row accumulates where the operation table gives it an identity at the
type its key names, whatever the cell's number. What a callee does with the
referent of a reference parameter is read from its body (`bodyUses`). A boundary
node counts as reaching a one-word cell. A write of a place that is not
resolved, or whose type is not known, may reach a shared handle [PAR-1]. -/
def siteJudges (prm : RowParams) (src : Source) (unproved : List (Member SitePlace)) (loops : List CertifiedAt)
    (R : SoloReader src := memberReads prm src) : Judges SitePlace where
  separate := siteSeparate R none
  obligations := fun m => if unproved.contains m then .unproved else .proved
  separateWith := fun rels => siteSeparate R (some rels)
  steps := fun l => ((loops.find? (·.location == l.location)).bind (·.judge prm src R)).getD noSteps
  basis := siteBasis R
  identity := fun _ => rowHasIdentity
  body := bodyUses prm src
  callees := src.fns.flatMap fun f => f.refParams.map (f.name, ·)
  next := fun _ => []
  oneWord := fun _ => true
  nodes := []
  holdsHandle := fun
    | some p => p.mayHold
    | none => true

/-- The judges of a list of members, those whose obligations are not proved
listed as unproved. -/
def judgesOf (prm : RowParams) (src : Source) (ms : List (Member SitePlace × Bool)) (loops : List CertifiedAt := []) :
    Judges SitePlace :=
  siteJudges prm src ((ms.filter fun x => !x.2).map (·.1)) loops

/-- The members that the accesses of some views are of. -/
def viewKeys (ms : List (Member SitePlace)) : List SoloKey :=
  (ms.flatMap fun m => m.accesses.filterMap fun a => a.place.map (·.key)).eraseDups

/-- `judgesOf`, evaluated with what is read of each member formed once and not for
every two accesses. -/
def judgesOfTable (prm : RowParams) (src : Source) (ms : List (Member SitePlace × Bool))
    (loops : List CertifiedAt := []) : Judges SitePlace :=
  let table := readTable prm src (loops.map (·.pair.key false) ++ viewKeys (ms.map (·.1)))
  siteJudges prm src ((ms.filter fun x => !x.2).map (·.1)) loops (table.look prm src)

@[csimp] theorem judgesOf_eq_table : @judgesOf = @judgesOfTable := by
  funext prm src ms loops
  unfold judgesOf judgesOfTable
  dsimp only
  rw [ReadTable.look_readTable]

/-- How the members `ms` accumulate the places of the shape `s` [PAR-4], read with it as
their only cell: by the row or the constant `Judges.cellAcc` finds. Where it is
a constant, no member touches the cell otherwise than by assigning it: a member's
copy of such a cell holds nothing before the member marks it, so a read of it,
even one whose value nothing uses, would find none. -/
def cellHow (prm : RowParams) (src : Source) (serves : Serves) (ms : List MemberCtx) (s : CellShape) : Option CellBy :=
  let ms := ms.map (·.withCells [s])
  let uses := ms.flatMap fun c => c.view.accesses.map (·.use)
  match (siteJudges prm src [] []).cellAcc serves uses 0 with
  | some (.op key) =>
    (ms.head?.bind (·.cellType 0)).bind fun t => (Op.all.find? fun o => (CellBy.op o t).key == key).map (.op · t)
  | some (.mark _) =>
    let onlyMarks := uses.all fun
      | .markWrite .. => true
      | u => u.cell?.isNone
    match ms.flatMap (·.marksOf s) with
    | v :: vs => if onlyMarks && vs.all (· == v) then some (.mark v) else none
    | [] => none
  | none => none

/-- Whether two members of a site may both reach one place of the shape `s`, one
of them by a write: some two accesses of places that meet it are not separated.
The iterations of a loop are two of one member. -/
def contended (prm : RowParams) (src : Source) (serves : Serves) (ms : List MemberCtx) (s : CellShape) : Bool :=
  let reach := ms.map fun c => (c.accesses.filterMap fun a =>
    a.place.bind fun q => if !a.own && s.meets q.shape then some (a.use.writes, q) else none).eraseDups
  let table := readTable prm src (reach.flatMap fun xs => xs.map fun x => x.2.key)
  let clash := fun (as bs : List (Bool × SitePlace)) => as.any fun (w, p) => bs.any fun (w', q) =>
    (w || w') && siteSeparate (table.look prm src) none p q != .proved
  reach.zipIdx.any fun (as, i) => reach.zipIdx.any fun (bs, j) => (serves != .statements || i != j) && clash as bs

/-- The union of bounds on the free coordinates of potentially shared
writes. A write proved separate from all other members can stay ordinary,
but it still goes through the same membership and pair checks as a read.
A whole argument, a prefix or an unknown bound keeps the whole family.
No proof that assumes different iterations is used to exclude a key. -/
def sharedKeys (prm : RowParams) (src : Source) (serves : Serves) (ms : List MemberCtx)
    (s : CellShape) : Option (List KeyRegion) := do
  guard (s.steps.contains .any)
  let reach := ms.map fun c => (c.accesses.filterMap fun a =>
    a.place.bind fun q => if !a.own && s.meets q.shape then some (a.use.writes, q) else none).eraseDups
  -- A single access has no other use to exclude. Keep an unrestricted
  -- accumulation whenever the complete flow already validates it.
  guard (reach.flatten.length > 1)
  guard (cellHow prm src serves ms s).isNone
  let writes := (ms.zip reach).zipIdx.flatMap fun ((c, accesses), i) =>
    accesses.filterMap fun (write, q) => if write then some (i, c, q) else none
  -- The final contention check already compares a lone target.
  let table := readTable prm src (reach.flatMap fun xs => xs.map fun x => x.2.key)
  let targets := writes.filterMap fun (i, c, q) =>
    if writes.length == 1 || reach.zipIdx.any (fun (others, j) =>
        (serves != .statements || i != j) && others.any fun (_, r) => siteSeparate (table.look prm src) none q r != .proved)
    then some (c, q) else none
  guard (!targets.isEmpty)
  let regions ← targets.mapM fun (c, q) => do
    guard (s.covers q.shape && q.argument.isNone)
    keyBounds c.bound s.steps q.offsets
  return regions.eraseDups

/-- Candidate cells the members `ms` accumulate [PAR-4]: of the places outside them
that they assign or pass to a function, those they accumulate in one way
(`cellHow`), shapes that meet taken as one. Each is judged by itself, so what
bars one leaves the others. A shape that is no whole binding is a cell only where
two members may reach one place of it (`contended`): elsewhere the accesses are
separate and need no copies. -/
def eligibleCells (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (serves : Serves)
    (ms : List SoloMember) : List SiteCell :=
  let members := ms.map fun m => MemberCtx.of prm src f outer m
  let shapes := CellShape.joined (members.flatMap (·.candidates))
  let refined := shapes.map fun s => { s with keys := sharedKeys prm src serves members s }
  refined.filterMap fun s =>
    (cellHow prm src serves members s).bind fun how =>
      if s.isBinding || contended prm src serves members s then
        how.family?.map fun family => { shape := s, how, family }
      else none

/-- On distinct reference roots, use the enclosing row's separation
[EFF-5]. Only the fields before the first subscript can occur in a
covering row entry, so the actual index values are immaterial. On one
root the shapes have already been separated by `CellShape.joined`. -/
def cellRootsApart (src : Source) (fn : String) (s t : CellShape) : Bool :=
  match s.root, t.root with
  | .refParam x, .refParam y =>
    let place := fun (a : CellShape) => MemberCtx.projectArgument { place := ⟨a.root, []⟩, fn } a.steps
    x == y || rowSeparates src (place s) (place t)
  | _, _ => true

/-- Drop both cells of a pair whose two parameters might alias. Ordinary
accesses to their places still have to pass the overlap judgment. -/
def cellsOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (serves : Serves)
    (ms : List SoloMember) : List SiteCell :=
  let cells := eligibleCells prm src f outer serves ms
  cells.filter fun a => cells.all fun b => cellRootsApart src f.name a.shape b.shape

/-- The views of the members `ms` of one site, each with whether its obligations
are proved, the cells they accumulate told as such; none when one of them has no
view. -/
def membersOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (serves : Serves)
    (ms : List SoloMember) (within : List (List SoloMember) := []) : Option (List (Member SitePlace × Bool)) :=
  ms.mapM fun m => memberOf prm src f outer m ((cellsOf prm src f outer serves ms).map (·.shape)) within

/-! ## What a certificate's reading leaves out -/

/-- Whether a row's result that bears on the comparison of a place is one of
which this reading does not have all the operation table says (`results`,
#2190), in the state `here` where the access is made. A value bears
on it where it is one of the values `offsets`, where a fact names it, since facts
that contradict each other separate any two places [DER-1], or where the result
of a row that bears on it has it as its operand. The facts of a value's type do
not count: every value has them, and they contradict nothing by themselves. -/
def resultsLeft {σ : StateSetting} (results : SitePair.Results) (here : State σ) (offsets : List String) : Bool :=
  let step := fun (xs : List String) => here.nodes.flatMap fun n =>
    match n.kind with
    | .val (.row _ args) => if xs.contains n.name then args.map here.canon else []
    -- A subscript in a branch condition can depend on a fill through
    -- the version of the array binding, even with a literal offset.
    | .val (.read ver _) => if xs.contains n.name then [ver] else []
    | .ver (.value v) => if xs.contains n.name then [here.canon v] else []
    | _ => []
  let rec closure : Nat → List String → List String
    | 0, xs => xs
    | n + 1, xs =>
      let ys := (xs ++ step xs).eraseDups
      if ys.length == xs.length then xs else closure n ys
  let named := (here.facts.filter (·.source != .type)).flatMap (·.stated.names)
  let related := closure here.nodes.length ((offsets ++ named).map here.canon).eraseDups
  results.any fun (n, _, all) => !all && related.contains n

/-- Whether the reading of two places of two iterations that it leaves
overlapping is not all the draft has to compare them with: two parameters the
row does not separate, a state or a value that is not formed, or a row's result
of which something is left out (`resultsLeft`). -/
def pairPartial {src : Source} (R : SoloReader src) (p q : SitePlace) : Bool :=
  ([p, q].any fun x => x.current.isSome || x.offsets.any (· matches .header ..)) ||
    p.place.root != q.place.root || !(pairMerged R true p q).any (fun m => (m.ordered false).WellFormed) ||
    [p, q].any fun x => (R x.key).any fun r =>
      (r.states.get.lookup x.point).any fun here =>
        resultsLeft (r.resultsOf x.point) here (x.offsets.filterMap (·.value? x.fn r.states.get))

namespace CertifiedAt

variable (l : CertifiedAt) (prm : RowParams) (src : Source)

/-- What the reading of its iteration's accesses takes. -/
def ctx : MemberCtx :=
  let cells := cellsOf prm src l.f l.outer .certificate [.iteration l.loop]
  .of prm src l.f l.outer (.iteration l.loop) (cells.map (·.shape)) (withheld := l.withheld)

/-- The certified loop as the judgment reads it. An iteration that binds a
reference variable of the code around it has no view (`memberOf`). -/
def view : Option (CertifiedLoop SitePlace) := do
  let steps ← l.steps
  if (l.ctx prm src).bindsReference then none
  else return { iteration := (l.ctx prm src).view, steps, location := l.location }

/-- The certified loop with what its iteration withholds: what rests on an
obligation the iteration does not derive by itself [PAR-1]. -/
def alone : CertifiedAt :=
  { l with withheld := (SoloMember.iteration l.loop).withheld src l.f.name (soloCode prm src l.f l.path) }

/-- Points whose states can contribute to the certificate. Entering an
outer member can skip preceding statements. The header uses no back edge
and an invariant after the loop cannot contribute to its entry. -/
def beforeHeader {σ : StateSetting} (c : SrcCode σ) : List SPt :=
  let header : SPt := { fn := l.f.name, pos := l.loop, tag := "header" }
  c.order.reverse.foldl (init := [header]) fun seen p =>
    if seen.contains p then (SymCode.into c p).incoming ++ seen else seen

/-- A local invariant that did not read has no point in the code. Check
whether its edge leads to the header, including the edge into the function. -/
def passedBefore (before : List SPt) : List Passed :=
  let (entry, start) := entryWith l.f
  (if before.contains (SPt.of entry) then start else []) ++
    ((fnEdges prm (siteStateParams src prm) src l.f).2.flatMap fun e =>
      if before.contains (SPt.of e.src) && before.contains (SPt.of e.dst) then e.passed else [])

/-- What of the source this reading does not follow that the draft's state of two
iterations may hold a fact of:

- a point of the iteration that is not followed (`SoloMember.gaps`), an operation
  whose domain nothing reads, or a run of elements whose ends the iteration does
  not derive to lie in their base, whose reference no value can stand for;
- an invariant that does not read, or one reaching the header that is
  not derived even in source order. A local proof that fails only because
  the outer member is judged alone gives no fact and is no obligation;
- a local invariant inside it that is not derived and has a step naming a
  range fact or a type's invariant.

An invariant inside the iteration that is read and that the iteration does not
derive is no fact of the draft's state either [PAR-1]. -/
def unfollowed : List String :=
  let m := SoloMember.iteration l.loop
  let c := withheldCode prm src l.f l.path l.withheld
  let derives := siteDerivationFor src c
  let states := statesOf c derives
  let mine := m.holds l.f.name
  let order := siteSym prm src l.f
  let ordered := Thunk.mk fun _ => statesOf order (siteDerivationFor src order)
  let before := Thunk.mk fun _ => l.beforeHeader c
  let passed := Thunk.mk fun _ => l.passedBefore prm src before.get
  let unreadRows := (rowRejections (siteStateParams src prm) c derives).filter fun x => mine x.point &&
    match x.fault with
    | .operation _ | .obligation _ => false
    | _ => true
  let written := (fnPositions l.f).filterMap fun p => (stmtAt l.f.body p).bind fun s =>
    if s.stmt.prod == "invariant_stmt" then some (p, localRead prm src l.f p) else none
  let headers := (fnPositions l.f).filter fun q => q != l.loop && !(siteHeaderInvariants prm src l.f q).isEmpty
  let inside := fun (p : SPos) => m.region.isPrefixOf p
  let refused := fun (c : SrcCode (siteStateSetting src)) (states : List (SPt × State (siteStateSetting src)))
      (p : SPos) => c.table.any fun (at_, i) =>
    match i with
    | .invariant q acts inv site => site == s!"invariant {p}" && (inside p || before.get.contains at_) &&
        !((states.lookup q).any fun st => (owedAtInvariant inv).all (siteDerivationFor src c (st.applyAll acts)))
    | _ => false
  let named := fun (i : LocalInvariant) => (i.certificate.getD []).any fun
    | .named .. => true
    | _ => false
  let after := fun (st : Option (State (siteStateSetting src))) (acts : List (Act (siteStateSetting src))) =>
    st.map (·.applyAll acts)
  let failed := if headers.all inside then [] else
    order.table.filterMap fun (p, i) =>
      match i with
      | .header e acts h =>
        let nexts := ((order.nexts.lookup p).getD []).map fun (q, acts) => after (ordered.get.lookup q) acts
        if inside p.pos || p.pos == l.loop || h.invariants.isEmpty || !before.get.contains p then none
        else if (after (ordered.get.lookup e) acts).any fun st =>
          nexts.all (·.isSome) && (headerRejection derives h st (nexts.filterMap id)).isNone then none
        else some s!"an invariant of the header at {p.pos}"
      | _ => none
  m.gaps prm src l.f c states ++ l.withheld.unread.map (s!"an unread row at {·}") ++
    unreadRows.map (fun x => s!"an operation at {x.point.pos}") ++
    ((rangeRejections c derives).filter fun x => mine x.point).map (fun x => s!"a run of elements at {x.point.pos}") ++
    (headers.filter fun q => (siteHeaderInvariants prm src l.f q).any (·.isNone) &&
      (inside q || before.get.contains { fn := l.f.name, pos := q, tag := "header" })).map
      (s!"an invariant of the header at {·}") ++
    failed ++
    (written.filter fun (p, i) => match i with
      | none => inside p || passed.get.contains (.invariant p)
      | some i => if inside p then named i && refused c states p else refused order ordered.get p).map
      (s!"an invariant at {·.1}")

/-- Only an unread first type or missing declaration reading leaves
the type lookup open. A known type with no declaration is a lookup miss. -/
def namesType (steps : List ProofUse) : Bool :=
  let d := SiteTypes.read src
  let sc := l.scope prm src
  steps.any fun
    | .named _ (v :: _) =>
      d.table.isNone || !(typeOf (siteStateSetting src).toRelSetting
        (sc.ctx.rootTy .localInvariant []) v).any MT.reads
    | _ => false

/-- Whether an assignment of the loop's body may accumulate the place `w`
[PAR-4]: some of the body writes it, and none of them writes the binder, whose
value each iteration has its own of and which no old value gives. A call's
write is no assignment of the body, and [PAR-3] counts none. -/
def mayAccumulate (w : SitePlace) : Bool :=
  let c := l.ctx prm src
  let binder := (c.stmt? l.loop).bind fun s => (bindsIn s 0).head?.map (binderName · (l.loop ++ [0]))
  let written := (c.member.positions l.f).filterMap fun p =>
    match c.stmt? p with
    | some (.node "set_stmt" (_ :: t :: _ :: e :: _)) =>
      if (c.placesAt p t).any fun q => (q.map fun x => (c.name p x).storage) == some w.storage then some (p, e) else none
    | _ => none
  !written.isEmpty && written.all fun (p, e) =>
    match e with
    | .node _ [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]] => (scopeAt l.f p).lookup x.text != binder
    | _ => true

/-- Whether something the draft judges a certificate by is left out where it
could change the verdict: a step lacks a type reading (`namesType`), or of
two accesses that the reading leaves overlapping, without the steps where there
are any, the pair may accumulate one cell in a form not yet read (#2152) or was compared in part
(`pairPartial`). -/
def leavesOut (v : CertifiedLoop SitePlace) (R : SoloReader src := memberReads prm src) : Bool :=
  let J := siteJudges prm src [] [l] R
  let separated := fun p q => if v.steps.isEmpty then J.separateWith [] p q == .proved else J.basis p q
  let accesses := (l.ctx prm src).accesses.filter (!·.own)
  l.namesType prm src v.steps || accesses.any fun a => accesses.any fun b =>
    (a.use.writes || b.use.writes) && !accumulatingPair (J.accOf .certificate [v.iteration]) a.use b.use &&
      match a.place, b.place with
      | some p, some q => !separated p q &&
          (([(a, p), (b, q)].filter (·.1.use.writes)).all (fun x => l.mayAccumulate prm src x.2) ||
            pairPartial R p q)
      | _, _ => true

end CertifiedAt

/-- Each certified loop of a source is the one at its place: its steps are those
of the certificate the statement there writes [PAR-3]. -/
theorem certifiedOf_written {prm : RowParams} {src : Source} {l : CertifiedAt} (h : l ∈ certifiedOf src)
    {v : CertifiedLoop SitePlace} (view : l.view prm src = some v) :
    l.f ∈ src.fns ∧ v.location = l.location ∧ ∃ s0, (l.loop, s0) ∈ statementsOf l.f ∧
      ∃ c, RelRead.separation s0.stmt = some c ∧ v.steps = c.steps := by
  obtain ⟨steps, read, view⟩ := Option.bind_eq_some_iff.mp view
  split at view
  · cases view
  have view : some ({ iteration := (l.ctx prm src).view, steps, location := l.location } : CertifiedLoop SitePlace) =
    some v := view
  cases view
  obtain ⟨c, written, same⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨s0, stands, reads⟩ := Option.bind_eq_some_iff.mp written
  unfold certifiedOf at h
  obtain ⟨f, mem, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, here, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · cases h
    refine ⟨mem, rfl, s0, ?_, c, reads, same.symm⟩
    unfold statementsOf
    exact List.mem_filterMap.2 ⟨p, here, by rw [stands]; rfl⟩
  · cases h

/-- What this reading says of a certificate. It judges one whether or not the
iteration proves its other obligations, with what rests on one it does not prove
withheld (`CertifiedAt.alone`), since [PAR-3] asks for disjointness alone. It
gives no verdict where it does not form what [PAR-3] judges, so that a rejection it
gives is one the draft gives:

- a loop whose view or state it does not form, or an access of it that this file
  resolves to no place;
- a part of the source it does not follow that may give the draft a fact
  (`CertifiedAt.unfollowed`);
- a step whose first argument has no type reading;
- two accesses left overlapping that may accumulate one cell in a form not yet read (#2152), or whose
  comparison is not formed or lacks something the operation table says of a row's
  result (`pairPartial`, #2190);
- two accesses left overlapping of which one is to a place whose target, or an
  offset of it, a loop's header gave a variable: of either this reading knows only
  that it is one for the round (`pairPartial`, #2209).

An unread certificate must prevent acceptance without a [PAR-3] rejection.
#2175 must list the source's sites and certificates and report unread forms.
#2173 must require the unread list to be empty, since `Accepts.certificates`
checks only listed certificates (see #2081 and
`research/investigations/spec-redesign/S5-PREMISES/2108.md`). -/
inductive CertificateVerdict where
  | unread
  | holds
  | rejected (r : PermissionRejection)
  deriving DecidableEq, Repr

/-- The verdict on one certified loop [PAR-3], with a table of what is read of the
members of its view. -/
def CertifiedAt.verdictBy (l : CertifiedAt) (prm : RowParams) (src : Source)
    (table : List SoloKey → ReadTable src) : CertificateVerdict :=
  let l := l.alone prm src
  match l.view prm src with
  | some v =>
    let t := table (l.pair.key false :: viewKeys [v.iteration])
    if (l.judge prm src (t.look prm src)).isNone || v.iteration.accesses.any (·.place.isNone) ||
        !(l.unfollowed prm src).isEmpty ||
        l.leavesOut prm src v (t.look prm src) then
      .unread
    else
      match (siteJudges prm src [] [l] (t.look prm src)).certificate v with
      | none => .holds
      | some r => .rejected r
  | none => .unread

/-- The verdict on one certified loop [PAR-3]. -/
def CertifiedAt.verdict (l : CertifiedAt) (prm : RowParams) (src : Source) : CertificateVerdict :=
  l.verdictBy prm src fun _ => []

/-- `verdict`, evaluated with what is read of the iteration formed once. -/
def CertifiedAt.verdictTable (l : CertifiedAt) (prm : RowParams) (src : Source) : CertificateVerdict :=
  l.verdictBy prm src (readTable prm src)

@[csimp] theorem CertifiedAt.verdict_eq_table : @CertifiedAt.verdict = @CertifiedAt.verdictTable := by
  funext l prm src
  unfold CertifiedAt.verdict CertifiedAt.verdictTable CertifiedAt.verdictBy
  have empty : ReadTable.look prm src [] = memberReads prm src := rfl
  simp only [ReadTable.look_readTable, empty]

end Kernel
