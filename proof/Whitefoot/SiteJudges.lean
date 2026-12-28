import Whitefoot.SiteReading
import Whitefoot.SideSymbols
import Whitefoot.Permission
import Whitefoot.RelRead

/-!
# What the judges of a source's overlap sites answer (PAR-1 to PAR-3)

[PAR-1] asks whether two places of two members are disjoint wherever both
accesses are made, from what holds at the launch and what each member
establishes by itself up to its access. This file forms the state that says so
(`SitePair.state`) and answers from it, by the one derivation, the questions
OWN-7's judgment asks (`siteAnswers`).

The state is the launch's, with the integer values each of the two members has
where it evaluates an offset, and the facts it has there, added under names of
the member's own side: the two members may give one name two values. What the
operation table says of a row's result is added with them (`resultRels`). A value the
launch has keeps its name on both sides. A fact enters with no condition and
only where every value it reads is there, so what enters holds of both members
at once; what does not enter only leaves more places overlapping (#2148). The
iterations of a loop have two values of its binder, one below the other. Which
of the two is lower a certificate says, by its names' order [PAR-3]; without one
each order is asked, and the answer is yes when both give it [PAR-2].

Steps below two ranges are compared only where the ranges are one [OWN-7], that
is where their ends are values that [STATE-3] makes one with no proof. Each
value gets a number for that (`valueKind`), and corresponding offsets with the
same number share a symbol (`sameOffsets`).

`separate` is OWN-7's `judgeLoc` with these answers, so that the premise of
part L12's race statement that says so (`SeparatesAsOwn7`) holds of it by its
definition, for every source.

A certificate's steps are judged by part L10's `StepJudge.at` in the same
state of its loop, where its two names read the two binders. It holds besides
the products of a shared value and the binder that the loop's body forms, at
each of the two iterations [PRF-1].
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

/-- A binding of the launch's own that names a value for the derivation. -/
def boundTo {σ : StateSetting} (st : State σ) (name v : String) : State σ :=
  st.declare name name v (name ++ " version")

/-- A state with what a member has at one of its points: each integer value the
launch does not have, a row's result with its operands where those are there,
and each unconditioned relation whose reads are all there and which the launch
does not have. `shared` says which names are the launch's. -/
def addSide {σ : StateSetting} (shared : String → Bool) (tag : String) (st here : State σ) : State σ :=
  let named := fun (x : String) => let x := here.canon x; if shared x then x else tag ++ x
  let st := here.nodes.reverse.foldl (init := st) fun st n =>
    if shared n.name || (σ.range n.ty).isNone then st
    else
      match n.kind with
      | .val (.lit v) => st.addValue (tag ++ n.name) (.lit v) n.ty
      | .val (.row r args) =>
        let args := args.map named
        st.addValue (tag ++ n.name) (if args.all st.isVal then .row r args else .own) n.ty
      | .val _ => st.addValue (tag ++ n.name) .own n.ty
      | .ver _ => st
  here.facts.foldl (init := st) fun st f =>
    match f.stated with
    | .rel r =>
      let names := r.names
      if f.plain && names.all fun x => st.isVal (named x) then
        if names.all shared && st.facts.any (·.id == f.id) then st
        else st.addFact (tag ++ f.id) [] (.rel (r.substMany (names.map fun x => (x, .name (named x))))) f.source
      else st
    | .range _ => st

/-- A state with what the operation table says of the results of rows that a
member has at one of its points (`resultRels`), under the names `addSide` gives
its values. `states` are the member's. -/
def addResults {src : Source} (shared : String → Bool) (tag : String)
    (states : List (SPt × State (siteStateSetting src))) (st here : State (siteStateSetting src)) :
    State (siteStateSetting src) :=
  let named := fun (x : String) => let x := here.canon x; if shared x then x else tag ++ x
  here.nodes.foldl (init := st) fun st n =>
    let id := s!"{named n.name} result "
    if !st.isVal (named n.name) || st.facts.any (·.id == id ++ "0") then st
    else
      (resultRels states n).1.zipIdx.foldl (init := st) fun st (r, i) =>
        if r.names.all fun x => st.isVal (named x) then
          st.addFact (id ++ toString i) [] (.rel (r.substMany (r.names.map fun x => (x, .name (named x))))) .row
        else st

/-- The two members two places are compared for: whose they are, the members
each lies in with itself last, and the state they are launched in. -/
structure SitePair where
  f : SourceFn
  first : List SoloMember
  second : List SoloMember

namespace SitePair

variable (prm : RowParams) (src : Source) (s : SitePair)

/-- The path of one of the two. -/
def path (second : Bool) : List SoloMember := if second then s.second else s.first

/-- The states of the points of one of the two members, run by itself. -/
def states (second : Bool) : List (SPt × State (siteStateSetting src)) :=
  statesOf (soloCode prm src s.f (s.path second)) (siteDerives src)

/-- The point whose state both are launched in, the code that has it, and the
binder's value and version there, which each iteration has its own of. -/
def launch : Option (State (siteStateSetting src) × Option (String × String)) :=
  match s.first.getLast? with
  | some (.statement first _) =>
    ((statesOf (soloCode prm src s.f s.first.dropLast) (siteDerives src)).lookup { fn := s.f.name, pos := first }).map
      (·, none)
  | some (.iteration q) =>
    let c := soloCode prm src s.f s.first
    let header : SPt := { fn := s.f.name, pos := q, tag := "header" }
    match (statesOf c (siteDerives src)).lookup header, c.table.lookup header with
    | some st, some (.header _ _ h) => h.counted.map fun b => (st, some (b.value, b.ver))
    | _, _ => none
  | none => none

/-- Whether a name is one the launch gives both members: any its state has but
the binder's value and version, which each iteration has its own of. -/
def shares {σ : StateSetting} (launch : State σ × Option (String × String)) (x : String) : Bool :=
  launch.1.has x && !(launch.2.any fun (v, ver) => x == v || x == ver)

/-- The binding that names offset `i` of a place of one of the two. -/
def offsetName (second : Bool) (i : Nat) : String := s!"{sideTag second}offset {i}"

/-- Where an iteration's body begins: every iteration that runs passes it, with
its binder below the range's end. -/
def begins : Option SPt :=
  match s.first.getLast? with
  | some (.iteration q) => some { fn := s.f.name, pos := q ++ [0, 0] }
  | _ => none

/-- The state both accesses are made in. `points` are the points of each member
whose states enter it, after an iteration's header, which has its binder, and
the beginning of its body. `lower` says which iteration's binder is the lower.
It is none where a point has no state. -/
def state (points : Bool → List SPt) (lower : Bool) : Option (State (siteStateSetting src)) := do
  let (st, binder) ← s.launch prm src
  let shared := shares (st, binder)
  let header : List SPt := match s.first.getLast? with
    | some (.iteration q) => [{ fn := s.f.name, pos := q, tag := "header" }]
    | _ => []
  let side := fun (st : State (siteStateSetting src)) (second : Bool) =>
    let states := s.states prm src second
    let first := s.begins.toList.filter fun p => (states.lookup p).isSome
    (header ++ first ++ points second).foldlM (init := st) fun st p =>
      (states.lookup p).map fun here =>
        addResults shared (sideTag second) states (addSide shared (sideTag second) st here) here
  let st ← side st false
  let st ← side st true
  match binder with
  | none => return st
  | some (v, _) =>
    let (a, b) := if lower then (true, false) else (false, true)
    return st.addFact "%order" [] (.rel (.cmp .lt (.name (sideTag a ++ v)) (.name (sideTag b ++ v)))) .header

end SitePair

/-! ## What a certificate names -/

/-- A counted loop with a separation certificate: its function, its position,
the members it lies in and its header's two names. -/
structure CertifiedAt where
  f : SourceFn
  loop : SPos
  outer : List SoloMember := []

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

variable (prm : RowParams) (src : Source)

/-- The products the body forms of the binder and a value the launch has, with
the domain derived where the body begins [PRF-1]: each as the row's name and
its operands, true for the binder. -/
def products : List (String × List (String × Bool)) :=
  let s : SitePair := { f := l.f, first := l.path, second := l.path }
  match s.launch prm src with
  | some (st, some (binder, ver)) =>
    let states := s.states prm src false
    let begins := states.lookup { fn := l.f.name, pos := l.loop ++ [0, 0] }
    let shared := SitePair.shares (st, some (binder, ver))
    ((states.filter fun x => (SoloMember.iteration l.loop).holds l.f.name x.1).flatMap fun (_, here) =>
      here.nodes.filterMap fun n =>
        match n.kind with
        | .val (.row r args) =>
          let args := args.map here.canon
          if (rowKeyParts r).1 == "*" && args.contains binder && args.all (fun x => x == binder || shared x) &&
              begins.any fun b => (judgeRowAct (siteStateParams prm src) (siteDerives src) b r args).isEmpty then
            some (r, args.map fun x => (x, x == binder))
          else none
        | _ => none).eraseDups
  | _ => []

/-- The name of product `i` at one of the two iterations. -/
def productName (second : Bool) (i : Nat) : String := s!"{sideTag second}product {i}"

/-- A state of two iterations with the certificate's names reading their
binders, the first name the lower, and each product of the body at both
[PAR-3, PRF-1]. -/
def named (binder : String) (st : State (siteStateSetting src)) : Option (State (siteStateSetting src)) := do
  let (a, b) ← l.names
  let ty ← st.tyOf (sideTag false ++ binder)
  let st := [false, true].foldl (init := st) fun st second =>
    (l.products prm src).zipIdx.foldl (init := st) fun st ((r, args), i) =>
      let name := productName second i
      let at_ := fun (x : String × Bool) => if x.2 then sideTag second ++ x.1 else x.1
      boundTo (st.applyRow (name ++ " value") r (args.map at_) ty) name (name ++ " value")
  return boundTo (boundTo st a (sideTag false ++ binder)) b (sideTag true ++ binder)

end CertifiedAt

/-- The certified loop a member is an iteration of. -/
def certifiedOn (f : SourceFn) (path : List SoloMember) : Option CertifiedAt :=
  match path.getLast? with
  | some (.iteration loop) => some { f, loop, outer := path.dropLast }
  | _ => none

/-! ## The questions about two places -/

/-- The value an offset has in the states of a member's points: a captured one
where the reference was formed. -/
def SiteOffset.value? {σ : StateSetting} (fn : String) (states : List (SPt × State σ)) : SiteOffset → Option String
  | .lit _ => none
  | .value r p | .captured r p _ _ _ => (states.lookup { fn, pos := p }).bind fun st => (st.rootVer r).bind st.valueOf

/-- The points of the member where it evaluates the offsets of a place. -/
def SitePlace.points (p : SitePlace) : List SPt :=
  (p.offsets.filterMap fun
    | .value _ q => some { fn := p.fn, pos := q }
    | _ => none).eraseDups

/-- The members two places are of: the two sides, where each has offsets, and
otherwise the one that has any on both, since the other's are none. -/
def sitePairOf (src : Source) (p q : SitePlace) : Option SitePair :=
  let of := fun (x : SitePlace) (first second : List SoloMember) =>
    (src.fn? x.fn).map fun f => { f, first, second : SitePair }
  if p.offsets.isEmpty then of q q.path q.path
  else if q.offsets.isEmpty then of p p.path p.path
  else if p.fn == q.fn then of p p.path q.path
  else none

/-! ## Offsets that are one value -/

/-- What a value of a member is beside those of another member: one with each
value of its number, with no proof [STATE-3]; a value of its own, one with no
value of the other; or one this reading does not follow, as a join's is, which
may be one with another. -/
inductive ValueKind where
  | one (number : Nat)
  | own
  | unfollowed
  deriving DecidableEq, Repr

/-- The number of a value that has one. -/
def ValueKind.number? : ValueKind → Option Nat
  | .one n => some n
  | _ => none

/-- What a numbering of values has so far: what each value of the state read now
is, and what makes each numbered value the one it is, by its number. That speaks
of other values by their numbers, so it stays as short as what is written. -/
structure Numbering where
  kinds : List (String × ValueKind) := []
  made : List (List String) := []

/-- The number of the values that `made` describes: the one it has, or the
next. -/
def numberOf (made : List String) : StateM Numbering ValueKind :=
  modifyGet fun s =>
    match s.made.idxOf? made with
    | some n => (.one n, s)
    | none => (.one s.made.length, { s with made := s.made ++ [made] })

/-- What a value of a state is. It has a number where it is a literal, one row's
result at numbered operands, in either order where the row takes them so, the
read of a version the launch has along a numbered path, or a value the launch
has (`shared`). The launch may have two results of one row at two literals that
are equal, so what a value is made of comes before the launch's name for it. Each
value is gone through once, however many others it is an operand of. -/
def valueKind {σ : StateSetting} (shared : String → Bool) (here : State σ) :
    Nat → String → StateM Numbering ValueKind
  | 0, _ => pure .unfollowed
  | fuel + 1, x => do
    let x := here.canon x
    if let some known := (← get).kinds.lookup x then return known
    let given : ValueKind → StateM Numbering ValueKind := fun k =>
      if shared x then numberOf ["launch", x] else pure k
    let kind : Option NodeKind := (here.node? x).map fun n => n.kind
    let found ← match kind with
      | some (.val (.lit (.int bits signed n))) =>
        numberOf ["literal", toString bits, toString signed, toString n]
      | some (.val (.row r args)) => do
        let ks ← args.mapM (valueKind shared here fuel)
        match ks.mapM ValueKind.number? with
        | some ns =>
          let ns := if σ.commutes r then ns.mergeSort fun a b => decide (a ≤ b) else ns
          numberOf ("row" :: r :: ns.map toString)
        | none => given (if ks.contains .unfollowed then .unfollowed else .own)
      | some (.val (.read ver path)) => do
        let step : SStep → StateM Numbering (Option (List String)) := fun
          | .field f => pure (some ["field", f])
          | .payload v f => pure (some ["payload", v, f])
          | .index i => do
            let k ← valueKind shared here fuel i
            return k.number?.map fun n => ["index", toString n]
        let steps ← path.mapM step
        match steps.mapM id with
        | some ks => if shared ver then numberOf ("read" :: ver :: ks.flatten) else given .unfollowed
        | none => given .unfollowed
      | some (.val .own) => given .own
      | _ => given .unfollowed
    modify fun s => { s with kinds := (x, found) :: s.kinds }
    return found

/-- What the launch of a site gives each member (`SitePair.shares`). -/
def SitePair.sharedAt (prm : RowParams) (src : Source) (s : SitePair) : Option (String → Bool) :=
  (s.launch prm src).map SitePair.shares

/-- What the launch gives the member a place is of (`SitePair.sharedAt`), and
the states of that member's points; none for a place whose offsets are all
literals, which are read in no state. -/
def SitePlace.states (prm : RowParams) (src : Source) (p : SitePlace) :
    Option ((String → Bool) × List (SPt × State (siteStateSetting src))) := do
  guard (p.offsets.any (· matches .value .. | .captured ..))
  let g ← src.fn? p.fn
  let s : SitePair := { f := g, first := p.path, second := p.path }
  return (← s.sharedAt prm src, s.states prm src false)

/-- What `f` says of the value of an offset of a place, in the state the
offset is evaluated in, of `states` (`SitePlace.states`). -/
def SiteOffset.valueWith {A : Type} {σ : StateSetting} (states : Option ((String → Bool) × List (SPt × State σ)))
    (p : SitePlace) (f : (String → Bool) → State σ → Nat → String → A) (o : SiteOffset) : Option A := do
  let (shared, states) ← states
  let at_ ← match o with
    | .value _ q | .captured _ q _ _ _ => some q
    | .lit _ => none
  let here ← states.lookup { fn := p.fn, pos := at_ }
  return f shared here (here.nodes.length + 1) (← o.value? p.fn states)

/-- What each offset of a place is (`valueKind`), each in the state it is
evaluated in. -/
def SitePlace.kinds (prm : RowParams) (src : Source) (p : SitePlace) : StateM Numbering (List ValueKind) :=
  let states := p.states prm src
  p.offsets.mapM fun
    | .lit n => numberOf ["literal", toString 64, toString false, toString (n : Int)]
    | o => do
      modify fun s => { s with kinds := [] }
      (o.valueWith states p valueKind).getD (pure .unfollowed)

/-- Whether a place goes through a range. -/
def SitePlace.ranged (p : SitePlace) : Bool := p.place.steps.any selectsRun

/-- Match each numbered offset of the second place to the same value in the
first. Prefer the corresponding position. A transparent prefix consumes the
same number of offsets on both sides, so even when nested ranges repeat an
endpoint, their corresponding steps then have identical symbols [OWN-7].
Other matches can still share a term in the separation queries. -/
def sameOffsets (prm : RowParams) (src : Source) (p q : SitePlace) : List (Option Nat) :=
  if p.ranged && q.ranged then
    let both : StateM Numbering (List ValueKind × List ValueKind) := do
      let ps ← p.kinds prm src
      return (ps, ← q.kinds prm src)
    let (ps, qs) := Id.run (StateT.run' both {})
    qs.zipIdx.map fun (k, i) => k.number?.bind fun n =>
      if ps[i]? == some (.one n) then some i else ps.findIdx? (· == .one n)
  else []

/-- Whether an end of a range of a place may be one value with another though it
has no number (`ValueKind.unfollowed`). -/
def rangeUnfollowed (prm : RowParams) (src : Source) (p : SitePlace) : Bool :=
  let kinds := Id.run (StateT.run' (p.kinds prm src) {})
  p.place.steps.any fun
    | .range _ lo hi => kinds.zipIdx.any fun (k, i) => (lo == .at i || hi == .at i) && k == .unfollowed
    | _ => false

/-- A state with each offset of a place named (`SitePair.offsetName`), or none
where one has no value, or where a captured one's is none the launch's state
has. A literal needs no name. -/
def nameOffsets {σ : StateSetting} (shared : String → Bool) (second : Bool) (states : List (SPt × State σ))
    (p : SitePlace) (st : State σ) : Option (State σ) :=
  p.offsets.zipIdx.foldlM (init := st) fun st (o, i) =>
    match o with
    | .lit _ => some st
    | _ => (o.value? p.fn states).bind fun v =>
      let known := shared v || o.isRead
      let v := if shared v then v else sideTag second ++ v
      if known && st.isVal v then some (boundTo st (SitePair.offsetName second i) v) else none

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

/-- The state the questions about two places are asked in, each offset named,
and, under a certificate, what it names (`CertifiedAt.named`). -/
def pairState (prm : RowParams) (src : Source) (certified : Bool) (p q : SitePlace) (lower : Bool) :
    Option (State (siteStateSetting src)) := do
  let s ← sitePairOf src p q
  let (launch, binder) ← s.launch prm src
  let shared := SitePair.shares (launch, binder)
  let st ← s.state prm src (fun second => (if second then q else p).points) lower
  let st ← nameOffsets shared false (s.states prm src false) p st
  let st ← nameOffsets shared true (s.states prm src true) q st
  match certified, binder with
  | true, some (v, _) => (certifiedOn s.f s.first).bind fun l => l.named prm src v st
  | _, _ => some st

/-- The orders of two iterations the questions about two places are asked in:
the certificate's, the first being the lower, or each. -/
def ordersOf (ask : Option (List Stated)) : List Bool :=
  match ask with
  | some _ => [false]
  | none => [false, true]

/-- The states of two places, one for each order asked. They are formed once for
all the questions about the two, and not at all where none is asked. -/
def pairStates (prm : RowParams) (src : Source) (ask : Option (List Stated)) (p q : SitePlace) :
    Thunk (List (Option (State (siteStateSetting src)))) :=
  .mk fun _ => (ordersOf ask).map (pairState prm src ask.isSome p q)

/-- The answer to a question about two places where `holds` judges the relation
it asks in each of their states. -/
def answersIn (src : Source) (p q : SitePlace) (states : Thunk (List (Option (State (siteStateSetting src)))))
    (holds : State (siteStateSetting src) → Rel → Bool) : Query String → Bool :=
  answered src p q fun r => states.get.all fun st => st.any (holds · r)

-- spec PAR-1 05ed2fa8ed9332c8
/-- What the one derivation answers to a question OWN-7's judgment asks of two
places of two members, the certificate's relations among the premises where one
is given. -/
def siteAnswers (prm : RowParams) (src : Source) (ask : Option (List Stated)) (p q : SitePlace) :
    Query String → Bool :=
  answersIn src p q (pairStates prm src ask p q) fun st r => siteDerives src st (.entails (ask.getD []) (.rel r))

/-! ## Separation -/

/-- The cells of the types of the places this file resolves: an `Array`, whose
subscript selects slot `i` [TYPE-12] and whose ranges are runs of those slots
[REF-4], and every other, of which nothing is said. -/
def siteCells : TypeCells String where
  copy := fun _ => false
  dropStatus := fun _ => .unavailable
  fields := fun _ => []
  variants := fun _ => []
  elem := fun t => if t == arrayCell then some "element" else none
  window := fun _ => false
  subscript := fun _ => directSubscript
  rangeKind := fun t => if t == arrayCell then some .contiguous else none
  pageSize := fun _ => 0
  segmentExtent := fun _ _ _ => none
  segmented := fun _ => false
  handle := fun _ => false
  primitive := fun t => t != arrayCell
  scalar := fun _ v => v.isInt 64 false
  releaseAction := fun _ => false
  word := "u64"

/-- The location a view's place names. -/
def SitePlace.loc (p : SitePlace) : Loc String := .path p.place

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

def declaredApart (prm : RowParams) (src : Source) (ask : Option (List Stated)) (p q : SitePlace) : Bool :=
  (p.argument.isNone && q.argument.isNone) ||
    separatedBy (sameOffsets prm src p.declared q.declared)
      (siteAnswers prm src ask p.declared q.declared) p.declared q.declared

/-- Whether the one derivation separates two places [OWN-7, PAR-1], with the
relations of a certificate where one is given [PAR-3]. -/
def siteSeparate (prm : RowParams) (src : Source) (ask : Option (List Stated)) (p q : SitePlace) : Derived :=
  if separatedBy (sameOffsets prm src p q) (siteAnswers prm src ask p q) p q && declaredApart prm src ask p q then .proved else .unproved

/-! ## Certificates -/

/-- Whether the basis alone decides a clause in a state [DER-3], read as
`ObligationProblem.derivesStated` reads it. -/
def basisDecides {σ : StateSetting} (st : State σ) (g : Stated) : Bool :=
  open ObligationProblem in
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  st.WellFormed && us.all (fun u => (st.names.lookup u.root).isNone || (σ.constant u.root).isNone) &&
    statedShapedB g &&
    match g.checkedValues σ m [] with
    | some g' => (problemOf t (mappedTyped st t m us) [] false g' (made := mappedMade m us)).any fun p =>
        decide p.WellFormed && Der.basis Der.TheoryChoice.first p
    | none => false

namespace CertifiedAt

variable (l : CertifiedAt) (prm : RowParams) (src : Source)

/-- The state the certificate's steps are judged in: the loop's after its
endpoints, at two iterations, the first the lower, with what the certificate
names (`named`) [PAR-3, PRF-1]. -/
def state : Option (State (siteStateSetting src)) := do
  let s : SitePair := { f := l.f, first := l.path, second := l.path }
  let (_, binder) ← s.launch prm src
  let (binder, _) ← binder
  let st ← s.state prm src (fun _ => []) false
  l.named prm src binder st

/-- The value a term names in a state, where it is a name. -/
def valueNamed {σ : StateSetting} (st : State σ) : Term → Option String
  | .name x =>
    match (st.names.lookup x).bind st.rootVer with
    | some ver => st.valueOf ver
    | none => if st.isVal x then some (st.canon x) else none
  | _ => none

/-- What part L10 reads at a certificate of a source: the products of `state`,
one value two names of it read, and no named invariant, since this reading has
none. -/
def setting : CertSetting (siteStateSetting src).toRelSetting
    (stateDerivation (siteStateSetting src) (siteDerives src)) where
  basis := fun st s => basisDecides st s
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => [false, true].flatMap fun second => (l.products prm src).zipIdx.filterMap fun ((_, args), i) =>
    match args.map (fun (x, isBinder) => Term.name (if isBinder then sideTag second ++ x else x)) with
    | [x, y] => some (x, y, .name (productName second i))
    | _ => none
  same := fun st s t => s.beq t ||
    match valueNamed st s, valueNamed st t with
    | some x, some y => x == y
    | _, _ => false
  declared := fun _ => []
  held := fun _ _ _ => none

/-- What the certificate's place gives its steps: the bindings live at the
loop and its two names, of the binder's type. -/
def scope : Scope (siteStateSetting src).toRelSetting :=
  let tys := siteBindings prm src l.f
  let live : List (String × MT) := (scopeAt l.f l.loop).filterMap fun (x, r) => (tys.lookup r).map (x, ·)
  let named : List (String × MT) := match l.names, tys.lookup (hiddenName "lower" l.loop) with
    | some (a, b), some t => [(a, t), (b, t)]
    | _, _ => []
  { ctx := { live := named ++ live, pending := pendingAt l.f l.loop } }

/-- The judgment of the certificate's steps; none where its state is not
formed. -/
def judge : Option StepJudge :=
  (l.state prm src).map fun st => StepJudge.at (l.setting prm src) (l.scope prm src) st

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
def siteJudges (prm : RowParams) (src : Source) (unproved : List (Member SitePlace)) (loops : List CertifiedAt) :
    Judges SitePlace where
  separate := siteSeparate prm src none
  obligations := fun m => if unproved.contains m then .unproved else .proved
  separateWith := fun rels => siteSeparate prm src (some rels)
  steps := fun l => ((loops.find? (·.location == l.location)).bind (·.judge prm src)).getD noSteps
  basis := fun p q =>
    let apart := fun (p q : SitePlace) => separatedBy (sameOffsets prm src p q)
      (answersIn src p q (pairStates prm src (some []) p q) fun st r => basisDecides st (.rel r)) p q
    apart p q && ((p.argument.isNone && q.argument.isNone) || apart p.declared q.declared)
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
  let clash := fun (as bs : List (Bool × SitePlace)) => as.any fun (w, p) => bs.any fun (w', q) =>
    (w || w') && siteSeparate prm src none p q != .proved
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
  let targets := writes.filterMap fun (i, c, q) =>
    if writes.length == 1 || reach.zipIdx.any (fun (others, j) =>
        (serves != .statements || i != j) && others.any fun (_, r) => siteSeparate prm src none q r != .proved)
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
    (ms : List SoloMember) : Option (List (Member SitePlace × Bool)) :=
  ms.mapM fun m => memberOf prm src f outer m ((cellsOf prm src f outer serves ms).map (·.shape))

/-! ## What a certificate's reading leaves out -/

/-- Whether a state of a member has something that bears on a comparison of the
values `offsets` and that the comparison leaves out or weakens: a fact under a
condition or of a range, one that reads a value of another type than an
integer's, a value that is a read, a join's among them, or a row's result of
which `whole` does not say that all the operation table says of it is there. A
value bears on the comparison where it is an offset or a fact names it, whatever
the offsets, since facts that contradict each other separate any two places
[DER-1], or where the result of a row that bears on it has it as its operand.
The facts of a value's type do not count: every value has them, and they
contradict nothing by themselves. -/
def omits {σ : StateSetting} (whole : SNode σ → Bool) (shared : String → Bool) (launch here : State σ)
    (offsets : List String) : Bool :=
  let names := fun (f : Fact) => f.stated.names.map here.canon
  let kept := fun x => shared x || (here.node? x).any fun n => (σ.range n.ty).isSome
  let step := fun (xs : List String) =>
    here.nodes.flatMap fun n =>
      match n.kind with
      | .val (.row _ args) => if xs.contains n.name then args.map here.canon else []
      | _ => []
  let rec closure : Nat → List String → List String
    | 0, xs => xs
    | n + 1, xs =>
      let ys := (xs ++ step xs).eraseDups
      if ys.length == xs.length then xs else closure n ys
  let facts := here.facts.filter (·.source != .type)
  let related := closure here.nodes.length (offsets.map here.canon ++ facts.flatMap names).eraseDups
  (facts.any fun f =>
    !(launch.facts.any (·.id == f.id) && (names f).all shared) &&
      match f.stated with
      | .rel _ => !(f.plain && (names f).all kept)
      | .range _ => true) ||
    here.nodes.any fun n => related.contains n.name && (!whole n || !shared n.name &&
      match n.kind with
      | .val .own | .val (.lit _) => false
      | .val (.row _ args) => !(args.map here.canon).all kept
      | _ => true)

/-- Whether the reading of two places of two iterations is not all the draft
has to compare them with: two parameters the row does not separate, a state or
a value that is not formed, an end of a range that may be one value with another
(`rangeUnfollowed`), or a state that leaves out something that bears on the
comparison (`omits`). -/
def pairPartial (prm : RowParams) (src : Source) (p q : SitePlace) : Bool :=
  if p.place.root != q.place.root then !rowSeparates src p q
  else
    match sitePairOf src p q with
    | none => true
    | some s =>
      match s.launch prm src with
      | none => true
      | some (launch, binder) =>
        (pairState prm src true p q false).isNone ||
          (p.ranged && q.ranged && (rangeUnfollowed prm src p || rangeUnfollowed prm src q)) ||
          [(p, false), (q, true)].any fun (x, second) =>
            let states := s.states prm src second
            (s.begins.toList ++ x.points).any fun at_ => (states.lookup at_).all fun here =>
              omits (fun n => (resultRels states n).2) (SitePair.shares (launch, binder)) launch here
                (x.offsets.filterMap (·.value? x.fn states))

namespace CertifiedAt

variable (l : CertifiedAt) (prm : RowParams) (src : Source)

/-- The certified loop's iteration as the judgment reads it, with whether its
obligations are proved. -/
def iteration : Option (Member SitePlace × Bool) :=
  match membersOf prm src l.f l.outer .certificate [.iteration l.loop] with
  | some [m] => some m
  | _ => none

/-- The certified loop as the judgment reads it. -/
def view : Option (CertifiedLoop SitePlace) := do
  let (m, _) ← l.iteration prm src
  return { iteration := m, steps := (← l.steps), location := l.location }

/-- Whether an assignment of the loop's body may accumulate the place `w`
[PAR-4]: some of the body writes it, and none of them writes the binder, whose
value each iteration has its own of and which no old value gives. A call's
write is no assignment of the body, and [PAR-3] counts none. -/
def mayAccumulate (w : SitePlace) : Bool :=
  let c := MemberCtx.of prm src l.f l.outer (.iteration l.loop)
  let binder := (c.stmt? l.loop).bind fun s => (bindsIn s 0).head?.map (binderName · (l.loop ++ [0]))
  let written := (c.member.positions l.f).filterMap fun p =>
    match c.stmt? p with
    | some (.node "set_stmt" (_ :: t :: _ :: e :: _)) =>
      if (c.placeAt p t).map c.name == some w then some (p, e) else none
    | _ => none
  !written.isEmpty && written.all fun (p, e) =>
    match e with
    | .node _ [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]] => (scopeAt l.f p).lookup x.text != binder
    | _ => true

/-- Whether an iteration has at a statement a fact that the comparison of a
place of it has not (`pairState`): one that holds neither where the iteration
begins nor where an offset of the place is evaluated. The condition of a branch
the access lies in is one, where the offsets are literals or were evaluated for
a reference formed before the branch. Two iterations that take the branch may
then be told apart by it [PAR-1]. Two kinds are none. That a value lies in its
type's range holds of every value of the type. That the length of a run is the
difference of its ends, where a reference to it is formed, names a value of its
own: of the ends it gives only that they are in order, which the formation has
proved of what is known there [REF-4]. -/
def knowsMore (states : List (SPt × State (siteStateSetting src))) (p : SPos) (x : SitePlace) : Bool :=
  let s : SitePair := { f := l.f, first := l.path, second := l.path }
  let compared : List SPt := { fn := l.f.name, pos := l.loop, tag := "header" } :: s.begins.toList ++ x.points
  let ids := (compared.filterMap fun q => states.lookup q).flatMap fun st => st.facts.map (·.id)
  (states.lookup { fn := l.f.name, pos := p }).all fun here =>
    here.facts.any fun f => !(f.source matches .type | .formation) && !ids.contains f.id

/-- Whether what two iterations are compared with contradicts itself, as where
the range leaves the binder one value. The draft then separates any two places
of theirs, and OWN-7's judgment asks nothing of two places that are one whole
binding. -/
def contradicts (p q : SitePlace) : Bool :=
  (pairState prm src true p q false).any fun st =>
    siteDerives src st (.entails [] (.rel (.cmp .le (tK 1) (tK 0))))

/-- Whether something the draft judges a certificate by is left out where it
could change the verdict: a step names a range fact or a type's invariant, whose
lookup [PRF-2] this reading does not make, or of two accesses that the reading
leaves overlapping and that accumulate no listed cell, without the steps where
there are any, the pair may accumulate one in a form this reading does not know
(#2152), was compared in part (`pairPartial`, #2148, #2190),
without a fact that holds where one of the accesses is made (`knowsMore`,
#2148) or with facts that contradict each other (`contradicts`, #2167). -/
def leavesOut (v : CertifiedLoop SitePlace) : Bool :=
  let J := siteJudges prm src [] [l]
  let separated := fun p q => if v.steps.isEmpty then J.separateWith [] p q == .proved else J.basis p q
  let named := v.steps.any fun
    | .named _ _ => true
    | _ => false
  let cells := (cellsOf prm src l.f l.outer .certificate [.iteration l.loop]).map (·.shape)
  let c := MemberCtx.of prm src l.f l.outer (.iteration l.loop) cells
  let accesses := ((c.member.positions l.f).flatMap fun at_ => (c.statementAccesses at_).map (some at_, ·)) ++
    c.unseen.map (none, ·)
  let accesses := accesses.filter (!·.2.own)
  let states := SitePair.states prm src { f := l.f, first := l.path, second := l.path } false
  let more := fun (at_ : Option SPos) (x : SitePlace) => at_.any fun p => l.knowsMore src states p x
  -- A place without offsets does not say whose member it is of.
  let mine := fun (x : SitePlace) => if x.offsets.isEmpty then { x with fn := l.f.name, path := l.path } else x
  named || accesses.any fun (at_, a) => accesses.any fun (at', b) =>
    (a.use.writes || b.use.writes) && !accumulatingPair (J.accOf .certificate [v.iteration]) a.use b.use &&
      match a.place, b.place with
      | some p, some q => !separated p q &&
          (([(a, p), (b, q)].filter (·.1.use.writes)).all (fun x => l.mayAccumulate prm src x.2) ||
            pairPartial prm src (mine p) (mine q) || contradicts prm src (mine p) (mine q) || more at_ p ||
            more at' q)
      | _, _ => true

end CertifiedAt

/-- Each certified loop of a source is the one at its place: its steps are those
of the certificate the statement there writes [PAR-3]. -/
theorem certifiedOf_written {prm : RowParams} {src : Source} {l : CertifiedAt} (h : l ∈ certifiedOf src)
    {v : CertifiedLoop SitePlace} (view : l.view prm src = some v) :
    l.f ∈ src.fns ∧ v.location = l.location ∧ ∃ s0, (l.loop, s0) ∈ statementsOf l.f ∧
      ∃ c, RelRead.separation s0.stmt = some c ∧ v.steps = c.steps := by
  obtain ⟨⟨m, _⟩, _, view⟩ := Option.bind_eq_some_iff.mp view
  obtain ⟨steps, read, view⟩ := Option.bind_eq_some_iff.mp view
  have view : some ({ iteration := m, steps, location := l.location } : CertifiedLoop SitePlace) = some v := view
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

/-- What this reading says of a certificate. It gives no verdict where it does
not form what [PAR-3] judges, so that a rejection it gives is one the draft
gives:

- a loop whose view or state it does not form, or an access of it that this file
  resolves to no place;
- an obligation of the iteration it does not prove, since the facts it would add
  are then missing too;
- an invariant anywhere in the function, whose facts it does not read (#2148);
- a step that names a range fact (#2148) or a type's invariant (#2207);
- two accesses left overlapping that may accumulate one cell in a form it does
  not read, or whose
  offsets the reading compares without all that the states say of them, such as
  the facts and values that depend on a branch taken (#2148), what the operation
  table says of a row's result beyond the comparisons `resultRels` gives (#2190),
  or what the iteration knows where it makes the access and not where the offsets
  are evaluated (#2148);
- two accesses left overlapping although no two iterations run, or none that
  makes both (`contradicts`, #2167).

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

/-- The verdict on one certified loop [PAR-3]. -/
def CertifiedAt.verdict (l : CertifiedAt) (prm : RowParams) (src : Source) : CertificateVerdict :=
  match l.iteration prm src, l.view prm src, l.judge prm src with
  | some (m, true), some v, some _ =>
    let invariants := (fnPositions l.f).any fun p => (stmtAt l.f.body p).any fun s =>
      s.stmt.own.any fun n => ["invariant_stmt", "header_invariant"].contains n.prod
    if invariants || m.accesses.any (·.place.isNone) || l.leavesOut prm src v then .unread
    else
      match (siteJudges prm src [] [l]).certificate v with
      | none => .holds
      | some r => .rejected r
  | _, _, _ => .unread

end Kernel
