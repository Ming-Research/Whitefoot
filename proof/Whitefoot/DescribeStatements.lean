import Whitefoot.SafetyPremises
import Whitefoot.StateCallsAgree
import Whitefoot.ComparedCalls
import Whitefoot.RowWalks
import Whitefoot.SourceRootTypes
import Whitefoot.ViewsProof.Targets
import Whitefoot.LedPlaces
import Whitefoot.PlaceTypes
import Whitefoot.EntryRegions
import Whitefoot.WriteActs

/-!
# The pieces that say symbolic execution describes real execution (part L8)

SAFE-2 rests on `ArrivalsDescribedIn`: each strand that executes a row next is reached
by a symbolic run at its point. For the executions in which no overlap site's
permission is taken, `DescribeProof/Compose.lean` proves it from the statements
of this file, by induction on the execution. They are six pieces, each with an
item of its own; `research/investigations/spec-redesign/S5-PREMISES.md` lists
what each takes and who proves it, with `S5-PREMISES/1915.md` beside it for
what an overlap site adds and `S5-PREMISES/2000.md` for the parts of
`FormsTakeActs` and for `SlotsHold`.

1. `AcceptedCodeFormed` (#1910): the symbolic code of an accepted program is
   formed. `DescribeProof/Formed.lean` proves it.
2. `RowTakesActs`, `WaysKept` (#2136), `ReferencesSelect`, `ReferentsTyped`,
   `ClauseReadsAvailable` and `AcceptedOperationsDefined`: a row executed is a
   symbolic run over the acts of its edge, a stop for a reason of an operation's is a run up to a site
   that is undefined, which acceptance excludes, an activation's beginning and
   its calls keep the ways to what its references select, each live reference has
   one selected target and refers to values of its type, and what the clauses read is
   there. `RowActsStatements.lean` divides `RowTakesActs` into parts (#2161, #2010,
   #2025, #2026, #2154, #2181 and #2182),
   `ClauseReadStatements.lean` divides `ClauseReadsAvailable` (#2028 to #2030), and
   `AcceptedOperationsDefined` is #2002, proved in `DescribeProof/Operations.lean`.
3. `EntriesAndReturns`: an activation begins, and goes on after a call, as
   the entry and the continuation say. `EntryReturnStatements.lean` divides it
   into four parts (#1992, #2179, #2189 with #2187, and #2192), three of which
   take that a call's writes are apart from what other roots read (#2178), and
   `DescribeProof/Entries.lean` proves it from them.
4. `JoinsAndHeaders` (#2020): the machine's record keeps the edge a join took,
   and a loop's header is reached as its invariants' batches assume.
5. `OthersAndAtomic` (#2021) and `ObjectStatesKept` (#2011): other sources
   leave what a state reads as it was, and an unheld object's state satisfies
   the invariants of its type. `DescribeProof/Others.lean` proves the
   clause `others` of the first, but for the hidden slots, where each root of
   the state is placed within what the strand can read. What members run in
   order add to the first, whose activations a strand's frames read, is
   `SiteFramesStand` (#2024), proved in `DescribeProof/SiteFrames.lean`.
6. `SiteStepsTaken` (#2024): an overlap site begins its members where the
   activation that reached it stands, and a member's return leads on from the
   point after its statement's call. `DescribeProof/SiteReturns.lean` proves it
   from `HeaderPartsFollow` (#2128), which says of the symbolic code alone what a
   loop's header lists of the writes to a referent the loop writes in part.

A member run in order is a statement of the activation that reached its site
[PAR-1]: every piece reads it there (`PointReading`). The entry of a member runs
the statement's own row (`SiteCode.member_row`), so what a piece says of a row
is said of it too. Its return makes no edge of a row: that step and the site's
beginning are piece 6's alone. `FormsTake` leaves them out, and so does
`CallsTake` the row that begins a site, which evaluates no argument.
`research/investigations/spec-redesign/LEAN-L8.md`, "Members", says of each
field what it says at the three points a site adds.

A machine's step from one point to the next passes symbolic points at which no
machine stands: a call's continuation, invariant statements and a loop's
header. `SymChain` is that way, and `Settles` what separates its last arrival
from the machine's, which other strands and the releases of a scope's end
change. Each piece speaks of every way between two points that ends at the
machine's arrival (`OnTheWay`), so that the pieces need not name one between
them. It begins at the reading of the machine that ran the activation's last
row, at the return of the call that row made, or at the activation's entry
(`Begins`), and not at an arrival of an earlier passage of a loop. No machine
holds the arrivals on it, so the way names the trace whose references they
count as valid and the store they agree with (`Moment`): the ends of the scopes
a row leaves come after the first of them, and the releases of owners the next
state still has before it, as the acts of the row's edge make them. The way of
one step (`StepWay`) passes no point of the machine, and it starts where the
activation stood before the step (`StartsFrom`): a join's input is the one the
activation came by last, which a run from an earlier round of a loop does not
give (`Fixtures/JoinRecords.lean`).

The types of the values a row's walks give are the source's by the types of
the state's roots (`SourceRootsTyped`, `SourceRootTypes.lean`). `RowTakesActs`
takes that statement, and so does each piece that takes `RowTakesActs`.

Where a piece needs what another concludes, it takes that piece's statement,
and none states the condition again.

`DescribePremises.ownership` holds that every answer of chapter 7's derivation
is true (`OwnershipPremises.holds`), at every machine of every execution. What
gives that is an execution's description, so the two are to be proved
together, one machine after another (#1967). A proof of a piece that uses the
answers says at which machines it does, and uses them at none after the
newest machine it speaks of.
-/

namespace Kernel

/-! ## The way from one machine point to the next -/

section Chains

variable {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ]

/-- One transfer of a run between two symbolic points, with what it makes of
the arrival and of the valuations, and without what a run asks besides
(`SymRun`): of a join, the input's index; of a header, its binder, the parts
the loop leaves alone and the reads of its clauses; and of an invariant
statement the reads of its relation. A call's continuation is no such
transfer: a callee runs before it. -/
inductive SymStep (c : C) (derives : State σ → Obligation → Bool) :
    P → ArrivalAt σ → (SValuation → Prop) → P → ArrivalAt σ → (SValuation → Prop) → Prop
  | step (p q : P) (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .step p acts → stateAt c derives p = some st → ActsTaken σ st acts a a' prior out →
      SymStep c derives p a prior q a' out
  | join (q : P) (j : String) (fork : P) (inputs : List (P × List (Act σ))) (i : Nat) (p : P)
      (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) → stateAt c derives p = some st →
      ActsTaken σ st acts a a' prior out →
      SymStep c derives p a prior q { a' with took := fun x => if x == j then some i else a'.took x }
        (fun w => ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) a' v ∧ w = v.atJoin (st.applyAll acts) a' j i)
  | headerEnter (q p : P) (acts : List (Act σ)) (h : HeaderInfo) (st : State σ) (a a' : ArrivalAt σ)
      (prior out : SValuation → Prop) :
      SymCode.into c q = .header p acts h → stateAt c derives p = some st → ActsTaken σ st acts a a' prior out →
      SymStep c derives p a prior q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out)
  | headerNext (q p e : P) (acts eacts : List (Act σ)) (h : HeaderInfo) (st est : State σ)
      (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      stateAt c derives e = some est → stateAt c derives p = some st → ActsTaken σ st acts a a' prior out →
      SymStep c derives p a prior q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)
  | invariant (q p : P) (acts : List (Act σ)) (inv : LocalInvariant) (site : String) (st : State σ)
      (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .invariant p acts inv site → stateAt c derives p = some st →
      ActsTaken σ st acts a a' prior out →
      SymStep c derives p a prior q a' (FromInput (st.applyAll acts) a' out)

/-- A call's return, from the point that makes the call to its continuation:
what `SymRun.continuation` asks beside the run at the call. The arguments are
evaluated at `a1`, under the valuations `args`, and `a2` is the arrival the call
leaves, before the acts that take its result. -/
inductive SymReturn (c : C) (derives : State σ → Obligation → Bool) :
    P → ArrivalAt σ → (SValuation → Prop) → ArrivalAt σ → (SValuation → Prop) → ArrivalAt σ →
      P → ArrivalAt σ → (SValuation → Prop) → Prop
  | mk (q p : P) (before after : List (Act σ)) (info : CallInfo σ) (st : State σ) (a a1 a2 a' : ArrivalAt σ)
      (prior args out : SValuation → Prop) (params : List (RootEntry σ.toRelSetting))
      (result : RootEntry σ.toRelSetting) :
      SymCode.into c q = .continuation p before info after → stateAt c derives p = some st →
      ActsTaken σ st before a a1 prior args →
      (∀ v, args v → CoversUnder σ (st.applyAll before) a1 v →
        CallReturned σ (st.applyAll before) info v a1 a2 params result ∧
        ReturnArgs σ (st.applyAll before) info v params) → ResultEntry σ info result →
      PostconditionsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history) →
      InvariantsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history) →
      ActsTaken σ (callContinuation σ (st.applyAll before) info) after a2 a'
        (FromCall (st.applyAll before) info a1 a2 result.held args) out →
      SymReturn c derives p a prior a1 args a2 q a' out

/-- The transfers from one point to another, none or several, `passes` holding
of each point after the first and the arrival there. -/
inductive SymChain (c : C) (derives : State σ → Obligation → Bool) (passes : P → ArrivalAt σ → Prop) :
    P → ArrivalAt σ → (SValuation → Prop) → P → ArrivalAt σ → (SValuation → Prop) → Prop
  | nil (p : P) (a : ArrivalAt σ) (inputs : SValuation → Prop) : SymChain c derives passes p a inputs p a inputs
  | cons (p q r : P) (a b d : ArrivalAt σ) (before here after : SValuation → Prop) :
      SymStep c derives p a before q b here → passes q b → SymChain c derives passes q b here r d after →
      SymChain c derives passes p a before r d after

/-- A way goes on by one more transfer. -/
theorem SymChain.snoc {c : C} {derives : State σ → Obligation → Bool} {passes : P → ArrivalAt σ → Prop}
    {p q r : P} {a b d : ArrivalAt σ} {before here after : SValuation → Prop}
    (way : SymChain c derives passes p a before q b here) (step : SymStep c derives q b here r d after)
    (holds : passes r d) : SymChain c derives passes p a before r d after := by
  induction way with
  | nil p a inputs => exact .cons p r r a d d inputs after after step holds (.nil r d after)
  | cons p q s a b e before here last first ok _ ih =>
    exact .cons p q r a b d before here after first ok (ih step)

/-- The arrival `a'` at a point is the arrival `a` there, but for what other
sources and the releases of a scope's end changed since: the entry store and
each root's place are the same, and what the state at the point reads is
untouched, under every valuation the run admits. -/
def Settles (c : C) (derives : State σ → Obligation → Bool) (p : P) (inputs : SValuation → Prop)
    (a a' : ArrivalAt σ) : Prop :=
  a'.entry = a.entry ∧ a'.place = a.place ∧
    ∀ st, stateAt c derives p = some st → ∀ v, inputs v → CoversUnder σ st a v → Untouched σ st v a a'

/-- Whether the code goes on from a point only once a call it makes
returns. -/
def PassesCall (c : C) (p : P) : Prop :=
  ∃ y before info after, SymCode.into c y = .continuation p before info after

end Chains

/-! ## What the version of a parameter's referent keeps of the store -/

/-- A value without what its parts hold: a scalar itself; an aggregate's
storage kind, tag and number of parts; and of a map, what an index with no cell
holds. -/
def Owned.node : Owned → Owned
  | .agg heap tag ps => .agg heap tag (Parts.ofList (List.replicate ps.length none))
  | .keyed s => .keyed (.nil s.numbers)
  | w => w

mutual
/-- The paths at which a value holds one, its own among them. -/
def Owned.nodePaths : Owned → List Path
  | .agg _ _ ps => [] :: Parts.nodePaths 0 ps
  | .keyed s => [] :: Sparse.nodePaths 0 s
  | _ => [[]]

/-- Those of parts, the first being part `k`. -/
def Parts.nodePaths : Nat → Parts → List Path
  | _, .nil => []
  | k, .vacant r => Parts.nodePaths (k + 1) r
  | k, .full v r => (Owned.nodePaths v).map (k :: ·) ++ Parts.nodePaths (k + 1) r

/-- Those of a map's cells, counted from index `k`: each cell's own, a hole's
too, that of the first part under it, and those of its payload. An index with no
cell may hold a value of one part (`EntryFill.parts`), and another content with one
default may have a cell there whose payload holds none. -/
def Sparse.nodePaths : Nat → Sparse → List Path
  | _, .nil _ => []
  | k, .cell gap ps r =>
    ([k + gap] :: [k + gap, 0] :: (Parts.nodePaths 0 ps).map ((k + gap) :: ·)) ++ Sparse.nodePaths (k + gap + 1) r
end

/-- Whether `free` admits a path or one above it. -/
def freeAt (free : Path → Bool) (q : Path) : Bool :=
  (List.range (q.length + 1)).any fun n => free (q.take n)

/-- Whether two contents have one shape and the same values, but at and below
the paths `free` admits. A map's entries are compared one by one as the parts of
an aggregate are: a function given a structure and an entry of a map in it can
write the entry, where its row reads another field of the structure. -/
def ownedAlike (free : Path → Bool) (x y : Owned) : Bool :=
  (x.nodePaths ++ y.nodePaths).all fun q =>
    freeAt free q || decide ((x.at? q).map Owned.node = (y.at? q).map Owned.node)

/-- The place a path selects in what a reference refers to. -/
def Held.placeBelow : Held → Path → Option Place
  | .ref p _, q => some { p with path := p.path ++ q }
  | .range _ es _, i :: q => es[i]?.map fun p => { p with path := p.path ++ q }
  | _, _ => none

/-- The captures of the reference parameters whose referents a state's roots
are. -/
def capturesOf {σ : StateSetting} (st : State σ) (memo : List (String × Option Held)) :
    List (String × FormalReads × Held) :=
  st.roots.filterMap fun x => (st.formal? x.1).bind fun d => (contentIn memo d.capture).map fun h => (x.1, d, h)

/-- What `versionsFollow` asks of one root. -/
def rootFollows (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (memo : List (String × Option Held))
    (captures : List (String × FormalReads × Held)) (r ver : String) : Bool :=
  match st.formal? r with
  | none => (rootProblems σ st a memo r ver).isEmpty
  | some d =>
    match contentIn memo d.capture with
    | none => false
    | some h =>
      let elsewhere := captures.flatMap fun (r', d', h') =>
        if r' == r || d'.writes.isEmpty then [] else heldPlaces h'
      let free := fun (q : Path) => (h.placeBelow q).any fun p => elsewhere.any (·.covers p)
      match contentValue memo ver, captureContents a.store h with
      | some x, some y => ownedAlike free x y
      | none, none => true
      | _, _ => free []

/-- Whether the version of each reference parameter's referent and what the
store holds there have one shape and differ only at or below a place another
reference parameter refers to that the function's row writes through. A
valuation can hold the older value of such a part, since a write through
another root changes the store alone (`PlaceApart`), and the version's other
parts are what the store holds. Any other root holds its version's content. -/
def versionsFollow (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Bool :=
  let memo := evalAll σ v st
  let captures := capturesOf st memo
  st.roots.all fun (r, ver) => rootFollows σ st a memo captures r ver

/-- `versionsFollow` under every valuation a run admits. -/
def VersionsFollowStore {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (p : P) (a : ArrivalAt σ) (inputs : SValuation → Prop) : Prop :=
  ∀ st, stateAt c derives p = some st → ∀ v, inputs v → CoversUnder σ st a v → versionsFollow σ st v a = true

/-! ## What a statement's row leaves for a later one of its rows -/

/-- The hidden slots of an activation that hold, at a point, a value an earlier
row of the statement there left for a later one, each with the name the
statement's edges gave the value: the result of a call or an object, which the
row at the point takes first; the values a return or a passed-on failure
returns, from the row that knows them to the one that ends the activation; and
the values of a result list whose expressions have a row each, those before the
point's. A function of several results has a slot for each, and the end names
all of them by one value (`SrcCode.exits`), so such a slot comes with its
ordinal: it holds that part of the value. No state has a hidden slot as a root,
so covering an arrival says nothing of one. -/
def hiddenSlots {σ : StateSetting} (prm : RowParams) (src : Source) (c : SrcCode σ) (row : Row SourcePt)
    (pt : SourcePt) (act : ActId) : List (String × String × Option Nat) :=
  let taken := fun (p : Place) =>
    let slot := hiddenName "result" pt.pos
    if p = Place.binding act slot then [(slot, s!"{pt.pos}.0 result", none)] else []
  let result := match row with
    | .read p _ => taken p
    | .consume p _ _ => taken p
    | _ => []
  let returned :=
    if [4, 9, 12, 13, 14].contains pt.phase then
      let results := ((src.fn? pt.fn).map (·.results.length)).getD 0
      (c.exits.filter fun x => x.point.fn == pt.fn && x.point.pos == pt.pos).flatMap fun x =>
        (List.range results).map fun i =>
          (hiddenName s!"ret{i}" pt.pos, x.value, if results = 1 then none else some i)
    else []
  let listed := match (src.fn? pt.fn).bind fun f => (stmtAt f.body pt.pos).map fun s => (f, s.stmt) with
    | some (f, s) =>
      if s.prod == "return_stmt" then
        let names := listedValues prm src pt.pos (scopeAt f pt.pos) (s.kids.filter (·.prod == "expr"))
        let made := if pt.phase = 17 then names.length else (pt.phase - 20) / 2
        (names.take made).zipIdx.map fun (x, i) => (s!"#list{i}", x, none)
      else []
    | none => []
  result ++ returned ++ listed

/-- Whether each of these slots of an activation that holds something holds the
content of its name, or the part of it the slot comes with. -/
def slotsAgree (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (act : ActId)
    (slots : List (String × String × Option Nat)) : Bool :=
  let memo := evalAll σ v st
  slots.all fun (slot, x, part) =>
    match a.store.get? (Place.binding act slot) with
    | none => true
    | some h => sameHeld (some h) (match part with
      | none => contentIn memo (st.canon x)
      | some i => (contentValue memo (st.canon x)).bind fun w => ((partsOf w)[i]?.join).map Held.owned)

/-! ## A site of an operation that is undefined -/

/-- The elements of the run of elements a path starts in, where it starts in
one: those the reference it goes through captured [REF-4], or those a
reference parameter was given. -/
def runElements {σ : StateSetting} (st : State σ) (memo : List (String × Option Held)) (base : PathBase) :
    Option (List Place) :=
  let held := match base with
    | .through ref => contentIn memo (st.canon ref)
    | .root r => (st.formal? r).bind fun d => contentIn memo d.capture
  match held with
  | some (.range _ es _) => some es
  | _ => none

/-- The endpoints of the run of elements an act forms by them, and the
reference it is taken through, where it is a part of a run or of one place whose
root the code does not know. -/
def Act.interval? {σ : StateSetting} : Act σ → Option (String × String × Option String)
  | .formRange _ _ _ _ _ (.interval _ lo hi parent) _ => some (lo, hi, parent)
  | .slice _ _ ref _ lo hi _ _ => some (lo, hi, some ref)
  | _ => none

/-- Whether a path starts in a run of elements by what the state records of
the reference it goes through, or of the one a reference parameter was given:
one of that reference's targets is a run [REF-4]. -/
def State.startsInRun {σ : StateSetting} (st : State σ) (base : PathBase) : Bool :=
  (match base with
    | .through ref => some ref
    | .root r => st.projectionOf r).any fun ref =>
      (st.targetsOf st.nodes.length ref).any (·.capture.isRun)

/-- An operand of an act holds `h`, a value of the type the state gives the
operand. -/
def OperandHolds (σ : StateSetting) (st : State σ) (v : SValuation) (x : String) (h : Held) : Prop :=
  contentIn (evalAll σ v st) (st.canon x) = some h ∧
    ∃ ty, st.tyOf (st.canon x) = some ty ∧ typedHeld σ h ty = true

/-- A place an act uses goes first through a subscript of a run, whose offset
is past the run's elements [OP-4]; `names` are the names the base and the
offset are read by. -/
def PastRun (σ : StateSetting) (st : State σ) (v : SValuation) (act : Act σ) (names : List String) : Prop :=
  ∃ p i rest es z, act.place? = some p ∧ p.path = .index i :: rest ∧ names = p.namesTo 1 ∧
    st.startsInRun p.base = true ∧ runElements st (evalAll σ v st) p.base = some es ∧
    OperandHolds σ st v i (.owned (.int 64 false z)) ∧ (es.length : Int) ≤ z

/-- An act that no store admits under a valuation, for a reason part L5's
judgments of operations and runs exclude: a row with no result at its
operands' values, where one of the operation table's is outside its Domain
[OP-17]; and a run whose lower endpoint is past its upper one, or whose upper
one is past the elements of the run it is taken of [REF-4]. The operands hold
values of their types, as the judgments take them to. -/
def SiteUndefined (σ : StateSetting) (st : State σ) (v : SValuation) (act : Act σ) : Prop :=
  (∃ name r args ty ws, act = .row name r args ty ∧ args.length = ws.length ∧
    (∀ x w, (x, w) ∈ args.zip ws → OperandHolds σ st v x (.owned w)) ∧ σ.apply r ws = none ∧
    ∀ o ts, OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o) →
      (rowKeyParts r).2.mapM numTyNamed? = some ts → o.domainAt ts ws = some false) ∨
  ∃ lo hi parent l h, act.interval? = some (lo, hi, parent) ∧
    OperandHolds σ st v lo (.owned (.int 64 false l)) ∧ OperandHolds σ st v hi (.owned (.int 64 false h)) ∧
      (h < l ∨ ∃ ref es, parent = some ref ∧ st.startsInRun (.through ref) = true ∧
        runElements st (evalAll σ v st) (.through ref) = some es ∧ (es.length : Int) < h)

/-- An act that a row comes to after the acts `pre` and then `rest` is
undefined in the state after `pre`: at once, or at the subscript of a run.
That subscript's bound is judged after the last act that gives its base or its
offset (`judgeSubscripts`), so `pre` ends in one that does and none of `rest`
does, and a row that stops there has evaluated nothing of `rest`. -/
def UndefinedBefore (σ : StateSetting) (st : State σ) (v : SValuation) (pre rest : List (Act σ)) (act : Act σ) :
    Prop :=
  (rest = [] ∧ SiteUndefined σ st v act) ∨
    ∃ names, PastRun σ st v act names ∧ (∃ init last, pre = init ++ [last] ∧ names.any last.gives = true) ∧
      ∀ b ∈ rest, ∀ n ∈ names, b.gives n = false

/-! ## What the pieces take -/

namespace Reader

variable (R : Reader)

/-- The reader's reading of a program is true of its records
(`StateReading`). -/
def Reads (src : SourceProgram) : Prop :=
  StateReading (R.source src) (R.params src) (R.stateParams src) (Code.consts (P := SourcePt) (R.code src))

/-- A symbolic run of the program's symbolic code. -/
abbrev Run (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  SymRun (R.setting src) (R.symbolic src) (R.derives src) p a inputs

/-- The transfers one step of the machine passes, one or more but at a member's
return (`here`): each point
between the first and the last is one at which no machine stands, a call's
continuation, an invariant statement or a loop's header, whose tag says so
(`SPt.tag`). `passes` holds of each point after the first and the arrival
there, as in `SymChain`, and of the only one where the way passes none, so
always of the last.

- `here`: the way passes no transfer. A member's return stands at the
  continuation of its statement's call (`SPt.of`), so the way of the step into
  it ends where it starts, and no other point a machine stands at has a tag. -/
inductive StepWay (src : SourceProgram) (passes : SPt → ArrivalAt (R.setting src) → Prop) :
    SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → SPt → ArrivalAt (R.setting src) →
      (SValuation → Prop) → Prop
  | here (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      p.tag ≠ "" → passes p a → StepWay src passes p a inputs p a inputs
  | last (p q : SPt) (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop) :
      SymStep (R.symbolic src) (R.derives src) p a before q b after → passes q b →
      StepWay src passes p a before q b after
  | more (p q r : SPt) (a b d : ArrivalAt (R.setting src)) (before here after : SValuation → Prop) :
      SymStep (R.symbolic src) (R.derives src) p a before q b here → passes q b → q.tag ≠ "" →
      StepWay src passes q b here r d after → StepWay src passes p a before r d after

/-- The records of the arrivals of an execution, up to its newest machine. -/
def recordsOf (src : SourceProgram) (ms : List (Machine SourcePt)) : Option (ArrivalState SourcePt) :=
  (arrivalRecords (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens (fromStart ms))[ms.length - 1]?

/-- A frame of a strand of an execution's newest machine, read as an arrival
(`arrivalRead`). -/
def reading (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) : ArrivalAt (R.setting src) :=
  arrivalRead (R.setting src) (R.history src) referentBinding (R.recordsOf src (m :: prior)) s f m

/-- Where the activation of a frame arrived last before the newest machine,
where it had arrived. -/
def lastPoint (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) :
    Option SourcePt :=
  if prior.isEmpty then none else ((R.recordsOf src prior).bind (·.get (recordKey s f))).map (·.last)

/-- Strand `s` begins an overlap site's first member, in frame `f`, in an
execution's newest machine. The activation that reached the site is at that
statement already. -/
def Launches (ms : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ a ∈ arrivalsAt (fromStart ms) (ms.length - 1), a.strand = s ∧ a.frame = f ∧
    a.how = .enter ∧ f.point.caller.isSome = true

/-- The edges the joins took that activation `act` of strand `s` had recorded
before the newest machine: none where it had not arrived. -/
def tookBefore (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId) (act : ActId) :
    String → Option Nat :=
  fun j => ((R.recordsOf src prior).bind (·.get (s, act))).bind (·.took.lookup j)

/-- Where the way of the step into a frame's arrival starts: at an entry where
its activation had not arrived; else at the point it arrived at last, or at
the continuation of the call it made there. -/
def StartsFrom (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (start : SPt) : Prop :=
  match R.lastPoint src prior s f with
  | none => ∃ sig, SymCode.into (R.symbolic src) start = .entry sig
  | some p => start = SPt.of p ∨
      ∃ before info after, SymCode.into (R.symbolic src) start = .continuation (SPt.of p) before info after

/-- Strand `s` arrives at frame `f` in an execution's newest machine: by its
last step, or at its start. The beginning of a site's members is no arrival of
the activation that reached it (`Launches`), so a loop's iteration whose body
begins with a site is counted once. -/
def Arrives (ms : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ a ∈ arrivalsAt (fromStart ms) (ms.length - 1), a.strand = s ∧ a.frame = f ∧
    ¬ (a.how = .enter ∧ f.point.caller.isSome = true)

/-- An arrival of a run reads a machine of the execution: its store, its
history and where the activation's roots are there. -/
def AtMachine (src : SourceProgram) (ms : List (Machine SourcePt)) (act : ActId) (a : ArrivalAt (R.setting src)) :
    Prop :=
  ∃ n ∈ ms, a.store = n.store ∧ a.history = R.history src n.trace ∧
    a.place = placesAt a.entry [] act referentBinding

/-- Activation `act` of strand `s` begins at the point `p` in one of the
machines: `a` is its first reading, and transfers lead from `p` to the point the
frame stands at there. An arrival that merely meets what an entry asks can be
a later machine's, in which the body gave a parameter another reference: one to
a word of a layout for a parameter the function writes through, which no caller
passes [TYPE-2]. -/
def BeginsAt (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) (p : SPt)
    (a : ArrivalAt (R.setting src)) : Prop :=
  ∃ m prior f last to_, (m :: prior) <:+ ms ∧ Ready m s f ∧ Reader.Arrives (m :: prior) s f ∧
    R.lastPoint src prior s f = none ∧ f.readAct = act ∧ a = R.reading src m prior s f ∧
    R.StepWay src (fun _ _ => True) p a (fun _ => True) (SPt.of f.point) last to_

end Reader

/-! ### What a strand owes after its row -/

/-- Those of the bindings `ends` that are no roots of the state `st` of
activation `act`. The state at a point can keep bindings the row on the way
there ended: a return's row ends its scopes and then goes on to the point that
gives its values back, whose state has the scope of the return. -/
def endedIn {σ : StateSetting} (st : State σ) (act : ActId) (ends : List Root) : List Root :=
  ends.filter fun e => st.roots.all fun x => e != .binding act x.1

/-- The records of the consumptions a strand still makes after a row that left
the releases `rel`: of each released place whose binding is not among `gone`,
those the state where the edge ends has no more (`endedIn`). A return releases
the owners in scope, and a statement that moves a part releases what is left of
its owner. The edge of such a row makes each by an act of its own, in this
order (`PlacesRead.releases`, `PlacesRead.remains`), and no act says that the
binding left scope. A place whose binding the state has no more needs none: the
end of its scope ends every reference into it. -/
def owedConsumes (r : StrandReach) (gone : List Root) (rel : List (Place × (Owned → List ObjId))) : List RowEvent :=
  (rel.filter fun x => !gone.contains x.1.root).map fun x =>
    .access { kind := .consume, place := x.1.redirectBy r.redirect } none

/-- The store with each of these places emptied, where it can be: what a
machine holds once the releases of them are done. -/
def Store.emptied (s : Store) (ps : List Place) : Store :=
  ps.foldl (fun s p => (s.put p none).getD s) s

/-- What the arrivals on a way are compared with (`Reader.Moment`): a trace,
whose references they count as valid, and a store, whose contents they have. -/
structure MomentView where
  trace : Array Event
  store : Store

/-- What a machine itself gives. -/
def Machine.view {P : Type} (m : Machine P) : MomentView := { trace := m.trace, store := m.store }

/-- The row `start`, executed from the store `initial`, completed and left the
release of the place `p` to its strand, `acc` being the row's records and the
consumptions the strand owes before that one. The row itself makes no access
there. -/
def RowReleases {P : Type} (r : StrandReach) (start : Row P) (initial : Store) (acc : List RowEvent) (p : Place) :
    Prop :=
  ∃ store events gone rel next before after, execRow r start initial [] = .ok store events (.scopeExit gone rel next) ∧
    owedConsumes r [] rel = before ++ .access { kind := .consume, place := p } none :: after ∧ acc = events ++ before

/-! ### The machine in which a call ended -/

/-- The row by which activation `act` of strand `s` left the machine `made`
for a call: the last machine before the newest at which the activation
executed a row next, and what that row ended with, `c` its control. A row of a
member run in order is one of the activation that reached the site
(`Frame.readAct`). -/
structure CallRow (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (act : ActId) (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
    (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (c : Control SourcePt) : Prop where
  before : (made :: earlier) <:+ prior
  ready : Ready made s g
  own : g.readAct = act
  last : ∀ n later, (n :: later) <:+ prior → earlier.length < later.length → ∀ g', g'.readAct = act → ¬ Ready n s g'
  running : made.strand? s = some strand
  row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c

/-- Frame `h` returned `rs` from strand `s`, `under` being the strand then:
its last row was executed at the machine `n`, with `later` before it. `atEnd` is
the machine after that row's events (`Machine.afterRow`): what the row itself
did is in it, as of a row that returns what a call it makes in place gives, and
the end of the activation's bindings, which its control makes next, is not. -/
structure FrameReturns (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (under : Strand SourcePt) (n : Machine SourcePt) (later : List (Machine SourcePt)) (h : Frame SourcePt)
    (rs : List Owned) (atEnd : Machine SourcePt) : Prop where
  before : (n :: later) <:+ prior
  ready : Ready n s h
  running : n.strand? s = some under
  row : ∃ store events,
    execRow under.reach (Code.rowAt (R.code src) h.point h.act) n.store [] = .ok store events (.ret rs) ∧
      atEnd = n.afterRow s store events

/-- The callee of a call that ran a body in the strand `s` of its caller, at
its end (`FrameReturns`): it returns to the activation `caller`, after the call,
which `earlier` has before it. -/
structure CalleeEnds (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (caller : ActId) (earlier : List (Machine SourcePt)) (h : Frame SourcePt) (rs : List Owned)
    (atEnd : Machine SourcePt) : Prop where
  returns : ∃ under n later below callers, FrameReturns R src prior s under n later h rs atEnd ∧
    earlier.length < later.length ∧ under.frames = h :: below :: callers ∧ below.act = caller

/-- Each reference parameter of a return's frame is at the binding that keeps
what its callee was passed (`entryName`), so a postcondition reads that
reference though the body assigned the parameter another [MSR-3]. -/
def ParametersAtEntry {σ : RelSetting} (act : ActId) (params : List (RootEntry σ)) : Prop :=
  ∀ e ∈ params, (∀ w, e.held ≠ .owned w) → e.root = .binding act (entryName e.name)

/-- `atEnd` is the machine in which the call that a row ended with control `c`
made has ended, whose store the return's clauses read through the parameters
`params`. The history the return has is that of `Control.goesOnFrom`.

- `body`: the callee ran in the caller's strand, and its last row was executed.
- `joined`: the call was started [WAIT-3], and the row joins it by its
  destination: the last row of the strand it ran in was executed.
- `inPlace`: the row carried the call out, and ended it with the store and the
  records of the call's own evaluation (`CalledInPlace`), which are the first of
  the row's. What the row does after the call is not in the machine: a write of
  its result can end a reference that an act before that write reads through
  [REF-2]. Such a row goes on from operands that are values (`ownedAll_values`),
  so no parameter holds a reference. -/
inductive CallEnds (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (params : List (RootEntry (R.setting src).toRelSetting)) (atEnd : Machine SourcePt) :
    Control SourcePt → Prop
  | body (entry : SourcePt) (passed : List (String × Held)) (dests : List Place) (resume : SourcePt)
      (h : Frame SourcePt) (rs : List Owned) :
      CalleeEnds R src prior s g.act earlier h rs atEnd → ParametersAtEntry h.act params →
      CallEnds R src prior s made earlier g store events params atEnd (.call entry passed dests resume)
  | joined (dest : Place) (next : SourcePt) (t : StrandId) (under : Strand SourcePt) (n : Machine SourcePt)
      (later : List (Machine SourcePt)) (h : Frame SourcePt) (rs : List Owned) :
      t ∈ g.children → FrameReturns R src prior t under n later h rs atEnd → under.frames = [h] →
      under.resultTo = some dest → ParametersAtEntry h.act params →
      CallEnds R src prior s made earlier g store events params atEnd (.joinOne dest next)
  | inPlace (c : Control SourcePt) (callee : String) (targs : List String) (called : Store) (own : List RowEvent)
      (r : Owned) :
      (∀ entry passed dests resume, c ≠ .call entry passed dests resume) → (∀ dest next, c ≠ .joinOne dest next) →
      CalledInPlace R src made s g callee targs called own r → own <+: events → atEnd = made.afterRow s called own →
      (∀ e ∈ params, ∃ w, e.held = .owned w) →
      CallEnds R src prior s made earlier g store events params atEnd c

/-- The machine whose history the arrival after a call has, of the machine
`made` whose row ended with this control and the one in which the call ended
(`CallEnds`). A started call can have ended long before the row that joins it
[WAIT-3], and its caller can have bound a reference since then. It was passed
no reference and ends none of its caller's, so the caller goes on from what the
join's own machine counts as valid (`Fixtures/JoinHistories.lean`). -/
def Control.goesOnFrom {P : Type} (made atEnd : Machine P) : Control P → Machine P
  | .joinOne _ _ => made
  | _ => atEnd

namespace Reader

variable (R : Reader)

/-- The arrival `a2` a call at the point `p` leaves, on the way to `q`, has the
history of the machine `from_` it goes on from (`Control.goesOnFrom`), and at
each place the call writes (`callPlaces`) what the machine `atEnd` in which the
call ended holds. Its arguments are evaluated at `a1`, under the valuations
`args`. -/
abbrev CallLeaves (src : SourceProgram) (from_ atEnd : Machine SourcePt) (p q : SPt)
    (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src)) : Prop :=
  a2.history = R.history src from_.trace ∧
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
          a2.store.get? w.2 = atEnd.store.get? w.2

/-- A call that activation `act` of strand `s` made at the point `p`, and that
goes on at `q`, ended. The arrival `a` before it is the reading of the machine
that made it: the activation can have made other calls there, in other passages
of a loop, and the history one of those ended with counts other references as
valid. The arrival `a2` after it has what the machine in which it ended
(`CallEnds`) and the one it goes on from (`Control.goesOnFrom`) give it
(`CallLeaves`). The parameters of that end are the arguments the state
gives the call (`ReturnArgs`). In particular, when the row itself computes
the result, it is those arguments that are all values. -/
def CallEnded (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) (p q : SPt)
    (a a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src)) : Prop :=
  ∃ prior made earlier g strand store events c atEnd,
    prior <:+ ms ∧ CallRow R src prior s act made earlier g strand store events c ∧ SPt.of g.point = p ∧
    a = R.reading src made earlier s g ∧
    ∃ params, CallEnds R src prior s made earlier g store events params atEnd c ∧
      R.CallLeaves src (c.goesOnFrom made atEnd) atEnd p q a1 args a2 ∧
      ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
        R.stateAt src p = some st →
        ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
          ReturnArgs (R.setting src) (st.applyAll before) info v params

/-- Each reference of the roots of the state at `p` that is valid at `a'` was
valid at `a`, an earlier arrival of activation `act` there. What other sources
do between the two, and the ends of scopes and releases the strand owes, make
no reference valid. `Settles` compares the store alone. -/
def ValidFrom (src : SourceProgram) (act : ActId) (p : SPt) (a a' : ArrivalAt (R.setting src)) : Prop :=
  ∀ st, R.stateAt src p = some st → ∀ r ∈ st.roots, (R.setting src).refValid a'.history (.binding act r.1) = true →
    (R.setting src).refValid a.history (.binding act r.1) = true

/-- A symbolic run of activation `act` of strand `s` that reads the execution
`ms`: it begins at the activation's entry in one of its machines (`BeginsAt`), goes on by
transfers and returns (`CallEnded`), each reaching a run (`Run`), and changes by other
sources (`SymRun.others`) only to the reading of a machine at which the strand
executes the activation's row next, whose valid references the arrival had
(`ValidFrom`). A run in general may change to any
arrival its state reads alike, one no machine holds among them; this one
passes what the activation passed, so an earlier passage of a loop's header is
part of it. -/
inductive Traced (src : SourceProgram) (s : StrandId) (act : ActId) :
    List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | entry (ms : List (Machine SourcePt)) (p : SPt) (sig : EntrySig (R.setting src)) (a : ArrivalAt (R.setting src)) :
      SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a → R.AtMachine src ms act a →
      R.BeginsAt src s act ms p a → Traced src s act ms p a (fun _ => True)
  | along (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) :
      Traced src s act ms p a before → SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.Run src q b after → Traced src s act ms q b after
  | returned (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
      (a2 : ArrivalAt (R.setting src)) :
      Traced src s act ms p a before → SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 →
      Traced src s act ms q b after
  | later (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
      (inputs : SValuation → Prop) :
      Traced src s act ms p a inputs → Traced src s act (m :: ms) p a inputs
  | settles (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      Traced src s act (m :: prior) (SPt.of f.point) a inputs → Ready m s f → f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Traced src s act (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs

/-- A run of activation `act` stands at `a` in the execution's newest machine:
one that reads the execution (`Traced`), or, while the strand waits at the
guard of an atomic statement whose row began in an earlier machine, one that
settles into what the newest holds, whose valid references it had
(`ValidFrom`). -/
def Standing (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (act : ActId) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∃ a0, R.Traced src s act (m :: prior) p a0 inputs ∧
    (a = a0 ∨ ∃ f, f.readAct = act ∧ SPt.of f.point = p ∧ a = R.reading src m prior s f ∧ a.took = a0.took ∧
      Settles (R.symbolic src) (R.derives src) p inputs a0 a ∧ R.ValidFrom src act p a0 a)

/-- Under every valuation a run admits at a frame's point, the hidden slots a
later row of the statement takes hold the contents of their names
(`hiddenSlots`). They are slots of the activation the statement belongs to,
for a member the one that reached the site. -/
def SlotsHold (src : SourceProgram) (f : Frame SourcePt) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) : Prop :=
  ∀ st, R.stateAt src (SPt.of f.point) = some st → ∀ v, inputs v → CoversUnder (R.setting src) st a v →
    slotsAgree (R.setting src) st v a f.readAct
      (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point
        f.readAct) = true

/-- An object of the execution was made by the row at a point: before the
step it was not, after it it is, and the strand that stepped executed that
row. -/
def MadeAt (src : SourceProgram) (env : Env) (ms : List (Machine SourcePt)) (o : ObjId) (p : SourcePt) : Prop :=
  ∃ (j : Nat) (n n' : Machine SourcePt) (s : StrandId) (f : Frame SourcePt),
    (fromStart ms)[j]? = some n ∧ (fromStart ms)[j + 1]? = some n' ∧ n.obj? o = none ∧ (n'.obj? o).isSome = true ∧
      stepBy (R.code src) env n s = some n' ∧ Ready n s f ∧ f.point = p

/-- The state of object `o`, where no strand of the machine holds it,
satisfies each invariant the type `ty` carries [INV-2, SHARE-2]. A strand that
holds an object may leave its state without them until the atomic statement
ends, which owes them. -/
def StateMeets (src : SourceProgram) (m : Machine SourcePt) (o : ObjId) (ty : (R.setting src).Ty) : Prop :=
  ∀ w : Owned, (∀ y ∈ m.strands, o ∉ y.holding) →
    m.store.get? { root := .state o, path := [] } = some (.owned w) →
    InvariantsMet (R.setting src) (R.history src m.trace) m.store (.state o) w ty

/-- Each shared object no strand holds has a state that satisfies the
invariants its type carries (`StateMeets`).

- `made`: of an object the execution made, the type is that of the value it
  was made with, in the state of the row that made it.
- `brought`: of an object the execution started with, it is the type a typing
  of the start gives it, under which each state met its invariants at the
  start. The trusted base gives one (`StartFormed.typed`). The typing is
  chapter 7's, so this speaks of the type a symbolic state gives the object
  only where the reader's map between the two is right
  (`DescribePremises.types`, `.bindings`). -/
structure ObjectStatesHold (src : SourceProgram) (env : Env) (start : EntryStart)
    (ms : List (Machine SourcePt)) : Prop where
  made : ∀ m ∈ ms.head?, ∀ (o : ObjId) (p : SourcePt) (acts : List (Act (R.setting src))) (x : String)
    (st : State (R.setting src)) (ty : (R.setting src).Ty),
    R.MadeAt src env ms o p → (SPt.of p, acts, x) ∈ (R.symbolic src).objects →
    R.stateAt src (SPt.of p) = some st → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty →
    R.StateMeets src m o ty
  brought : ∀ m ∈ ms.head?, ∀ (callerTy : String → R.BodyTy) (objectTy : Nat → R.BodyTy),
    StartTyped (R.cells src) (R.bodies src)[0]? ((R.bodies src).constants (Code.consts (R.code src))) start callerTy objectTy →
    StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
      (R.startOf src start).store start objectTy →
    ∀ (i : Nat) (x : StartObject) (ty : (R.setting src).Ty), start.objects[i]? = some x → x.kind = .shared →
      R.ownType src ty = some (objectTy i) → R.StateMeets src m ([], i) ty

/-! #### What a started call was given -/

/-- Whether point `q` is one an activation comes to after the start at point
`start` before it leaves the start's block or comes to the start again: it
stands in a later statement of that block or below one, or it joins a call
started in the block. The joins of a block's calls make a chain, each at the
statement of its start (`joinsAt`), so one of an earlier start's can stand
before this start and come after it. -/
def startReach (start q : SPt) : Bool :=
  q.fn == start.fn && start.pos.dropLast.isPrefixOf q.pos &&
    match start.pos.getLast?, q.pos.drop start.pos.dropLast.length with
    | some i, k :: below => decide (i < k) || (below.isEmpty && (q.phase == 5 || q.phase == 6))
    | _, _ => false

/-- Activation `act` of strand `s` started a call whose result a binding takes
[WAIT-3], by the row of frame `g` at the machine `n`, with `later` before it:
`args` are the values the started function was given, and `acts` and `info`
what the symbolic code has of the start. A call that is a whole statement gives
its caller no postcondition, so none is spoken of. -/
structure StartRow (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId) (act : ActId)
    (n : Machine SourcePt) (later : List (Machine SourcePt)) (g : Frame SourcePt) (args : List (String × Held))
    (acts : List (Act (R.setting src))) (info : CallInfo (R.setting src)) : Prop where
  before : ∃ n', (n' :: n :: later) <:+ ms ∧ n'.strand? s ≠ n.strand? s
  ready : Ready n s g
  own : g.readAct = act
  row : ∃ strand store events entry dest next rel, n.strand? s = some strand ∧
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) n.store [] =
      .ok store events (.start entry args (some dest) next rel)
  given : (SPt.of g.point, acts, info) ∈ (R.symbolic src).starts

/-- Each row the activation came to after the machine that has `later` before
it is one `startReach` admits from `p`, the newest it stands at among them. -/
def InReach (ms : List (Machine SourcePt)) (s : StrandId) (act : ActId) (later : List (Machine SourcePt))
    (p : SPt) : Prop :=
  ∀ n later', (n :: later') <:+ ms → later.length < later'.length → ∀ g, Ready n s g → g.readAct = act →
    startReach p (SPt.of g.point) = true

/-- At point `q`, under every valuation `inputs` admits, the name of each
argument of a started call stands for the value the function was given. The
name can be another name of an older value (`State.canon`), and a state that
gives it a content has it. -/
def ArgumentsKept (src : SourceProgram) (q : SPt) (inputs : SValuation → Prop) (info : CallInfo (R.setting src))
    (args : List (String × Held)) : Prop :=
  ∀ y x h, (y, x) ∈ info.values → (y, h) ∈ args → ∀ st, R.stateAt src q = some st → ∀ v, inputs v →
    contentIn (evalAll (R.setting src) v st) (st.canon x) = some h

/-- The arguments of each call the activation started and is in the reach of
(`InReach`) are kept (`ArgumentsKept`), so its join, which evaluates none of
them, finds what the started function was given [CALL-6]. Of a start whose
block the activation left, or which it came to again, nothing is said: the
names can stand for the values of another passage, which a join of states
brings where this one did not pass the start. -/
def StartedHold (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (inputs : SValuation → Prop) : Prop :=
  ∀ n later g args acts info, R.StartRow src ms s f.readAct n later g args acts info →
    InReach ms s f.readAct later (SPt.of g.point) → R.ArgumentsKept src (SPt.of f.point) inputs info args

/-- What the induction carries at an execution's newest machine: each strand
that executes a row next is at the arrival of a symbolic run that reads the
execution, whose versions follow the store, whose hidden slots hold what the
run names, and which keeps the arguments of the calls the activation started
(`StartedHold`), and the unheld objects' states satisfy their invariants. -/
def Described (src : SourceProgram) (env : Env) (start : EntryStart) : List (Machine SourcePt) → Prop
  | [] => True
  | m :: prior =>
    (∀ s f, Ready m s f → ∃ inputs,
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      R.SlotsHold src f (R.reading src m prior s f) inputs ∧
      R.StartedHold src (m :: prior) s f inputs) ∧
    R.ObjectStatesHold src env start (m :: prior)

/-- The execution so far is described at every machine of it. -/
def DescribedBefore (src : SourceProgram) (env : Env) (start : EntryStart) (prior : List (Machine SourcePt)) : Prop :=
  ∀ ms, ms <:+ prior → R.Described src env start ms

/-- Strand `s` runs in activation `act` at a machine, whatever it still owes. -/
def RunsIn (m : Machine SourcePt) (s : StrandId) (act : ActId) : Prop :=
  ∃ st g callers, m.strand? s = some st ∧ st.mode = .run ∧ st.frames = g :: callers ∧ g.readAct = act

/-- The trace and the store after a row of strand `s` that ends the scopes of
`gone` and leaves the releases `rel`, on the way to frame `f`: with the row's
own events and the consumptions the strand owes of owners the state at the
frame's point still has, whose places are emptied. An owner of a block that
ends on the way is in the store: the edge makes no act for its release, and an
invariant between the ends of two blocks may read one of the outer block. -/
def leftView (src : SourceProgram) (n : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) (r : StrandReach)
    (store : Store) (events : List RowEvent) (gone : List Root) (rel : List (Place × (Owned → List ObjId))) :
    MomentView :=
  let owed := owedConsumes r ((R.stateAt src (SPt.of f.point)).elim gone (endedIn · f.readAct gone)) rel
  { trace := (n.afterRow s store (events ++ owed)).trace
    store := store.emptied ((RowEvent.accesses owed).map (·.place)) }

/-- The trace and the store `t` the arrivals on the way to frame `f` agree with
(`ValidIn`), and the bindings `ends` that leave scope on that way: what the row
the activation left its last point by did is in them, with the end of a call or
a wait that followed; so are the consumptions the strand owes of owners the state at the frame's
point still has, which the row's edge makes by acts (`owedConsumes`); and the
end of the scopes that it leaves is not. A way may pass an invariant between the ends of two blocks,
which reads the bindings of the outer one [REL-6], so each arrival adds the
end of those already left (`ValidIn`).
`CallRow` names that row, whether or not it makes a call.

- An activation that executed no row yet arrives at its entry, in the newest
  machine.
- Of a row that ends scopes or leaves releases it is what the row's own events
  and those consumptions leave (`leftView`).
- Of any other row it is the first machine after it at which the strand runs in
  the activation again. -/
def Moment (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (t : MomentView) (ends : List Root) : Prop :=
  ((∀ n earlier, (n :: earlier) <:+ prior → ∀ g, g.readAct = f.readAct → ¬ Ready n s g) ∧ t = m.view ∧ ends = []) ∨
  ∃ n earlier g strand store events c, CallRow R src prior s f.readAct n earlier g strand store events c ∧
    match c with
    | .scopeExit names rel _ => ends = names.map (Root.binding f.readAct) ∧
        t = R.leftView src n s f strand.reach store events ends rel
    | _ => ends = [] ∧ ∃ n' later, (n' :: later) <:+ (m :: prior) ∧ earlier.length < later.length ∧ RunsIn n' s f.readAct ∧
        (∀ x between, (x :: between) <:+ (m :: prior) → earlier.length < between.length →
          between.length < later.length → ¬ RunsIn x s f.readAct) ∧ t = n'.view

/-- Whether an arrival counts the references of the roots of the state `st` as
valid where the trace `t` does once the bindings of `ends` that the state has no
more have left scope. -/
def validAt {σ : StateSetting} (st : State σ) (act : ActId) (t : Array Event) (ends : List Root) (a : ArrivalAt σ) :
    Bool :=
  st.roots.all fun r => σ.refValid a.history (.binding act r.1) ==
    Kernel.refValid (t.push ⟨[], .scopeEnd (endedIn st act ends), [], false⟩)
      (.binding act r.1)

/-- Whether an arrival's store has what the store `s` holds at the place of
each ordinary root of the state `st`, and at the places the reference there
selects, where the arrival counts it as valid. A root that has left scope is no
root of the state, so it is compared where it still stands.

It is of the roots `s` holds something at. An edge's acts can have a root no
machine has: a propagation keeps the outcome in one while it reads the payload
[ERR-3]. A formal referent is reached by the reference its parameter holds,
whose places are compared. An ended reference is left out, since another
strand may write the state of an object it went into. -/
def holdsAt {σ : StateSetting} (st : State σ) (s : Store) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun r => (st.formal? r.1).isSome || (a.place r.1).all fun p => (s.get? p).all fun h =>
    sameHeld (a.store.get? p) (some h) &&
      (!σ.refValid a.history p.root || (heldPlaces h).all fun q => sameHeld (a.store.get? q) (s.get? q))

/-- Whether each root of the state `st` that is a binding is placed at that
binding of the activation `act`, as `placesAt` places it. An act that binds one
gives it any place apart from the others (`ActTaken`), so without this nothing
said that a root an edge both binds and leaves stands where the machine has
it. A root that a reference of the activation refers to is a place elsewhere
(`referentBinding`). -/
def bindingsPlaced {σ : StateSetting} (st : State σ) (act : ActId) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun r => (referentBinding r.1).isSome || a.place r.1 == some (.binding act r.1)

/-- An arrival of activation `act` at a point agrees with the moment `t`: its
bindings are the machine's (`bindingsPlaced`), it counts references as valid as
the trace does with the ends so far (`validAt`), and its store has what the
moment's holds at each ordinary root the state there has (`holdsAt`). `Settles`
compares only the last arrival of a way, whose state has lost the roots that
left on it. -/
def ValidIn (src : SourceProgram) (act : ActId) (t : MomentView) (ends : List Root) (p : SPt)
    (a : ArrivalAt (R.setting src)) : Prop :=
  ∀ st, R.stateAt src p = some st →
    bindingsPlaced st act a = true ∧ validAt st act t.trace ends a = true ∧ holdsAt st t.store a = true

/-- A way whose arrivals agree with the moment `t` and the ends of `ends`
(`ValidIn`), and that passes no point where a machine stands, as a step's way
passes none on its way to its last (`StepWay`). -/
abbrev WayIn (src : SourceProgram) (act : ActId) (t : MomentView) (ends : List Root) (p : SPt)
    (a : ArrivalAt (R.setting src)) (before : SValuation → Prop) (q : SPt) (b : ArrivalAt (R.setting src))
    (after : SValuation → Prop) : Prop :=
  SymChain (R.symbolic src) (R.derives src) (fun x c => x.tag ≠ "" ∧ R.ValidIn src act t ends x c) p a before q b after

/-- What is left of a step's way (`StepWay`) at a point it came to: nothing at
its end, else the way from a point where no machine stands. -/
def RestOfWay (src : SourceProgram) (passes : SPt → ArrivalAt (R.setting src) → Prop) (p : SPt)
    (a : ArrivalAt (R.setting src)) (before : SValuation → Prop) (q : SPt) (b : ArrivalAt (R.setting src))
    (after : SValuation → Prop) : Prop :=
  (p = q ∧ a = b ∧ before = after) ∨ (p.tag ≠ "" ∧ R.StepWay src passes p a before q b after)

/-- Where the way to the arrival of frame `f` begins, with the valuations
there.

- `entry`: an activation that had not arrived before begins at its function's
  entry, at the reading of the newest machine.
- `row`: after a row that makes no call, at the point of the row and the
  reading of the machine that ran it, the row `Moment` names.
- `returned`: after a call, at its continuation, where the return leads from
  the reading of the machine that made the call, with what the machine in
  which that call ended and the one it goes on from give the arrival after it
  (`CallEnds`, `Control.goesOnFrom`, `CallLeaves`).

An arrival of an earlier passage of a loop is a run's too (`Traced`), and what
chapter 7 judges at the row's node says nothing of it. -/
inductive Begins (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | entry (start : SPt) (sig : EntrySig (R.setting src)) (inputs : SValuation → Prop) :
      R.lastPoint src prior s f = none → SymCode.into (R.symbolic src) start = .entry sig →
      Begins src m prior s f start (R.reading src m prior s f) inputs
  | row (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (strand : Strand SourcePt)
      (store : Store) (events : List RowEvent) (c : Control SourcePt) (inputs : SValuation → Prop) :
      CallRow R src prior s f.readAct made earlier g strand store events c →
      Begins src m prior s f (SPt.of g.point) (R.reading src made earlier s g) inputs
  | returned (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
      (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (c : Control SourcePt)
      (atEnd : Machine SourcePt) (start : SPt) (a1 a2 b : ArrivalAt (R.setting src))
      (before args after : SValuation → Prop) :
      CallRow R src prior s f.readAct made earlier g strand store events c →
      CallEnds R src prior s made earlier g store events [] atEnd c →
      R.Traced src s f.readAct (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) before →
      SymReturn (R.symbolic src) (R.derives src) (SPt.of g.point) (R.reading src made earlier s g) before
        a1 args a2 start b after →
      R.CallLeaves src (c.goesOnFrom made atEnd) atEnd (SPt.of g.point) start a1 args a2 →
      Begins src m prior s f start b after

/-- A run of the activation stands at `p` on the way to a machine's arrival:
a way that begins where that of the step does (`Begins`) leads there, and the
transfer from there to `q` and more reach the point of frame `f`, where the
last arrival settles into the machine's. The arrivals after the first agree
with that moment (`Moment`, `ValidIn`), and those between the first and the
last stand where no machine does, as on the way of one step. -/
def OnTheWay (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (p : SPt) (a : ArrivalAt (R.setting src)) (before : SValuation → Prop)
    (q : SPt) (b : ArrivalAt (R.setting src)) (after : SValuation → Prop) : Prop :=
  R.Traced src s f.readAct (m :: prior) p a before ∧
    ∃ t ends, R.Moment src m prior s f t ends ∧
    (∃ start a0 from0, R.Begins src m prior s f start a0 from0 ∧ R.WayIn src f.readAct t ends start a0 from0 p a before) ∧
    R.ValidIn src f.readAct t ends q b ∧
    ∃ last to_, R.RestOfWay src (R.ValidIn src f.readAct t ends) q b after (SPt.of f.point) last to_ ∧
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f)

/-- The arguments of a started call are kept from where a way of one step
begins, or, where the row the way leaves is the start itself, from its first
transfer on, whose acts evaluate them. -/
def KeptFrom (src : SourceProgram) (passes : SPt → ArrivalAt (R.setting src) → Prop) (p : SPt)
    (a : ArrivalAt (R.setting src)) (before : SValuation → Prop) (r : SPt) (d : ArrivalAt (R.setting src))
    (after : SValuation → Prop) (info : CallInfo (R.setting src)) (args : List (String × Held)) : Prop :=
  R.ArgumentsKept src p before info args ∨
    ∃ q b here, SymStep (R.symbolic src) (R.derives src) p a before q b here ∧ passes q b ∧
      ((q = r ∧ b = d ∧ here = after) ∨ (q.tag ≠ "" ∧ R.StepWay src passes q b here r d after)) ∧
      R.ArgumentsKept src q here info args

/-- A frame's arrival is reached from a run of its activation at `start`, where
the way to it begins (`Begins`), by the way of one step (`StepWay`), which
agrees with its moment (`Moment`, `ValidIn`); the versions there follow the
store, and the hidden slots hold what the run names. The run stands where the
joins took what the activation had recorded before the step, and the way has the
arguments of each call the activation started and is in the reach of
(`KeptFrom`). That the last arrival has them (`StartedHold`) follows, as every
transfer keeps what a name stands for (`DescribeProof/StartedCalls.lean`). -/
def ReachedFrom (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (start : SPt) : Prop :=
  ∃ a0 from0 last to_, R.Traced src s f.readAct (m :: prior) start a0 from0 ∧ R.Begins src m prior s f start a0 from0 ∧
    a0.took = R.tookBefore src prior s f.readAct ∧
    (∃ t ends, R.Moment src m prior s f t ends ∧
      R.StepWay src (R.ValidIn src f.readAct t ends) start a0 from0 (SPt.of f.point) last to_ ∧
      ∀ n later g args acts info, R.StartRow src (m :: prior) s f.readAct n later g args acts info →
        InReach (m :: prior) s f.readAct later (SPt.of g.point) →
        R.KeptFrom src (R.ValidIn src f.readAct t ends) start a0 from0 (SPt.of f.point) last to_ info args) ∧
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) ∧
    VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_ ∧
    R.SlotsHold src f (R.reading src m prior s f) to_

/-- What a function's end reads of its parameters is there as the machine has
it. `last` is the arrival at the end, `a` the one at the row that returns, and
`atEnd` the machine after the row's own events. The two arrivals have one entry
store and one place of each parameter. Where a parameter was given a reference,
the store of `last` holds at each place of it what `atEnd` holds, and its
history counts the reference valid as the trace of `atEnd` does: at the binding
that keeps what the function was given (`entryName`), where a postcondition
reads it [MSR-3]. Of another root or another place nothing is said. The two
histories need not be equal: `last` reads the row's events by the acts of an
edge. -/
def EndReads (src : SourceProgram) (act : ActId) (fn : String) (last a : ArrivalAt (R.setting src))
    (atEnd : Machine SourcePt) : Prop :=
  last.entry = a.entry ∧
    ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = fn → ∀ x ∈ sig.params.map (·.1),
      last.place x = a.place x ∧
        ∀ p h, last.place x = some p → last.entry.get? p = some h → (∀ w, h ≠ .owned w) →
          (∀ q ∈ heldPlaces h, last.store.get? q = atEnd.store.get? q) ∧
            (R.setting src).refValid last.history (.binding act (entryName x)) =
              (R.setting src).refValid (R.history src atEnd.trace) (.binding act (entryName x))

/-- The activation of a frame, whose row returns `rs` from the machine `n`,
with `later` before it, is at an end of the symbolic code that names the value
it returns, and reads there what the machine holds (`EndReads`). `atEnd` is
the machine after the row's events (`Machine.afterRow`), as `FrameReturns`
has it. -/
def EndsAt (src : SourceProgram) (n : Machine SourcePt) (later : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (rs : List Owned) (atEnd : Machine SourcePt) : Prop :=
  ∃ x ∈ (R.symbolic src).exits, { x.point with tag := "" } = SPt.of f.point ∧
    ∃ last to_, R.Traced src s f.readAct (n :: later) x.point last to_ ∧
      R.EndReads src f.act f.point.fn last (R.reading src n later s f) atEnd ∧
      ∀ st, R.stateAt src x.point = some st → ∀ v, to_ v → CoversUnder (R.setting src) st last v →
        contentIn (evalAll (R.setting src) v st) (st.canon x.value) = some (.owned (packResults rs))

/-- A run up to a site that is undefined: the acts before it are taken, and
under every valuation the run then admits no store admits the act there
(`UndefinedBefore`). -/
def SiteReached (src : SourceProgram) : Prop :=
  ∃ (p : SPt) (st : State (R.setting src)) (acts pre rest post : List (Act (R.setting src)))
    (act : Act (R.setting src)) (a a' : ArrivalAt (R.setting src)) (prior out : SValuation → Prop),
    (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧ R.stateAt src p = some st ∧
      R.Run src p a prior ∧ acts = pre ++ rest ++ act :: post ∧
      ActsTaken (R.setting src) st pre a a' prior out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a' v →
        UndefinedBefore (R.setting src) (st.applyAll pre) v pre rest act

end Reader

variable {R : Reader}

/-- EFF-5's judgment of a call holds in the store of the machine that makes it
(`ArgumentsApart`): at each running frame of `m` whose row ends with a call or
a start, over the node of chapter 9's view the point stands at.
`comparedCallsApart` (`DescribeProof/ComparedCalls.lean`) proves it at one
machine from the answers of the states there and of the function's row
(`RowApartHoldsAt`, which `RowApartSound` gives where no parallel group's
permission was taken, and `RowRangesApartHoldsAt`); #1967 takes it of the
machines so far, in the induction that gives those answers. The start of an execution is no step: what its
arguments meet is the trusted base's. -/
def ComparedCallsApart (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) : Prop :=
  ∀ (s : StrandId) (st : Strand SourcePt) (fr : Frame SourcePt) (fn : String) (i : Nat) (site : CallSite)
    (callee : Boundary R.BodyTy R.Clause) (store : Store) (evs : List RowEvent) (ctl : Control SourcePt)
    (args : List (String × Held)),
    RunningFrame (R.started src start received) env m s st fr → (w.realization src).site fr.point = some (fn, i) →
    (∃ f b, (R.functions src).fn? fn = some f ∧ f.body = some b ∧ (b.node i).callSite? = some site) →
    boundaryOf (R.functions src) site.callee = some callee →
    execRow st.reach (Code.rowAt (R.code src) fr.point fr.act) m.store [] = .ok store evs ctl →
    ctl.passed = some args →
    letI := R.bodyTypes src; ArgumentsApart (w.realization src) m fr fn i site callee args

/-- Chapter 7's callees are the functions the symbolic code names. Each node a
point of the code stands at is of the point's function, which the source
declares, by the name chapter 9's view gives it (`functions`); and where the
node of a point ends with a call, the call the symbolic code makes there is of
that callee (`calls`), as `sameNode` has it of chapter 9's node. -/
structure CalleesNamed (w : Witness R) (src : SourceProgram) : Prop where
  functions : ∀ (p : SourcePt) (k n : Nat), w.nodeOf.node p = some (k, n) →
    ∃ f ∈ (R.source src).fns, f.name = w.views.name k ∧ p.fn = f.name
  calls : ∀ (p : SourcePt) (k j : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy) (e : Ev R.BodyTy) (callee : Nat)
    (writes : List (RPlace R.BodyTy)), w.nodeOf.node p = some (k, j) → (R.bodies src)[k]? = some b →
    b.nodes[j]? = some node → node.evs.getLast? = some e → e.callee = some (callee, writes) →
    ∀ q before (info : CallInfo (R.setting src)) after,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after → info.callee = w.views.name callee

/-- Each value of the type `ty` a reference names in a store, or of its element
type where it is a range, is `proper` where it has its type's shape. A value
with a part moved out has not. -/
def ReferentProper (w : Witness R) (src : SourceProgram) (s : Store) (ty : (R.setting src).Ty) (h : Held) : Prop :=
  (∀ p ks, h = .ref p ks → ∀ u t, ownedAt s p = some u → R.ownType src ty = some t →
    fitsTy (R.cells src) t u = true → w.proper src ty u = true) ∧
  ∀ b es ks, h = .range b es ks → ∀ el, (R.setting src).element ty = some el → ∀ p ∈ es, ∀ u t,
    ownedAt s p = some u → R.ownType src el = some t → fitsTy (R.cells src) t u = true → w.proper src el u = true

/-- What each reference a call passes names is `proper` where the call's row
ends, and again where the callee ends if the reference is still valid there. It
says nothing of the machines between, at which a write may stand between two
that keep a value proper together. -/
def PassedProper (w : Witness R) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events entry passed dests resume,
    CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume) →
    ∀ q before (info : CallInfo (R.setting src)) after,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    ∀ x ty rty v, (x, ty) ∈ info.ctx.params → (R.setting src).referent ty = some rty → (x, v) ∈ passed →
      ReferentProper w src store rty v ∧
        ∀ h rs atEnd, CalleeEnds R src prior s g.act earlier h rs atEnd →
          refValid atEnd.trace (.binding h.act (entryName x)) = true → ReferentProper w src atEnd.store rty v

/-- What an activation of `b` receives in `args` keeps what the contract of
`callee`, its boundary, reads apart from what the body's row writes, as EFF-5
has it of a call: no place the row writes lies strictly above what a passed
reference the contract reads through selects, or at or above its range's base
or a key set it depends on. -/
def ReadsKeptApart {T K : Type} [TypeSys T] [ContractReads K] (callee : Boundary T K) (b : Body T)
    (args : List (String × Held)) (store : Store) (act : ActId) : Prop :=
  ∀ rd ∈ callee.contractReads, ∀ v ts,
    (entryName rd.read.param, v) ∈ args → v.targets = some ts → ∀ c ∈ writeEntryPlaces store b act,
      (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false

/-- What the implementation passes the entry function keeps the entry's contract
reads apart from its writes (`ReadsKeptApart`). The row is chapter 7's, each
path cut before its first position or window part, as the calls' are
(`cutCallOk`). -/
def EntryReadsApart (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∀ b, (R.bodies src)[0]? = some b → ∀ callee, boundaryOf (R.functions src) (w.views.name 0) = some callee →
    ReadsKeptApart callee b start.args (Machine.start (R.started src start received)).store start.act

/-- What an activation that a row entered finds at its first arrival, of the regions a
caller compares: each position has one value in the entry's reading and in chapter 9's
(`EntryPositionsRead`), and what each reference parameter leads to has the parameter's
type (`ParametersTyped`). It speaks of the machine and of the arguments there. It takes
neither that the arrival is described nor that the arguments are apart, which
`EntriesDescribed` proves with it. Item #814 owes it, with `ParametersReachStorage`. -/
def EntriesRead (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed) :
    Prop :=
  letI := R.bodyTypes src
  ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m → prior ≠ [] →
    ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → R.lastPoint src prior s f = none →
      ∀ g ∈ (R.source src).fns, f.point = entryOf g → ∀ sig, (R.stateParams src).entry g = some sig →
        ∀ i j body fn b n o, w.nodeOf.node f.point = some (i, j) → (R.bodies src)[i]? = some body →
          viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o) →
          RegionReads.EntryPositionsRead (R.setting src) fn.boundary o (w.callVal m f) sig
              (entryFrame (R.setting src) sig (R.reading src m prior s f)).roots m.store ∧
            ∃ rt, RegionReads.ParametersTyped (R.cells src) rt m.store f.act body.params

/-- What each piece takes of a program, and the composition with them: that
it is accepted, by a reading that is true of its records and under a trusted
base that is correct; the laws of the setting and the soundness of the
derivation; that the setting reads the validity of references of the trace
(`validity`); and what the other chapters' statements take. `callsRead` says
that chapter 9's boundaries are those of the source, one map giving each of its
types the setting's: without it EFF-5's judgment says nothing of the calls the
symbolic code compares. `compared` is EFF-5's judgment in the store of each
call (`ComparedCallsApart`) of an execution that took no parallel group's
permission. `apart` says that the function's row and contract hold two places
apart in the store of each such machine (`RowApartHoldsAt`), and `ranges` that
they do for the elements a range still has where its window lost others
(`RowRangesApartHoldsAt`). `own` says it of the entries of one parameter that EFF-5
compares (`OwnEntriesApartHoldsAt`; #1967, as `apart` and `ranges`). `writes` says that
chapters 7 and 9 list each write the acts make through a reference (`WriteActsListed`;
#2170), without which the row's entry for the write says nothing of the act. No proof
takes it yet: #814 needs it for `ParametersReach.reached`.
`regions` says that the regions a state reads of a parameter are the paths
chapter 9 compares (`RegionsListed`; #2170), and `ends` that none goes on after a
selection of many elements, below which a path selects nothing
(`AllSelectionsEnd`; #2090 takes the condition away). `entries` says what `regions`
does of the regions a caller compares at a function's entry (`EntryRegionsListed`;
#2170), and `entered` what an activation finds of them there (`EntriesRead`; #814).
`runs` says that a point is one node in the views of chapters 7 and 9, which read one
value for a symbol there (`RunsAgree`; #762 for the nodes and #2088 for the values).

`paths` and `summaries` say of chapter 9's view what the reading of a program
gives (#2170, #762): place resolution takes a path step by step
(`PathsResolveByStep`), and no path of a row or a contract names an unknown
descendant. With them EFF-5's judgment of a
contract's read says what no write of the call lies above (`ReturnsReadThere`).
`tails` is a limit, as `RowPremises.modeled` is: the construct table has no row
for `return musttail f(..)`, so the bodies hand over to no activation in place.
#1848 writes the row; #1889 makes chapter 7 accept the calls and removes the
limit.

`callees` says that the views name one callee at each call (`CalleesNamed`), so
what the callee's clauses read is what EFF-5 compared; the reading of a program
gives it (#2170). `typed` is the definition of the setting's judgment of a
value: chapter 7's shape and `Witness.proper` (#2087). `proper` takes the second
only of what a call's references name, at the call and at the callee's end
(#2130). `entryReads` is EFF-5's comparison of the entry's own arguments
(`EntryReadsApart`), which no call in the program makes; it has the limit the
calls have (#2018).

`types` and `bindings` say that chapter 7's view of the program gives its
types and bindings the types this part's view does (`Reader.ownType`). The
body of a function is the one the witness maps the function's points to. An
object the execution starts with has a type in chapter 7's view alone, and
its handles reach the atomic statements through the bindings of both.

`places` says that the types of values in places are the setting's step by step
(`PlaceTypes`), and `points` that the two maps of the witness agree on the function
a point is of: the body its node is in is the one chapter 9's function of that name
is read as. -/
structure DescribePremises (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src)
  bindings : ∀ f ∈ (R.source src).fns, ∀ (p : SourcePt) (k n : Nat) (b : Body R.BodyTy),
    p.fn = f.name → w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b →
      BindingsMatch (R.params src) (R.stateParams src) (R.source src) (R.ownType src) f b
  places : ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf
  points : ∀ (p : SourcePt) (k n : Nat), w.nodeOf.node p = some (k, n) → w.views.name k = p.fn
  base : R.TrustedBase permits src env start
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  validity : ReadsTrace (R.setting src) (R.history src)
  ownership : OwnershipPremises w src env start received
  calls : CallPremises w src env start received
  contexts : ContextPremises w src env start received
  rows : RowPremises w src env start received
  callsRead : letI := R.bodyTypes src; ∃ tyOf : R.BodyTy → (R.setting src).Ty,
    CallReading (R.source src) (R.stateParams src) tyOf (R.functions src)
  compared : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    ComparedCallsApart w src env start received m
  paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src)
  summaries : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary
  tails : ∀ b ∈ R.bodies src, ∀ node ∈ b.nodes, node.transfers = false
  callees : CalleesNamed w src
  typed : ∀ (t : (R.setting src).Ty) (s : R.BodyTy), R.ownType src t = some s →
    ∀ u, (R.setting src).typed u t = (fitsTy (R.cells src) s u && w.proper src t u)
  proper : RaceFreeRuns (R.started src start received) env → ∀ m prior,
    Execution (R.started src start received) env (m :: prior) → PassedProper w src prior
  entryReads : EntryReadsApart w src start received
  apart : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  ranges : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  own : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; OwnEntriesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  writes : WriteActsListed ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node (R.bodies src)
    (writtenPaths (R.functions src) (R.nodeStates src) w.views)
  regions : letI := R.bodyTypes src
    RegionReads.RegionsListed (R.setting src) (R.cells src) ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node
      (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src))
  entries : letI := R.bodyTypes src
    RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
      ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
      w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  entered : RaceFreeRuns (R.started src start received) env → EntriesRead w src env start received
  runs : RunsAgree w.views w.nodeOf.node (w.realization src) w.ownVal

/-- What a piece takes of one execution in which no overlap site's permission is
taken: every machine before the newest is described. -/
structure DescribedSoFar (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  execution : Execution (R.started src start received) env (m :: prior)
  inOrder : NoneTaken m
  before : R.DescribedBefore src env start prior

/-- A statement of every program a piece takes, where no execution has a race,
and of every execution of it in which no overlap site's permission is taken. -/
def EveryDescribed (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        DescribedSoFar (R := R) src env start received m prior → S R src env start m prior

/-! ## Piece 1: the symbolic code is formed (#1910) -/

/-- The symbolic code of an accepted program read truly is formed: `srcCode`
orders its points, and each transfer is formed in the states before it.
Acceptance asks the second itself (`codeFormed_of`), so what a proof adds is
the order. -/
def AcceptedCodeFormed : Prop :=
  ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    CodeFormed (R.setting src) (R.symbolic src) (R.derives src)

/-! ## Piece 5: other sources and atomic statements (#2021, #2011) -/

/-- What the steps of other sources and the atomic statements keep.

- `others`: a step that leaves a ready strand's record as it was leaves what
  the state at its point reads as it was, the condition of `SymRun.others`,
  makes no reference of its roots valid (`ValidFrom`), the versions still follow
  the store, and the hidden slots still hold what the run names.
- `waits`: so do the steps while a strand waits at the guard of an atomic
  statement, since the machine at which its row began.
- `apart`: no root of a state reads under the state of an object that a
  strand executing or waiting there does not hold, so an atomic statement's
  state gets a root of its own (`AtomicPlacement`).
- `guarded`: where a strand waits at an atomic statement whose object no other
  strand holds, the object's state is a value of the type the statement's act
  gives it, and satisfies the invariants that type carries. The act adds both
  to the state at the block's entry, and `ObjectStatesHold` speaks of the type
  the object was made with, or has in a typing of the start. -/
structure OthersKeep (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  others : ∀ m0 before, prior = m0 :: before → ∀ s f, Ready m s f → m.strand? s = m0.strand? s →
    ∀ inputs, R.Traced src s f.readAct (m0 :: before) (SPt.of f.point) (R.reading src m0 before s f) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m0 before s f)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src m0 before s f) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f).took ∧
        (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m0 before s f) inputs →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs) ∧
        (R.SlotsHold src f (R.reading src m0 before s f) inputs →
          R.SlotsHold src f (R.reading src m prior s f) inputs)
  waits : ∀ m0 before, (m0 :: before) <:+ prior → ∀ s f o header seen next st callers,
    Ready m0 s f → m.strand? s = some st → st.pending = [] → st.mode = .atomic o header seen next →
    st.frames = f :: callers → (∀ n later, (n :: later) <:+ (m :: prior) → before.length < later.length →
      ∀ g, ¬ Ready n s g) →
    ∀ inputs, R.Traced src s f.readAct (m0 :: before) (SPt.of f.point) (R.reading src m0 before s f) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m0 before s f)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src m0 before s f) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f).took
  apart : ∀ s f st callers o, m.strand? s = some st → st.frames = f :: callers → o ∉ st.holding →
    ∀ state, R.stateAt src (SPt.of f.point) = some state →
      storeRootApart state (R.reading src m prior s f) (.state o) = true
  guarded : ∀ s f st callers o header seen next, m.strand? s = some st → st.pending = [] →
    st.mode = .atomic o header seen next → st.frames = f :: callers →
    (∀ y ∈ m.strands, y.id ≠ s → o ∉ y.holding) →
    ∀ st0 acts root ver ty site, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      Act.atomic root ver ty site ∈ acts →
      ∃ w, m.store.get? { root := .state o, path := [] } = some (.owned w) ∧
        typedHeld (R.setting src) (.owned w) ty = true ∧
        ∀ k ∈ (R.setting src).carries ty,
          Holds (R.setting src).toRelSetting
            { entry := m.store, now := m.store, history := R.history src m.trace,
              roots := [{ name := ((R.setting src).carriedClause k).1, root := .state o, held := .owned w, ty }] }
            ((R.setting src).carriedClause k).2

/-- Of every ready strand of an execution in which no overlap site's permission
is taken, one that ran a site's members in order among them. A member reads the
bindings of the activation that reached the site, which are not of its frame's
own activation; a proof takes `SiteFramesStand` for whose they are.

The state at the point where a strand waits covers its arrival
(`StepStaysCovered`), which gives `guarded` the handle the statement's row
read. A row's acts are no premise: `RowTakesActs` takes this statement. -/
def OthersAndAtomic : Prop := StepStaysCovered → AcceptedCodeFormed → EveryDescribed fun R src env _ m prior =>
  OthersKeep R src env m prior

/-- The origins whose activations a strand runs where its members run in order:
its own, and each member begun in order by one of them. A machine lists its
members in the order they began, so a member's own come after it. -/
def Machine.originsRun {P : Type} (m : Machine P) (s : StrandId) : List StrandId :=
  m.members.foldl (fun os x => if !x.2.taken && os.contains x.2.origin then x.1 :: os else os) [s]

/-- Below each frame of a stack at a member's point stands a frame of the
activation that reached the site. -/
def callersStand : List (Frame SourcePt) → Bool
  | [] => true
  | f :: below => (f.point.caller.all fun act => below.any (·.act == act)) && callersStand below

/-- What a machine that ran members in order holds of whose activations its
strands' frames are.

- Each frame's activation, and each a strand still has to drop, is of an
  origin the strand runs (`Machine.originsRun`).
- The activation a member's statement belongs to waits below the member's
  frame, on the same strand's stack (`callersStand`).
- No two strands run one origin.

So the activation a frame is read in (`Frame.readAct`) is of an origin its own
strand runs, and of none another strand does. -/
def SiteFrames (m : Machine SourcePt) : Prop :=
  (∀ st ∈ m.strands, (∀ f ∈ st.frames, f.act.1 ∈ m.originsRun st.id) ∧
      ∀ act ∈ st.pending.filterMap (fun | .drop act => some act | _ => none), act.1 ∈ m.originsRun st.id) ∧
    (∀ st ∈ m.strands, callersStand st.frames = true) ∧
    ∀ st ∈ m.strands, ∀ st' ∈ m.strands, ∀ o ∈ m.originsRun st.id, o ∈ m.originsRun st'.id → st.id = st'.id

instance (m : Machine SourcePt) : Decidable (SiteFrames m) := by
  unfold SiteFrames
  infer_instance

/-- Every machine of an execution in which no overlap site's permission is
taken is one, after its members have run too (#2024). It is what a site adds to
the proof of `OthersAndAtomic`. -/
def SiteFramesStand : Prop := EveryDescribed fun _ _ _ _ m _ => SiteFrames m

/-! ## Piece 2: a row and the acts of its edge -/

/-- Whether a row that ends so evaluated the arguments of the call at its
point. The join of a started call evaluates none: the start did. The row that
begins an overlap site evaluates none either: its point is the first member's
statement, and that call's arguments are evaluated at the member's entry, whose
row is the statement's own (`SiteCode.member_row`). -/
def Control.evaluatesArguments {P : Type} : Control P → Bool
  | .joinOne _ _ | .overlap _ _ _ => false
  | _ => true

/-- What the evaluation of a call's arguments gives, of a row at a point that
makes a call: from the row's arrival `a` the acts before the call are taken to
`a1`, and the values the call is given are the row's. Those acts make no
binding of the activation and no store its entry, so every root keeps its
place, and they pass no join, so the arrival keeps what the joins took.

`store`, `events` and `c` are what the row of the frame `f` ended with in the
machine `m`. The store after the acts, `a1`'s, is that one but where the row
wrote a result after them, which only a call made in place does. A row that
enters a body writes nothing, and the two differ only at a destination it left
empty: an in-place update takes its target's value, which the acts read, and
leaves it to the return to put one there [OP-12]. So they agree at the target
of `x = f(&x)`. Where the row enters a body or starts a call, its activation's
arguments are the values. Where it carries the call out in place, the operation
it ran had them as operands. The operation ran once, so its operands and its
result are the same whatever valuation reads them, and `a1` is where that
evaluation left the row (`CalledInPlace`): in its store, with exactly the
references valid that are after its records. It is said of no row that
evaluates none
(`Control.evaluatesArguments`). -/
def ArgumentsGiven (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (before : List (Act (R.setting src))) (info : CallInfo (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop :=
  ActsTaken (R.setting src) st before a a1 inputs values ∧ a1.entry = a.entry ∧ a1.place = a.place ∧
    a1.took = a.took ∧
    (∀ q : Place,
      (match c with
        | .call _ _ dests _ => ∀ d ∈ dests, store.get? d = none → d.overlaps q = false
        | _ => ∀ x ∈ RowEvent.accesses events, x.kind = .write → x.place.overlaps q = false) →
      a1.store.get? q = store.get? q) ∧
    match c with
    | .call _ args _ _ | .start _ args _ _ _ =>
      ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧ ∀ e ∈ params, (e.name, e.held) ∈ args
    | _ => ∃ own r targs ws, CalledInPlace R src m s f info.callee targs a1.store own r ∧
        ValidAs m s f.readAct own (st.applyAll before) a1 ∧
        (R.params src).operation info.callee targs ws = .ok r ∧
        ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
          ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
            params.map (·.held) = ws.map Held.owned

/-- The acts that evaluate a call's arguments are taken, to some arrival and
with some values (`ArgumentsGiven`). -/
def ArgumentsTaken (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (st : State (R.setting src)) (before : List (Act (R.setting src))) (info : CallInfo (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) (store : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  ∃ a1 values, ArgumentsGiven R src m s f st before info a inputs store events c a1 values

/-- What a row that evaluates a call's arguments takes of them: the acts that do
(`ArgumentsTaken`). It opens no atomic statement's state.

- `calls`: a row at a point that makes a call, where it evaluates the arguments
  (`Control.evaluatesArguments`). What the call then gives is
  `EntriesAndReturns`'.
- `starts`: a row that starts a call, whether or not a binding takes the result
  [WAIT-3]. The start owes the callee's requirements (`SrcCode.owedCalls`), so
  what the started function finds at its entry is read here; its join, where it
  has one, is a point that makes the call. -/
structure CallsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  calls : R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ q before info after st inputs,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after →
      R.stateAt src (SPt.of f.point) = some st →
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events c,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
      c.evaluatesArguments = true →
      (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
        ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c
  starts : R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ before info st inputs,
      (SPt.of f.point, before, info) ∈ (R.symbolic src).starts →
      R.stateAt src (SPt.of f.point) = some st →
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events entry args dest next rel,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
        .ok store events (.start entry args dest next rel) →
      (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
        ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events
          (.start entry args dest next rel)

/-- What each form of a statement's row is of its edge, but for a call.

- `arrives`: where the activation arrived before at a point that makes no
  call, its arrival is reached from a run there: the row's edge is the way,
  its acts taken as the row took them, among them that each write is apart
  from what another root reads (`PlaceApart`), and the versions of the
  reference parameters' referents follow the store there. The step of an
  overlap member's return makes no edge of a row (`SiteStepsTake.returns`).
- `ends`: a row that returns, at a point that makes no call, is at an end that
  names what it returns. A member's return ends no activation of the source.
- `stops`: a strand that is stuck for a reason of an operation's reached a site
  that is undefined, at a row or in the guard of an atomic statement. -/
structure FormsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  arrives : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    p.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of p) → R.ReachedFrom src m prior s f (SPt.of p)
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    f.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)
  stops : R.Described src env start (m :: prior) → ∀ s why, stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations → R.SiteReached src

/-- What a row executed is of its edge: what its form is, and that the arguments
of a call it makes or starts are taken. -/
structure RowsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop extends FormsTake R src env start m prior where
  calls : CallsTake R src env start m prior

/-- A row takes the acts of its edge, where other sources keep what a state
reads and give an atomic statement's state a place of its own. The state at
each point covers the arrivals there, so what acceptance derived in it holds. -/
def RowTakesActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → EveryDescribed RowsTake

section Live

variable {σ : StateSetting}

/-- What an act taken from the arrival `a` ends of references [REF-2]: the event
of the place it changes, or of the root that leaves. A binding's coming to exist
changes a place nothing referred to. -/
def Act.ends (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Option (InvEv Place Root)
  | .write root place w _ => (placeUnder σ st v root place).map w.event
  | .through ref place w _ =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => (throughPlace σ st v a.store ref t place).map w.event
    | _ => none
  | .leave root => some (.scopeEnd (a.leaving root))
  | _ => none

/-- Whether an act gives a reference a name before a binding holds it. -/
def Act.givesReference : Act σ → Bool
  | .form .. | .formRange .. | .refPart .. | .slice .. | .atomic .. | .read .. => true
  | _ => false

/-- The reference that an act takes a part of, or another run of. -/
def Act.parent? : Act σ → Option String
  | .slice _ _ ref .. | .refPart _ ref .. => some ref
  | .formRange _ _ _ _ _ (.interval _ _ _ parent) _ => parent
  | _ => none

/-- The acts are taken from the arrival `a` in the state `st` to `b`, and none
of them ends a reference that holds `h`. -/
inductive TakenSparing (h : Held) :
    State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ → (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) : TakenSparing h st [] a a prior prior
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' b : ArrivalAt σ) (prior mid out : SValuation → Prop) :
      (∀ v, prior v → CoversUnder σ st a v → ∀ ev, act.ends st v a = some ev → h.endedBy ev = false) →
      ActsTaken σ st [act] a a' prior mid → TakenSparing h (st.perform act) acts a' b mid out →
      TakenSparing h st (act :: acts) a b prior out

/-- The reference value `ref` is live after some acts of an edge, which lead from
the arrival `a0` in the state `st` to `a`, under a valuation they admit.

- `held`: a valid binding of the state holds it (`heldReferenceValid`, `State.holdersOf`).
- `made`: one of the acts gave it its name (`Act.givesReference`), and no act
  since ends it. An act that takes a part or a run of a reference takes it of one
  that is live there. That is asked here because `refPart` and `sliceAt` count an
  unheld reference whatever has happened since it was formed (`referenceValid`), and
  `rangeAt` reads its validity of the history alone, which no act constrains for it.

A reference that an act of the edge made and a later one ended is not live: a
block whose last statement puts a reference to its own binding into an outer one
makes it and ends it on one edge. -/
inductive LiveReference (st : State σ) (a0 : ArrivalAt σ) (inputs : SValuation → Prop) :
    List (Act σ) → ArrivalAt σ → (SValuation → Prop) → SValuation → String → Prop
  | held (acts : List (Act σ)) (a : ArrivalAt σ) (out : SValuation → Prop) (v : SValuation) (ref : String) :
      heldReferenceValid (st.applyAll acts) a v ref = true →
      (st.applyAll acts).holdersOf ref ≠ [] → LiveReference st a0 inputs acts a out v ref
  | made (before since : List (Act σ)) (act : Act σ) (b c a : ArrivalAt σ) (there after out : SValuation → Prop)
      (v : SValuation) (ref : String) (h : Held) :
      ActsTaken σ st before a0 b inputs there → ActsTaken σ (st.applyAll before) [act] b c there after →
      act.givesReference = true →
      (st.applyAll before).has ((st.applyAll (before ++ act :: since)).canon ref) = false →
      ((st.applyAll before).perform act).has ((st.applyAll (before ++ act :: since)).canon ref) = true →
      (∀ parent, act.parent? = some parent → ∀ u, there u → CoversUnder σ (st.applyAll before) b u →
        LiveReference st a0 inputs before b there u parent) →
      contentIn (evalAll σ v (st.applyAll (before ++ act :: since)))
        ((st.applyAll (before ++ act :: since)).canon ref) = some h →
      TakenSparing h ((st.applyAll before).perform act) since c a after out →
      LiveReference st a0 inputs (before ++ act :: since) a out v ref

end Live

/-- What a reference holds refers to values of the type `ty` in the store: the
part of `ReadUse.available` that says nothing of a path below it. -/
def ReferentThere (σ : StateSetting) (s : Store) (ty : σ.Ty) (h : Held) : Prop :=
  ∃ w, captureContents s h = some w ∧
    match h with
    | .ref _ _ => typedHeld σ (.owned w) ty = true
    | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧ ElementsHeld σ s ty es
    | _ => False

/-- The places an activation begins with are ones that steps of types lead to: with a
type for each root of the store, each parameter's binding has a root to itself, of the
parameter's type, and what is passed for a reference parameter `x` refers to places
that steps lead to from the types of their roots (`PlaceLed`). A write below such a
place is then of no word of a layout. A parameter the row does not write through may
refer to the word of a measure [TYPE-2]. Each element of a run passed lies in a slot
below the place the run is taken of, and so is not that whole place [REF-4]. -/
def ArgumentsLed (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  (∃ T : Root → Option σ.Ty,
    (∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p.path = [] ∧ T p.root = some ty) ∧
    ∀ x tx p h ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some h →
      σ.referent tx = some ty → ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
        (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1) ∧
  ∀ x tx p b es ks ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some (.range b es ks) →
    σ.referent tx = some ty → ∀ e ∈ es, b.covers e = true ∧ (slotUnder σ ty (e.path.drop b.path.length)).isSome = true

/-- What the acts of an activation leave open of the ways to what its
references select, since the machine did it in another activation.

- `enters`: the references an activation begins with (`ArgumentsLed`).
- `returns`: a call leaves each reference that a binding of the activation holds,
  and that was valid before it and is valid after it, its way: a target that resolved to the place it holds does so still
  (`targetAt`), and where it referred to values of its type it does so still
  (`ReferentThere`). An event that changes a word above such a place ends the
  reference: the rows that move a window's start or remove an element write
  the whole window or consume the slot, and those that keep the references into
  it lower no length below a slot that stays [OP-10]. An in-place update's
  target holds its old value at both arrivals: the acts read it and take
  nothing out, and the callee's row writes no prefix of the target [OP-12]. So a
  reference to a value the target is part of refers to a whole value before the
  call and after it, until the act that writes the result.
  Nor does the call change the tag of a value above a place the reference holds
  (`tagAt`), for a write of a whole variant ends what refers into it. So steps lead
  still to the place, and to each place above it.
  It asks nothing of the acts after the call. A write through a reference among them
  takes the way the reference has there (`ActTaken`), which this gives.

Between a strand's own rows the state's reads say it: `Untouched` compares the
whole content of each root and of each formal's referent. -/
structure KeepsWays (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s act p sig a, SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a →
    R.BeginsAt src s act (m :: prior) p a → ArgumentsLed (R.setting src) sig a
  returns : ∀ s act p q (a a1 a2 : ArrivalAt (R.setting src)) inputs args,
    R.Traced src s act (m :: prior) p a inputs →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st → ActsTaken (R.setting src) st before a a1 inputs args →
    ∀ params result, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result ∧
        ReturnArgs (R.setting src) (st.applyAll before) info v params) →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      (∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      (∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p → tagAt a2.store d = tagAt a1.store d

/-- What a call keeps of the ways, for a return whose acts after the call were taken. -/
theorem KeepsWays.returned {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (keeps : KeepsWays R src env start m prior) :
  ∀ s act p q (a a1 a2 b : ArrivalAt (R.setting src)) inputs args out,
    R.Traced src s act (m :: prior) p a inputs →
    SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      (∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      (∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p → tagAt a2.store d = tagAt a1.store d := by
  intro s act p q a a1 a2 b inputs args out traced back ended before info after st into at_
  cases back with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ params result into' at' taken returned _ _ _ _ =>
    rw [into] at into'
    cases into'
    cases Option.some.inj (at_.symm.trans at')
    exact keeps.returns s act p q a a1 a2 inputs args traced ended _ _ _ _ into at_ taken params result returned

/-- #2136. It is to be proved of the machine's own steps, from chapter 7's typing
of the store, and so takes no statement of what a row's acts are: those rest on
`ReferencesSelect`, which takes this. -/
def WaysKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays

/-- Each element of the run a reference holds lies in a slot of the storage that
the path of a target the reference selects names, where that storage has
elements. -/
def RunInSlots (σ : StateSetting) (st : State σ) (v : SValuation) (ref : String) (h : Held) : Prop :=
  ∀ b es ks, h = .range b es ks →
    ∀ t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)), ∀ q ∈ es,
      t.inSlot σ (contentIndex (evalAll σ v st)) (v.place t.root) (t.projection.bind (contentIn (evalAll σ v st)))
        ((st.rootVer t.root).bind st.tyOf) q = true

/-- Each subscript on the path of the target that leads to what a reference
holds is a value of `u64` [OP-4]. The key of a map's entry is no such subscript:
a map has no elements (`StateSetting.element`), so no path through a key leads
to a place. -/
def SubscriptsCounted (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (ref : String) (h : Held)
    (ty : σ.Ty) : Prop :=
  ∀ t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)),
    targetAt σ st v s t h ty = true → ∀ x ∈ t.path.subscripts, ∃ z,
      contentIn (evalAll σ v st) x = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true

/-- Along a run of an activation, each live reference whose places the state
knows has exactly one selected target, and it resolves to the place the
reference holds (`SelectedSource`): at a point, and after some of the acts of
one of its edges. Every path has to give the reference a known place
(`placesKnown`): after a join that only one arm bound a root before, the state
has that arm's target alone, while the run may have come by the other, and a copy
of the root's reference has that target too. Each act and each clause through a
reference asks this of it already.

- The first clause is of a reference value (`LiveReference`).
- The second is of the version a root has there, which no binding holds as a
  value, so `referenceValid` never counts it: where the root's binding is
  valid.
- The third is of such a version that holds a run of slots: each element of the
  run lies in a slot of the storage the selected target's path names, where that
  storage has elements (`RefTarget.inSlot`). The selected target does not say it:
  `targetAt` asks only that each element lies below that place. A loop's header
  that saves the run takes it from here (`SummaryInputs`).
- The fourth is of the subscripts on that target's path: each is a value of
  `u64`. The state gives a subscript no type, and the selected target says only
  that it selects a slot. A header that saves the reference gives its own
  subscripts these values.
- The fifth is of each root whose version's places are known, also one whose use
  has ended [REF-2]: it holds a value. A use of a reference copies it, so its
  binding keeps it until its scope ends. A header takes the reference of
  each root it summarizes from here, ended or not.

What the store has at that place is `TypesReferents`'. -/
def SelectsReferences (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    (∀ ref h t ty, contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon ref) = some h →
      (st.applyAll pre).tyOf ((st.applyAll pre).canon ref) = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ref = true →
      LiveReference st a inputs pre a1 out v ref →
      SelectedSource (R.setting src) (st.applyAll pre) v a1.store ref h ty) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      SelectedSource (R.setting src) (st.applyAll pre) v a1.store ver h ty) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      RunInSlots (R.setting src) (st.applyAll pre) v ver h) ∧
    (∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true →
      SubscriptsCounted (R.setting src) (st.applyAll pre) v a1.store ver h ty) ∧
    ∀ root ver, (root, ver) ∈ (st.applyAll pre).roots → (st.applyAll pre).placesKnown ver = true →
      ∃ h, contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h

/-- #2161. It is to be proved from what an act leaves of the history
(`historyAfter`) and `DescribePremises.validity`. What other activations leave
of the ways to the targets is `KeepsWays`, which `WaysKept` gives. -/
def ReferencesSelect : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → EveryDescribed SelectsReferences

/-- At each arrival the second clause of `SelectsReferences` speaks of, the
store has values of the referent's type where a root's valid reference refers
to (`ReferentThere`). The selected target does not say it: a place a loop's
header saved for a reference is known only to lie below the target
(`targetAt`). It is also of a reference whose paths are not all of one kind,
whose target the state does not read. -/
def TypesReferents (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p (a : ArrivalAt (R.setting src)) inputs, R.Standing src m prior s act p a inputs →
    ∀ st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      R.stateAt src p = some st → acts = pre ++ post →
    ∀ a1 out, ActsTaken (R.setting src) st pre a a1 inputs out →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    ∀ root ver p h t ty, (root, ver) ∈ (st.applyAll pre).roots → a1.place root = some p →
      (R.setting src).refValid a1.history p.root = true →
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) ver = some h →
      (st.applyAll pre).tyOf ver = some t → (R.setting src).referent t = some ty →
      (st.applyAll pre).placesKnown ver = true → ReferentThere (R.setting src) a1.store ty h

/-- #2161. It takes from `ReferencesSelect` where a reference refers to, and from
`SourceRootsTyped` that an argument is of the type of the part it refers to. -/
def ReferentsTyped : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    EveryDescribed TypesReferents

/-- The states of the objects no strand holds satisfy their invariants still:
each object is made with a value that does, and each atomic statement leaves
one that does, since acceptance derived both (#2011). An object an execution
starts with has one there: the trusted base says so of the type chapter 7
gives the object, and the two views' types match
(`DescribePremises.types`, `.bindings`), so of the type an atomic statement
on it reads. It takes from
`RowTakesActs` that the value a row makes an object with, and the state an
atomic statement leaves, are what the row's acts give. -/
def ObjectStatesKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src env start m prior => R.ObjectStatesHold src env start (m :: prior)

/-- Acceptance excludes every site that is undefined: it derived each
operation's Domain, each subscript's bound and each run's endpoints in the
state before it, and a run's arrivals are covered by the states
(`StepStaysCovered`). #2002. -/
def AcceptedOperationsDefined : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) → DerivesSound (R.setting src) (R.derives src) → ¬ R.SiteReached src

/-- At an activation's entry what the clauses its entry state adds read is
available (`ReadUse.available`). -/
structure EntryReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  entry : ∀ act p sig (a : ArrivalAt (R.setting src)), SymCode.into (R.symbolic src) p = .entry sig →
    R.AtMachine src (m :: prior) act a → sig.formed = true → a.entry = a.store →
    EntryMeets (R.setting src) sig a →
    ConstantsInStore (R.setting src).toRelSetting (entryFrame (R.setting src) sig a) →
    ∀ u ∈ entryUses (R.setting src) sig, u.available (R.setting src) (entryFrame (R.setting src) sig a)

/-- A clause that a call's continuation adds reads through the reference the
parameter named `x` holds, at the return or as it was at the call. -/
def CallInfo.readsThrough {σ : StateSetting} (info : CallInfo σ) (x : String) : Prop :=
  ∃ s tag, (s, tag) ∈ info.returnClauses ∧ ∃ u ∈ s.readUses, u.root = x ∧ u.selection.isSome = true

/-- At a call's return what the clauses its continuation adds read is
available, in the store of the machine in which the call ended (`CallEnds`) and
the history of the one it goes on from (`Control.goesOnFrom`): the same but at
a join, where no clause reads through a reference. At another machine the
reference a clause reads through may be no longer valid, or not yet made. The
two stores are compared only where a clause reads through a parameter's
reference (`CallInfo.readsThrough`): another reference can lead to the target
of an in-place update, which is empty until the return writes the result there
[OP-12]. The values the call was given are those the row gave it
(`ArgumentsGiven`), where the row evaluated them: a join of a started call
does not. -/
structure ReturnReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  returns : ∀ s act made earlier g strand store events c,
    CallRow R src prior s act made earlier g strand store events c →
    ∀ q before after (info : CallInfo (R.setting src)) st (a1 a2 : ArrivalAt (R.setting src))
    inputs args params result v,
    SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    R.stateAt src (SPt.of g.point) = some st →
    R.Traced src s act (m :: prior) (SPt.of g.point) (R.reading src made earlier s g) inputs →
    ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args →
    ((∀ dest next, c ≠ .joinOne dest next) →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args) →
    args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ReturnArgs (R.setting src) (st.applyAll before) info v params → ResultEntry (R.setting src) info result →
    ConstantsKept (R.setting src).toRelSetting a1.store a2.store →
    (∃ atEnd, CallEnds R src prior s made earlier g store events params atEnd c ∧
      a2.history = R.history src (c.goesOnFrom made atEnd).trace ∧
      ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p) →
    PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
    ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store a2.history)

/-- What the invariants read is there (`ReadsAvailable`, `ReadsHeld`).

- `enters`, `goesOn`: at a loop's header, on entering it and for a further
  iteration, for its endpoints and its invariants. Each reference the
  invariants read through also points where the state each batch is derived in
  records (`ReadSources`).
- `invariants`: at an invariant statement, for its relation. -/
structure InvariantReads (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (st.applyAll acts) h) a' h.stated
        (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).valueReads h.endpoints) ∧
      ReadsHeld (R.setting src) (baseBatchState (st.applyAll acts) h) a'
        ((baseBatchState (st.applyAll acts) h).readsFor h.stated) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (baseBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) h) a' h.stated
        (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) ∧
      ReadsHeld (R.setting src) (nextBatchState (st.applyAll acts) h) a'
        ((nextBatchState (st.applyAll acts) h).readsFor h.stated ++
          (nextBatchState (st.applyAll acts) h).valueReads h.endpoints) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (nextBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)
  invariants : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts (inv : LocalInvariant) site st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromInput (st.applyAll acts) a' out) →
    ReadsAvailable (R.setting src) (st.applyAll acts) a' [.rel inv.rel] out ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).readsFor [.rel inv.rel])

/-- What the clauses read is there where they are read: those of an entry, of
a return, and of the invariants at a loop's header and at an invariant
statement. `ClauseReadStatements.lean` divides it into parts. -/
structure ReadsThere (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop
    extends EntryReads R src m prior, ReturnReads R src m prior, InvariantReads R src m prior

/-- Each clause is read where its state covers the arrival, and what bounds a
subscript in it is a fact of that state (#2001). -/
def ClauseReadsAvailable : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed fun R src _ _ m prior => ReadsThere R src m prior

/-! ## Piece 3: entries and returns (#1912) -/

/-- What an activation's first arrival and a call's return are of the symbolic
code. A call is one that runs a body or one a row makes in place, of an
operation table's row for one. Each has a continuation. `RowsTake` gives there
only the evaluation of the call's arguments (`calls`), and its other fields
speak of points that make no call. This structure says what the call then
gives.

- `enters`: the first arrival of an activation is reached from a run at its
  function's entry, whose arrival meets `EntryArrival`.
- `returns`: where the activation arrived before at a point that makes a call,
  its arrival is reached from a run at the call's continuation. The run is
  what the call gives the caller: what it wrote (`CallReturned`, with
  `writesAlike` at each place its row names and `shownAlike` at each part it
  brings into view), the source of each referent its clauses read
  (`ReturnSelectionSource`), the postconditions its callee's exits owe, and
  the acts that take its result. Of a call made in place it is that the step
  ran the row's function (`rowExecuted`) at operands that agree with the
  symbolic ones (`rowAgrees`).
- `ends`: a row that returns what a call it makes gave it, in place or by a
  body, is at an end that names it. -/
structure EntersAndReturns (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → R.lastPoint src prior s f = none →
    ∃ start sig, SymCode.into (R.symbolic src) start = .entry sig ∧ R.ReachedFrom src m prior s f start
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    PassesCall (R.symbolic src) (SPt.of p) →
    ∃ start before info after, SymCode.into (R.symbolic src) start = .continuation (SPt.of p) before info after ∧
      R.ReachedFrom src m prior s f start
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)

/-! ## Piece 4: joins and headers (#2020) -/

/-- What the joins and the loops' headers on a way take.

- `took`: the machine's record keeps the edge each join took, which the last
  arrival of the step's way gives, where the way starts at the activation's
  last point from what was recorded there and its last arrival is a run's. A
  transfer whose run admits no valuation leaves the next arrival's record free
  (`ActsTaken`); at a run's arrival one is admitted (`StepStaysCovered`), and
  so at each arrival of the way before it.
- `enters`: on entering a loop its binder holds the lower endpoint, and the
  summaries of the references the loop rebinds describe what each holds.
- `goesOn`: a further iteration comes from an arrival at the header before it,
  and keeps every part the loop does not change (`UnwrittenKept`), the
  valuation of what is outside the loop, and the binder's count. -/
structure JoinsTake (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  took : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ start, R.StartsFrom src prior s f start →
    ∀ a0 from0 last to_, R.Traced src s f.readAct (m :: prior) start a0 from0 →
    a0.took = R.tookBefore src prior s f.readAct →
    R.StepWay src (fun _ _ => True) start a0 from0 (SPt.of f.point) last to_ → R.Run src (SPt.of f.point) last to_ →
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) →
    (R.reading src m prior s f).took = last.took
  enters : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p acts h st (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header p acts h → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
    BinderHolds (R.setting src) h (st.applyAll acts) a' false ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        SummaryInputs (R.setting src) (st.applyAll acts) (st.applyAll acts) h v a') ∧
      (headerValues (R.setting src) (R.derives src) (st.applyAll acts) h).bindingsApart
        (h.stated.flatMap Stated.names).eraseDups = true
  goesOn : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ q p e acts eacts h st est (a a' : ArrivalAt (R.setting src)) inputs out,
    SymCode.into (R.symbolic src) q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
    R.stateAt src e = some est → R.stateAt src p = some st →
    ActsTaken (R.setting src) st acts a a' inputs out →
    R.OnTheWay src m prior s f p a inputs q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
    ∃ previous earlier, R.Run src q previous earlier ∧
      UnwrittenKept (R.setting src) (est.applyAll eacts) h previous a' ∧
      BinderHolds (R.setting src) h (est.applyAll eacts) a' true ∧
      NextBinder (est.applyAll eacts) h previous a' ∧ TookKept (est.applyAll eacts) previous a' ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        SummaryInputs (R.setting src) (est.applyAll eacts) (st.applyAll acts) h v a' ∧
        ∀ u, earlier u →
          CoversUnder (R.setting src) (header (R.setting src) (R.derives src) (est.applyAll eacts) h) previous u →
          KeepsInputs (est.applyAll eacts) u v
  apart : ∀ q p acts (inv : LocalInvariant) site st,
    SymCode.into (R.symbolic src) q = .invariant p acts inv site → R.stateAt src p = some st →
    (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true

/-- Joins and headers, where the code is formed, other sources keep what a
state reads and the rows of a loop's body take the acts of their edges. -/
def JoinsAndHeaders : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src _ _ m prior => JoinsTake R src m prior

/-! ## What a loop leaves of a referent it writes in part (#2128) -/

/-- What a loop's header lists of the writes to a reference parameter's
referent is every place at which its next-header input's version of the
referent can differ from the version on entering the loop.

Where the loop writes a part of the referent of `r` and never all of it, the
header's version is the entering one with what the store holds at the listed
places (`headerOverlay`). At an arrival over a back edge whose input's versions
follow the store, the header's version of such a referent follows it too. At
the other places the entering version holds what the input's does, since the
transfers of the loop's body write only at listed places
(`HeaderInfo.writes`), and that is a fact of the code `srcCode` builds alone.

`T` is the header's state, `v` a valuation of the input and `w` one of the
header, as `FromHeader` relates them. -/
def HeaderPartsFollow : Prop :=
  AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) →
    ∀ q e p eacts acts h est st T, SymCode.into (R.symbolic src) q = .header e eacts h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
      R.stateAt src e = some est → R.stateAt src p = some st → R.stateAt src q = some T →
    ∀ r d ver, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (∀ c ∈ h.writes, c.1 = r → c.2.whole = false) → (r, ver) ∈ T.roots →
    ∀ (a : ArrivalAt (R.setting src)) v w, CoversUnder (R.setting src) (st.applyAll acts) a v →
      versionsFollow (R.setting src) (st.applyAll acts) v a = true →
      KeepsInputs (est.applyAll eacts) v w → w.own (h.name ++ " " ++ r) = rootContent (est.applyAll eacts) a r →
      CoversUnder (R.setting src) T a w →
      let memo := evalAll (R.setting src) w T
      rootFollows (R.setting src) T a memo (capturesOf T memo) r ver = true

/-! ## What piece 3 gives -/

/-- Entries and returns, where a callee's row reaches its ends as `RowTakesActs`
says, other sources keep what a state reads, and the clauses' reads are
available. The requirements hold at an entry because the caller's state, which
derives them, covers the call, and the postconditions at a return because the
callee's covers its end: so a run is covered (`StepStaysCovered`) by code that
is formed (`AcceptedCodeFormed`). A call can be the last act of a loop's body:
the versions over the back edge that leaves its return take
`HeaderPartsFollow`, as after an overlap site (`SiteStepsTaken`). -/
def EntriesAndReturns : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs → ClauseReadsAvailable →
    HeaderPartsFollow → EveryDescribed EntersAndReturns

/-! ## Piece 6: the steps of an overlap site (#2024) -/

/-- What the steps that only an overlap site makes are of the activation that
reached it, where its members run in order.

- `launches`: the step that begins the members leaves that activation at the
  statement it was at, now its first member's: what the state there reads,
  the edges the joins took and what the hidden slots hold are as they were, no
  reference of the state's roots becomes valid (`ValidFrom`), and the step
  starts no call, so the arguments of those started before are kept.
- `returns`: a member's return leads from the point after its statement's call
  to the next member's statement, or, after the last, to the one the site goes
  on at, by what the statement's edge passes: the invariants, a loop's header
  and a join. -/
structure SiteStepsTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  launches : ∀ s f, Ready m s f → Reader.Launches (m :: prior) s f →
    ∃ m0 before f0, prior = m0 :: before ∧ Ready m0 s f0 ∧ f0.readAct = f.readAct ∧
      SPt.of f0.point = SPt.of f.point ∧
      ∀ inputs, R.Traced src s f0.readAct (m0 :: before) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
        Settles (R.symbolic src) (R.derives src) (SPt.of f0.point) inputs (R.reading src m0 before s f0)
            (R.reading src m prior s f) ∧
          R.ValidFrom src f0.readAct (SPt.of f0.point) (R.reading src m0 before s f0) (R.reading src m prior s f) ∧
          (R.reading src m prior s f).took = (R.reading src m0 before s f0).took ∧
          (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
            VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m prior s f) inputs) ∧
          (R.SlotsHold src f0 (R.reading src m0 before s f0) inputs →
            R.SlotsHold src f (R.reading src m prior s f) inputs) ∧
          (R.StartedHold src (m0 :: before) s f0 inputs → R.StartedHold src (m :: prior) s f inputs)
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    p.returnsMember = true → R.ReachedFrom src m prior s f (SPt.of p)

/-- An overlap site's own steps, where the code is formed. A loop's back edge
can leave the return of a site's last member, so the versions over it take
`HeaderPartsFollow`. -/
def SiteStepsTaken : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EveryDescribed SiteStepsTake

/-! ## Calls started before a loop (#2063) -/

namespace Reader

variable (R : Reader)

/-- A point a way of one step passes and does not end at: one with a tag, or
one a call goes on at. -/
def Between (src : SourceProgram) (q : SPt) : Prop :=
  q.tag ≠ "" ∨ ∃ p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after

/-- An edge of the symbolic code, a loop's back edge among them. -/
def EdgeTo (src : SourceProgram) (p q : SPt) : Prop :=
  p ∈ (SymCode.into (R.symbolic src) q).incoming ∨ ∃ acts, (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q

/-- Edges lead from one point to another, over none but those a way of one step
passes. -/
inductive Leads (src : SourceProgram) : SPt → SPt → Prop
  | here (p : SPt) : Leads src p p
  | on (p q r : SPt) : R.EdgeTo src p q → (q = r ∨ R.Between src q) → Leads src q r → Leads src p r

/-- What the symbolic code has of the calls that are started.

- `alone`: a row that starts a call makes no other.
- `loops`: on a way of one step between two points in the reach of a start
  (`startReach`), or from the start itself, a loop whose next iteration the way
  begins stands after the start. So the activation entered it after the start:
  the state on entering has what the name of each argument stands for, the
  name stands for the same in the state that comes back, and that state has
  every value of the first. A header keeps the values of the entering state alone (`FromHeader`),
  and no statement of a run says which names that state has. -/
structure StartsPrecede (src : SourceProgram) : Prop where
  alone : ∀ p acts info, (p, acts, info) ∈ (R.symbolic src).starts → ¬ PassesCall (R.symbolic src) p
  loops : ∀ p before info, (p, before, info) ∈ (R.symbolic src).starts →
    ∀ first last, (first = p ∨ startReach p first = true) → startReach p last = true →
    ∀ q b e acts eacts h st est, SymCode.into (R.symbolic src) q = .header e eacts h →
      (b, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
      (b = first ∨ (R.Between src b ∧ R.Leads src first b)) → (q = last ∨ (R.Between src q ∧ R.Leads src q last)) →
      R.stateAt src e = some est → R.stateAt src b = some st →
      (∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes) ∧
        ∀ y x, (y, x) ∈ info.values →
          (est.applyAll eacts).has ((est.applyAll eacts).canon x) = true ∧
            (est.applyAll eacts).canon x = (st.applyAll acts).canon x

end Reader

/-- `Reader.StartsPrecede` of every accepted program, by the shape of the code
that `srcCode` builds of its blocks. `DescribeProof/StartsPrecede.lean` proves
it. -/
def StartedCallsPrecede : Prop :=
  AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) → R.StartsPrecede src

/-! ## The composition -/

/-- The pieces give what part L8 owes of the executions in which no overlap
site's permission is taken: the symbolic code's points are ordered, it describes them, and no strand
of theirs is stuck for a reason of an operation's. Proved in
`DescribeProof/Compose.lean`. -/
def PiecesDescribe : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → RowTakesActs → ObjectStatesKept → ClauseReadsAvailable →
    AcceptedOperationsDefined → EntriesAndReturns → JoinsAndHeaders → OthersAndAtomic →
    StartedCallsPrecede → HeaderPartsFollow → SiteStepsTaken →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received →
      SymCode.Ordered (R.symbolic src) ∧ DescribedInOrder (R := R) src env start received

end Kernel
