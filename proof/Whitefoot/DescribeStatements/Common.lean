module

public import Whitefoot.CreationFlow
public import Whitefoot.SuppliedConditions
public import Whitefoot.StateCallsAgree
public import Whitefoot.ComparedCalls
public import Whitefoot.RowWalks
public import Whitefoot.ViewsProof.Targets
public import Whitefoot.LedPlaces
public import Whitefoot.PlaceTypes
public import Whitefoot.MemberView
public import Whitefoot.EntryRegions
public import Whitefoot.WriteActs
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.StateProof.MeasuredState

/-!
# The shared readings of symbolic execution (part L8)

A way of one machine step passes symbolic points where no machine stands.
`SymChain` gives the way, `Settles` relates its last arrival to the machine,
and `Moment` gives the trace and store it reads. Each piece speaks of the
way that begins at the activation's entry, at its last row, or at the return
of the call that row made (`Begins`, `StartsFrom`). For one step, that way
passes no machine point (`StepWay`). Its arrivals count the scope ends and
owner releases that have already taken effect there (`ValidIn`).
`DescribeProof/Compose.lean` composes the pieces by induction over machines.
-/

@[expose] public section


namespace Kernel

/-! ## The way from one machine point to the next -/

section Chains

variable {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ]

/-- One transfer of a run between two symbolic points, with what it makes of
the arrival and of the valuations, and without what a run asks besides
(`SymRun`): of a join, the input's index; of a header, its binder, the parts
the loop leaves alone and the reads of its clauses; and of an invariant
statement the reads of its relation. A loop's header is reached with nothing saved
between the writes of an exchange (`ArrivalAt.saved`). A call's continuation is no
such transfer: a callee runs before it. -/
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
      a'.saved = none → SymStep c derives p a prior q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out)
  | headerNext (q p e : P) (acts eacts : List (Act σ)) (h : HeaderInfo) (st est : State σ)
      (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      stateAt c derives e = some est → stateAt c derives p = some st → ActsTaken σ st acts a a' prior out →
      a'.saved = none → SymStep c derives p a prior q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)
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
all of them by one value (`SrcCode.exits`), the list of them (`packResults`).
So such a slot comes with its ordinal and the number of results: it holds that
part of the value, which has that many. No state has a hidden slot as a root, so
covering an arrival says nothing of one. -/
def hiddenSlots {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ) (row : Row SourcePt)
    (pt : SourcePt) (act : ActId) : List (String × String × Option (Nat × Nat)) :=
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
          (hiddenName s!"ret{i}" pt.pos, x.value, if results = 1 then none else some (i, results))
    else []
  let listed := match (src.fn? pt.fn).bind fun f => (stmtAt f.body pt.pos).map fun s => (f, s.stmt) with
    | some (f, s) =>
      if s.prod == "return_stmt" then
        let names := listedValues prm sp src f.name pt.pos (scopeAt f pt.pos) (s.kids.filter (·.prod == "expr"))
        let made := if pt.phase = 17 then names.length else (pt.phase - 20) / 2
        (names.take made).zipIdx.map fun (x, i) => (s!"#list{i}", x, none)
      else []
    | none => []
  result ++ returned ++ listed

/-- What a hidden slot is to hold, by the name `x` it comes with: the name's
content, or the part of it the slot comes with, where that content is a list of
as many values as the slot says. -/
def slotContent (memo : List (String × Option Held)) (x : String) : Option (Nat × Nat) → Option Held
  | none => contentIn memo x
  | some (i, n) => (contentValue memo x).bind fun w =>
    match w with
    | .agg false 0 _ => if (partsOf w).length = n then ((partsOf w)[i]?.join).map Held.owned else none
    | _ => none

/-- Whether each of these slots of an activation that holds something holds the
content it is to hold (`slotContent`). -/
def slotsAgree (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (act : ActId)
    (slots : List (String × String × Option (Nat × Nat))) : Bool :=
  let memo := evalAll σ v st
  slots.all fun (slot, x, part) =>
    match a.store.get? (Place.binding act slot) with
    | none => true
    | some h => sameHeld (some h) (slotContent memo (st.canon x) part)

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

/-- The read of the base used by the bounds judgment. Its value is
typed, the offset survives the read, and the selected measure fails
the strict bound. The two alternatives mirror the views of judgeRange. -/
def DescriptorView (σ : StateSetting) (st : State σ) (v : SValuation)
    (root : String) (path : SPath) (i : String) (z : Nat) (capture : Capture) : Prop :=
  ∀ a, CoversUnder σ st a v →
    ∃ (S : State σ) (w : SValuation) (name : String) (u : Owned) (ty : σ.Ty) (n : Int),
      S.WellFormed = true ∧ CoversUnder σ S a w ∧
      contentIn (evalAll σ w S) (S.canon name) = some (.owned u) ∧ S.tyOf (S.canon name) = some ty ∧
      σ.typed u ty = true ∧ (∀ b s j, u ≠ .int b s j) ∧
      OperandHolds σ S w i (.owned (.int 64 false z)) ∧ n ≤ z ∧
      let (view, base) := S.bindOperand "the base" "the base's version" name
      match capture with
      | .segment _ => σ.measure ty "len" u = some n ∧ ∃ len,
          st.lengthAt ⟨.root root, path⟩ = some (view,len) ∧
          (fixedLen σ ty base = some len ∨ len = .measure base "len")
      | .page _ => σ.measure ty MeasureCell.pageCount.name u = some n ∧
          st.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name = some (view,base,ty)
      | _ => False

/-- The selector is past the segment count or the start of its page
is past the last element. Read the count at the captured owner path. -/
def PastDescriptor (σ : StateSetting) (st : State σ) (v : SValuation) (act : Act σ) : Prop :=
  match act with
  | .formRange _ _ root path _ capture _ =>
    ∃ tc ver t w, ∃ n : Nat, ∃ i, ∃ z : Nat, σ.rangeCells = some tc ∧ st.rootVer root = some ver ∧
      ((st.tyOf ver).bind fun u => pathTy σ u (path.canonical st.canon)) = some t ∧
      readContent σ (evalAll σ v st) st.tyOf ver (path.canonical st.canon) = some (.owned w) ∧
      w.at? [Layout.len] = some (.int 64 false n) ∧ OperandHolds σ st v i (.owned (.int 64 false z)) ∧
      DescriptorView σ st v root path i z capture ∧
      ((capture = .segment i ∧ tc.segmented t = true ∧ n ≤ z) ∨
       (capture = .page i ∧ 0 < tc.pageSize t ∧ n ≤ z * tc.pageSize t))
  | _ => False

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
  PastDescriptor σ st v act ∨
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

/-- The point `p` has a state, and one valuation among `inputs` under which it
covers the arrival `a` also types what the state measures (`Measured`). -/
def Seen (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∃ st v, R.stateAt src p = some st ∧ StateProof.Measured st a inputs v

/-- A symbolic run of the program's symbolic code, which keeps of each arrival
at a loop's header and at a local invariant that the state there covers it
(`Seen`). A run whose transfers alone are allowed can reach an arrival there
that no valuation covers, so whoever takes such an edge gives this of it. The
run's other arrivals are then covered too (`RunsCovered`). -/
abbrev Run (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  SymRun (R.setting src) (R.symbolic src) (R.derives src) (R.Seen src) p a inputs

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
    a.how = .enter ∧ f.point.callAct?.isSome = true

/-- Frame `f` stands where a site is launched from the values its members are
given: a run whose outer references have been read, or a counted loop whose
range has. -/
def AtLaunch (f : Frame SourcePt) : Prop :=
  ∃ range refs inside, f.point.caller = some (.launch range refs inside)

/-- Strand `s` comes to a launch in frame `f`, in an execution's newest machine.
The step to it read what the site's members are given. A run's strand is at the
statement it was at, whose edge is not taken yet. -/
def Prepares (ms : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  (∃ a ∈ arrivalsAt (fromStart ms) (ms.length - 1), a.strand = s ∧ a.frame = f) ∧ AtLaunch f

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
begins with a site is counted once, and neither is the step that reads what the
members are given (`Prepares`). -/
def Arrives (ms : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ a ∈ arrivalsAt (fromStart ms) (ms.length - 1), a.strand = s ∧ a.frame = f ∧
    ¬ (a.how = .enter ∧ f.point.callAct?.isSome = true) ∧ ¬ AtLaunch f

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

/-- Every arrival a recorded run of an accepted program reaches is covered under
a valuation of the run, in the state at its point, and the state's carried
forms hold there. An arrival on the way ends a run of its own. Proved in
`SafetyProof/RunCovered.lean`. -/
def RunsCovered : Prop :=
  ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src → StateLaws (R.setting src) →
    DerivesSound (R.setting src) (R.derives src) →
      ∀ (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop), R.Run src p a inputs →
        ∃ st v, stateAt (R.symbolic src) (R.derives src) p = some st ∧ inputs v ∧ CoversUnder (R.setting src) st a v ∧
          CarriedHold (R.setting src) st v a.entry a.store a.history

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
call member launched outside any member and run in order belongs to the
activation that reached the site (`Frame.readAct`). -/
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
the end of the activation's bindings, which its control makes next, is not.

`last` says that the row was executed at `n`: at no later machine before the
newest is this same installation about to execute it. A later installation
may have the identical frame after this one retires. Other strands may step while it is, and
a row that reads a one-word cell can then return another value [SHARE-3]
(`Fixtures/PreludeCalls.lean`). -/
structure FrameReturns (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (under : Strand SourcePt) (n : Machine SourcePt) (later : List (Machine SourcePt)) (h : Frame SourcePt)
    (rs : List Owned) (atEnd : Machine SourcePt) : Prop where
  before : (n :: later) <:+ prior
  ready : Ready n s h
  last : ∀ n' later', (n' :: later') <:+ prior → later.length < later'.length →
    (FrameSlot.mk s under.frames.tail.length h.act).Through (n :: later) (n' :: later') → ¬ Ready n' s h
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

/-- Replay the part of an immediate host call up to its last argument
write. The next machine must record this answer at the row's exact trace
offset. As in `applyControl`, the call has used its number before the event. -/
def hostNowEnd? (after seen : Machine SourcePt) (s : StrandId) (origin : StrandId)
    (strand : Strand SourcePt) (events : List RowEvent) (fn : HostFn) (args : List Owned)
    (v : Held) : List (Place × Held) → Option (Machine SourcePt) := fun pairs =>
  let c := after.counts origin
  let ev := EvKind.hostNow fn args c.hostCalls v (pairs.map Prod.snd) (RowEvent.accesses events)
  let expected : Event := { strand := s, kind := ev, origin }
  if seen.trace[after.trace.size]? = some expected then
    let counted := after.setCounts origin { c with hostCalls := c.hostCalls + 1 }
    (writePairs (counted.emit s [ev]) s strand.writes pairs).toOption
  else none

/-- The host has given its outcome and written through the arguments, before
the destination write. The execution `ms` includes the newest machine, which
can be the one immediately after the call. A waiting call has a production
step of its own, including the record of exactly the writes it made. -/
def HostWrote (ms : List (Machine SourcePt)) (s : StrandId) (made : Machine SourcePt)
    (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (strand : Strand SourcePt) (store : Store)
    (events : List RowEvent) (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place) (writes : List Place)
    (next : SourcePt) (v : Held) (values : List Held) (atEnd : Machine SourcePt) : Prop :=
  let call := (made.counts g.origin).hostCalls
  let given := (writes.map strand.reached).zip values
  if waits then
    ∃ before later st produced, (atEnd :: before :: later) <:+ ms.tail ∧ earlier.length < later.length ∧
      before.strand? s = some st ∧ st.mode = .host call dest writes next none ∧ st.origin = g.origin ∧
      produce before s st.writes call v given = .ok produced ∧
      atEnd = commit (produced.setStrand { st with mode := .host call dest writes next (some v) }) [.host] ∧
      atEnd.store = hostWritten before.store given
  else
    ∃ seen, (seen :: made :: earlier) <:+ ms ∧
      hostNowEnd? (made.afterRow s store events) seen s g.origin strand events fn args v given = some atEnd

/-- `atEnd` is the machine in which the call that a row ended with control `c`
made has ended, whose store the return's clauses read through the parameters
`params`. The history the return has is that of `Control.goesOnFrom`.

- `body`: the callee ran in the caller's strand, and its last row was executed.
- `joined`: the call was started [WAIT-3], and the row joins it by its
  destination: the last row of the strand it ran in was executed.
- `host`: the row called the host, and the host gave `v` and wrote `values`
  through the call's arguments (`HostWrote`), which are what its declaration says
  (`HostGives`). The result goes to its destination after that. The machine
  binds no parameter of a host call, so nothing is said of a parameter's root:
  its postconditions read through none (`DeclarationAgrees.host`).
- `inPlace`: the row carried the call out, and ended it with the store and the
  records of the call's own evaluation (`CalledInPlace`), which are the first of
  the row's. What the row does after the call is not in the machine: a write of
  its result can end a reference that an act before that write reads through
  [REF-2]. Such a row goes on from operands that are values (`ownedAll_values`),
  so no parameter holds a reference.

A call of a library function is a `body` or a `joined` one: its definition runs
in a frame of its own. -/
inductive CallEnds (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (params : List (RootEntry (R.setting src).toRelSetting)) (atEnd : Machine SourcePt) :
    Control SourcePt → Prop
  | body (entry : SourcePt) (passed : List (String × Held)) (dests : List Place) (resume : SourcePt)
      (h : Frame SourcePt) (rs : List Owned) :
      CalleeEnds R src ms.tail s g.act earlier h rs atEnd → ParametersAtEntry h.act params →
      CallEnds R src ms s made earlier g store events params atEnd (.call entry passed dests resume)
  | joined (dest : Place) (next : SourcePt) (t : StrandId) (under : Strand SourcePt) (n : Machine SourcePt)
      (later : List (Machine SourcePt)) (h : Frame SourcePt) (rs : List Owned) :
      t ∈ g.children → FrameReturns R src ms.tail t under n later h rs atEnd → under.frames = [h] →
      under.resultTo = some dest → ParametersAtEntry h.act params →
      CallEnds R src ms s made earlier g store events params atEnd (.joinOne dest next)
  | host (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place) (writes : List Place) (next : SourcePt)
      (strand : Strand SourcePt) (v : Held) (values : List Held) :
      made.strand? s = some strand → HostGives R src made g strand store fn args writes params v values →
      HostWrote ms s made earlier g strand store events fn args waits dest writes next v values atEnd →
      CallEnds R src ms s made earlier g store events params atEnd (.host fn args waits dest writes next)
  | inPlace (c : Control SourcePt) (callee : String) (targs : List String) (called : Store) (own : List RowEvent)
      (r : Owned) :
      (∀ entry passed dests resume, c ≠ .call entry passed dests resume) → (∀ dest next, c ≠ .joinOne dest next) →
      CalledInPlace R src made s g callee targs called own r → own <+: events → atEnd = made.afterRow s called own →
      (∀ e ∈ params, ∃ w, e.held = .owned w) →
      CallEnds R src ms s made earlier g store events params atEnd c

/-- The machine whose history the arrival after a call has, of the machine
`made` whose row ended with this control and the one in which the call ended
(`CallEnds`). A started call can have ended long before the row that joins it
[WAIT-3], and its caller can have bound a reference since then. It was passed
no reference and ends none of its caller's, so the caller goes on from what the
join's own machine counts as valid (`Fixtures/JoinHistories.lean`). -/
def Control.goesOnFrom {P : Type} (made atEnd : Machine P) : Control P → Machine P
  | .joinOne _ _ => made
  | _ => atEnd

/-- The destinations a row that enters a body left empty, `store` being the
store after its own accesses: an in-place update takes its target's value, and
the return writes the result there [OP-12]. The state gives the target its old
value until that write, and the machine holds nothing there. -/
def Control.vacated {P : Type} (store : Store) : Control P → List Place
  | .call _ _ dests _ => dests.filter fun d => (store.get? d).isNone
  | _ => []

/-- The roots that a strand's frames can read (`StrandLocal.Readable`) and that
the end of the activation `act` leaves: `held` are the objects the strand
holds. -/
def KeptRoot (s : StrandId) (held : List ObjId) (act : ActId) (r : Root) : Prop :=
  StrandLocal.Readable id s held r ∧ ∀ x, r ≠ .binding act x

/-- Argument evaluation agrees with the machine outside vacated destinations,
including the shapes of their ancestors and the list of active bindings. -/
def BodyStoresAgree (t store : Store) (dests : List Place) : Prop :=
  (∀ q : Place, (∀ d ∈ dests, store.get? d = none → d.overlaps q = false) →
    t.get? q = store.get? q) ∧
  t.acts = store.acts ∧
  ∀ q : Place, (∀ d ∈ dests, store.get? d = none → d.covers q ≠ true) →
    (t.get? q).map Held.shape = (store.get? q).map Held.shape

namespace Reader

variable (R : Reader)

/-- The arrival `a2` a call at the point `p` leaves, on the way to `q`, has the
history of the machine `from_` it goes on from (`Control.goesOnFrom`), and at
each place the call writes (`callPlaces`) what the machine `atEnd` in which the
call ended holds. Its arguments are evaluated at `a1`, under the valuations
`args`. -/
abbrev CallLeaves (src : SourceProgram) (from_ atEnd : Machine SourcePt) (p q : SPt)
    (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src)) : Prop :=
  (a2.history = R.history src from_.trace ∧ a2.saved = none) ∧
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
          a2.store.get? w.2 = atEnd.store.get? w.2

/-- The calling row that enters a body and the acts that evaluate its
arguments agree off the destinations the row left empty [OP-12]. For each
covered valuation, the parameter values the acts give occur among the
bindings the row passes. The witnesses need not be the exit frame. -/
def BodyArguments (src : SourceProgram) (p q : SPt) (a1 : ArrivalAt (R.setting src))
    (args : SValuation → Prop) (store : Store) (passed : List (String × Held)) (dests : List Place) : Prop :=
  BodyStoresAgree a1.store store dests ∧
  ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
    R.stateAt src p = some st → ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∃ sent, ReturnArgs (R.setting src) (st.applyAll before) info v sent ∧ ∀ e ∈ sent, (e.name, e.held) ∈ passed

/-- Where a call that entered a body ended, in the frame `h`, the caller's store
with the destinations the call left empty emptied (`Control.vacated`) is the one its
last row left, at every root the caller's strand can read (`KeptRoot`). A
destination left empty holds its old value in the one and nothing in the other
until the return writes it [OP-12]. -/
def BodyStore (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (c : Control SourcePt) (store : Store)
    (atEnd : Machine SourcePt) (a2 : ArrivalAt (R.setting src)) : Prop :=
  ∃ h rs, CalleeEnds R src prior s g.act earlier h rs atEnd ∧ ∀ under, atEnd.strand? s = some under →
    StrandLocal.SameOn (KeptRoot s under.holding h.act) atEnd.store (a2.store.emptied (c.vacated store))

/-- At a host call the row store precedes the host's writes. Only a vacant
result destination can interrupt the store comparison. The call name
is read at the same valuation as the arguments. No binding of the caller
`act` that the row left empty holds a place, a range's base or a key set of
a reference the call passes: a move among the arguments that ended one of
them is refused at the call [PRE-1, EFF-5]. The control of the row names the
places the host writes alone, so this is said of the arguments themselves. -/
def HostArguments (src : SourceProgram) (p q : SPt) (act : ActId) (a1 : ArrivalAt (R.setting src))
    (args : SValuation → Prop) (store : Store) (fn : HostFn) (dest : Place) : Prop :=
  (∀ z : Place, (store.get? dest = none → dest.overlaps z = false) → a1.store.get? z = store.get? z) ∧
  ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
    R.stateAt src p = some st → ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      fn = info.callee ∧ ∃ sent, ReturnArgs (R.setting src) (st.applyAll before) info v sent ∧ ∀ e ∈ sent, ∀ y,
        store.root? (.binding act y) = none → e.held.endedBy (.consume (Place.binding act y)) = false

/-- A call that activation `act` of strand `s` made at the point `p`, and that
goes on at `q`, ended. The arrival `a` before it is the reading of the machine
that made it: the activation can have made other calls there, in other passages
of a loop, and the history one of those ended with counts other references as
valid. The arrival `a2` after it has what the machine in which it ended
(`CallEnds`) and the one it goes on from (`Control.goesOnFrom`) give it
(`CallLeaves`). The parameters of that end are the arguments the state
gives the call (`ReturnArgs`). In particular, when the row itself computes
the result, it is those arguments that are all values. A call that enters
a body retains its actual bindings and the comparison of the two stores at the
call (`BodyArguments`) and at the return (`BodyStore`).
The row and the return are both earlier than `now`. -/
def CallEnded (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) (p q : SPt)
    (a a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src)) : Prop :=
  ∃ now prior made earlier g strand store events c atEnd params,
    (now :: prior) <:+ ms ∧ CallRow R src prior s act made earlier g strand store events c ∧ SPt.of g.point = p ∧
    a = R.reading src made earlier s g ∧
    CallEnds R src (now :: prior) s made earlier g store events params atEnd c ∧
    (∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st → ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        ReturnArgs (R.setting src) (st.applyAll before) info v params) ∧
    R.CallLeaves src (c.goesOnFrom made atEnd) atEnd p q a1 args a2 ∧
    (∀ entry passed dests resume, c = .call entry passed dests resume →
      R.BodyArguments src p q a1 args store passed dests ∧ R.BodyStore src prior s earlier g c store atEnd a2) ∧
    ∀ fn inputs waits dest writes next, c = .host fn inputs waits dest writes next →
      R.HostArguments src p q g.act a1 args store fn dest

/-- Each reference of the roots of the state at `p` that is valid at `a'` was
valid at `a`, an earlier arrival of activation `act` there. What other sources
do between the two, and the ends of scopes and releases the strand owes, make
no reference valid. `Settles` compares the store alone. -/
def ValidFrom (src : SourceProgram) (act : ActId) (p : SPt) (a a' : ArrivalAt (R.setting src)) : Prop :=
  ∀ st, R.stateAt src p = some st → ∀ r ∈ st.roots, (R.setting src).refValid a'.history (.binding act r.1) = true →
    (R.setting src).refValid a.history (.binding act r.1) = true

/-- Strand `s` waits in frame `f` at the guard of an atomic statement, whose row
began in an earlier machine: its next step tests the guard. -/
def WaitsAtGuard (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ st callers o header seen next, m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .atomic o header seen next ∧
    st.frames = f :: callers

/-- A symbolic run of activation `act` of strand `s` that reads the execution
`ms`: it begins at the activation's entry in one of its machines (`BeginsAt`), goes on by
transfers and returns (`CallEnded`), each reaching a run (`Run`), and changes by other
sources (`SymRun.others`) only to the reading of a machine at which the strand
executes the activation's row next, or waits at the guard of the atomic
statement whose row it executed (`WaitsAtGuard`), whose valid references the
arrival had (`ValidFrom`). A run in general may change to any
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
      Traced src s act (m :: prior) (SPt.of f.point) a inputs → Ready m s f ∨ WaitsAtGuard m s f → f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Traced src s act (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs

/-- The stretch of a run that reads an execution (`Traced`) since a visit of the
point `q`: the run reached `q` at the arrival `previous` with the valuations
`earlier`, in the machines `visited`, and went on by the steps of `Traced`, each
to a point for which `passes` holds. With `(· ≠ q)` for `passes` the visit is the
last one: no later step arrives at `q`. -/
inductive Since (src : SourceProgram) (s : StrandId) (act : ActId) (passes : SPt → Prop) (q : SPt)
    (visited : List (Machine SourcePt)) (previous : ArrivalAt (R.setting src)) (earlier : SValuation → Prop) :
    List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | visit : R.Traced src s act visited q previous earlier →
      Since src s act passes q visited previous earlier visited q previous earlier
  | along (ms : List (Machine SourcePt)) (p r : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) :
      Since src s act passes q visited previous earlier ms p a before →
      SymStep (R.symbolic src) (R.derives src) p a before r b after → R.Run src r b after → passes r →
      Since src s act passes q visited previous earlier ms r b after
  | returned (ms : List (Machine SourcePt)) (p r : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
      (a2 : ArrivalAt (R.setting src)) :
      Since src s act passes q visited previous earlier ms p a before →
      SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 r b after →
      R.CallEnded src s act ms p r a a1 args a2 → passes r →
      Since src s act passes q visited previous earlier ms r b after
  | later (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
      (inputs : SValuation → Prop) :
      Since src s act passes q visited previous earlier ms p a inputs →
      Since src s act passes q visited previous earlier (m :: ms) p a inputs
  | settles (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      Since src s act passes q visited previous earlier (m :: prior) (SPt.of f.point) a inputs →
      Ready m s f ∨ WaitsAtGuard m s f → f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Since src s act passes q visited previous earlier (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs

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
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point
        f.readAct) = true

/-- An object of the execution was made by the row at a point: before the
step it was not, after it it is, and the strand that stepped executed that
row. -/
def MadeAt (src : SourceProgram) (env : Env) (ms : List (Machine SourcePt)) (o : ObjId) (p : SourcePt) : Prop :=
  ∃ (j : Nat) (n n' : Machine SourcePt) (s : StrandId) (f : Frame SourcePt),
    (fromStart ms)[j]? = some n ∧ (fromStart ms)[j + 1]? = some n' ∧ n.obj? o = none ∧ (n'.obj? o).isSome = true ∧
      stepBy (R.code src) env n s = some n' ∧ Ready n s f ∧ f.point = p

/-- The supplied entry creates a shared object from its single owned
parameter. The step and its position in the execution come from Birth.
The declaration, argument and control refer to the same activation. -/
def SuppliedShare (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (o : ObjId) (ty : (R.setting src).Ty) (own : R.BodyTy) : Prop :=
  ∃ name sig result written x st store events value dest next,
    (R.layout src).entry name = some f.point ∧ (R.layout src).supplied f.point = some name ∧
    R.declaration src name = some (sig, result, written) ∧ sig.fn = name ∧
    sig.params = [(x, ty, false)] ∧
    (∀ c ∈ (R.setting src).carries ty,
      (x, c, PlaceKind.requirement) ∈ invariantPositions (R.setting src).toRelSetting sig.ctx) ∧
    R.ownType src ty = some own ∧
    m.strand? s = some st ∧ o = (f.origin, (m.counts f.origin).creations) ∧
    m.store.get? ((Place.binding f.act x).redirectBy st.reach.redirect) = some (.owned value) ∧
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store events (.create .shared (releaseWalk (R.cells src) own) value dest next) ∧
    (R.layout src).supplied next = some name ∧
    CreationFlow (R.code src) f.point next .shared (releaseWalk (R.cells src) own)

/-- Where no strand of the machine holds the shared object `o`, its state is
an owned value while the object is live, and a value there is one of the type
`ty` and satisfies each invariant that type carries [INV-2, SHARE-2]. A strand
that holds an object may leave its state without them until the atomic
statement ends, which owes them. -/
def StateMeets (src : SourceProgram) (m : Machine SourcePt) (o : ObjId) (ty : (R.setting src).Ty) : Prop :=
  (∀ y ∈ m.strands, o ∉ y.holding) →
    (∀ ob, m.obj? o = some ob → ob.kind = .shared → ob.live = true →
      ∃ w, m.store.get? { root := .state o, path := [] } = some (.owned w)) ∧
    ∀ w : Owned, m.store.get? { root := .state o, path := [] } = some (.owned w) →
      typedHeld (R.setting src) (.owned w) ty = true ∧
        InvariantsMet (R.setting src) (R.history src m.trace) m.store (.state o) w ty

/-- Strand `s` of a machine waits in frame `f` at the guard of an atomic
statement on object `o`, having finished what its row owed [SHARE-3]. -/
def WaitsOn (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) (o : ObjId) : Prop :=
  ∃ st callers primary header seen next, m.strand? s = some st ∧ st.pending = [] ∧
    st.mode = .atomic primary header seen next ∧ st.frames = f :: callers ∧ o ∈ header.held primary

/-- The opening root names the object reached through its own binding. -/
def BoundObject (store : Store) (act : ActId) (o : ObjId) (root : String) : Prop :=
  (referentBinding root).bind (fun x => store.get? (Place.binding act x)) = some (.ref ⟨.state o, []⟩)

/-- At a wait, each act that opens a state gives it the object's type.
The type map is the same one used at creation. -/
def OpenedAs {σ : StateSetting} {T : Type} (ownType : σ.Ty → Option T) (acts : List (Act σ)) (own : T)
    (names : String → Prop) : Prop :=
  ∀ root ver ty site, Act.atomic root ver ty site ∈ acts → names root → ownType ty = some own

/-- At each machine of `ms` where a strand waits at an atomic statement on an
object of the start, the state's type there is one that chapter 7's type for
the object, `objectTy`, is given for. -/
def WaitedAs (src : SourceProgram) (start : EntryStart) (ms : List (Machine SourcePt)) (objectTy : Nat → R.BodyTy) :
    Prop :=
  ∀ m ∈ ms, ∀ s f i, (start.objects[i]?).isSome = true → WaitsOn m s f ([], i) →
    ∀ st0 acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      OpenedAs (R.ownType src) acts (objectTy i) (BoundObject m.store f.act ([], i))

/-- Each statement that waited for the object in `ms` opens its state at a type
the map gives `own`. -/
def ShareWaits (src : SourceProgram) (ms : List (Machine SourcePt)) (o : ObjId) (own : R.BodyTy) : Prop :=
  ∀ (n : Machine SourcePt) (rest : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt)
    (st0 : State (R.setting src)) (acts : List (Act (R.setting src))) (root ver : String) (u : (R.setting src).Ty)
    (site : String), (n :: rest) <:+ ms → Reader.WaitsOn n s g o → Reader.BoundObject n.store g.act o root →
      (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      Act.atomic root ver u site ∈ acts → R.ownType src u = some own

/-- A supplied creation on this prefix, including its successful step. -/
def SuppliedMade (src : SourceProgram) (env : Env) (ms : List (Machine SourcePt))
    (o : ObjId) (ty : (R.setting src).Ty) (own : R.BodyTy) : Prop :=
  ∃ n n' earlier s f, (n' :: n :: earlier) <:+ ms ∧ stepBy (R.code src) env n s = some n' ∧
    Ready n s f ∧ n.obj? o = none ∧ n'.obj? o ≠ none ∧ R.SuppliedShare src n s f o ty own

/-- Each shared object no strand holds has a state of its type that satisfies
the invariants the type carries (`StateMeets`), at every type of the setting
that the reader's map gives the one type of chapter 7.

- `made`: of an object the execution made, the type is that of the value it
  was made with, in the state of the row that made it.
- `supplied`: the constructor parameter sets the type at the recorded step.
- `brought`: of an object the execution started with, it is the type a typing
  of the start gives it, under which each state met its invariants at the
  start. Two typings of the start can differ on an object, and an atomic
  statement leaves a state of its own handle's type, so the typing is one each
  statement that waited so far agrees with (`WaitedAs`). The guarantee covers
  every type mapped to that object's entry type.

No case names a premise or a machine after `ms`, so an induction on the
execution can carry them. -/
structure ObjectStatesHold (src : SourceProgram) (env : Env) (start : EntryStart)
    (ms : List (Machine SourcePt)) : Prop where
  made : ∀ m ∈ ms.head?, ∀ (o : ObjId) (p : SourcePt) (acts : List (Act (R.setting src))) (x : String)
    (st : State (R.setting src)) (ty : (R.setting src).Ty),
    R.MadeAt src env ms o p → (SPt.of p, acts, x) ∈ (R.symbolic src).objects →
    R.stateAt src (SPt.of p) = some st → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty →
    ∀ (own : R.BodyTy) (u : (R.setting src).Ty), R.ownType src ty = some own → R.ownType src u = some own →
      R.StateMeets src m o u
  brought : ∀ m ∈ ms.head?, ∀ (objectTy : Nat → R.BodyTy), R.WaitedAs src start ms objectTy →
    StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
      (R.startOf src start).store start objectTy →
    ∀ (i : Nat) (x : StartObject) (ty : (R.setting src).Ty), start.objects[i]? = some x → x.kind = .shared →
      R.ownType src ty = some (objectTy i) → R.StateMeets src m ([], i) ty
  supplied : ∀ m ∈ ms.head?, ∀ o ty own, R.SuppliedMade src env ms o ty own →
    R.ShareWaits src ms o own → ∀ u, R.ownType src u = some own → R.StateMeets src m o u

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
- Of a row that joins every context the activation started it is the machine
  right after the row. The strand waits there and holds what it held, so what
  it can read stays the same until it runs again
  (`DescribeProof.joined_since`). The state of an object it does not hold can
  change, and an arrival has to agree there too (`holdsAt`).
- Of any other row it is the first machine after it at which the strand runs in
  the activation again. -/
def Moment (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (t : MomentView) (ends : List Root) : Prop :=
  ((∀ n earlier, (n :: earlier) <:+ prior → ∀ g, g.readAct = f.readAct → ¬ Ready n s g) ∧ t = m.view ∧ ends = []) ∨
  ∃ n earlier g strand store events c, CallRow R src prior s f.readAct n earlier g strand store events c ∧
    match c with
    | .scopeExit names rel _ => ends = names.map (Root.binding f.readAct) ∧
        t = R.leftView src n s f strand.reach store events ends rel
    | .join _ => ends = [] ∧ ∃ n1, (n1 :: n :: earlier) <:+ (m :: prior) ∧ t = n1.view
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
- `guarded`: after the wait of an atomic statement, at the point of its row, which
  is the one `Moment` names, and the reading of the machine that tested the guard,
  the last before the newest: the way ends at the arrival itself, the machine the
  strand's step into the block made (`Arrives`), and not at a later one that finds
  the strand ready still. What the statement's edge reads is what holds when the
  strand comes into the block: while it waited, other strands may have written the
  object's state and what it refers to.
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
  | guarded (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
      (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (c : Control SourcePt)
      (n : Machine SourcePt) (later : List (Machine SourcePt)) (inputs : SValuation → Prop) :
      CallRow R src prior s f.readAct made earlier g strand store events c → prior = n :: later →
      WaitsAtGuard n s g → Begins src m prior s f (SPt.of g.point) (R.reading src n later s g) inputs
  | returned (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
      (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (c : Control SourcePt)
      (atEnd : Machine SourcePt) (start : SPt) (a1 a2 b : ArrivalAt (R.setting src))
      (before args after : SValuation → Prop) :
      CallRow R src prior s f.readAct made earlier g strand store events c →
      (∃ params, CallEnds R src (m :: prior) s made earlier g store events params atEnd c) →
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

/-- A run of activation `act` of strand `s` that reads an execution, as
`Traced`, where each transfer is on the way to an arrival of the newest machine
at the time (`OnTheWay`). What is known of a header and of an invariant
statement (`InvariantReads`, `JoinsEnter`, `IterationKeeps`) is known only
there, and `Traced` lets a run go on past the point where its machine stands. -/
inductive Walked (src : SourceProgram) (s : StrandId) (act : ActId) :
    List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | entry (ms : List (Machine SourcePt)) (p : SPt) (sig : EntrySig (R.setting src)) (a : ArrivalAt (R.setting src)) :
      SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a → R.AtMachine src ms act a →
      R.BeginsAt src s act ms p a → Walked src s act ms p a (fun _ => True)
  | edge (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt) (p q : SPt)
      (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop) :
      Walked src s act (m :: prior) p a before → Ready m s f → Arrives (m :: prior) s f → f.readAct = act →
      SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.OnTheWay src m prior s f p a before q b after → R.Run src q b after →
      Walked src s act (m :: prior) q b after
  | returned (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
      (a2 : ArrivalAt (R.setting src)) :
      Walked src s act ms p a before → SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 → Walked src s act ms q b after
  | later (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
      (inputs : SValuation → Prop) : Walked src s act ms p a inputs → Walked src s act (m :: ms) p a inputs
  | settles (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      Walked src s act (m :: prior) (SPt.of f.point) a inputs → Ready m s f ∨ WaitsAtGuard m s f →
      f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Walked src s act (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs

/-- A walk is a run that reads the execution. -/
theorem Walked.traced {R : Reader} {src : SourceProgram} {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)}
    {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (walked : R.Walked src s act ms p a inputs) :
    R.Traced src s act ms p a inputs := by
  induction walked with
  | entry ms p sig a into arrival at_ begins => exact .entry ms p sig a into arrival at_ begins
  | edge m prior f p q a b before after _ _ _ _ step _ run ih => exact .along _ p q a b before after ih step run
  | returned ms p q a b before after a1 args a2 _ back ended ih =>
    exact .returned ms p q a b before after a1 args a2 ih back ended
  | later m ms p a inputs _ ih => exact .later m ms p a inputs ih
  | settles m prior f a inputs _ ready same settled valid took ih =>
    exact .settles m prior f a inputs ih ready same settled valid took

/-- `Standing` of a walk. -/
def StandingWalk (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (act : ActId) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∃ a0, R.Walked src s act (m :: prior) p a0 inputs ∧
    (a = a0 ∨ ∃ f, f.readAct = act ∧ SPt.of f.point = p ∧ a = R.reading src m prior s f ∧ a.took = a0.took ∧
      Settles (R.symbolic src) (R.derives src) p inputs a0 a ∧ R.ValidFrom src act p a0 a)

theorem StandingWalk.standing {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (h : R.StandingWalk src m prior s act p a inputs) : R.Standing src m prior s act p a inputs := by
  obtain ⟨a0, walked, rest⟩ := h
  exact ⟨a0, walked.traced, rest⟩

/-- A walk that stands at an arrival. -/
theorem Walked.stands {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (walked : R.Walked src s act (m :: prior) p a inputs) : R.StandingWalk src m prior s act p a inputs :=
  ⟨a, walked, .inl rfl⟩

/-- Strand `s`, which executes the row of frame `f` next in the newest machine,
is at the arrival of a symbolic walk whose steps lead to arrivals, whose versions
follow the store, whose hidden slots hold what the run names, and which keeps
the arguments of the calls the activation started (`StartedHold`). -/
def StrandDescribed (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) : Prop :=
  ∃ inputs, R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
    R.SlotsHold src f (R.reading src m prior s f) inputs ∧
    R.StartedHold src (m :: prior) s f inputs

/-- What the induction carries at an execution's newest machine: each strand
that executes a row of the source next is at the arrival of a symbolic run that reads the
execution and whose transfers each lie on the way to an arrival (`Walked`), whose versions follow the store, whose hidden slots hold what the
run names, and which keeps the arguments of the calls the activation started
(`StartedHold`), and the unheld objects' states satisfy their invariants. A
frame in a definition the build supplies is at no point of the symbolic code, so
nothing is said of it (`InSource`); its caller's frame waits below it, and is
described again once it returned. -/
def Described (src : SourceProgram) (env : Env) (start : EntryStart) : List (Machine SourcePt) → Prop
  | [] => True
  | m :: prior =>
    (∀ s f, Ready m s f → R.InSource src f.point → R.StrandDescribed src m prior s f) ∧
    R.ObjectStatesHold src env start (m :: prior)

/-- The execution so far is described at every machine of it. -/
def DescribedBefore (src : SourceProgram) (env : Env) (start : EntryStart) (prior : List (Machine SourcePt)) : Prop :=
  ∀ ms, ms <:+ prior → R.Described src env start ms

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

/-- A frame's arrival is reached from a walk of its activation (`Walked`) at `start`, where
the way to it begins (`Begins`), by the way of one step (`StepWay`), which
agrees with its moment (`Moment`, `ValidIn`); the versions there follow the
store, and the hidden slots hold what the run names. The run stands where the
joins took what the activation had recorded before the step, and the way has the
arguments of each call the activation started and is in the reach of
(`KeptFrom`). That the last arrival has them (`StartedHold`) follows, as every
transfer keeps what a name stands for (`DescribeProof/StartedCalls.lean`). -/
def ReachedFrom (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (start : SPt) : Prop :=
  ∃ a0 from0 last to_, R.Walked src s f.readAct (m :: prior) start a0 from0 ∧ R.Begins src m prior s f start a0 from0 ∧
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

/-- An activation can call and return in its last row. There is no
later machine in the history at which to record a return to this frame.
The operation ends at the event prefix `own`. The exit follows the acts
that take its result, and the machine at the end includes the whole row. -/
def DirectExit (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (rs : List Owned) (atEnd : Machine SourcePt)
    (p : SPt) (last : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop :=
  ∃ strand store events, Ready m s f ∧ m.strand? s = some strand ∧
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) ∧
    atEnd = m.afterRow s store events ∧
    ∃ inputs q before info st a1 args targs own r,
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info [] ∧
      R.stateAt src (SPt.of f.point) = some st ∧
      ActsTaken (R.setting src) st before (R.reading src m prior s f) a1 inputs args ∧
      CalledInPlace R src m s f info.callee targs a1.store own r ∧ own <+: events ∧
      let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
      let returned := FromCall (st.applyAll before) info a1 a2 (.owned r) args
      SymReturn (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs
        a1 args a2 q a2 returned ∧
      ∃ acts state, SymCode.into (R.symbolic src) p = .step q acts ∧ R.stateAt src q = some state ∧
        ActsTaken (R.setting src) state acts a2 last returned out

/-- Only the final exit may extend a trace by the current row's operation. -/
def ExitTrace (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (rs : List Owned) (atEnd : Machine SourcePt)
    (p : SPt) (last : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop :=
  R.Traced src s f.readAct (m :: prior) p last out ∨ R.DirectExit src m prior s f rs atEnd p last out

/-- The activation of a frame, whose row returns `rs` from the machine `n`,
with `later` before it, is at an end of the symbolic code that names the value
it returns, and reads there what the machine holds (`EndReads`). `atEnd` is
the machine after the row's events (`Machine.afterRow`), as `FrameReturns`
has it. -/
def EndsAt (src : SourceProgram) (n : Machine SourcePt) (later : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (rs : List Owned) (atEnd : Machine SourcePt) : Prop :=
  ∃ x ∈ (R.symbolic src).exits, { x.point with tag := "" } = SPt.of f.point ∧
    ∃ last to_, R.ExitTrace src n later s f rs atEnd x.point last to_ ∧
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

/-- At a host call there are no entry bindings. Use the path judgment
at the executing frame, with the boundary looked up at this node. -/
def ComparedHostPaths (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) : Prop :=
  ∀ s st fr fn i f b site actual store events host args waits dest writes next,
    RunningFrame (R.started src start received) env m s st fr →
    AtNode (R.functions src) (w.realization src) fr.point fn i f b →
    (b.node i).callSite? = some site →
    boundaryOf (R.functions src) site.callee = some actual →
    execRow st.reach (Code.rowAt (R.code src) fr.point fr.act) m.store [] =
      .ok store events (.host host args waits dest writes next) →
    letI := R.bodyTypes src; ComparedPathsApart (w.realization src) m fr fn i site actual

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

end Kernel

namespace Kernel

namespace FormsProof

section Simple

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- A root that stands for no referent is the activation's binding of its
name. -/
theorem reading_place {root : String} (own : referentBinding root = none) :
    (R.reading src m prior s f).place root = some (Place.binding f.readAct root) := by
  show placesAt _ _ _ _ root = _
  unfold placesAt
  rw [own]

end Simple

end FormsProof

end Kernel
