module

public import Whitefoot.Ownership
public import Whitefoot.StateRows
public import Whitefoot.StateSourceCode
public import Whitefoot.ViewsAgree

/-!
# That the views list what the acts write through a reference

Three readings of one source speak of a write: the symbolic code has an act for
it, chapter 7's body an event and chapter 9's body a path the node contributes.
Chapter 7 judges that the reference the event goes through is valid [REF-2], and
chapter 9 that the row declares the contributed path [EFF-2]. Neither says
anything of the act unless the three name one write. `WriteActsListed` says that
they do. It speaks of the program alone: an execution, a store and the value of
a position are no part of it.

It speaks only of a write through a reference. One at a binding of the
function's own needs no row, and may have no event of its own: the releases at a
return and the end of a value whose parts have moved are such acts, and chapter
7 has a scope exit or nothing there.

A call's row writes through references too, and no act of the caller says so:
the continuation takes the callee's entries with the arguments in place of the
parameters (`callWrites`). Chapter 9 substitutes them at the call's node.
`CallWritesListed` says that each entry the continuation takes has its path there.

The point that launches an overlap site and the first point of the site's first
member are one point of the symbolic code, and two nodes of the body. The member
makes the write, so there the two statements speak of its node (`ListedAt`).
-/

@[expose] public section


namespace Kernel

/-! ## The event -/

/-- The places an event of a statement writes by name. The binding it makes and
a callee's writes are not among them. -/
def Ev.assigned {Ty : Type} : Ev Ty → List (RPlace Ty)
  | .assign p _ | .update p .. => [p]
  | .swap p q => [p, q]
  | _ => []

/-- Whether chapter 7 can read a step of a symbolic path as this step. A field
has a name in the first and a number in the second, and a position a value in the
first and an occurrence in the second, so only their kinds are compared: the
root and the referent step tell which reference is written through. -/
def SStep.readAs {Ty : Type} : SStep → StepR Ty → Bool
  | .field _, .field _ | .payload .., .payload .. => true
  | .index _, .index .. | .index _, .segment .. | .index _, .key _ => true
  | _, _ => false

/-- Whether chapter 7 can read the symbolic path as these steps (`SStep.readAs`). The state
has the page selector and its position as two steps, and chapter 7 as one. -/
def readStepsAs {Ty : Type} : SPath → List (StepR Ty) → Bool
  | [], [] => true
  | .field f :: .index _ :: path, .page .. :: rest => f == "pages" && readStepsAs path rest
  | s :: path, t :: rest => s.readAs t && readStepsAs path rest
  | _, _ => false

/-- Whether the steps `steps` end with a step `lead` takes and then the path `path`. -/
def endsAs {Ty : Type} (lead : StepR Ty → Bool) (path : SPath) (steps : List (StepR Ty)) : Bool :=
  (List.range steps.length).any fun i =>
    match steps.drop i with
    | s :: rest => lead s && readStepsAs path rest
    | [] => false

/-- Whether the place `p` is the one `path` below the reference value `ref`: the
path below the referent of a binding that holds the value, or, where none has
ever held it, below the run the statement forms for it (`v[lo..hi][i]`). -/
def State.writesThrough {σ : StateSetting} {Ty : Type} (st : State σ) (ref : String) (path : SPath) (p : RPlace Ty) :
    Bool :=
  if st.temporaryReference (st.canon ref) then
    endsAs (fun | .range .. => true | _ => false) path p.steps
  else
    (match p.steps with
      | .deref :: rest => readStepsAs path rest
      | _ => false) &&
      (st.holdersOf ref).any fun r => p.root == .binding r.1

/-! ## The contributed path -/

/-- The step chapter 9 reads for a step of a symbolic path. Its position is the
state's name of the value, which `RStep.alike` leaves out. -/
def SStep.code : SStep → RStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .index i => .index i

/-- The steps below the place `t.path` that what a target's capture selects has,
one list for each way the state gives it: a run of a run, or a part of one,
starts with the steps of what it is taken of. There are none where the state
keeps a prefix of the place alone, as a loop's header does, or where it is
selected by a segment or a key set, whose elements the steps here do not name. -/
def State.captureSteps {σ : StateSetting} (st : State σ) : Nat → RefTarget → List (Option (List RStep))
  | 0, _ => [none]
  | n + 1, t =>
    let below := fun (ref : String) (steps : List RStep) =>
      match (st.targetsOf st.nodes.length ref).filter fun u => u.root == t.root && u.path == t.path with
      | [] => [none]
      | us => us.flatMap fun u => (st.captureSteps n u).map (·.map (· ++ steps))
    match t.capture with
    | .plain | .formal _ => [some []]
    | .interval _ lo hi none => [some [.range lo hi]]
    | .interval _ lo hi (some ref) => below ref [.range lo hi]
    | .element ref path => below ref (path.map SStep.code)
    | .page i => [some [.page i]]
    | .segment _ | .all | .saved _ | .entries .. => [none]

/-- The steps of the place `path` below a target, from the target's root, and
whether they are all of them (`State.captureSteps`). -/
def State.targetSteps {σ : StateSetting} (st : State σ) (t : RefTarget) (path : SPath) : List (List RStep × Bool) :=
  (st.captureSteps (st.nodes.length + 1) t).map fun
    | some steps => (t.path.map SStep.code ++ steps ++ path.map SStep.code, true)
    | none => (t.path.map SStep.code, false)

/-- Whether two steps are one but for the values their positions name. -/
def RStep.alike : RStep → RStep → Bool
  | .index _, .index _ | .range .., .range .. | .page _, .page _ => true
  | s, t => s == t

/-- Whether the steps `own` are the steps `known`, positions apart, up to an unknown
descendant in `own`. Where `known` is not the whole of a place's steps, either may end
before the other. The state has the page selector and its position as two steps, and
chapter 9 as one. -/
def RStep.along (whole : Bool) : List RStep → List RStep → Bool
  | [], known => !whole || known.isEmpty
  | s :: own, known => s.isBelow ||
      match s, known with
      | .page _, .field f :: .index _ :: rest => f == "pages" && RStep.along whole own rest
      | s, t :: rest => s.alike t && RStep.along whole own rest
      | _, [] => !whole

/-- Whether the path `p` has the steps `known`, positions apart. Where `known` is
the whole of a place's steps (`whole`), `p` has these and no more. Where it is a
prefix, or `p` goes on below the unknown descendant of a loop's header
[REF-1], the steps before are those both have: a row's entry has no such
descendant, so one that covers `p` ends before it. -/
def CodePath.isAt (p : CodePath) (known : List RStep) (whole : Bool) : Bool := RStep.along whole p.steps known

/-- Whether each target of the reference value under a reference parameter has
its place among the paths `written`, rooted at that parameter, whichever way the
state gives its steps. -/
def State.writtenListed {σ : StateSetting} (st : State σ) (ref : String) (path : SPath) (written : List CodePath) :
    Bool :=
  (st.targetsOf st.nodes.length ref).all fun t =>
    match st.formal? t.root with
    | none => true
    | some d => (st.targetSteps t path).all fun (known, whole) =>
        written.any fun p => p.root == .refParam d.parameter && p.isAt known whole

/-! ## The premise -/

/-- Whether an act taken in the state `st` is listed where it writes through a
reference: an event of `evs` writes the place, and each target under a reference
parameter is among the paths `written`. -/
def Act.writeListed {σ : StateSetting} {Ty : Type} (st : State σ) (evs : List (Ev Ty)) (written : List CodePath) :
    Act σ → Bool
  | .through ref path _ _ =>
    (evs.any fun e => e.assigned.any (st.writesThrough ref path)) && st.writtenListed ref path written
  | _ => true

/-- `Act.writeListed` of the acts of an edge, each in the state those before it
leave. -/
def writesListed {σ : StateSetting} {Ty : Type} (evs : List (Ev Ty)) (written : List CodePath) :
    State σ → List (Act σ) → Bool
  | _, [] => true
  | st, act :: acts => act.writeListed st evs written && writesListed evs written (st.perform act) acts

/-- The paths chapter 9 has for what node `j` of chapter 7's body `fn` writes
itself. -/
def writtenPaths {T K : Type} (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn j : Nat) :
    List CodePath :=
  match viewAt prog states vm fn j with
  | some (_, b, n, _) => b.written n
  | none => []

/-- What holds of the writes at each node a point `p` of the symbolic code stands at:
at the node itself, or where the row there launches an overlap site (`launches`), which
writes nothing, at a node of the same body that `p` stands at too [PAR-1]. -/
def ListedAt (launches : SourcePt → Bool) (nodeOf : SourcePt → Option (Nat × Nat)) (p : SPt)
    (listed : Nat → Nat → Prop) : Prop :=
  ∀ pt : SourcePt, SPt.of pt = p → ∀ fn j, nodeOf pt = some (fn, j) →
    ∃ k, (launches pt = false → k = j) ∧ (∃ qt : SourcePt, SPt.of qt = p ∧ nodeOf qt = some (fn, k)) ∧ listed fn k

/-- The two views list what the acts of the symbolic code write through a
reference: for each edge, at the node its source stands at (`ListedAt`), by
`Act.writeListed` in the state before the act. An activation of an overlap
member stands at the points of its function too, so this is of every point that
`SPt.of` takes to the edge's source.

Positions are compared by kind. That one names the same value in the act and in
the views is a statement about a run, and no part of this one.

#2170 gives it, which reads the two bodies and the symbolic code from one
source. -/
def WriteActsListed {σ : StateSetting} {Ty : Type}
    (transfers : List (SPt × Option (State σ) × List (Act σ))) (launches : SourcePt → Bool)
    (nodeOf : SourcePt → Option (Nat × Nat)) (bodies : OwnProgram Ty) (written : Nat → Nat → List CodePath) : Prop :=
  ∀ p st acts, (p, some st, acts) ∈ transfers → ListedAt launches nodeOf p fun fn j =>
    ∃ b node, bodies[fn]? = some b ∧ b.nodes[j]? = some node ∧ writesListed node.evs (written fn j) st acts = true

/-! ## What a call writes -/

/-- The steps chapter 9 has for an entry of a row. A segment is written as an
element, and no path selects every element by a step. -/
def RowRegion.code (r : RowRegion) : Option (List RStep) :=
  let selected : Option (List RStep) := match r.selection with
    | .whole => some []
    | .measure m => some [.measure m]
    | .interval lo hi => some [.range lo hi]
    | .page i => some [.page i]
    | .segment i => some [.index i]
    | .window p => (windowPart? p).map fun w => [.part w]
    | .all => none
  selected.map fun steps => r.path.map SStep.code ++ steps ++ r.suffix.map SStep.code

/-- `StepR.duringCall` of a step of a path of the source. -/
def RStep.duringCall : RStep → RStep
  | .part w => .part w.duringCall
  | s => s

/-- Whether each target under a reference parameter of each entry the call
writes has its place among the paths `contributed`, rooted at that parameter,
whichever way the state gives its steps. A part of a window is compared as the
call reaches it: the state names the slots the callee's body can reach
(`reachedPart`), and chapter 9 the one its row names. -/
def CallInfo.writesListed {σ : StateSetting} (info : CallInfo σ) (st : State σ) (contributed : List CodePath) : Bool :=
  (callWrites σ info st.canon).all fun (ref, row) =>
    (st.targetsOf st.nodes.length ref).all fun t =>
      match st.formal? t.root with
      | none => true
      | some d => row.code.any fun steps => (st.targetSteps t []).all fun (known, whole) =>
          contributed.any fun p => p.root == .refParam d.parameter &&
            ({ p with steps := p.steps.map RStep.duringCall } : CodePath).isAt
              ((if whole then known ++ steps else known).map RStep.duringCall) whole

/-- The calls of a symbolic code: the point of each, the state the call is made
in, after the acts before it, where the point has one, and what it is given. -/
def SrcCode.calls {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) :
    List (SPt × Option (State σ) × CallInfo σ) :=
  let states := statesOf c derives
  c.table.filterMap fun (_, into) =>
    match into with
    | .continuation p before info _ => some (p, (states.lookup p).map (·.applyAll before), info)
    | _ => none

/-- The paths chapter 9 has for what node `j` of chapter 7's body `fn` writes
itself and by the call it makes. -/
def contributedPaths {T K : Type} (prog : Prog T K) (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn j : Nat) :
    List CodePath :=
  match viewAt prog states vm fn j with
  | some (_, b, n, _) => ((nodeContributes prog b n).filter (·.write)).map (·.path)
  | none => []

/-- Chapter 9 lists what a call of the symbolic code writes through the
references it is passed: for each call, at the node its point stands at
(`ListedAt`), by `CallInfo.writesListed` in the state the call is made in.
Positions are compared by kind, as in `WriteActsListed`.

#2170 gives it, which reads the row of a callee and the arguments of a call
for the two from one source. -/
def CallWritesListed {σ : StateSetting} {Ty : Type} (calls : List (SPt × Option (State σ) × CallInfo σ))
    (launches : SourcePt → Bool) (nodeOf : SourcePt → Option (Nat × Nat)) (bodies : OwnProgram Ty)
    (contributed : Nat → Nat → List CodePath) : Prop :=
  ∀ p st info, (p, some st, info) ∈ calls → ListedAt launches nodeOf p fun fn j =>
    (∃ b node, bodies[fn]? = some b ∧ b.nodes[j]? = some node) ∧ info.writesListed st (contributed fn j) = true

end Kernel
