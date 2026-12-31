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

/-- Whether the steps `steps` end with `lead` and then the path `path`. -/
def endsAs {Ty : Type} (lead : StepR Ty → Bool) (path : SPath) (steps : List (StepR Ty)) : Bool :=
  match steps.drop (steps.length - (path.length + 1)) with
  | s :: rest => lead s && rest.length == path.length && (path.zip rest).all fun (a, b) => a.readAs b
  | [] => false

/-- Whether the place `p` is the one `path` below the reference value `ref`: the
path below the referent of a binding that holds the value, or, where none has
ever held it, below the run the statement forms for it (`v[lo..hi][i]`). -/
def State.writesThrough {σ : StateSetting} {Ty : Type} (st : State σ) (ref : String) (path : SPath) (p : RPlace Ty) :
    Bool :=
  if st.temporaryReference (st.canon ref) then
    endsAs (fun | .range .. => true | _ => false) path p.steps
  else
    p.steps.length == path.length + 1 && endsAs (fun | .deref => true | _ => false) path p.steps &&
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

/-- Whether the path `p` has the steps `known`, positions apart. Where `known` is
the whole of a place's steps (`whole`), `p` has these and no more. Where it is a
prefix, or `p` goes on below the unknown descendant of a loop's header
[REF-1], the steps before are those both have: a row's entry has no such
descendant, so one that covers `p` ends before it. -/
def CodePath.isAt (p : CodePath) (known : List RStep) (whole : Bool) : Bool :=
  let own := anchorSteps p.steps
  ((own.zip known).all fun (s, t) => s.alike t) &&
    (!whole || (own.length ≤ known.length && (own.length < p.steps.length || own.length == known.length)))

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

/-- The two views list what the acts of the symbolic code write through a
reference: for each edge, at the node its source stands at (`nodeOf`), by
`Act.writeListed` in the state before the act. An activation of an overlap
member stands at the points of its function too, so this is of every point that
`SPt.of` takes to the edge's source.

Positions are compared by kind. That one names the same value in the act and in
the views is a statement about a run, and no part of this one.

#2170 gives it, which reads the two bodies and the symbolic code from one
source. -/
def WriteActsListed {σ : StateSetting} {Ty : Type}
    (transfers : List (SPt × Option (State σ) × List (Act σ))) (nodeOf : SourcePt → Option (Nat × Nat))
    (bodies : OwnProgram Ty) (written : Nat → Nat → List CodePath) : Prop :=
  ∀ p st acts, (p, some st, acts) ∈ transfers → ∀ pt : SourcePt, SPt.of pt = p → ∀ fn j, nodeOf pt = some (fn, j) →
    ∃ b node, bodies[fn]? = some b ∧ b.nodes[j]? = some node ∧ writesListed node.evs (written fn j) st acts = true

/-! ## What a call writes -/

/-- The steps chapter 9 has for a selection. A segment is written as an element,
a part the body reaches as the row names it, and no path selects every element by
a step. -/
def SRowSelection.code : SRowSelection → Option (List RStep)
  | .whole => some []
  | .measure m => some [.measure m]
  | .interval lo hi => some [.range lo hi]
  | .page i => some [.page i]
  | .segment i => some [.index i]
  | .window p | .reached p => (windowPart? p).map fun w => [.part w]
  | .all => none

def stepsCode : List DeclaredStep → Option (List RStep)
  | [] => some []
  | .inl s :: rest => (stepsCode rest).map (s.code :: ·)
  | .inr sel :: rest => sel.code.bind fun here => (stepsCode rest).map (here ++ ·)

/-- The steps chapter 9 has for an entry of a row. -/
def RowRegion.code (r : RowRegion) : Option (List RStep) :=
  (stepsCode r.after).map (r.path.map SStep.code ++ ·)

/-- `stepsDuringCall` of the steps of a path of the source: the part a path ends
in as the call reaches it. A part with a step after it stays the one the path
names, for there `last` and `filled` select different elements. -/
def endDuringCall : List RStep → List RStep
  | [] => []
  | [.part w] => [.part w.duringCall]
  | s :: rest => s :: endDuringCall rest

/-- Whether each target under a reference parameter of each entry the call
writes has its place among the paths `contributed`, rooted at that parameter,
whichever way the state gives its steps. A contributed path that ends in the part
of a window that takes in the entry's, as `filled` takes in `last`, lists it too. -/
def CallInfo.writesListed {σ : StateSetting} (info : CallInfo σ) (st : State σ) (contributed : List CodePath) : Bool :=
  (callWrites σ info st.canon).all fun (ref, row) =>
    (st.targetsOf st.nodes.length ref).all fun t =>
      match st.formal? t.root with
      | none => true
      | some d => row.code.any fun steps => (st.targetSteps t []).all fun (known, whole) =>
          contributed.any fun p => p.root == .refParam d.parameter &&
            let named := if whole then known ++ steps else known
            (p.isAt named whole ||
              ({ p with steps := endDuringCall p.steps } : CodePath).isAt (endDuringCall named) whole)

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
(`nodeOf`), by `CallInfo.writesListed` in the state the call is made in.
Positions are compared by kind, as in `WriteActsListed`.

#2170 gives it, which reads the row of a callee and the arguments of a call
for the two from one source. -/
def CallWritesListed {σ : StateSetting} (calls : List (SPt × Option (State σ) × CallInfo σ))
    (nodeOf : SourcePt → Option (Nat × Nat)) (contributed : Nat → Nat → List CodePath) : Prop :=
  ∀ p st info, (p, some st, info) ∈ calls → ∀ pt : SourcePt, SPt.of pt = p → ∀ fn j, nodeOf pt = some (fn, j) →
    info.writesListed st (contributed fn j) = true

end Kernel
