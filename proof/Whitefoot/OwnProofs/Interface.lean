import Whitefoot.OwnProofs.Common

/-!
# The frame invariant of part L4 and its induction

Thirteen statements of part L4 say that at a frame of a realized run the
machine agrees with what the checker judged at the frame's node. They share
one invariant of every machine the run reaches (`FramesAgree`): each frame of
each strand agrees with the analysis's state on entry to its node
(`frameAgrees`), the running frame with that state, but at the places whose
releases its strand owes, and a frame waiting on a call with the state on
entry to the node it resumes at, but at the places the frames above it write
on their return (`Frame.dests`); and each waiting frame holds what the frame
above it was passed (`ArgsHeldAt`).

`framesAgree_of_obligations` proves the invariant from one obligation per
kind of step a realized run takes, each a statement of its own that a block
of the proofs proves: the start (`StartAgrees`), a step a strand owes after
a scope exit (`OwedStepAgrees`), a row step that goes on at a node, leaves
scopes, creates a shared object, calls or returns, the steps a realized
run does not take or that change nothing (`OtherStepsAgree`), and a step of
the host (`HostStepsAgree`). Lean checks
that the kinds are all the steps there are. The obligations read three
statements that hold between them: a row's events take agreement with the
state on entry to the node to agreement with the state after it
(`RowEventsAgree`), an edge keeps it (`EdgeKeepsAgreement`), and a row step
keeps the waiting frames in agreement (`SuspendedFramesAgree`).
`research/investigations/spec-redesign/LEAN-L4.md` gives each to its block.
-/

namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty]

/-- Whether, in activation `act` of body `b`, the places two different
reference parameters' entries of `b`'s effect row select are apart where one
entry writes: each `writes` entry of a parameter, read below the target that
parameter was passed on entry (`entryName`), selects no place that overlaps
one an entry of another parameter selects below its own; and, between a
self-tail call and its transfer, the same holds of the targets the argument
temporaries pass the next activation, against `b`'s own row. Every call
compared these entries, substituted with its arguments, before it was made
(`refArgsApart`) [EFF-5]. -/
def rowsApartHeld (store : Store) (b : Body Ty) (act : ActId) : Bool :=
  let sel := fun (x : String) (e : RowEntry) =>
    (((store.root? (.binding act x)).bind Held.targets).getD []).map (·.below e.path.below)
  let roots := fun (x : String) => entryName x :: ((b.params.findIdx? (·.1 == x)).map (tempName "arg")).toList
  b.row.all fun e =>
    e.cat != .writes ||
      b.row.all fun e' =>
        e'.path.param == e.path.param ||
          ((roots e.path.param).zip (roots e'.path.param)).all fun (r, r') =>
            (sel r e).all fun q => (sel r' e').all fun q' => !q.overlaps q'

/-- Whether the reference `held` that reference variable `x` of body `b` holds
selects places of `x`'s declared referent type's shape, or elements of its
element type's, but at the places of `holes` (`selFitsExcept`). -/
def heldFits (tc : TypeCells Ty) (store : Store) (holes : List Place) (b : Body Ty) (x : String) (held : Held) :
    Bool :=
  match b.decl? x with
  | some (t, .ref) => selFitsExcept tc store holes t held.sel?
  | _ => false

/-- Whether, in activation `act` of body `b`, a value whose release does work
(`Held.releaseWork`) is held only where the frame owns it: by an own-mode
binding live in `a`, by an argument temporary of a self-tail call
(`tempName "arg" i`, a name the body does not declare), which its transfer
consumes, or at the root of a place
of `releasing`, whose release the strand owes; and whether no place of
`holes` in the activation, which a control writes later, holds one. A binding
the analysis holds dead thus owns nothing: the program's form keeps that
across edges (`scopesClosed`) and where a control's result lands
(`resultsLandDead`), and the owner chose to state it here, for the blocks
that prove the invariant to keep it step by step. -/
def ownersLive (store : Store) (b : Body Ty) (act : ActId) (holes releasing : List Place) (a : AState Ty) :
    Bool :=
  ((store.activationRoots act).all fun r =>
    match r, store.root? r with
    | .binding _ x, some h =>
      !h.releaseWork ||
        (match b.decl? x with
         | some (_, .own) => a.live.contains x
         | _ => false) ||
        ((b.decl? x).isNone && (List.range b.params.length).any (tempName "arg" · == x)) ||
        releasing.any (·.root == r)
    | _, _ => true) &&
  holes.all fun q =>
    match q.root with
    | .binding a' _ =>
      a' != act ||
        (match store.get? q with
         | some h => !h.releaseWork
         | none => true)
    | _ => true

/-- Whether the frame of activation `act` agrees with the analysis's state
`a` at a node of body `b`, in a store and a trace, but at the places `holes`
that steps pending above the frame write and the places `releasing` whose
releases its strand owes: its values are of their types' shapes (`fitsIn`:
live own-mode bindings, the entry targets of the reference parameters its row
reaches, argument temporaries); it holds a value whose release does work only
where it owns one, and none at its holes (`ownersLive`); its reference
parameters' entries are apart where one writes (`rowsApartHeld`); and each
reference variable `a` holds valid holds a reference that one of its
locations selects (`locHolds`), to places that exist, valid by the trace
(`refValid`), whose place, or each of whose elements, holds a value of the
variable's declared referent or element type (`heldFits`). -/
def frameAgrees (tc : TypeCells Ty) (val : Valuation) (store : Store) (trace : History) (b : Body Ty)
    (act : ActId) (holes releasing : List Place) (a : AState Ty) : Bool :=
  fitsIn tc store b act holes a &&
  ownersLive store b act holes releasing a &&
  rowsApartHeld store b act &&
  (a.holders.all fun h =>
    h.invalid.isSome ||
      (match store.root? (.binding act h.name) with
       | some held =>
         (match held.targets with
          | some ts =>
            h.targets.any (fun l => locHolds tc val store act l ts held.base) &&
              ts.all store.placeExists && refValid trace (.binding act h.name) &&
              heldFits tc store holes b h.name held
          | none => false)
       | none => false))

/-- The type of the part at place `q` under place `a` of type `t`, read from
the value `a` holds (`typeAtPath`). -/
def typeUnder (tc : TypeCells Ty) (store : Store) (t : Ty) (a q : Place) : Option Ty :=
  if !a.covers q then none else
  let s := q.path.drop a.path.length
  if s.isEmpty then some t else
  match store.get? a with
  | some (.owned v) => typeAtPath tc t v s
  | _ => none

/-- Whether place `q` lies under a place that location `l` of a caller's body
`b`, of type `t`, selects, at a part of type `want`: the parameter's type, or
the element type of a range parameter for each element a range holds. A range
location selects its elements, each of the element type. A cover's places are
its anchor's, of the anchor's type. -/
def locGives (tc : TypeCells Ty) (val : Valuation) (store : Store) (act : ActId) (b : Body Ty) (t : Ty)
    (l : Loc Ty) (want : Ty) (q : Place) : Bool :=
  let ok := fun (t0 : Ty) (a : Place) => typeUnder tc store t0 a q == some want
  match l with
  | .path p =>
    match concretize tc val store act p with
    | some (.one a) => ok t a
    | some (.elems _ es) =>
      (match tc.elem t with
       | some e => es.any (ok e)
       | none => false)
    | none => false
  | .cover anc _ _ =>
    match b.placeTy tc anc with
    | some ta => (((concretize tc val store act anc).map Sel.places).getD []).any (ok ta)
    | none => false

/-- Whether a frame of activation `actg` of function `fn`, waiting to resume
at node `r`, waits on a call or an update of function `fa`, whose activation
`acta` runs above it, that one of its nodes makes: a node whose last event
calls `fa` and whose step goes on at `r`, where each reference that `acta`
holds for its reference parameter `k`, as the target `k` was passed on entry
(`entryName`) or in its argument temporary `k`, lies under a place that a
location of some reference argument of the call selects now, in the state
before the event, at a part of the parameter's type, or of its element type
for a range. The parameter's own binding, which an assignment may rebind
[REF-1], is not read, and a self transfer may pass one parameter's target on
as another's, so the argument is any of the call's. -/
def argsHeld (tc : TypeCells Ty) (prog : Program Ty) (pr : Nat → Nat → Query Ty → Bool) (val : Valuation)
    (store : Store) (fn r : Nat) (actg : ActId) (fa : Nat) (acta : ActId) : Bool :=
  match prog[fn]?, prog[fa]? with
  | some bg, some ba =>
    let an := analyzeBody tc (pr fn) bg
    let refsHeld := fun (sa : AState Ty) (args : List (Arg Ty)) =>
      let refArgs := args.filterMap fun
        | .ref p => (bg.placeTy tc p).map fun tp => (p, tp)
        | .own _ => none
      let under := fun (want : Ty) (q : Place) =>
        refArgs.any fun (p, tp) => (resolve sa p).any fun l => locGives tc val store actg bg tp l want q
      (List.range ba.params.length).all fun k =>
        match ba.params[k]? with
        | some (xk, tk, .ref) =>
          [entryName xk, tempName "arg" k].all fun x =>
            match store.root? (.binding acta x) with
            | some (.ref q) => under tk q
            | some (.range _ es) =>
              (match tc.elem tk with
               | some e => es.all (under e)
               | none => false)
            | _ => true
        | _ => true
    (List.range bg.nodes.length).any fun j =>
      match bg.nodes[j]?, (an.pass.ins[j]?).bind id with
      | some node, some st0 =>
        let c : Ctx Ty := { tc, pr := pr fn, body := bg, node := j, counted := countedAt bg j }
        (node.succ.contains r || node.back == some r) &&
          (match node.evs.getLast? with
           | some (.call f args _ _ false) => f == fa && refsHeld (stateBeforeLast c st0 node.evs) args
           | some (.update _ f args _) => f == fa && refsHeld (stateBeforeLast c st0 node.evs) args
           | _ => false)
      | _, _ => false
  | _, _ => false

end

/-- The machine just after a row of strand `s` made its events, before its
control: what `rowStep` passes on to `applyControl`. -/
def Machine.afterRow {P : Type} (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    Machine P :=
  (({ m with store } : Machine P).emit s (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)

/-- The places a step's control leaves to the strand to release: a scope
exit's. -/
def Control.releasedPlaces {P : Type} : Control P → List Place
  | .scopeExit _ rel _ => rel.map (·.1)
  | _ => []

/-- The places of the releases a strand owes. An end of life and the drop of
an activation a self-tail transfer replaced owe no release of a place. -/
def pendingPlaces (ps : List Pending) : List Place :=
  ps.filterMap fun p =>
    match p with
    | .release q _ => some q
    | .endOfLife .. => none
    | .drop _ => none

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

namespace Realized

/-- The analysis's state after the events of node `j` of function `fn`. -/
def outAt (R : Realized C P Ty) (fn j : Nat) : Option (AState Ty) :=
  (R.analysis fn).bind fun an => (an.pass.outs[j]?).bind id

omit [Code C P] in
/-- The analysis's state after the events of node `j` of function `fn`, read
from its pass. -/
theorem outAt_of {R : Realized C P Ty} {fn j : Nat} {b : Body Ty} {o : AState Ty}
    (hb : R.prog[fn]? = some b) (ho : (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? = some (some o)) :
    R.outAt fn j = some o := by
  simp [Realized.outAt, Realized.analysis, hb, ho]

/-- Frame `f` of `m` agrees with the analysis's state on entry to its node
(`frameAgrees`), but at the places `holes` and `releasing`. -/
def FrameAgreesAt (R : Realized C P Ty) (m : Machine P) (f : Frame P) (holes releasing : List Place) : Prop :=
  ∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    frameAgrees R.tc (R.val m f) m.store m.trace b f.act holes releasing a = true

/-- Frame `g` of `m` waits on the call that runs frame `above`, and the
targets `above`'s reference parameters were passed on entry, and those its
argument temporaries hold, are under the places `g`'s arguments select
(`argsHeld`). -/
def ArgsHeldAt (R : Realized C P Ty) (m : Machine P) (g above : Frame P) : Prop :=
  ∃ fn r fa ja, R.nodeOf g.point = some (fn, r) ∧ R.nodeOf above.point = some (fa, ja) ∧
    argsHeld R.tc R.prog R.pr (R.val m g) m.store fn r g.act fa above.act = true

/-- The frames below `above` wait on calls and agree, each but at the places
`holes` the frames above it write on their return, and each holds what the
frame above it was passed (`ArgsHeldAt`). -/
def SuspendedAgree (R : Realized C P Ty) (m : Machine P) : List Place → Frame P → List (Frame P) → Prop
  | _, _, [] => True
  | holes, above, g :: rest =>
    R.FrameAgreesAt m g (holes ++ above.dests) [] ∧ R.ArgsHeldAt m g above ∧
      SuspendedAgree R m (holes ++ above.dests) g rest

/-- A strand's frames agree: the running one, but at the places `releasing`
whose releases the strand owes, and those waiting on calls. -/
def StackAgrees (R : Realized C P Ty) (m : Machine P) (releasing : List Place) : List (Frame P) → Prop
  | [] => True
  | f :: rest => R.FrameAgreesAt m f [] releasing ∧ R.SuspendedAgree m [] f rest

/-- The invariant of a machine of a realized run: it keeps its trace, and
while the execution has not ended every strand's frames agree, the running
frame but at the places of the releases the strand owes. -/
def AllAgree (R : Realized C P Ty) (m : Machine P) : Prop :=
  m.record = true ∧
    (m.ended = none → ∀ s st, m.strand? s = some st → R.StackAgrees m (pendingPlaces st.pending) st.frames)

/-- What every machine of a realized run has: the code realizes the program,
the state's facts hold where proved, and the run reaches the machine. -/
def Reached (R : Realized C P Ty) (m : Machine P) : Prop :=
  RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val ∧
    ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val ∧ Reaches R.code R.env (Machine.start R.code) m

/-- A step of strand `s`, which is `st`, from a reached machine at which the
invariant holds, to `m'`. -/
def StepFrom (R : Realized C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (m' : Machine P) : Prop :=
  R.Reached m ∧ R.AllAgree m ∧ m.strand? s = some st ∧ stepBy R.code R.env m s = some m'

/-- The realized run with every machine's frames valued as at machine `m`: a
statement about the machine just after a row (`Machine.afterRow`), which no
run reaches, judges its frames under the valuation of the step's own machine.
-/
def valuedAt (R : Realized C P Ty) (m : Machine P) : Realized C P Ty :=
  { R with val := fun _ g => R.val m g }

end Realized

end

/-! ## The valuation across a step

A frame's agreement reads the valuation only at the captured symbols the
references the state holds valid name (`AState.heldSyms`), and a realized
run's step keeps those of the first frame of each strand and every symbol of
a frame that waits (`CapturesKept`). So agreement under the valuation of the
machine a step starts from is agreement under the next machine's, and the
statements about the machine just after a row (`RowEventsAgree`,
`SuspendedFramesAgree`) are stated under the former. -/

section
variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A frame agrees with a state alike under two valuations equal on the
symbols the state's valid references name. -/
theorem frameAgrees_congr_val {tc : TypeCells Ty} {v w : Valuation} {store : Store} {trace : History}
    {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty} (h : ∀ i ∈ a.heldSyms, v i = w i) :
    frameAgrees tc v store trace b act holes releasing a = frameAgrees tc w store trace b act holes releasing a := by
  unfold frameAgrees
  congr 1
  apply own_all_congr
  intro x hx
  try dsimp only
  cases hinv : x.invalid with
  | some _ => simp
  | none =>
    have hl : ∀ l ∈ x.targets, ∀ i ∈ l.known.steps.flatMap StepR.syms, v i = w i :=
      fun l hl i hi => h i (mem_heldSyms hx hinv hl hi)
    simp only [Option.isSome_none, Bool.false_or]
    cases hr : store.root? (.binding act x.name) with
    | none => rfl
    | some held =>
      try dsimp only
      cases ht : held.targets with
      | none => rfl
      | some ts =>
        try dsimp only
        rw [own_any_congr (fun l hl' => locHolds_congr (tc := tc) (st := store) (act := act) l ts held.base
          (hl l hl'))]

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Across a step of a realized run, the first frame of a strand agrees with
the state on entry to its node under the next machine's valuation exactly
when it does under the valuation the frame of its activation had in the
machine the step starts from (`CapturesKept`). -/
theorem frameAgrees_of_capturesKept {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    {m m' : Machine P} {s t t' : StrandId} {st st' : Strand P} {g g' : Frame P} {rest : List (Frame P)}
    (hreach : Reaches R.code R.env (Machine.start R.code) m) (hstep : stepBy R.code R.env m s = some m')
    (hst : m.strand? t = some st) (hg : g ∈ st.frames) (hst' : m'.strand? t' = some st')
    (hfr : st'.frames = g' :: rest) (hact : g'.act = g.act) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (hn : R.nodeOf g'.point = some (fn, j)) (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a)
    (store : Store) (trace : History) (act : ActId) (holes releasing : List Place) :
    frameAgrees R.tc (R.val m' g') store trace b act holes releasing a =
      frameAgrees R.tc (R.val m g) store trace b act holes releasing a := by
  have hk := (capturesKept_of_realizes hreal m m' s t t' st st' g g' hreach hstep hst hg hst' hact).1 rest hfr
    fn j b a hn hb (Realized.ins_of_stateAt hb ha)
  exact frameAgrees_congr_val hk

namespace Realized

/-- A frame agrees at machine `x` under the valuations of machine `m`
(`valuedAt`) exactly when it agrees at a machine `y` of `x`'s store and trace,
where `y` gives the frame `m`'s valuation. -/
theorem frameAgreesAt_valuedAt {R : Realized C P Ty} {m x y : Machine P} {g : Frame P}
    {holes releasing : List Place} (hs : y.store = x.store) (ht : y.trace = x.trace) (hv : R.val y g = R.val m g) :
    (R.valuedAt m).FrameAgreesAt x g holes releasing ↔ R.FrameAgreesAt y g holes releasing := by
  unfold FrameAgreesAt valuedAt
  rw [hs, ht, hv] <;> exact Iff.rfl

/-- A frame holds what the frame above it was passed at machine `x` under the
valuations of machine `m` exactly when it does at a machine `y` of `x`'s
store, where `y` gives the frame `m`'s valuation. -/
theorem argsHeldAt_valuedAt {R : Realized C P Ty} {m x y : Machine P} {g above : Frame P}
    (hs : y.store = x.store) (hv : R.val y g = R.val m g) :
    (R.valuedAt m).ArgsHeldAt x g above ↔ R.ArgsHeldAt y g above := by
  unfold ArgsHeldAt valuedAt
  rw [hs, hv] <;> exact Iff.rfl

/-- The frames that wait agree at machine `x` under the valuations of machine
`m` exactly when they agree at a machine `y` of `x`'s store and trace that
gives each of them `m`'s valuation, as a step keeps a waiting frame's
(`CapturesKept`). -/
theorem suspendedAgree_valuedAt {R : Realized C P Ty} {m x y : Machine P}
    (hs : y.store = x.store) (ht : y.trace = x.trace) :
    ∀ (holes : List Place) (above : Frame P) (callers : List (Frame P)),
      (∀ g ∈ callers, R.val y g = R.val m g) →
      ((R.valuedAt m).SuspendedAgree x holes above callers ↔ R.SuspendedAgree y holes above callers)
  | _, _, [], _ => by simp [SuspendedAgree]
  | holes, above, g :: rest, hv => by
    simp only [SuspendedAgree]
    rw [frameAgreesAt_valuedAt hs ht (hv g List.mem_cons_self), argsHeldAt_valuedAt hs (hv g List.mem_cons_self),
      suspendedAgree_valuedAt hs ht _ g rest (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]

end Realized

end

/-! ## The invariant -/

/-- Every machine of a realized run agrees with the analysis at every frame
of every strand (`Realized.AllAgree`). Part L4's block Z (#814) proves it
from the obligations below (`framesAgree_of_obligations`). -/
def FramesAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P),
    R.premises m → R.AllAgree m

/-! ## The statements between the obligations -/

/-- Block D (#817): a realized row's events take a running frame that agrees
with the state on entry to its node to the machine after the events, where
it agrees with the state after the node, but at the place the step's control
writes later (`Control.pendingDest`) and the places it releases
(`Control.releasedPlaces`), under the valuation of the step's machine: the
machine after the row is no machine a run reaches, and the captured symbols
the agreement reads keep their values across the step (`CapturesKept`,
`frameAgrees_of_capturesKept`). A transfer's node is left out: its row writes
the parameters, which the state after the node holds dead, and its step goes
on with the state on entry to the body (`entryState`), which no edge reaches,
so `GotoStepAgrees` judges it against that state. -/
def RowEventsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (fn j : Nat) (b : Body Ty) (node : Node Ty) (a o : AState Ty) (store : Store)
    (evs : List RowEvent) (ctl : Control P),
    R.Reached m → RunningFrame R.code R.env m s st f → R.nodeOf f.point = some (fn, j) →
    R.prog[fn]? = some b → b.nodes[j]? = some node → node.transfers = false →
    R.stateAt fn j = some a → R.outAt fn j = some o →
    frameAgrees R.tc (R.val m f) m.store m.trace b f.act [] [] a = true →
    R.result m st f = .ok store evs ctl →
    frameAgrees R.tc (R.val m f) store (m.afterRow s store evs).trace b f.act ctl.pendingDest
      ctl.releasedPlaces o = true

/-- Block E (#926): agreement with the state after a node is agreement with
the state on entry to each node its edges reach, a successor or the loop
head its backedge returns to, whose state joins them or is the head's
summary. The program is formed (`programFormed`): an edge is the structural
graph's (`Body.edgesFormed`), so the pass judged the state it reaches against
the node it leaves, and the scopes agree where the edges meet
(`scopesClosed`). -/
def EdgeKeepsAgreement : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (fn j k : Nat) (b : Body Ty)
    (node : Node Ty) (o a : AState Ty) (val : Valuation) (store : Store) (trace : History) (act : ActId)
    (holes releasing : List Place),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → (k ∈ node.succ ∨ node.back = some k) → R.outAt fn j = some o →
    R.stateAt fn k = some a → frameAgrees R.tc val store trace b act holes releasing o = true →
    frameAgrees R.tc val store trace b act holes releasing a = true

/-- Block F (#819): a realized row step keeps the frames that wait on calls
in agreement, but at the place the step's control writes later; what it may
write through a reference parameter is what the callee's effect rows cover
(`EffectCover`), at a part of the type the caller passed
(`callsTyped`, `tailArgsFromParams`), under a `writes` entry of each waiting
frame's row (`CallAliasing`, `writesFromRows`, `rowsCover`), which that
frame's other parameters' entries are apart from (`rowsApartHeld`). The
frames are valued as at the step's machine (`Realized.valuedAt`): a frame that
waits keeps every symbol's value across the step (`CapturesKept`). -/
def SuspendedFramesAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.Reached m → RunningFrame R.code R.env m s st f → st.frames = f :: callers →
    R.SuspendedAgree m [] f callers → R.result m st f = .ok store evs ctl →
    (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) ctl.pendingDest f callers

/-! ## The obligations, one per kind of step -/

/-- Block E (#926): the machine a realized run starts with agrees: the entry
takes no parameter, and its state on entry is the entry state, or its head's
summary where node 0 is a loop head. -/
def StartAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty),
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val → R.AllAgree (Machine.start R.code)

/-- Block E (#927): a step a strand owes after a scope exit, a release or an
end of life, keeps the invariant. -/
def OwedStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending ≠ [] → R.AllAgree m'

/-- Block D (#817): a realized row step that goes on at a node of its
function keeps the invariant (`RowEventsAgree`, `EdgeKeepsAgreement`,
`SuspendedFramesAgree`). A self transfer's step, which `RowEventsAgree` leaves
out, goes on at the body's first node with the state on entry to the body
(`entryState`), against which it is judged directly. -/
def GotoStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.goto n) → R.AllAgree m'

/-- Block E (#927): a realized row step that leaves scopes keeps the
invariant: the bindings that leave scope, and the releases the strand then
owes. -/
def ScopeExitStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (es : List Root) (rs : List (Place × (Owned → List ObjId))) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.scopeExit es rs n) → R.AllAgree m'

/-- Block D (#817): a realized row step that creates a shared object keeps
the invariant. -/
def CreateStepAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (w : Owned → List ObjId) (v : Owned) (d : Place) (n : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.create .shared w v d n) → R.AllAgree m'

/-- Block F (#819): a realized row step that calls keeps the invariant: the
callee's frame agrees with its entry state, and the caller waits on it. -/
def CallEntryAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.call entry args dests resume) → R.AllAgree m'

/-- Block F (#819): a realized row step that returns keeps the invariant: the
caller resumes with its result written. -/
def ReturnAgrees : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store) (evs : List RowEvent)
    (r : List Owned),
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store evs (.ret r) → R.AllAgree m'

/-- Block F (#819): every other step keeps the invariant. A realized run has
one strand, in the mode that runs rows (its controls start, join and overlap
nothing, and reach no host or atomic statement), and a step of a strand with
no frame or whose row is not defined gives no machine. -/
def OtherStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' → st.pending = [] →
    ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl) →
    R.AllAgree m'

/-- Block F (#819): a step of the host keeps the invariant. The host produces
the outcome of a strand's waiting host call, or terminates the execution
[HOST-2]. A realized run makes no host call, so the host produces nothing in
it, and once the host has terminated the execution the invariant asks only
that the machine keep its trace. -/
def HostStepsAgree : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P)
    (src : StepSource),
    R.Reached m → R.AllAgree m → (∀ s, src ≠ .strand s) → stepAt R.code R.env m src = some m' →
    R.AllAgree m'

/-! ## The induction -/

/-- The invariant holds of every machine of a realized run, by induction on
the run from its start: each step is of one kind, and that kind's
obligation keeps the invariant. A step of the host is `HostStepsAgree`'s. A
row step's control is one a realized step ends with
(`stepRealizes_realizable`). -/
theorem framesAgree_of_obligations (hStart : StartAgrees) (hOwed : OwedStepAgrees)
    (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees) (hCreate : CreateStepAgrees)
    (hCall : CallEntryAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hHost : HostStepsAgree) : FramesAgree := by
  intro C P Ty _ _ R m hp
  unfold Realized.premises RunPremises at hp
  obtain ⟨hreal, hproves, hreach, _, _⟩ := hp
  refine reaches_invariant (fun m => R.AllAgree m) (hStart C P Ty R hreal) ?_ hreach
  intro m₁ m₂ src hr hq hstep
  have hreached : R.Reached m₁ := by
    unfold Realized.Reached
    exact ⟨hreal, hproves, hr⟩
  cases src with
  | host s => exact hHost C P Ty R m₁ m₂ (.host s) hreached hq (by intro _ h; cases h) hstep
  | terminate => exact hHost C P Ty R m₁ m₂ .terminate hreached hq (by intro _ h; cases h) hstep
  | strand s =>
    have hstep : stepBy R.code R.env m₁ s = some m₂ := hstep
    obtain ⟨_, _, hn⟩ := stepBy_next hstep
    obtain ⟨hend, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hn
    have hfrom : R.StepFrom m₁ s st m₂ := by
      unfold Realized.StepFrom
      exact ⟨hreached, hq, hs, hstep⟩
    by_cases hpend : st.pending = []
    · by_cases hrow : st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
          R.result m₁ st f = .ok store evs ctl
      · obtain ⟨hmode, f, callers, store, evs, ctl, hfr, hres⟩ := hrow
        have hrun : RunningFrame R.code R.env m₁ s st f := by
          unfold RunningFrame
          exact ⟨hr, hend, hs, hpend, hmode, callers, hfr⟩
        obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
        have hres' := hres
        unfold Realized.result at hres'
        rw [hres'] at hrz
        have hk := stepRealizes_realizable hrz
        cases ctl with
        | goto n => exact hGoto C P Ty R m₁ m₂ s st f callers store evs n hfrom hpend hmode hfr hres
        | scopeExit es rs n =>
          exact hExit C P Ty R m₁ m₂ s st f callers store evs es rs n hfrom hpend hmode hfr hres
        | call entry args dest resume =>
          exact hCall C P Ty R m₁ m₂ s st f callers store evs entry args dest resume hfrom hpend hmode hfr hres
        | ret r => exact hRet C P Ty R m₁ m₂ s st f callers store evs r hfrom hpend hmode hfr hres
        | create k w v d n =>
          cases k with
          | shared => exact hCreate C P Ty R m₁ m₂ s st f callers store evs w v d n hfrom hpend hmode hfr hres
          | _ => simp [Control.realizable] at hk
        | _ => simp [Control.realizable] at hk
      · exact hOther C P Ty R m₁ m₂ s st hfrom hpend hrow
    · exact hOwed C P Ty R m₁ m₂ s st hfrom hpend

end Kernel
