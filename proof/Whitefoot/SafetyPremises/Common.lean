module

public import Whitefoot.Safety
public import Whitefoot.MemberKinds
public import Whitefoot.InvariantReads
public import Whitefoot.ContextParts
public import Whitefoot.LaunchPlaces
public import Whitefoot.SourceSitesFollow
public import Whitefoot.StuckOwners
public import Whitefoot.CallStatements
public import Whitefoot.StopStatements
public import Whitefoot.TypingStatements
public import Whitefoot.EventReads
public import Whitefoot.StateStatements
public import Whitefoot.StateTypes
public import Whitefoot.ViewsStatements

/-!
# The safety proof's readings (part L14)

The safety statements in `Safety.lean` quantify over a reader. A `Witness`
holds the maps and valuations that the proof chooses for that reader.
The premises below are conditions of the proof. Each chapter states what
it needs of the code and views, and `S5-PREMISES.md` records their sources.
-/

@[expose] public section


namespace Kernel

/-! ## The maps between the views -/

/-- What a proof about one program under one environment chooses: where the
points of the code stand in chapter 7's bodies, whose nodes are numbered
apart from chapter 9's (`PointLayout`); which of chapter 9's functions and
nodes each of chapter 7's is (`ViewMap`); the function whose overlapped
members execute at each point and the one whose member ends there [WAIT-2];
the values of the symbols each of the two judgments captured, at each frame;
what the target of each loop-header summary is at each frame, in both views
(`Loc.cover`); how a value of a type shows its variant; the types typing gives
what the rows form of their own, a literal, an operation's result and a
construction (`SourceTypes`); and, at each point a site is launched from, what
OWN-7's judgment of two of its members reads: the location each place of the
site's view names, the answers to the judgment's questions and the values its
symbols have for each member, from the member's own run or from what an outer
reference was formed with on the run to the launch (`atLaunch`). What a view's
place stands for is not chosen: `launchDenotes` reads it from these
(`launchReading`). The reading of a program gives the last two (#762). -/
structure Witness (R : Reader) where
  nodeOf : NodeMap SourcePt R.BodyTy
  views : ViewMap
  inMember : SourcePt → Option String
  memberEnd : SourcePt → Option String
  keyOrigins : KeyOrigins
  ownVal : Machine SourcePt → Frame SourcePt → Valuation
  callVal : Machine SourcePt → Frame SourcePt → Valuation
  targets : Machine SourcePt → Frame SourcePt → Nat × String → Option Sel
  variantOf : R.BodyTy → Owned → Option String
  okTag : Nat
  errTag : Nat
  types : SourceTypes R.BodyTy
  atLaunch : LaunchReading SourcePt R.OverlapPlace R.BodyTy

/-- Chapter 9's realization of the reader's layout under a witness. The
operand a node dispatches on is the one the source's own rows evaluate. -/
def Witness.realization {R : Reader} (w : Witness R) (src : SourceProgram) : Realization R.BodyTy SourcePt where
  site := (R.layout src).site
  entry := (R.layout src).entry
  supplied := (R.layout src).supplied
  inMember := w.inMember
  memberEnd := w.memberEnd
  operand := sourceOperand (R.code src)
  states := R.nodeStates src
  val := w.callVal
  targets := w.targets
  variantOf := w.variantOf
  okTag := w.okTag
  errTag := w.errTag

/-- The code of a program whose entry receives `start`: the runs from its
start are the program's from `start` (`startWith_started`). -/
def Reader.started (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed) :
    Started SiteCode := ⟨R.code src, start, received⟩

/-- The execution carries the very table prepared with its environment. -/
def Reader.startedFor (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (formed : start.Formed) {c : Prelude.LinkedSites} (_prepared : R.codeFor src env.inputs = some c) :
    Started Prelude.LinkedSites := ⟨c, start, formed⟩

/-- Chapter 9 uses the linked entry and continuation layout and evaluates
operands with the parameters installed in the same site's rows. -/
def Witness.realizationFor {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env)
    {c : Prelude.LinkedSites} (_prepared : R.codeFor src env.inputs = some c) :
    Realization R.BodyTy SourcePt :=
  let layout := c.layout (R.layout src)
  { w.realization src with
    site := layout.site, entry := layout.entry, supplied := layout.supplied
    operand := sourceOperand c.sites }

/-- Chapter 7 keeps the witness's valuation and uses the ownership
numbering of the linked program, including its private continuations. -/
def Witness.realizedFor {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (formed : start.Formed) {c : Prelude.LinkedSites}
    (prepared : R.codeFor src env.inputs = some c) (nodes : NodeMap SourcePt R.BodyTy) :
    Realized (Started Prelude.LinkedSites) SourcePt R.BodyTy where
  code := R.startedFor src env start formed prepared
  env := env
  tc := R.cells src
  pr := R.answers src
  prog := R.bodies src
  nodeOf := nodes
  val := w.ownVal

/-- How a witness reads the views of the program's sites at their launches, with
chapter 9's targets. The views are the reader's own. -/
def Witness.launchReading {R : Reader} (w : Witness R) (src : SourceProgram) :
    LaunchReading SourcePt R.OverlapPlace R.BodyTy :=
  { w.atLaunch with views := R.views src, targets := w.targets }

/-- Chapter 7's view of the program and its execution under a witness, as
part L4's statements take it. -/
def Witness.realized {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Realized (Started SiteCode) SourcePt R.BodyTy where
  code := R.started src start received
  env := env
  tc := R.cells src
  pr := R.answers src
  prog := R.bodies src
  nodeOf := w.nodeOf
  val := w.ownVal

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

end Kernel
