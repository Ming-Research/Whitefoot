module

public import Whitefoot.ReferenceFlow
public import Whitefoot.SourceSites

/-! # Which groups may hand references back

A member of a group can bind a reference variable that outlives it. Its last
step then gives the binding to the frame that launched the group. These checks
ask, of the sites of a code and the table of each function
(`ReferenceFlow.lean`), what the proof that the table follows those bindings
needs: who hands a name back, that no other member uses it, and that each
target is listed where control goes on. `ReferenceExits.lean` proves that they
suffice, and the selection of a source's groups asks them (`SiteSelection.lean`).
-/

@[expose] public section


namespace Kernel

/-- The binding in whose activation a target's root lies. What a parameter
refers to on entry is read from the copy saved there (`entryName`). A constant
and a shared object lie in no activation. -/
def SRoot.homeName : SRoot → Option String
  | .binding name => some name
  | .refParam name => some (entryName name)
  | .constant _ | .state _ => none

/-- A statement run starts at its first statement. A counted loop launches
after reading its bounds, at the node for `loopLaunchPhase`. -/
def SourceSite.launchNode (s : SourceSite) : FlowNode :=
  (s.first, if s.form == .run then 0 else 3)

namespace FnReads

/-- A declaration inside a member ends there. A declaration that is itself
a statement of a run can supply subsequent statements. -/
def outputs (c : FnReads) (m : SoloMember) : List String :=
  ((m.positions c.f).filterMap fun p => (c.formsAt p).bind fun (r, _) =>
    if p == m.region || !(declaredInside m c.f).contains r then some r else none).eraseDups

/-- Names read on entering this member, including a name used only by
a nested statement. -/
def memberUses (c : FnReads) (m : SoloMember) : List String :=
  match m with
  | .statement _ p | .iteration p => usedRefs c.f [p]

/-- The names used by the actual return row. Each iteration must leave
outside references alone, since two iterations could write that name. -/
def agreesOnOutputs (c : FnReads) (m : SoloMember) : Bool :=
  let names := c.outputs m
  match m with
  | .statement _ p =>
    (posInfo c.f p).any fun pi =>
      boundRefs c.f p pi.here == names && names.all fun r =>
        pi.here.contains r && !r.startsWith copyPrefix
  | .iteration p =>
    (posInfo c.f p).any fun pi => names.isEmpty && (boundRefs c.f (p ++ [0]) pi.header).isEmpty

/-- A name returned by one member is neither used nor returned by any
other. Number the entries even when two statements have the same text. -/
def separateOutputs (c : FnReads) (s : SourceSite) : Bool :=
  s.solo.zipIdx.all fun (m, i) =>
    c.agreesOnOutputs m && s.solo.zipIdx.all fun (other, j) =>
      i == j || (c.outputs m).all fun r =>
        !(c.memberUses other).contains r && !(c.outputs other).contains r

/-- Whether a member declares the variable: it is none of the names that the
member reads where it was launched. -/
def hides (c : FnReads) (m : SoloMember) (r : String) : Bool :=
  match m with
  | .statement _ p => (posInfo c.f p).any fun pi => !(namesOutside c.f p pi.here).contains r
  | .iteration q => (posInfo c.f q).any fun pi =>
      !(namesOutside c.f (q ++ [0]) (pi.header.filter (· != loopBinder pi.stmt q))).contains r

/-- All ordinary and block formations available at any phase of p. -/
def possibleForms (c : FnReads) (p : SPos) : List (String × Formation) :=
  ((c.formsAt p).toList.map fun (x, t) => (x, Formation.ordinary t)) ++ c.blockForms p

/-- Resolve uses again at each statement's own scope. Also check exactly
the group of names that a nested preparatory row passes to readRefs.
At the entry of a run member, siteAt excludes the enclosing run itself. -/
def untouched (c : FnReads) (sites : List SourceSite) (m : SoloMember) (r : String) : Bool :=
  (!(c.memberUses m).contains r && !(c.outputs m).contains r) &&
    ((m.positions c.f).all (fun p =>
      !(usedRefs c.f [p]).contains r &&
      (c.possibleForms p).all fun e => e.2.base?.bind (through? c.f p) != some r) &&
    sites.all fun s => s.fn != c.f.name || !m.region.isPrefixOf s.first ||
      (s.form == .run && m.region == s.first) || !(usedRefs c.f s.positions).contains r)

def siblingCopies (c : FnReads) (sites : List SourceSite) (s : SourceSite) : Bool :=
  s.solo.zipIdx.all fun (m, i) => s.solo.zipIdx.all fun (other, j) =>
    i == j || (c.outputs m).all (c.untouched sites other)

/-- The raw record of an unused sibling copy is kept across these
positions. No binding of that name changes it, and no loop whose header
one of them passes carries the name. -/
def copyStable (c : FnReads) (m : SoloMember) (r : String) : Bool :=
  (m.positions c.f).all fun p =>
    ((c.possibleForms p).all fun e => e.1 != r) &&
      ((c.headerAt (p, 0)).all (fun q => !(c.carried q).contains r) &&
        (c.headerAt (p, 1)).all fun q => !(c.carried q).contains r)

/-- At every strictly enclosing member, an output of a nested site belongs to
that member's own output list, or is a variable that the member declares.
Check resolved names in the same function. -/
def nestedOutputs (c : FnReads) (sites : List SourceSite) (s : SourceSite) : Bool :=
  sites.all fun outer => outer.fn != s.fn || outer.solo.all fun parent =>
    parent.region == s.first || !parent.region.isPrefixOf s.first || s.solo.all fun child =>
      (c.outputs child).all fun r => (c.outputs parent).contains r || c.hides parent r

end FnReads

/-- A statement of a group that is a call binds no reference. It runs in the
activation that launched it. -/
def SourceSite.localEntries (prm : RowParams) (src : Source) (f : SourceFn) (s : SourceSite) : Bool :=
  s.positions.all fun p => (posInfo f p).all fun pi =>
    !callStatement prm src pi.stmt || ((FnReads.of prm src f).outputs (.statement s.first p)).isEmpty

namespace RefFlow

/-- The successor before an enclosing member's `next` hides an exit. -/
def resume (w : RefFlow) (s : SourceSite) : Option FlowNode := do
  if s.form != .run then return w.reads.node s.first loopLaunchPhase
  let last ← s.positions.getLast?
  let target ← followingWith w.reads.f.body last
  let next := stmtContinuation posInfo w.reads.f last target
  let called := (posInfo w.reads.f last).any fun pi => callStatement w.reads.prm w.reads.src pi.stmt
  let phase := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
  return w.reads.node next.1.1 phase

def memberEntry (w : RefFlow) : SoloMember → Option FlowNode
  | .statement _ p => some (w.reads.node p 0)
  | .iteration p => (enterWith w.reads.f.body p 0).map fun a => w.reads.node a.1.1 a.1.2

/-- Check the image of the launching header, not the output of the
first assignment. This check is used both for the actual entry and for
names that must survive a group without a writer. -/
def passesTo (w : RefFlow) (n q : FlowNode) (r : String) : Bool :=
  (w.at_ n r).all fun x =>
    decide ((w.reads.stepAt w.names n).passed r (w.at_ n r) x ∈ w.at_ q r)

def leavesRegion (w : RefFlow) (m : SoloMember) (n : FlowNode) : Bool :=
  m.region.isPrefixOf n.1 && (w.reads.flowEdges n).any fun e => !m.region.isPrefixOf e.1

/-- A promised delivery cannot select storage declared by the member.
For a root with a home, check the same list that populates seenNames,
excluding the reference variables that the member keeps privately. -/
def outsideRoot (w : RefFlow) (m : SoloMember) (x : BoundTarget) : Bool :=
  x.place.any fun q => q.place.root.homeName.all fun name =>
    !(declaredInside m w.reads.f).contains name &&
    !(w.reads.memberUses m).contains name && !(w.reads.outputs m).contains name &&
    (posInfo w.reads.f m.region).any fun pi =>
      (namesOutside w.reads.f m.region pi.here).contains name

/-- All possible bindings at a normal exit must be usable at resumption.
A path without an assignment contributes its entering target via allAfter.
Require a nonempty output at some exit as well, so a missing member in
the table cannot pass by omission. -/
def exitsTo (w : RefFlow) (m : SoloMember) (q : FlowNode) (r : String) : Bool :=
  let outputs := fun (n : FlowNode) => w.reads.allAfter n.1 (w.reads.stepAt w.names n) false (w.at_ n) (w.at_ n) r
  w.names.contains r && (w.table.any fun (n, _) => w.leavesRegion m n && !(outputs n).isEmpty) &&
    w.table.all fun (n, _) =>
      if w.leavesRegion m n then (outputs n).all fun x => decide (x ∈ w.at_ q r) && w.outsideRoot m x
      else true

/-- A copied name with no use in a member need not satisfy the input
check there. A name with no writer still has to pass to the continuation. -/
def transfers (w : RefFlow) (s : SourceSite) : Bool :=
  (w.resume s).any fun q =>
    (s.solo.all fun m =>
      (w.memberEntry m).any fun entry =>
        ((w.reads.memberUses m ++ w.reads.outputs m).all (w.passesTo s.launchNode entry)) &&
          (w.reads.outputs m).all (w.exitsTo m q)) &&
    w.names.all fun r =>
      (s.solo.any fun m => (w.reads.outputs m).contains r) || w.passesTo s.launchNode q r

/-- Classify every name at each entry, including those with no use there.
A name that cannot pass the entry table must be unused throughout this
member. -/
def entryCopies (w : RefFlow) (sites : List SourceSite) (s : SourceSite) : Bool :=
  s.solo.all fun m => (w.memberEntry m).any fun entry =>
    w.names.all fun r => w.passesTo s.launchNode entry r ||
      (w.reads.untouched sites m r && w.reads.copyStable m r)

/-- What the references named may refer to where a nested group goes on is
listed where the enclosing group goes on, and lies outside the member that the
nested group stands in. -/
def resumesIn (w : RefFlow) (s outer : SourceSite) (parent : SoloMember) (r : String) : Bool :=
  (w.resume s).any fun q => (w.resume outer).any fun to =>
    (w.at_ q r).all fun x => decide (x ∈ w.at_ to r) && w.outsideRoot parent x

end RefFlow

/-- A nested group goes on within the enclosing statement, or ends it. Then
the enclosing member hands back what the nested group left, so those
targets are checked against the enclosing group. -/
def FnReads.nestedResume (c : FnReads) (w : RefFlow) (sites : List SourceSite) (s : SourceSite) : Bool :=
  (s.positions.getLast?.bind fun last =>
    (followingWith c.f.body last).map (stmtContinuation posInfo c.f last)).all fun next =>
      sites.all fun outer => outer.fn != s.fn || (outer.form != .run || outer.solo.all fun parent =>
        parent.region == s.first || (!parent.region.isPrefixOf s.first ||
          ((parent.region.isPrefixOf next.1.1 && next.1.2 != memberReturnPhase) ||
            (c.outputs parent).all (w.resumesIn s outer parent))))

/-- All of this of the sites of one function, whose table is read once. -/
def handsBack (prm : RowParams) (src : Source) (f : SourceFn) (sites : List SourceSite) : Bool :=
  let c := FnReads.of prm src f
  let w := RefFlow.of c
  sites.all fun s => s.keepsHandBacks prm src f && (c.separateOutputs s && (c.siblingCopies sites s &&
    ((if w.closed then w.transfers s else s.solo.all fun m => (w.reads.outputs m).isEmpty) &&
      ((!w.closed || w.entryCopies sites s) && (c.nestedOutputs sites s &&
        (s.localEntries prm src f && (s.form != .run || c.nestedResume w sites s)))))))

/-! The same, asked of a code whose sites may lie in several functions. -/


def SiteCode.separateOutputs (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (FnReads.of c.base.params c.base.source f).separateOutputs s

/-- A table that does not close says nothing, so no member may then hand back a
reference. -/
def SiteCode.transfers (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    let w := RefFlow.of (.of c.base.params c.base.source f)
    if w.closed then w.transfers s else s.solo.all fun m => (w.reads.outputs m).isEmpty

def SiteCode.siblingCopies (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (FnReads.of c.base.params c.base.source f).siblingCopies c.sites s

def SiteCode.entryCopies (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    let w := RefFlow.of (.of c.base.params c.base.source f)
    !w.closed || w.entryCopies c.sites s

def SiteCode.nestedOutputs (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    (FnReads.of code.base.params code.base.source fn).nestedOutputs code.sites s

def SiteCode.localEntries (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    s.localEntries code.base.params code.base.source fn

def SiteCode.nestedResume (code : SiteCode) : Bool :=
  code.sites.all fun s => s.form != .run || (code.base.source.fn? s.fn).any fun fn =>
    (FnReads.of code.base.params code.base.source fn).nestedResume
      (RefFlow.of (.of code.base.params code.base.source fn)) code.sites s

end Kernel
