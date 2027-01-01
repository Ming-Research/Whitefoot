module

public import Whitefoot.OwnProofs.NamedMembers
public import Whitefoot.SafetyProof.HeaderRows

/-!
# The boundary's stack across one control

`boundaryStack` reads the frames of a machine in the source's names. Those names
are the running members', and an ordinary turn leaves the same members running,
so one reading of the stack serves before and after it (`namedStack`). Here are
the stacks a control leads to, for a frame that runs a function's own code
(`plainStacks`, `plainAlone`) and for a member's (`memberStacks`).
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps
open InOrder (own push represent stack expand own_push member_push)

variable {Ty : Type} {g : Root → Root} {nodes : NodeMap SourcePt Ty}

/-- A frame at its boundary, in the names `g`. -/
def namedFrame (g : Root → Root) (f : Frame SourcePt) : Frame SourcePt :=
  { f with point := f.point.atSite g, dests := f.dests.map (Place.renamed g) }

/-- The boundary's stack with its names given. -/
def namedStack (nodes : NodeMap SourcePt Ty) (g : Root → Root) (fs : List (Frame SourcePt)) :
    List (Frame (InOrder.Point SourcePt)) :=
  (stack nodes (fs.map (namedFrame g))).map statementSpeaker

theorem boundaryStack_named (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt) (fs : List (Frame SourcePt)) :
    boundaryStack nodes m fs = namedStack nodes (viewNames m.running) fs := rfl

private theorem push_some (nodes : NodeMap SourcePt Ty) (f : Frame SourcePt)
    (gs : List (Frame (InOrder.Point SourcePt))) : (push nodes f gs).isEmpty = false := by
  cases gs with
  | nil => rfl
  | cons y ys =>
    rw [push]
    split <;> rfl

theorem namedStack_empty (nodes : NodeMap SourcePt Ty) (g : Root → Root) (fs : List (Frame SourcePt)) :
    (namedStack nodes g fs).isEmpty = fs.isEmpty := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    have some_ := push_some nodes (namedFrame g f) (stack nodes (fs.map (namedFrame g)))
    show ((push nodes (namedFrame g f) (stack nodes (fs.map (namedFrame g)))).map statementSpeaker).isEmpty = false
    cases pushed : push nodes (namedFrame g f) (stack nodes (fs.map (namedFrame g))) with
    | nil =>
      rw [pushed] at some_
      cases some_
    | cons y ys => rfl

/-! ## A frame of a function's own code -/

/-- A frame at a point of no member stands for itself. -/
theorem namedStack_plain {f : Frame SourcePt} (plain : f.point.caller = none) (fs : List (Frame SourcePt)) :
    namedStack nodes g (f :: fs) =
      { point := .own f.point, act := f.act, dests := f.dests.map (Place.renamed g), children := f.children,
        origin := f.origin } :: namedStack nodes g fs := by
  obtain ⟨⟨fn, pos, phase, caller⟩, act, dests, children, origin⟩ := f
  change caller = none at plain
  subst plain
  show (push nodes (namedFrame g _) (stack nodes (fs.map (namedFrame g)))).map statementSpeaker = _
  rw [own_push _ _ _ rfl]
  rfl

/-- Two points of a function's own code, the same in both. -/
def SamePlain (q q' : SourcePt) : Prop := q = q' ∧ q'.caller = none

theorem plainStacks {counts : StrandId → Counts} {a : Frame SourcePt} {as : List (Frame SourcePt)} :
    Stacks g SamePlain (fun e => e.caller = none) (fun q => .own (q.atSite g)) (namedStack nodes g) counts a as
      { point := .own a.point, act := a.act, dests := a.dests.map (Place.renamed g), children := a.children,
        origin := a.origin } (namedStack nodes g as) where
  point := by
    rintro ⟨fn, pos, phase, caller⟩ _ ⟨rfl, plain⟩
    change caller = none at plain
    subst plain
    rfl
  here := by
    rintro q _ ⟨rfl, plain⟩
    exact namedStack_plain (f := { a with point := q }) plain as
  calls := by
    rintro q _ ⟨rfl, plain⟩ e enters dests
    rw [namedStack_plain (f := { point := e, act := _, dests, origin := a.origin }) enters,
      namedStack_plain (f := { a with point := q }) plain as]

theorem plainAlone {counts : StrandId → Counts} {a : Frame SourcePt} {as : List (Frame SourcePt)}
    (plain : a.point.caller = none) (fixed : Fixed g a.act) :
    Alone g SamePlain (fun e => e.caller = none) (namedStack nodes g) counts a as
      { point := .own a.point, act := a.act, dests := a.dests.map (Place.renamed g), children := a.children,
        origin := a.origin } (namedStack nodes g as) where
  act := rfl
  dests := rfl
  children := rfl
  below := rfl
  fixed := fixed
  waits ch := namedStack_plain (f := { a with children := ch }) plain as
  onward := by
    rintro q _ ⟨rfl, goes⟩ ch
    exact namedStack_plain (f := { a with point := q, children := ch }) goes as
  first e enters child := namedStack_plain (f := contextFrame e child) enters []
  again e enters := namedStack_plain
    (f := { point := e, act := (a.origin, (counts a.origin).acts), dests := a.dests, origin := a.origin }) enters as

/-! ## A frame of a member -/

/-- Where a member's control goes on, in the activation that reached the site. -/
theorem next_atSite (w : MemberAt) {q : SourcePt} (plain : q.caller = none) :
    (w.next q).atSite g = w.atSite.next q ∧ (w.next q).inside = some w ∧ (w.next q).callAct? = none := by
  obtain ⟨fn, pos, phase, caller⟩ := q
  change caller = none at plain
  subst plain
  refine ⟨?_, ?_, w.next_called _⟩
  · unfold MemberAt.next
    show SourcePt.atSite g (if w.region.isPrefixOf pos then _ else _) = if w.region.isPrefixOf pos then _ else _
    split <;> rfl
  · unfold MemberAt.next
    split <;> rfl

/-- A member that runs its own statements stands for the frame of the activation
that reached its site, which keeps that frame's results and contexts. -/
theorem namedStack_member {f : Frame SourcePt} {w : MemberAt} (inside : f.point.inside = some w)
    (called : f.point.callAct? = none) (apart : f.act ≠ w.base) (dests : f.dests = []) (children : f.children = [])
    (active : nodes.memberEnd (f.point.atSite g) = none) {fs : List (Frame SourcePt)}
    {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    (below : stack nodes (fs.map (namedFrame g)) = y :: ys) (base : y.act = w.base) :
    namedStack nodes g (f :: fs) =
      { y with point := .own (f.point.atSite g), act := w.base, origin := f.origin } :: ys.map statementSpeaker := by
  have within : (f.point.atSite g).inside = some w.atSite := by
    obtain ⟨⟨fn, pos, phase, caller⟩, act, ds, cs, origin⟩ := f
    cases caller with
    | none => cases inside
    | some role =>
      cases role with
      | call _ => cases inside
      | member v =>
        cases inside
        rfl
      | launch range refs v =>
        change v = some w at inside
        subst inside
        rfl
  have outside : (f.point.atSite g).callAct? = none := by
    obtain ⟨⟨fn, pos, phase, caller⟩, act, ds, cs, origin⟩ := f
    cases caller with
    | none => rfl
    | some role =>
      cases role with
      | call _ => cases called
      | _ => rfl
  have read : (namedFrame g f).readAct = w.base := by
    show (f.point.atSite g).callAct?.getD (((f.point.atSite g).inside.map (·.base)).getD f.act) = w.base
    rw [outside, within]
    rfl
  show (push nodes (namedFrame g f) (stack nodes (fs.map (namedFrame g)))).map statementSpeaker = _
  have diff : (namedFrame g f).act ≠ (namedFrame g f).readAct := by
    rw [read]
    exact apart
  rw [below, member_push nodes (namedFrame g f) y ys diff (read.trans base.symm)
    (congrArg (List.map (Place.renamed g)) dests) children, List.map_cons]
  refine congrArg (· :: ys.map statementSpeaker) ?_
  have stands : represent nodes (namedFrame g f) y =
      { y with point := .member (f.point.atSite g) f.act (expand y), act := w.base, origin := f.origin } := by
    show ({ y with
      point := if (nodes.memberEnd (f.point.atSite g)).isSome then
          InOrder.Point.returning (f.point.atSite g) f.act (expand y)
        else .member (f.point.atSite g) f.act (expand y)
      act := (namedFrame g f).readAct, origin := f.origin } : Frame (InOrder.Point SourcePt)) = _
    rw [active, read]
    rfl
  rw [stands]
  show ({ y with
    point := if (f.point.atSite g).inside.isSome then InOrder.Point.own (f.point.atSite g)
      else .member (f.point.atSite g) f.act (expand y)
    act := w.base, origin := f.origin } : Frame (InOrder.Point SourcePt)) = _
  rw [within]
  rfl

/-- Two points a member's control goes on at, each in its own activation, before
the member's end. -/
def SameMember (nodes : NodeMap SourcePt Ty) (w : MemberAt) (q q' : SourcePt) : Prop :=
  ∃ x : SourcePt, x.caller = none ∧ q = w.next x ∧ q' = w.atSite.next x ∧ nodes.memberEnd q' = none

theorem memberStacks {w : MemberAt} {counts : StrandId → Counts} {a : Frame SourcePt} {as : List (Frame SourcePt)}
    (apart : a.act ≠ w.base) (dests : a.dests = []) (children : a.children = [])
    {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    (below : stack nodes (as.map (namedFrame g)) = y :: ys) (base : y.act = w.base) :
    Stacks g (SameMember nodes w) (fun e => e.caller = none) (fun q => .own (q.atSite g)) (namedStack nodes g) counts
      a as { y with point := .own (a.point.atSite g), act := w.base, origin := a.origin }
      (ys.map statementSpeaker) := by
  have goes : ∀ q q', SameMember nodes w q q' → namedStack nodes g ({ a with point := q } :: as) =
      { y with point := .own q', act := w.base, origin := a.origin } :: ys.map statementSpeaker := by
    rintro _ _ ⟨x, plain, rfl, rfl, active⟩
    obtain ⟨site, inside, called⟩ := next_atSite (g := g) w plain
    have read := namedStack_member (g := g) (nodes := nodes) (f := { a with point := w.next x }) inside called apart
      dests children (by rw [site]; exact active) below base
    rw [read, site]
  refine ⟨?_, goes, ?_⟩
  · rintro _ _ ⟨x, plain, rfl, rfl, _⟩
    exact congrArg InOrder.Point.own (next_atSite (g := g) w plain).1
  · intro q q' on e enters ds
    rw [namedStack_plain (f := { point := e, act := _, dests := ds, origin := a.origin }) enters, goes q q' on]

#print axioms namedStack_empty
#print axioms plainStacks
#print axioms plainAlone
#print axioms memberStacks

end Kernel.MemberEntry
