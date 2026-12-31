import Fixtures.PendingViews
import Whitefoot.CallProof.MixedArguments

/-! # What the members of the pending case contribute

Each frame below a member, at each turn of the execution, stands at a node whose
accesses the member's view declares, those of its callee among them. The check
fails without the declaration of the call, and with the assignment's in its
place. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-- Whether access `a` declares, for member `k` of the site turn `j` launches,
the contribution `x` that frame `fr` makes at turn `t`. -/
def declaresAt (j k t : Nat) (fr : Frame SourcePt) (x : PathAccess) (a : FootAccess SitePlace) : Bool :=
  !a.own && a.use.cell?.isNone && (!x.write || a.use.writes) && a.place.any fun q =>
    q.current.isNone && q.place == ⟨x.path.root, x.path.steps.map placed⟩ &&
      offsetOK termCode env (ms (j + 1)) (strandOf j k) q (indexAt (ms t) fr)

/-- A name of the member's own is private to it. Any other contribution is one
the member's view declares. -/
def contributionOk (j k t : Nat) (accesses : List (FootAccess SitePlace)) (fr : Frame SourcePt) (x : PathAccess) : Bool :=
  (match x.path.root with
    | .binding name => fr.home name == (strandOf j k, 0)
    | _ => false) || accesses.any (declaresAt j k t fr x)

/-- Whether a frame may be below a member through launches alone. -/
def belowMember (j k : Nat) (fr : Frame SourcePt) : Bool := (strandOf j k).isPrefixOf fr.act.1 && fr.act.2 == 0

def frameContributes (accesses : List (FootAccess SitePlace)) (j k t : Nat) (fr : Frame SourcePt) : Bool :=
  match real.site fr.point with
  | none => true
  | some (fn, i) => (nodeContributes prog (bodyOf fn) i).all (contributionOk j k t accesses fr)

/-- The check with the accesses of each member's view given. -/
def contributesWith (view : SourcePt → Nat → List (FootAccess SitePlace)) (j : Nat) : Bool :=
  match head (ms j) (who j) with
  | none => false
  | some g => [0, 1].all fun k => (List.range 17).all fun t => decide (t ≤ j) || (ms t).strands.all fun st =>
      match st.frames.head? with
      | none => true
      | some fr => !belowMember j k fr || frameContributes (view g.point k) j k t fr

def declared (pt : SourcePt) (k : Nat) : List (FootAccess SitePlace) := ((shown pt).member k).accesses

set_option maxHeartbeats 0 in
theorem contributes : ∀ j ∈ launches, contributesWith declared j = true := by decide +kernel

/-! ## What the declaration is for

The same check of the same execution fails where the call's member declares
nothing, and where it declares the assignment's accesses instead of its own. -/

theorem undeclared_fails : contributesWith (fun pt k => if pt.pos == [0, 0, 0] && k == 0 then [] else declared pt k) 11 = false := by
  decide +kernel

theorem misattributed_fails : contributesWith (fun pt k => if pt.pos == [0, 0, 0] then declared pt 1 else declared pt k) 11 = false := by
  decide +kernel

end MemberProbe.CopyCases.Pending
