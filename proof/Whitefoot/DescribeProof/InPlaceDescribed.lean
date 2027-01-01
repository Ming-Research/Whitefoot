module

public import Whitefoot.DescribeProof.InPlaceRoutes
public import Whitefoot.DescribeProof.InPlaceEnding
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.StartsPrecede
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.HeaderParts
public import Whitefoot.DescribeProof.BoundRoots
public import Whitefoot.DescribeProof.Entries

/-!
# The calls a row makes in place

After an operation the row goes on at the next arrival, or it ends its
function. Each follows from the row that made the call and what the
history before it says.
-/

@[expose] public section


namespace Kernel

open DescribeProof FormsProof DescribeProof.InPlaceCalls

/-- What a call is that a row makes in place (#2384). -/
theorem rowCallsDescribed : RowCallsDescribed := by
  intro typed alike keys written expressions _ covered formed roots others _ ways references reads
    R w permits src env start received h free m prior so
  have takes := expressions covered formed roots ways references typed referentsKnown alike keys written others
  have known := codeKnown covered formed startedCallsPrecede h.static
  refine ⟨?_, ?_⟩
  · intro s f ready arrives made earlier g strand store events ctl row noCall noJoin noHost passes
    have before := DescribeProof.soFar_before so row.before
    have reach := DescribeProof.newest_reached before.execution
    have runs := h.runsAt free reach
    obtain ⟨strand', _, _, _, _, here⟩ := here_of runs covered (so.before _ row.before) row.ready
      (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs row.ready) row.row)
    obtain rfl := Option.some.inj (here.at_.symm.trans row.running)
    exact continuing_calls h covered formed free known (fun _ _ => parts_follow known.laws known.formed known.states _ _) so
      (reads covered formed R w permits src env start received h free m prior so) ready arrives row
      noCall noJoin noHost here (BoundRoots.reached_plain h free reach)
      (others covered formed R w permits src env start received h free made earlier before) takes
      (written R w permits src env start received h free made earlier before) passes
  · intro described s f strand ready found passes store events rs row
    have reach := DescribeProof.newest_reached so.execution
    have runs := h.runsAt free reach
    obtain ⟨strand', _, _, _, _, here⟩ := here_of runs covered described ready
      (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs ready) row)
    obtain rfl := Option.some.inj (here.at_.symm.trans found)
    have walks := takes R w permits src env start received h free m prior so
    obtain ⟨_, _, _, _, _, point, called⟩ :=
      return_opening h covered formed so described walks here row passes
    exact opening_ends h covered formed known free so (BoundRoots.reached_plain h free reach) described walks here
      (others covered formed R w permits src env start received h free m prior so) row passes point called
      (returning_kind here point row)

end Kernel
