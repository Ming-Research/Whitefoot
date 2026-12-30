# Reference rebinding

Reference variables that change target: joins, references carried around loops, and passing a reference to a call.

### decision rebound-reference-keeps-all-targets
A reference variable may be rebound, and a join keeps every incoming target, with every check applying to each target.
- rejected: an agent proposed one fixed resolved root for each reference variable; the owner rejected it, because a local name can stand for alternatives without becoming storage or needing a new type.
- rejected: an agent proposed comparing two joined references arm by arm at a call; the overseer rejected it for the owner, because the check covers combinations of arms and needs a limit of its own, while a call in each arm is accepted.
- rejected: an agent proposed taking one rebound reference used by two parallel members as one target; the architect rejected it for the owner, because the parallel judgment and the call check should use one standard, and a stricter rule can be loosened later without refusing programs.

### decision loop-carried-location-summaries
A loop-carried reference has one static shape per root, or a containing prefix whose unknown tail covers descendants including values reached recursively through frozen handles.
- rejected: an agent proposed refusing iterative descent through frozen links; the owner rejected it, because a cursor needs to traverse chains of unknown depth just as it does for owned links.
- replaced: keeping every entering shape while no other joins was on main; the overseer changed it for the owner, because the shapes double at each two-way choice before the loop, and comparing two such sets exactly cannot avoid that growth.
- rejected: an agent proposed keeping up to 64 entering shapes of a root; the overseer rejected it for the owner, because it puts an arbitrary number in the rule and could not be lowered later without refusing accepted programs (data: `research/investigations/loop-header-paths/README.md`).
- replaced: Refusing every path that extends itself around a loop, and so every iterative descent, was on main; the owner changed it, because recursion and indexed pools do not give the iterative cursor edits that owned lists and trees need.
- rejected: an agent proposed promising convergence after one more visit of the body; the owner rejected it, because shortening prefixes over finite roots gives checking that is deterministic and ends, without losing the separations of the entering shapes.
- rejected: an agent proposed treating targets with equal descendant covers as equal; the owner rejected it, because two cursors can select different nodes under the same root, so a cover shows possible interference but never equal targets.
- rejected: an agent proposed letting a projection keep, at an inner loop's header, its suffix below an outer holder's target; the owner rejected it, because it reworks how holder identities pass through the specification, the compiler and the Lean model to accept a few more programs.

### decision reference-passed-as-an-argument
A reference is passed in the ordinary argument form and checked against the callee's effect row with the argument paths substituted.
- replaced: Child reborrow forms with their own permission, region, suspension and endpoint rules was on main; the owner changed it, because the comparison at the call already decides which accesses may coexist.