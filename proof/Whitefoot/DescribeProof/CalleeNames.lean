module

public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.DescribeProof.RowCalls
public import Whitefoot.DescribeStatements.Premises

/-!
# The function a call enters, in every view (part L8, #2243)

A row enters a function of the source or a definition the build supplies
(`EntryOf`). Chapter 9 names the body of the entered node, and
`CalleesNamed.functions` gives that body the name of the point's function. A
point of a library definition is in no function of the source, so its name is
the one the layout marks it with.

- `entry_name`: of either kind, the entered node has the name the call names.
- `source_of_undeclared`: what is entered is a function of the source where the
  name called has no supplied declaration. The call says so, not the node: a
  library definition's entry could have a node too.
- `source_of_node`: what is entered is a function of the source where its entry
  has a node. It holds only while no library point has one (#2261).
- `named_supplied`: the condition at the entry of a library definition holds of
  the instance's name and of no other.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeNames

variable {R : Reader} {src : SourceProgram}

/-- The node at the entry of what a call enters, a function of the source or a
library definition, has the callee's name in chapter 9's view. -/
theorem entry_name {w : Witness R} (callees : CalleesNamed w src) (declarations : DeclarationsAgree R src)
    {caller : String} {entry : SourcePt} {name : String} {k n : Nat} (node : w.nodeOf.node entry = some (k, n))
    (enters : EntryOf (R.params src) (R.source src) caller entry name) : w.views.name k = name := by
  have named := callees.functions entry k n node
  rcases enters with ⟨g, mem, rfl, rfl⟩ | ⟨offset, t, there, kind, rfl⟩
  · exact (named.source g mem (Formed.entry_point g).1).symm
  · obtain ⟨_, _, _, _, _, _, agrees⟩ := declarations _ _ _ there
    exact (named.supplied _ (agrees.entered entry kind).2.1).symm

/-- A call of a name with no supplied declaration enters a function of the
source. -/
theorem source_of_undeclared (declarations : DeclarationsAgree R src) {caller : String} {entry : SourcePt}
    {name : String} (undeclared : R.declaration src name = none)
    (enters : EntryOf (R.params src) (R.source src) caller entry name) :
    ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ g.name = name := by
  rcases enters with source | ⟨offset, t, there, _, rfl⟩
  · exact source
  · obtain ⟨_, _, _, _, declared, _⟩ := declarations _ _ _ there
    cases declared.symm.trans undeclared

/-- What a call enters is a function of the source where its entry has a node:
`RunsAgree` gives a point with a node a site, and `SuppliedConfined` gives a
library point none. When #2261 lets a library point have a node, the uses of
this lemma owe the library case. -/
theorem source_of_node {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {caller : String}
    {entry : SourcePt} {name : String} {k n : Nat} (node : w.nodeOf.node entry = some (k, n))
    (enters : EntryOf (R.params src) (R.source src) caller entry name) :
    ∃ g ∈ (R.source src).fns, entry = entryOf g ∧ g.name = name := by
  rcases enters with source | ⟨offset, t, there, kind, rfl⟩
  · exact source
  · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
    have noSite := h.base.supplied.1 entry (by simp [(agrees.entered entry kind).2.1])
    cases noSite.symm.trans (h.runs.site entry k n node)

/-- At the entry of a library definition that a call names, the names the
layout and the source allow are the instance's alone. -/
theorem named_supplied (reads : R.Reads src) (declarations : DeclarationsAgree R src) {caller : String}
    {offset : Nat} {t : CallTarget} (there : (R.params src).target caller offset = some t) {entry : SourcePt}
    (kind : t.kind = .supplied entry) {name : String} :
    (R.layout src).NamedAt (R.source src) entry name ↔ name = t.name := by
  obtain ⟨_, _, _, _, _, _, agrees⟩ := declarations _ _ _ there
  obtain ⟨_, marked, outside⟩ := agrees.entered entry kind
  constructor
  · exact fun named => (named.supplied _ marked).symm
  · rintro rfl
    refine ⟨fun f mem inside => ?_, fun fn mark => ?_⟩
    · rw [inside, Formed.found_fn reads mem] at outside
      cases outside
    · exact (Option.some.inj (marked.symm.trans mark)).symm

end Kernel.DescribeProof.CalleeNames
