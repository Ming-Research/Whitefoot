import Whitefoot.ReferenceCleanup

/-! # The homes of root and selector names in nested runs

A resolved name outside every member can be passed through multiple
launches. Each level must see the name and must not replace it with a
private reference binding. -/

namespace Kernel.ReferenceRoots

def sharedNames (code : SiteCode) (roots : List String) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    s.positions.all fun p => (posInfo fn p).all fun pi =>
      roots.all fun r => (namesOutside fn p pi.here).contains r &&
        !(usedRefs fn [p]).contains r && !(boundRefs fn p pi.here).contains r

def Homes (roots : List String) (a : ActId) (pt : SourcePt) : Prop :=
  ∀ r ∈ roots, (homeIn pt.inside a r).1 = []

namespace Homes

variable {roots : List String} {code : SiteCode} {a : ActId} {pt q : SourcePt}
  {s : SourceSite} {fn : SourceFn} {p : SPos} {pi : PosInfo}

theorem member (checked : sharedNames code roots = true)
    (mem : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn)
    (pos : p ∈ s.positions) (info : posInfo fn p = some pi)
    (before : Homes roots a pt) (given : List String) (own : ActId) :
    ∀ r ∈ roots, ((runMember s.fn fn pt.inside a p pi given).home own r).1 = [] := by
  have site := List.all_eq_true.mp checked s mem
  rw [found, Option.any_some] at site
  have entry := List.all_eq_true.mp site p pos
  rw [info, Option.all_some] at entry
  intro r hr
  have test := List.all_eq_true.mp entry r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at test
  obtain ⟨⟨outside, unused⟩, unbound⟩ := test
  have seen := outerNames.lookup_of_mem (List.mem_of_elem_eq_true outside) pt.inside a
  have keeps : (runMember s.fn fn pt.inside a p pi given).keeps r = false := by
    have absent : r ∉ usedRefs fn [p] := by simpa using unused
    have free : r ∉ boundRefs fn p pi.here := by simpa using unbound
    simp [MemberAt.keeps, runMember, absent, free]
  unfold MemberAt.home
  rw [keeps, ite_eq_right (by decide)]
  change (((outerNames pt.inside a (namesOutside fn p pi.here)).lookup r).getD own).1 = []
  rw [seen]
  exact before r hr

theorem back (before : Homes roots a pt) (plain : q.caller = none) :
    Homes roots a (backTo pt.inside q) := by
  have same : (backTo pt.inside q).inside = pt.inside := by
    cases pt.inside with
    | none => simp [backTo, SourcePt.inside, plain]
    | some v =>
      simp only [backTo, MemberAt.next, plain]
      split <;> rfl
  intro r hr
  rw [same]
  exact before r hr

theorem entry (ok : ReferenceRun code) (checked : sharedNames code roots = true)
    (before : Homes roots a pt) (mem : s ∈ code.sites)
    (found : code.base.source.fn? s.fn = some fn) (form : s.form = .run)
    {es : Launch.Entries SourcePt}
    (made : s.positions.mapM (siteMember code.base.params code.base.source s fn pt.inside a pt.refs) =
      .ok es) {j : Nat} {e : SourcePt × Launch.Args} (actual : es[j]? = some e)
    (own : ActId) : Homes roots own e.1 := by
  obtain ⟨p, source, created⟩ :=
    (ReferenceChecks.runEntries (c := code) (pt := pt) form made).2 j e actual
  have part := List.mem_of_getElem? source
  simp only [SourceSite.solo, form, List.mem_map] at part
  obtain ⟨q, pos, eq⟩ := part
  have posP : p ∈ s.positions := by cases eq; exact pos
  obtain ⟨pi, info, ⟨called, _, _⟩ | ownRow⟩ := RowReasons.siteMember_entry created
  · have all := List.all_eq_true.mp ok.localEntries s mem
    rw [found, Option.any_some] at all
    have allowed := List.all_eq_true.mp all p posP
    simp [info, called] at allowed
  · rw [ownRow]
    have h := member checked mem found posP info before (pt.refs.map (·.1)) own
    unfold MemberAt.next
    split <;> exact h

#print axioms member
#print axioms entry

end Homes
end Kernel.ReferenceRoots
