module

public import Whitefoot.ReferenceCleanup

/-! # The homes of root and selector names in nested runs

A resolved name outside every member can be passed through multiple
launches. Each level must see the name and must not replace it with a
private reference binding. -/

@[expose] public section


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

namespace Kernel.ReferenceRoots.Homes

variable {roots : List String} {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- A non-site control continuing in its own activation preserves the
enclosing member, also when the original edge leaves the region. -/
theorem sameInside (ok : ReferenceRun c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) (away : c.code.siteAt f.point = none) :
    ctl.LeadsTo (fun q => q.inside = f.point.inside) (fun _ => True) (fun _ => True) := by
  have before := ok.running past run
  refine own_execRow_finishes (Q := fun k =>
    k.LeadsTo (fun q => q.inside = f.point.inside) (fun _ => True) (fun _ => True)) t.reach ?_ run.row
  cases known : c.code.base.source.fn? f.point.fn with
  | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
  | some fn =>
    rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
    rcases before.2.1 away with role | ⟨v, role⟩
    · simp only [SiteCode.rowAt, away, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl ok.rows ok.texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      refine flows.mono fun _ h => h.mono ?_ (fun _ _ => trivial) (fun _ _ => trivial)
      intro q lead
      simp [SourcePt.inside, role, lead.1]
    · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
      have member := (before.1 v inside).1.hasMember ok.rows
      simp only [SiteCode.rowAt, away, role, member, ↓reduceIte]
      split
      · exact v.handBack_finishes f.act trivial
      · refine v.row_finishes f.act (fun raw flow =>
          RunFrame.liftControl (v := v) (own := f.act) (ctl := raw) ?_ (fun _ _ => trivial) flow)
          (SiteCode.markingFlows (pt := f.point) (a := f.act) ok.rows ok.texts known)
        intro q plain
        rw [inside]
        unfold MemberAt.next
        rw [plain]
        split <;> rfl

#print axioms sameInside

/-- At a direct borrow, member relocation changes the activation and
leaves the selected path intact. -/
theorem borrow {pt : SourcePt} {a : ActId} {r : String} (before : Homes roots a pt)
    (mem : r ∈ roots) (path : Path) :
    External (match pt.inside with
      | none => Held.ref ⟨.binding a r, path⟩
      | some v => v.held a (.ref ⟨.binding a r, path⟩)) := by
  have actual : (match pt.inside with
      | none => Held.ref ⟨.binding a r, path⟩
      | some v => v.held a (.ref ⟨.binding a r, path⟩)) =
      Held.ref ⟨.binding (homeIn pt.inside a r) r, path⟩ := by
    cases pt.inside <;> simp [homeIn, MemberAt.held, MemberAt.place]
  rw [actual]
  intro p hp b name eq
  change p ∈ [Place.mk (.binding (homeIn pt.inside a r) r) path] at hp
  rw [List.mem_singleton.mp hp] at eq
  exact (Root.binding.inj eq).1 ▸ before r mem

#print axioms borrow

end Kernel.ReferenceRoots.Homes
