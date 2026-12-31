module

public import Whitefoot.SafetyProof.HostComparison
public import Whitefoot.SourceRowsRealize
public import Whitefoot.OwnProofs.FitEdit

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {T : Type} [DecidableEq T] {o : OverlapAt T} {v : Valuation} {s : Store}
  {a : ActId} {targets : Nat × String → Option Sel} {rename : Root → Root}

/-- A nonempty path reading implies successful resolution. Empty ranges
require no control write and need no such inference. -/
theorem selectedMember {p : CodePath} {z : Place}
    (mem : z.renamed rename ∈ o.places v s a targets p)
    (held : ∀ l, o.resolve p = some l →
      l.heldAt o.tc v s a targets = true ∧ l.targetHeld o.tc v s a targets = true) :
    SelectsAt o v s a targets rename p z := by
  unfold OverlapAt.places at mem
  cases eq : o.selected v s a targets p with
  | none => simp [eq] at mem
  | some x =>
    obtain ⟨l,found,sel⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨l,x,found,⟨(held l found).1,(held l found).2,sel⟩,by simpa [eq] using mem⟩

/-- Sibling slots come from the actual path walk in the comparison
store. A cover starts at the saved selection of its target. -/
theorem standingSlots {l : Loc T} {x : Sel}
    (ranges : rangesWellFormed s = true)
    (stands : LocStands o.tc v s a targets l x) : SibsO (some x) := by
  have walk {start : Sel} {steps : List (StepR T)}
      (sibs : SibsO (some start)) (nd : .deref ∉ steps)
      (run : stepsFrom o.tc v s start steps = some x) : SibsO (some x) :=
    (ov_suffixDepth ranges sibs nd (ov_stepsFrom run (RowComparison.shaped run)).1).1
  obtain ⟨held,target,selected⟩ := stands
  cases l with
  | path p =>
    obtain ⟨r,ts⟩ := p
    obtain ⟨nd,z,hz,run⟩ := steps_of_stands (r := r) (ts := ts) (tc := o.tc)
      (val := v) (st := s) (act := a) (x := x) ⟨held,selected⟩
    have start := (ov_root_sibs (act := a) ranges r).1
    rw [hz] at start
    exact walk start nd run
  | cover p i suffix measured =>
    cases ht : targets i with
    | none => simp [Loc.targetHeld,ht] at target
    | some z =>
      simp only [Loc.targetHeld,ht,Option.any_some,Bool.and_eq_true] at target
      simp only [Loc.heldAt,ht,Option.all_some,Bool.and_eq_true,Bool.not_eq_true'] at held
      simp only [Loc.select,ht] at selected
      refine (ov_suffixDepth (tc := o.tc) (val := v) (sel := z) (s := suffix) ranges ?_
        (fun h => Bool.eq_false_iff.mp held.1.2 (List.contains_iff_mem.mpr h)) selected).1
      cases z with
      | one => trivial
      | elems b es => exact (ov_range_ok (r := b.root) (keys := []) target.1).1

theorem HostWriteAt.selection {σ : StateSetting} {sig : EntrySig σ} {hs : List Held}
    {site : CallSite} {i : Nat} {z : Place}
    (write : HostWriteAt σ sig hs i z)
    (args : SelectsPaths (o.places v s a targets) site (hs.map (Held.renamed rename)))
    (modes : ∀ (j : Nat) x ty, sig.params[j]? = some (x,ty,true) →
      ∃ paths, site.args[j]? = some (CallArg.ref paths))
    (held : ∀ (j : Nat) paths, site.args[j]? = some (CallArg.ref paths) → ∀ p ∈ paths, ∀ l,
      o.resolve p = some l → l.heldAt o.tc v s a targets = true ∧ l.targetHeld o.tc v s a targets = true) :
    ∃ paths p, site.args[i]? = some (CallArg.ref paths) ∧ p ∈ paths ∧
      SelectsAt o v s a targets rename p z := by
  obtain ⟨x,ty,h,es,param,_,arg,sel,mem⟩ := write
  obtain ⟨paths,atSite⟩ := modes _ _ _ param
  obtain ⟨p,hp,eq⟩ := args i paths _ atSite (by rw [List.getElem?_map,arg]; rfl)
  have mapped : (h.renamed rename).targets = some (es.map (Place.renamed rename)) := by
    cases h <;> cases sel <;> rfl
  rw [mapped] at eq
  refine ⟨paths,p,atSite,hp,selectedMember ?_ (held i paths atSite p hp)⟩
  rw [← Option.some.inj eq]
  exact List.mem_map_of_mem mem

theorem HostWriteAt.sameDepth {σ : StateSetting} {sig : EntrySig σ} {hs : List Held}
    {site : CallSite} {i : Nat} {z : Place}
    (write : HostWriteAt σ sig hs i z)
    (args : SelectsPaths (o.places v s a targets) site (hs.map (Held.renamed rename)))
    (modes : ∀ (j : Nat) x ty, sig.params[j]? = some (x,ty,true) →
      ∃ paths, site.args[j]? = some (CallArg.ref paths))
    (held : ∀ (j : Nat) paths, site.args[j]? = some (CallArg.ref paths) → ∀ p ∈ paths, ∀ l,
      o.resolve p = some l → l.heldAt o.tc v s a targets = true ∧ l.targetHeld o.tc v s a targets = true)
    (ranges : rangesWellFormed s = true) {y : Place}
    (other : HostWriteAt σ sig hs i y) : z.path.length = y.path.length := by
  obtain ⟨x,ty,h,es,param,_,arg,sel,mem⟩ := write
  obtain ⟨_,_,g,fs,_,_,arg',sel',mem'⟩ := other
  cases Option.some.inj (arg'.symm.trans arg)
  cases Option.some.inj (sel'.symm.trans sel)
  obtain ⟨paths,atSite⟩ := modes _ _ _ param
  obtain ⟨p,hp,eq⟩ := args i paths _ atSite (by rw [List.getElem?_map,arg]; rfl)
  have mapped : (h.renamed rename).targets = some (es.map (Place.renamed rename)) := by
    cases h <;> cases sel <;> rfl
  rw [mapped] at eq
  have first : z.renamed rename ∈ o.places v s a targets p := by
    rw [← Option.some.inj eq]
    exact List.mem_map_of_mem mem
  obtain ⟨l,sel0,resolve,stands,hz⟩ := selectedMember first (held i paths atSite p hp)
  have sibs := standingSlots (o := o) ranges stands
  have hy : y.renamed rename ∈ sel0.places := by
    simp only [OverlapAt.places,OverlapAt.selected,resolve,Option.bind_some,stands.select,
      Option.map_some,Option.getD_some] at eq
    rw [← Option.some.inj eq]
    exact List.mem_map_of_mem mem'
  exact (ov_place_depth sibs hz).trans (ov_place_depth sibs hy).symm

variable {K : Type} [TypeSys T] [ContractReads K]
  {formal self : Boundary T K} {site : CallSite} {entry : Store}

theorem effectsApart {x y : Place} {first other : CallEffect}
    (leftMem : first ∈ callAccesses formal site.args)
    (rightMem : other ∈ callAccesses formal site.args)
    (write : first.access.write = true) (ne : first.arg ≠ other.arg)
    (checked : (eff5Check (o.withRow self) formal site).isNone = true)
    (facts : RowComparison.RowFacts o.tc (o.withRow self).pr v entry s a)
    (left : SelectsAt o v s a targets rename first.access.path x)
    (right : SelectsAt o v s a targets rename other.access.path y) :
    x.overlaps y = false := by
  obtain ⟨l, r, hl, hr, verdict⟩ := compared_locations checked
    (StateProof.ComparedCalls.own_compared leftMem rightMem (.inl ne)) (by simp [write])
  obtain ⟨l', u, hl', hu, hx⟩ := left
  obtain ⟨r', z, hr', hz, hy⟩ := right
  cases Option.some.inj (hl'.symm.trans hl)
  cases Option.some.inj (hr'.symm.trans hr)
  have apart : u.Apart z := by
    rcases verdict with h | h
    · exact ViewsProof.locationsApart facts h hu.held hz.held hu.target hz.target hu.select hz.select
    · exact (ViewsProof.locationsApart facts h hz.held hu.held hz.target hu.target hz.select hu.select).swap
  have clear := StorePut.not_covers_of_overlaps (apart.1 _ (Sel.places_reach hx) _ (Sel.places_reach hy))
  apply Bool.eq_false_iff.mpr
  intro overlap
  rcases Bool.or_eq_true_iff.mp overlap with h | h
  · exact Bool.eq_false_iff.mp clear.1 (Place.renamed_covers h)
  · exact Bool.eq_false_iff.mp clear.2 (Place.renamed_covers h)

/-- A row edit comes from one by-value argument. Its address is the
redirected address of the selected path. At ordinal zero an update
consumes the result position itself. -/
def Consumes (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId)
    (targets : Nat × String → Option Sel) (rename : Root → Root)
    (site : CallSite) (child : Strand SourcePt) (events : List RowEvent) (update : Option Place) : Prop :=
  ∀ e ∈ RowEvent.accesses events, e.writes = true →
    ∃ i p offsets name z, site.args[i]? = some (.byValue true (some p) offsets name) ∧
      SelectsAt o v s a targets rename p z ∧ z.outsideCopies = true ∧
      child.reached z = e.place ∧ (i = 0 → ∀ d, update = some d → z = d)

theorem Consumes.safe {child : Strand SourcePt} {events : List RowEvent} {update : Option Place}
    (edits : Consumes o v s a targets rename site child events update)
    (valid : JoinProtection.Redirects child.redirect)
    (checked : (eff5Check (o.withRow self) formal site).isNone = true)
    (facts : RowComparison.RowFacts o.tc (o.withRow self).pr v entry s a)
    {z : Place} (outside : z.outsideCopies = true)
    {other : CallEffect} (mem : other ∈ callAccesses formal site.args)
    (selected : SelectsAt o v s a targets rename other.access.path z)
    (same : ∀ p offsets name, site.args[other.arg]? = some (.byValue true (some p) offsets name) →
      other.arg = 0 ∧ update = some z) :
    ∀ e ∈ RowEvent.accesses events, e.writes = true →
      e.place.covers (child.reached z) = true → (child.reached z).path.length ≤ e.place.path.length := by
  intro e he wr cover
  obtain ⟨i,p,offsets,name,x,arg,sel,plain,hit,zero⟩ := edits e he wr
  rw [← hit] at cover ⊢
  by_cases eq : i = other.arg
  · subst i
    obtain ⟨index,dest⟩ := same _ _ _ arg
    rw [zero index z dest]
    exact Nat.le_refl _
  have apart := effectsApart (List.mem_append_right _ (updateEffect arg)) mem rfl eq checked facts sel selected
  unfold Strand.reached at cover
  rw [Strand.reach_redirect] at cover
  exact False.elim (Bool.eq_false_iff.mp (StorePut.not_covers_of_overlaps apart).1
    (JoinProtection.original valid plain outside cover))

end Kernel.MemberEntry
