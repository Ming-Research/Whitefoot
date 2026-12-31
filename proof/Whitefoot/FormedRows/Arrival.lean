module

public import Whitefoot.FormedRows.Redirect
public import Whitefoot.FormedRows.MemberCall

/-! # Rows at every point reached from the entry -/

@[expose] public section


namespace Kernel.FormedRows

variable {c : SiteCode} {pt : SourcePt} {act : ActId} {f : SourceFn}

private theorem ordinary (source : SourceFormed c.base.params c.base.source)
    (fn : c.base.source.fn? f.name = some f) {ctl : Control SourcePt}
    (flow : Flow c.base.source True (Next c.base.params c.base.source f) ctl) : Step c ctl := by
  refine ⟨flow.finish, ?_⟩
  intro q mem
  rcases flow.reaches mem with e | n
  · exact Valid.entry source e
  · exact Valid.plain (f := f) (by rw [n.1]; exact fn) n.2.1 n.2.2

private theorem outside_source (source : SourceFormed c.base.params c.base.source)
    (valid : Valid c pt) : SafeRow c (sourceRowOf c.base.params c.base.source posInfo pt act) := by
  apply safe_of
  cases role : pt.caller with
  | some r =>
    simp only [sourceRowOf, sourceRowWith, role]
    exact .outside _ (by decide +kernel)
  | none =>
    simp only [Valid, role] at valid
    rcases valid with ⟨name, missing⟩ | ⟨f, found, phase⟩
    · simp only [sourceRowOf, sourceRowWith, role, missing]
      rw [ite_eq_left name]
      exact .outside _ (by decide +kernel)
    · have key := fn_named found
      have fn : c.base.source.fn? f.name = some f := by rw [key]; exact found
      have eq : pt = {fn := f.name, pos := pt.pos, phase := pt.phase} := by rw [key, ← role]
      rw [eq]
      exact RowEnds.weaken (fun _ => ordinary source fn) (source_ends source fn phase (fun _ => True.intro))

private theorem plain_safe (source : SourceFormed c.base.params c.base.source)
    (sites : SitesFormed c) (valid : Valid c pt) (role : pt.caller = none) :
    SafeRow c (c.plainRow pt act) := by
  have h := valid
  simp only [Valid, role] at h
  rcases h with ⟨_, missing⟩ | ⟨f, found, phase⟩
  · simp only [SiteCode.plainRow, missing]
    exact outside_source source valid
  · have key := fn_named found
    have fn : c.base.source.fn? f.name = some f := by rw [key]; exact found
    have eq : pt = {fn := f.name, pos := pt.pos, phase := pt.phase} := by rw [key, ← role]
    rw [eq]
    apply safe_of
    refine RowEnds.weaken ?_ (plain_ends (c := c) source fn (loop_kind sites fn) phase (fun _ => True.intro))
    intro ctl flow
    rcases flow with h | ⟨_, _, _, _, rfl⟩
    · exact ordinary source fn h
    · apply Step.go
      intro m eq
      cases eq

private theorem returned : Step c (.ret []) :=
  ⟨True.intro, fun _ mem => nomatch mem⟩

theorem row_safe (source : SourceFormed c.base.params c.base.source)
    (sites : SitesFormed c) (permitted : SitesPermitted c) (valid : Valid c pt) (a : ActId) :
    SafeRow c (Code.rowAt c pt a) := by
  refine c.rowAt_cases pt a (K := SafeRow c) (fun _ site => safe_of (site_ends sites site valid a))
    (outside_source source valid) (plain_safe source sites valid) (safe_of (.finish _ returned))
    (fun w => safe_of (w.handBack_ends a returned)) ?_
    (fun _ role member => member_safe source sites permitted valid role member)
  intro caller _ _ _
  apply safe_of
  refine RowEnds.weaken ?_ (member_call_ends source pt caller)
  intro ctl h
  refine ⟨h.finish, ?_⟩
  intro q mem
  rcases h.reaches mem with entry | back
  · exact Valid.entry source entry
  · unfold Valid
    rw [back.2.2.1]
    trivial

theorem arriving (source : SourceFormed c.base.params c.base.source)
    (sites : SitesFormed c) (permitted : SitesPermitted c) (arr : Arrives c pt) : Valid c pt := by
  induction arr with
  | entry => exact Valid.initial source
  | next p a ctl q _ may mem ih =>
    exact may _ (row_safe source sites permitted ih a).2 q mem

theorem at_point (source : SourceFormed c.base.params c.base.source)
    (sites : SitesFormed c) (permitted : SitesPermitted c) (arr : Arrives c pt) :
    FormedRowEnds c pt act :=
  formed (row_safe source sites permitted (arriving source sites permitted arr) act).1

end Kernel.FormedRows

namespace Kernel

/-- Every reached row and each guard it can begin exclude form stops for
all answers to reads. Structural formation supplies the loop and run edges.
Permission rules out returns in the statements of a relocated member. -/
theorem formedRowsEnd : FormedRowsEnd :=
  fun _ _ _ source sites permitted arr => FormedRows.at_point source sites permitted arr

theorem sitesFormed_empty (base : SourceCodeK) : SitesFormed ⟨base, []⟩ :=
  fun _ h => absurd h List.not_mem_nil

theorem formedRowsEnd_empty (base : SourceCodeK) (pt : SourcePt) (act : ActId)
    (source : SourceFormed base.params base.source) (arr : Arrives (SiteCode.mk base []) pt) :
    FormedRowEnds ⟨base, []⟩ pt act :=
  formedRowsEnd _ _ _ source (sitesFormed_empty base) (sitesPermitted_empty base) arr

theorem formedRowsEnd_of_sitesOf (base : SourceCodeK) (pt : SourcePt) (act : ActId)
    (source : SourceFormed base.params base.source) (arr : Arrives (siteCodeOf base) pt) :
    FormedRowEnds (siteCodeOf base) pt act :=
  formedRowsEnd _ _ _ source (sitesFormed_of_sitesOf base) (sitesPermitted_of_sitesOf base) arr

#print axioms formedRowsEnd

end Kernel
