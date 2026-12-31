module

public import Whitefoot.TypingStatements
public import Whitefoot.SourceSitesFormed

/-!
# Form of rows at the points of a source

The site judgment excludes returns in a member's own statements. This is
needed before relocation, where a tail transfer would become a form stop.
-/

@[expose] public section


namespace Kernel

theorem sitesPermitted_of_sitesOf (base : SourceCodeK) : SitesPermitted (siteCodeOf base) :=
  fun _ hs => (sitesOf_derived (prm := base.params) (src := base.source) hs).1

theorem SitesPermitted.membersStayInRegion {c : SiteCode} (sites : SitesPermitted c) :
    MembersStayInRegion c :=
  fun s hs _ fn _ hm => (permitted_control (sites s hs) fn hm).2

theorem membersStayInRegion_of_sitesOf (base : SourceCodeK) : MembersStayInRegion (siteCodeOf base) :=
  (sitesPermitted_of_sitesOf base).membersStayInRegion

namespace FormedRows

private theorem member_region {c : SiteCode} {w : MemberAt} (member : c.hasMember w = true) :
    ∃ s ∈ c.sites, s.fn = w.fn ∧ ∃ m ∈ s.solo, m.region = w.region := by
  rcases Bool.or_eq_true_iff.mp member with run | loop
  · obtain ⟨s, hs, ok⟩ := List.any_eq_true.mp run
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    refine ⟨s, hs, ok.1.1, .statement s.first w.region, ?_, rfl⟩
    unfold SourceSite.solo
    rw [ok.1.2]
    exact List.mem_map.mpr ⟨_, ok.2, rfl⟩
  · obtain ⟨last, site⟩ := Bool.and_eq_true_iff.mp loop
    obtain ⟨s, hs, ok⟩ := List.any_eq_true.mp site
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
    refine ⟨s, hs, ok.1.1, .iteration s.first, ?_, ?_⟩
    · cases form : s.form with
      | run => exact (ok.1.2 form).elim
      | loop | certified => simp [SourceSite.solo, form]
    · obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp (eq_of_beq last)
      simp [SoloMember.region, ok.2, eq]

theorem member_no_return {c : SiteCode} (sites : SitesPermitted c) {w : MemberAt}
    (member : c.hasMember w = true) {f : SourceFn} (fn : c.base.source.fn? w.fn = some f)
    {p : SPos} (inside : w.region <+: p) {t : Tree} (found : stmtAt f.body p = some t) :
    t.stmt.prod ≠ "return_stmt" := by
  obtain ⟨s, hs, name, m, hm, region⟩ := member_region member
  have stays := sites.membersStayInRegion s hs f (name ▸ fn) m hm
  have mem : p ∈ m.positions f :=
    List.mem_filter.mpr ⟨mem_bodyPositions found, List.isPrefixOf_iff_prefix.mpr (region ▸ inside)⟩
  have node : (p, t.stmt) ∈ m.statementNodes f := by
    refine List.mem_flatMap.mpr ⟨p, mem, ?_⟩
    rw [found]
    refine List.mem_map.mpr ⟨t.stmt, ?_, rfl⟩
    unfold Tree.own
    rw [Nat.add_mul, Nat.one_mul]
    exact SourceStarts.own_self _
  intro ret
  have quiet := List.any_eq_false.mp stays _ node
  simp [ret] at quiet

/-- An ordinary row can transfer to its own entry. A row about to be
relocated into a member must also exclude that finish. -/
def Finish (tail : Prop) : Control SourcePt → Prop
  | .tail .. => tail
  | .atomicBegin _ h _ => ∀ seen, TestEnds (fun why => stuckOwner why ≠ some .form) (h.test seen)
  | _ => True

abbrev Ends (tail : Prop) := RowEnds (Finish tail) (fun why => stuckOwner why ≠ some .form)

private theorem move_test (w : MemberAt) (act : ActId) {out : String → Prop} {test : Test}
    (h : TestEnds out test) : TestEnds out (w.test act test) := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | result _ => exact .result _
  | outside _ ok => exact .outside _ ok

theorem move_row (w : MemberAt) (act : ActId) {row : Row SourcePt}
    (h : Ends False row) : Ends True (w.row act row) := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write _ _ _ _ ih => exact .write _ _ _ ih
  | claim _ _ _ _ ih => exact .claim _ _ _ ih
  | outside _ ok => exact .outside _ ok
  | finish ctl ok =>
    cases ctl
    case tail => exact False.elim ok
    case atomicBegin => exact .finish _ (fun seen => move_test w act (ok seen))
    all_goals exact .finish _ True.intro

theorem formed {code : SiteCode} {pt : SourcePt} {act : ActId}
    (h : Ends True (code.rowAt pt act)) : FormedRowEnds code pt act := by
  refine ⟨RowEnds.weaken (fun _ _ => True.intro) h, ?_⟩
  intro o hd n seen may
  have finishes : RowFinishes (Finish True) (code.rowAt pt act) := by
    clear may
    generalize code.rowAt pt act = row at h ⊢
    induction h with
    | read _ _ _ ih => exact .read _ _ ih
    | consume _ _ _ ih => exact .consume _ _ ih
    | write _ _ _ _ ih => exact .write _ _ _ ih
    | claim _ _ _ _ ih => exact .claim _ _ _ ih
    | outside => exact .outside _
    | finish _ ok => exact .finish _ ok
  exact may _ finishes seen

end FormedRows
end Kernel
