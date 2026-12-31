module

public import Whitefoot.CallProof.InputOperands

/-! # The names a launch gives its members, in the source

A launch gives a member names by the scope its region stands in, or, where the
member is a whole call, the names the call's statement writes. `GivenName` says
this of a name at the point of a launch, with no word of an execution, and
`supplied_given` gives it of every name that a launched entry holds. What the
source reading says of a given name (`NamesWhole`) is so a condition on the
source and its reading alone.
-/

@[expose] public section


namespace Kernel.CallProof

open DescribeProof.MemberStacks RowReasons SourceJoins EndOf ReadyArrivalsProof

/-- A site launched at `pt` has a member to which `name` is given: a name in
scope where the member's region stands, or one its statement can write. -/
def GivenName (c : SiteCode) (pt : SourcePt) (name : String) : Prop :=
  ∃ s f, ∃ m ∈ s.solo, c.siteAt pt = some s ∧ c.base.source.fn? s.fn = some f ∧
    ((∃ outside, HandBackHomes.LaunchScope f m.region outside ∧ name ∈ outside) ∨
      ∃ pi, posInfo f m.region = some pi ∧ ∃ e ∈ pi.scope, e.2 = name)

/-- Where a site is launched the reading has a node, and there each name given
to a member resolves, with no step written, to its whole binding. -/
def NamesWhole {T : Type} (c : SiteCode) (r : Realization T SourcePt) : Prop :=
  ∀ pt name, GivenName c pt name → ∃ fn k, r.site pt = some (fn, k) ∧
    (r.states fn k).resolve ⟨.binding name, []⟩ = some (.path ⟨.binding name, []⟩)

namespace GivenNames

/-- The outer names of each member that a site's row launches are in scope
where the member's region stands. -/
def Scoped (src : Source) (s : SourceSite) : Control SourcePt → Prop
  | .overlap entries _ _ => ∀ e ∈ entries, ∀ w, e.1.inside = some w →
      ∃ f, ∃ m ∈ s.solo, ∃ outside, src.fn? s.fn = some f ∧ HandBackHomes.LaunchScope f m.region outside ∧
        ∀ q ∈ w.outer, q.1 ∈ outside
  | _ => True

private theorem outer_in {inside : Option MemberAt} {act : ActId} {names : List String} {q : String × ActId}
    (mem : q ∈ outerNames inside act names) : q.1 ∈ names := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp mem
  exact hn

private theorem row_scoped (prm : RowParams) (src : Source) (s : SourceSite) (g : Frame SourcePt) :
    RowFinishes (Scoped src s) (siteRow prm src s g.point g.act) := by
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · rename_i runForm
    split
    rotate_left
    · exact readRefs_finishes _ (fun _ => .finish _ trivial) _ _
    split
    · exact .outside _
    rename_i entries ok
    split
    · exact .outside _
    refine .finish _ ?_
    intro e he w inside
    obtain ⟨p, hp, at_⟩ := SourceCopies.mapM_ok_mem ok e he
    unfold siteMember at at_
    split at at_
    · cases at_
    rename_i pi info
    split at at_
    · cases at_
    split at at_
    · cases at_
    split at at_
    · cases at_
      cases inside
    · cases at_
      rw [next_inside] at inside
      cases inside
      refine ⟨body, .statement s.first p, ?_, pi.here, fn, .inl ⟨pi, info, rfl⟩, fun q hq => outer_in hq⟩
      unfold SourceSite.solo
      rw [runForm]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · rename_i notRun
    split
    · rename_i info _ _
      refine .finish _ ?_
      intro e he w inside
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rw [next_inside] at inside
      cases inside
      refine ⟨body, .iteration s.first, ?_, _, fn, .inr ⟨_, _, rfl, info, rfl⟩,
        fun q hq => (List.mem_filter.mp (outer_in hq)).1⟩
      unfold SourceSite.solo
      split
      · rename_i form
        exact (notRun form).elim
      · exact List.mem_singleton.mpr rfl
    · exact .outside _

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
  {st : Strand SourcePt} {g : Frame SourcePt} {entries : Launch.Entries SourcePt} {cells : List Cell}
  {next : SourcePt} {y : StrandId} {i : Nat} {entry : SourcePt × Launch.Args} {name : String} {d : ActId}

/-- Each name a launched entry holds is given to a member of the site in the
source, for either schedule and either role of the member. -/
theorem supplied_given (at_ : WrapperInput.InstalledAt c env ms p j st g entries cells next y i)
    (index : entries[i]? = some entry) (given : InputOperands.Supplied g entry name d)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name) : GivenName c.code g.point name := by
  rcases given with ⟨called, _, listed⟩ | ⟨w, role, outer⟩
  · obtain ⟨s, found, kind⟩ := HandBackHomes.entryRole at_.1 index
    have form : s.form = .run := by
      rcases kind with ⟨form, _⟩ | ⟨w, inside⟩
      · exact form
      · simp [SourcePt.inside, called] at inside
    have atCall : entry.1.callAct? = some g.act := by simp only [SourcePt.callAct?, called]
    obtain ⟨inRange, atIndex⟩ := List.getElem?_eq_some_iff.mp index
    obtain ⟨bound, f, pi, fn, info, _, _, _, args⟩ :=
      WrapperInput.arguments (caller := g.act) at_.1 found form inRange (by rw [atIndex]; exact atCall)
    rw [atIndex] at args
    rw [args] at listed
    rcases List.mem_append.mp listed with own | captured
    · unfold memberBindings at own
      obtain ⟨m, hm, eq⟩ := List.mem_map.mp own
      have same : m = name := (String.append_right_inj "%arg.").mp (Prod.mk.inj eq).1
      subst m
      obtain ⟨t, _, look⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hm)
      split at look
      · refine ⟨s, f, .statement s.first s.positions[i], ?_, found, fn, .inr ⟨pi, info, SourceNames.lookup_mem look⟩⟩
        unfold SourceSite.solo
        rw [form]
        exact List.mem_map.mpr ⟨_, List.getElem_mem bound, rfl⟩
      · cases look
    · exact (fresh _ captured rfl).elim
  · obtain ⟨_, _, _, _, _, _, row⟩ := at_.1
    obtain ⟨s, found, _⟩ := SiteCode.launch_row (c := c.code) row
    have control : Scoped c.code.base.source s (.overlap entries cells next) := by
      change execRow st.reach (c.code.rowAt g.point g.act) _ [] = _ at row
      simp only [SiteCode.rowAt, found] at row
      exact own_execRow_finishes _ (row_scoped _ _ s g) row
    obtain ⟨f, m, solo, outside, fn, scope, names⟩ :=
      control entry (List.mem_of_getElem? index) w (by simp only [SourcePt.inside, role])
    exact ⟨s, f, m, solo, found, fn, .inl ⟨outside, scope, names _ outer⟩⟩

#print axioms supplied_given

end GivenNames

end Kernel.CallProof
