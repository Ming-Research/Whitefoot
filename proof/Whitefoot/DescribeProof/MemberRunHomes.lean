module

public import Whitefoot.DescribeProof.MemberDeclared
public import Whitefoot.DescribeProof.MemberRunScope

/-!
# The activations a run's names stand for (part L8, #2350)

A frame that launches a run names its own activation, the one its member is
of, and the one each name stands for in that member. Each is the activation of
a frame below it on the same stack, which runs the same function and stands in
no region but one around the launching frame's (`home_frame`, `base_frame`).
None of the run's statements lies around that region. So each target a value
keeps in one of these activations is an owned binding declared outside the
statement (`target_outside`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowReasons SourceJoins RunRegions RowTargets ReadyArrivalsProof

variable {c : SiteCode} {fn : SourceFn} {n : String}

/-- A frame in the function of `g` whose region is around `g`'s. -/
structure Encloses (c : SiteCode) (h g : Frame SourcePt) : Prop where
  runs : fnOf c h.point = fnOf c g.point
  around : ∀ o, regionOf h.point = some o → ∃ r, regionOf g.point = some r ∧ o <+: r

theorem Encloses.refl (g : Frame SourcePt) : Encloses c g g := ⟨rfl, fun o at_ => ⟨o, at_, List.prefix_refl o⟩⟩

theorem Encloses.trans {f g h : Frame SourcePt} (a : Encloses c h g) (b : Encloses c g f) : Encloses c h f := by
  refine ⟨a.runs.trans b.runs, fun o at_ => ?_⟩
  obtain ⟨r, next, low⟩ := a.around o at_
  obtain ⟨r', last, low'⟩ := b.around r next
  exact ⟨r', last, low.trans low'⟩

private theorem below {g x : Frame SourcePt} (u : Under c g.point x) (some_ : g.point.memberOf ≠ none) :
    Encloses c x g := by
  refine ⟨?_, u.outer⟩
  cases of : g.point.memberOf with
  | none => exact absurd of some_
  | some m =>
    have near := u.near m.1 m.2.1 m.2.2 of
    rw [← near]
    simp only [fnOf, of]

private theorem inside_member {g : Frame SourcePt} {w : MemberAt} (uncalled : g.point.callAct? = none)
    (inside : g.point.inside = some w) : g.point.memberOf ≠ none := by
  rw [memberOf_uncalled uncalled, inside]
  exact Option.some_ne_none _

/-- The activation a name stands for has a frame on the stack. -/
theorem home_frame (n : String) : ∀ {fs : Frames}, Stacked (Nested c) fs → ∀ {g : Frame SourcePt}, g ∈ fs →
    g.point.callAct? = none → ∃ h ∈ fs, h.act = homeIn g.point.inside g.act n ∧ Encloses c h g
  | [], _, _, mem, _ => by cases mem
  | k :: rest, stack, g, mem, uncalled => by
    rcases List.mem_cons.mp mem with rfl | deep
    · cases inside : g.point.inside with
      | none => exact ⟨g, List.mem_cons_self, rfl, .refl g⟩
      | some w =>
        by_cases own : w.home g.act n = g.act
        · exact ⟨g, List.mem_cons_self, own.symm, .refl g⟩
        have some_ := inside_member uncalled inside
        obtain ⟨_, x, hx, u⟩ := stack.1 some_
        obtain ⟨ns, seen⟩ := (u.parent w inside).seen
        have moved := (MemberInputs.home (own := g.act) seen n).resolve_left own
        obtain ⟨h, hh, act, rel⟩ := home_frame n stack.2 hx u.uncalled
        exact ⟨h, List.mem_cons_of_mem _ hh, act.trans moved.symm, rel.trans (below u some_)⟩
    · obtain ⟨h, hh, done⟩ := home_frame n stack.2 deep uncalled
      exact ⟨h, List.mem_cons_of_mem _ hh, done⟩

/-- So has the activation the member is of. -/
theorem base_frame : ∀ {fs : Frames}, Stacked (Nested c) fs → ∀ {g : Frame SourcePt}, g ∈ fs →
    g.point.callAct? = none → ∃ h ∈ fs, h.act = reaching g.point.inside g.act ∧ Encloses c h g
  | [], _, _, mem, _ => by cases mem
  | k :: rest, stack, g, mem, uncalled => by
    rcases List.mem_cons.mp mem with rfl | deep
    · cases inside : g.point.inside with
      | none => exact ⟨g, List.mem_cons_self, rfl, .refl g⟩
      | some w =>
        have some_ := inside_member uncalled inside
        obtain ⟨_, x, hx, u⟩ := stack.1 some_
        obtain ⟨h, hh, act, rel⟩ := base_frame stack.2 hx u.uncalled
        exact ⟨h, List.mem_cons_of_mem _ hh, act.trans (u.parent w inside).base.symm, rel.trans (below u some_)⟩
    · obtain ⟨h, hh, done⟩ := base_frame stack.2 deep uncalled
      exact ⟨h, List.mem_cons_of_mem _ hh, done⟩

/-- A statement of the run a frame launches lies around no region that is
around the frame's. -/
theorem run_outside {h g : Frame SourcePt} {s : SourceSite} {p : SPos} (good : c.Good g.point)
    (stay : Stay c.sites c.base.source g.point) (site : c.siteAt g.point = some s) (form : s.form = .run)
    (found : c.base.source.fn? g.point.fn = some fn) (hp : p ∈ s.positions) (rel : Encloses c h g) :
    Statement c fn p ∧ ∀ o, regionOf h.point = some o → ¬ p <+: o := by
  have nm : fn.name = g.point.fn := by simpa using List.find?_some found
  obtain ⟨b, i, whole, led, _⟩ := launched stay good site form found
  rw [← nm] at led
  obtain ⟨k, lt, rfl⟩ := mem_run led.found hp
  refine ⟨⟨b, i, s, k, led, lt, rfl⟩, fun o at_ under => ?_⟩
  obtain ⟨r, region, low⟩ := rel.around o at_
  rw [regionOf_uncalled (site_uncalled site)] at region
  obtain ⟨w, inside, rfl⟩ := Option.map_eq_some_iff.mp region
  have near := ((launching site good).inside w inside).2.2
  have whole_low := under.trans (low.trans near)
  rw [whole] at whole_low
  have len := whole_low.length_le
  have same : b ++ [i + k] = b ++ [i] := whole_low.eq_of_length (by simp)
  rw [same] at under
  refine run_strict site good form w inside ?_
  rw [whole]
  rw [whole] at near
  exact near.eq_of_length (Nat.le_antisymm near.length_le (under.trans low).length_le)

/-- A target kept in an activation a launching frame names is owned, and seen
outside each statement of the run. -/
theorem target_outside {m : Machine SourcePt} {y : Strand SourcePt} {h g : Frame SourcePt} {s : SourceSite}
    {p : SPos} {pi : PosInfo} (hy : y ∈ m.strands) (mode : y.mode = .run) (hh : h ∈ y.frames)
    (good : c.Good g.point) (stay : Stay c.sites c.base.source g.point) (site : c.siteAt g.point = some s)
    (form : s.form = .run) (found : c.base.source.fn? g.point.fn = some fn) (hp : p ∈ s.positions)
    (info : posInfo fn p = some pi) (runs : fnOf c g.point = some fn) (rel : Encloses c h g)
    (kept : Declared c m h.act n) :
    isReference fn ((fnPositions fn).length + 1) n = false ∧ n ∈ namesOutside fn p pi.here := by
  have role : (h.act, placeOf c h.point) ∈ MemberRoles.rolesBy (placeOf c) y.mode y.frames := by
    rw [mode]
    exact List.mem_map.mpr ⟨h, hh, rfl⟩
  obtain ⟨owned, away⟩ := kept y hy _ role fn (rel.runs.trans runs)
  obtain ⟨st, off⟩ := run_outside good stay site form found hp rel
  refine ⟨owned, (away p st pi info).resolve_left ?_⟩
  rintro ⟨r, at_, under⟩
  exact off r at_ under

#print axioms home_frame
#print axioms base_frame
#print axioms target_outside

end Kernel.DescribeProof.MemberStacks
