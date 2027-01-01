module

public import Whitefoot.CallProof.Launches
public import Whitefoot.ContextParts
public import Whitefoot.LaunchViewsProof

/-! # One reading of the launches along a path [PAR-1, EFF-2]

The routes by which steps keep frozen values are layered by the views of the
sites around them, whichever launching machine each site's places are read at
(`RoutesLayered`). Along one execution every site is read at the machine of
that execution, so the layers and the accesses speak of the same places.
-/

@[expose] public section


namespace Kernel.CallProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p j : Nat}
  {st : Strand P} {g : Frame P} {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
  {y : StrandId} {k : MemberKey} {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
  {D : Denotes Q} {a : Access}

/-- `D` reads each site at the machine of the path that launched it. -/
def ReadsPath (c : C) (env : Env) (den : Machine P → Frame P → PlaceReading Q) (ms : Nat → Machine P)
    (p : Nat) (D : Denotes Q) : Prop :=
  ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
    ¬ Race (ms j).trace → D k.origin k.site = den (ms j) g

/-- The routes of the steps to turn `p`, layered by the views read along this
path. -/
def RoutesOnPath (c : C) (env : Env) (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∃ D : Denotes Q, ReadsPath c env den ms p D ∧
    RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c views (ms p)) D (ms p)) c env (ms p)

theorem MemberLaunch.launched_at_end (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (free : ¬ Race (ms j).trace) : Launched c env (ms p) k.origin k.site (ms j) g where
  reached := run.started (Nat.le_of_lt L.begins.lt)
  raceFree := free
  origin := L.origin.symm
  count := by rw [L.origin]; exact L.count.symm
  passed := ⟨st, members, cells, next, ms (j + 1), L.site, L.begins.begins.step,
    run.reaches L.begins.lt (Nat.le_refl _)⟩

theorem MemberLaunch.view (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (free : ¬ Race (ms j).trace) :
    viewsAt c views (ms p) k.origin k.site = views g.point := by
  unfold viewsAt
  rw [LaunchViews.launched_point (L.launched_at_end run free)]

/-- A cover by the views of the endpoint is one at the launch. -/
theorem ReadsPath.listed (reads : ReadsPath c env den ms p D)
    (L : MemberLaunch c env ms p j st g members cells next y k) (run : RunTo c env ms p)
    (free : ¬ Race (ms j).trace) (cover : AccessCovered (viewsAt c views (ms p)) D (ms p) y k a) :
    AccessCovered (fun _ _ => views g.point) (fun _ _ => den (ms j) g) (ms p) y k a := by
  unfold AccessCovered at cover ⊢
  rw [L.view run free, reads _ _ _ _ _ _ _ _ L free] at cover
  exact cover

/-- The machine of the path that launched a site, with the launching frame. -/
private def OnPath (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (o : StrandId) (n : Nat)
    (z : Machine P × Frame P) : Prop :=
  ∃ j st members cells next y k, MemberLaunch c env ms p j st z.2 members cells next y k ∧
    ¬ Race (ms j).trace ∧ z.1 = ms j ∧ k.origin = o ∧ k.site = n

theorem RoutesOnPath.of_layered
    (layered : ∀ D : Denotes Q, ReadAtLaunches c env den (ms p) D →
      RowsKeptBy (FrozenBorrow.Order.Supported c env (viewsAt c views (ms p)) D (ms p)) c env (ms p))
    (run : RunTo c env ms p) : RoutesOnPath c env views den ms p := by
  classical
  let D : Denotes Q := fun o n =>
    if h : ∃ z, OnPath c env ms p o n z then den h.choose.1 h.choose.2
    else denotesAt c env den (ms p) o n
  refine ⟨D, ?_, layered D ?_⟩
  · intro j st g members cells next y k L free
    have h : ∃ z, OnPath c env ms p k.origin k.site z :=
      ⟨(ms j, g), j, st, members, cells, next, y, k, L, free, rfl, rfl, rfl⟩
    have read : D k.origin k.site = den h.choose.1 h.choose.2 := dite_eq_left h
    rw [read]
    obtain ⟨j', st', members', cells', next', y', k', L', _, eq, origin, site⟩ := h.choose_spec
    obtain ⟨time, _, frame⟩ := launched_together run L L' origin.symm site.symm
    rw [eq, ← time, ← frame]
  · intro o n launched
    by_cases h : ∃ z, OnPath c env ms p o n z
    · obtain ⟨j', st', members', cells', next', y', k', L', free, eq, origin, site⟩ := h.choose_spec
      refine ⟨h.choose, ?_, dite_eq_left h⟩
      have here := L'.launched_at_end run free
      rw [origin, site, ← eq] at here
      exact here
    · exact ⟨launched.choose, launched.choose_spec, (dite_eq_right h).trans (denotesAt_launched launched)⟩

end Kernel.CallProof
