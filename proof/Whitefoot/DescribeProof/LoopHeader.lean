module

public import Whitefoot.DescribeProof.LoopControl

/-! Entering or leaving a site, including sites run by another member. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt}
  {st : Strand SourcePt} {g : Frame SourcePt} {fs : List (Frame SourcePt)}
  {t : Store} {evs : List RowEvent} {ctl : Control SourcePt}
  {fn : SourceFn} {pi : PosInfo} {lo hi : Int}

def localPoint (p : SourcePt) : SourcePt := {p with caller := none}

theorem atHeader (role : g.point.caller = none ∨
      ∃ w, g.point.caller = some (.member w) ∧ b.code.hasMember w = true)
    (phase : g.point.phase = 2 ∨ g.point.phase = loopLaunchPhase)
    (body : b.code.base.source.fn? g.point.fn = some fn)
    (site : b.code.isLoop g.point.fn g.point.pos = true) :
    b.code.loopStep g.point = true ∧
    Code.rowAt b g.point g.act = withinFrame g.point.inside g.act
      (if g.point.phase = 2 then loopHeaderRow fn (localPoint g.point) g.act
       else loopEndRow fn (localPoint g.point) g.act) := by
  have absent : b.code.siteAt g.point = none := by
    apply List.find?_eq_none.mpr
    intro s _
    rcases role with plain | ⟨w, member, _⟩
    · rcases phase with p | p <;> cases s.form <;> simp [plain, p, loopLaunchPhase]
    · rcases phase with p | p <;> cases s.form <;> simp [member, p, loopLaunchPhase]
  constructor
  · rcases phase with p | p <;> simp [SiteCode.loopStep, p, site]
  change b.code.rowAt g.point g.act = _
  rcases role with plain | ⟨w, member, has⟩
  · have eq : localPoint g.point = g.point := by
      unfold localPoint
      rw [← plain]
    rw [eq]
    rcases phase with p | p <;>
      simp [SiteCode.rowAt, absent, plain, SiteCode.plainRow, body, p, site, loopLaunchPhase,
        withinFrame, SourcePt.inside]
  · have body' : b.code.marking.base.source.fn? g.point.fn = some fn := body
    have site' : b.code.marking.isLoop g.point.fn g.point.pos = true := site
    rcases phase with p | p <;>
      simp [SiteCode.rowAt, absent, member, has, SiteCode.plainRow, body', p, site',
        loopLaunchPhase, memberReturnPhase, withinFrame, SourcePt.inside, localPoint]

def slot (g : Frame SourcePt) (name : String) := Root.binding (homeIn g.point.inside g.act name) name

def number (x : Int) := Held.owned (.int 64 false x)

def moved (m u : Machine SourcePt) (st : Strand SourcePt) (g : Frame SourcePt)
    (fs : List (Frame SourcePt)) (next : SourcePt) : Prop :=
  u.strand? st.id = some {Launch.tick st with frames := {g with point := next} :: fs} ∧
  u.store = m.store ∧ u.members = m.members

theorem guardStep (run : Launch.Running b env m st g fs t evs ctl)
    (step : stepBy b env m st.id = some u) (plain : st.reach.redirect = [])
    (row : Code.rowAt b g.point g.act =
      withinFrame g.point.inside g.act (loopHeaderRow fn (localPoint g.point) g.act))
    (info : posInfo fn g.point.pos = some pi)
    (binder : m.store.root? (slot g (loopBinder pi.stmt g.point.pos)) = some (number lo))
    (upper : m.store.root? (slot g (hiddenName "upper" g.point.pos)) = some (number hi)) :
    (hi ≤ lo ∧ moved m u st g fs (backTo g.point.inside {(localPoint g.point) with phase := leavePhase 1})) ∨
    (lo < hi ∧ ∃ refs, moved m u st g fs (backTo g.point.inside
      { fn := g.point.fn, pos := g.point.pos, phase := loopLaunchPhase,
        caller := some (.launch (some (lo, hi)) refs none) }) ∧
      refs.map Prod.fst = usedRefs fn [g.point.pos] ∧
      ∀ x ∈ refs, m.store.root? (slot g x.1) = some x.2) := by
  have exec := run.row
  rw [row] at exec
  obtain ⟨rfl, cases_⟩ := guardRow (inside := g.point.inside) (own := g.act) (pt := localPoint g.point) (lo := lo) (hi := hi) info
    (by rw [plain]; exact binder) (by rw [plain]; exact upper) exec
  rcases cases_ with ⟨le, rfl⟩ | ⟨lt, refs, rfl, names, reads⟩
  · exact .inl ⟨le, advance run step⟩
  · rw [plain] at reads
    exact .inr ⟨lt, refs, advance run step, names, reads⟩

/-- This includes both descending ranges and the last test after finishStep. -/
theorem exitStep (run : Launch.Running b env m st g fs t evs ctl)
    (step : stepBy b env m st.id = some u) (plain : st.reach.redirect = [])
    (row : Code.rowAt b g.point g.act =
      withinFrame g.point.inside g.act (loopHeaderRow fn (localPoint g.point) g.act))
    (info : posInfo fn g.point.pos = some pi)
    (binder : m.store.root? (slot g (loopBinder pi.stmt g.point.pos)) = some (number lo))
    (upper : m.store.root? (slot g (hiddenName "upper" g.point.pos)) = some (number hi))
    (done : hi ≤ lo) :
    moved m u st g fs (backTo g.point.inside {(localPoint g.point) with phase := leavePhase 1}) ∧
    u.store.root? (slot g (loopBinder pi.stmt g.point.pos)) = some (number lo) := by
  have exit_ := ((guardStep run step plain row info binder upper).resolve_right
    (fun more => by have := more.1; omega)).2
  exact ⟨exit_, by rw [exit_.2.1]; exact binder⟩

/-- The one write returns to phase two with equal operands. Applying
guardStep to these operands excludes preparation of another launch. -/
theorem finishStep (run : Launch.Running b env m st g fs t evs ctl)
    (step : stepBy b env m st.id = some u) (plain : st.reach.redirect = [])
    (row : Code.rowAt b g.point g.act =
      withinFrame g.point.inside g.act (loopEndRow fn (localPoint g.point) g.act))
    (info : posInfo fn g.point.pos = some pi)
    (upper : m.store.root? (slot g (hiddenName "upper" g.point.pos)) = some (number hi))
    (sep : hiddenName "upper" g.point.pos ≠ loopBinder pi.stmt g.point.pos) :
    let key := slot g (loopBinder pi.stmt g.point.pos)
    let head := backTo g.point.inside {(localPoint g.point) with phase := 2}
    u.strand? st.id = some {Launch.tick st with frames := {g with point := head} :: fs} ∧
    u.members = m.members ∧ u.store = m.store.setRoot key (some (number hi)) ∧
    u.store.root? key = some (number hi) ∧
    u.store.root? (slot g (hiddenName "upper" g.point.pos)) = some (number hi) := by
  have exec := run.row
  rw [row] at exec
  obtain ⟨rfl, rfl⟩ := endRow (inside := g.point.inside) (own := g.act) (pt := localPoint g.point) (hi := hi) info plain upper exec
  obtain ⟨frames, store, members⟩ := advance run step
  refine ⟨frames, members, store, ?_, ?_⟩
  · rw [store]
    exact Store.root?_setRoot_self _ _ _
  · rw [store, Store.root?_setRoot_other _ _ (by simp [slot, localPoint, sep])]
    exact upper

#print axioms guardStep
#print axioms finishStep

end Kernel.DescribeProof.Loop
