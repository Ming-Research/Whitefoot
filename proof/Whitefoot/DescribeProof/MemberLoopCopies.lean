import Whitefoot.DescribeProof.MemberCopies
import Whitefoot.DescribeProof.LoopHeader

/-!
# Ordered loop preparation and the lifetime of sibling copies
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs

variable {Ty : Type} [DecidableEq Ty] {R : SeqRun (Started SiteCode) SourcePt Ty}
  {ms : Loop.History} {i j : Nat} {x : Strand SourcePt} {g : Frame SourcePt} {fs : Frames}

private theorem backSaved {s : Store} {a : ActId} {inside : Option MemberAt}
    {refs : List (String × Held)} {bounds : Option (Int × Int)}
    (h : Saved s (homeIn inside a) refs) (q : SourcePt) :
    let p := backTo inside {q with caller := some (.launch bounds refs none)}
    Saved s (homeIn p.inside a) p.refs := by
  cases inside with
  | none => exact h.launch q bounds none
  | some w =>
    simp only [backTo, MemberAt.next]
    split
    · exact h.launch q bounds (some w)
    · intro v hv
      cases hv

theorem loopCopies (run : RunTo R.code R.env ms j) (lt : i < j)
    (live : (ms j).ended = none) (waits : Waiting R ms (i+1) j x.id)
    (h : Located R.code.code (ms i))
    {t : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (running : Launch.Running R.code R.env (ms i) x g fs t es ctl)
    (step : stepBy R.code R.env (ms i) x.id = some (ms (i+1)))
    {fn : SourceFn} {pi : PosInfo} {lo hi : Int}
    (role : g.point.caller = none ∨
      ∃ w, g.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (phase : g.point.phase = 2) (body : R.code.code.base.source.fn? g.point.fn = some fn)
    (site : R.code.code.isLoop g.point.fn g.point.pos = true)
    (info : posInfo fn g.point.pos = some pi)
    (binder : (ms i).store.root? (Loop.slot g (loopBinder pi.stmt g.point.pos)) = some (Loop.number lo))
    (upper : (ms i).store.root? (Loop.slot g (hiddenName "upper" g.point.pos)) = some (Loop.number hi))
    (more : lo < hi) :
    ∃ y f, (ms j).strand? x.id = some y ∧ y.frames = f :: fs ∧
      Saved (ms j).store (homeIn f.point.inside f.act) f.point.refs := by
  have row := (Loop.atHeader (b := R.code) (g := g) role (.inl phase) body site).2
  rw [ite_eq_left phase] at row
  have plain := h.straight x (List.mem_of_find?_eq_some running.lookup)
  obtain ⟨_, refs, ⟨found, store, _⟩, _, reads⟩ :=
    (Loop.guardStep running step plain row info binder upper).resolve_left (fun z => (Int.not_le.mpr more) z.1)
  let q : SourcePt := { fn := g.point.fn, pos := g.point.pos, phase := loopLaunchPhase }
  let f := {g with point := backTo g.point.inside {q with caller := some (.launch (some (lo, hi)) refs none)}}
  have saved : Saved (ms (i+1)).store (homeIn f.point.inside f.act) f.point.refs := by
    rw [store]
    exact backSaved (a := g.act) (inside := g.point.inside) (bounds := some (lo, hi)) (refs := refs) reads q
  obtain ⟨here, now⟩ := savedAtLaunch run lt live waits found (g := f) (fs := fs) rfl saved
  exact ⟨_, f, here, rfl, now⟩

/-- Even repeated occurrences of the name in the hand-back list cannot
change a sibling's private slot. -/
theorem siblingCopy {s t : Store} {w : MemberAt} {a sibling : ActId} {names : List String}
    (handed : Loop.Handed w a names s t) {n : String} (apart : sibling ≠ w.owner a n) :
    t.root? (.binding sibling n) = s.root? (.binding sibling n) := by
  apply handed.keeps
  intro k _ eq
  obtain ⟨same, rfl⟩ := Root.binding.inj eq
  exact apart same

theorem handedValue {s t : Store} {w : MemberAt} {a sibling : ActId} {names : List String}
    {v old : Held} {n : String} (handed : Loop.Handed w a (n :: names) s t)
    (read : s.root? (.binding a n) = some v) (passes : Loop.departing a v = false)
    (owner : w.owner a n ≠ a) (apart : sibling ≠ w.owner a n)
    (copy : s.root? (.binding sibling n) = some old) :
    t.root? (.binding (w.owner a n) n) = some v ∧ t.root? (.binding sibling n) = some old := by
  refine ⟨?_, (siblingCopy handed apart).trans copy⟩
  suffices ∀ {ns : List String} {u : Store}, Loop.Handed w a ns u t →
      u.root? (.binding a n) = some v → u.root? (.binding (w.owner a n) n) = some v →
      t.root? (.binding (w.owner a n) n) = some v by
    cases handed with
    | skip get dep _ =>
      cases read.symm.trans get
      rw [passes] at dep
      cases dep
    | put get _ rest =>
      cases read.symm.trans get
      exact this rest ((Store.root?_setRoot_other _ _ (by simp [Ne.symm owner])).trans read)
        (Store.root?_setRoot_self _ _ _)
  clear handed
  intro ns u path
  induction path with
  | done => exact fun _ h => h
  | skip _ _ _ ih => exact ih
  | @put k _ u _ z get _ _ ih =>
    intro original dest
    by_cases same : n = k
    · subst k
      cases original.symm.trans get
      exact ih ((Store.root?_setRoot_other _ _ (by simp [Ne.symm owner])).trans original)
        (Store.root?_setRoot_self _ _ _)
    · exact ih ((Store.root?_setRoot_other _ _ (by simp [same])).trans original)
        ((Store.root?_setRoot_other _ _ (by simp [same])).trans dest)

#print axioms loopCopies
#print axioms handedValue

end Kernel.DescribeProof.MemberStacks
