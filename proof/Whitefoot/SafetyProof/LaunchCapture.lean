import Whitefoot.SafetyProof.LaunchInputs

namespace Kernel.MemberEntry
open CallProof

variable {Ty : Type}

/-- Recover the value captured by a source binding, including the
selection's own base when there are no element addresses to compare.
A summarized location supplies only the cover checked by locHolds. -/
theorem capturedValue {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId}
    {b : RefCapture Ty} {ts : List Place} {v : Held}
    (targets : v.targets = some ts) (matched : b.matchesRecord tc val s act ts v.support = true) :
    ∃ now sel reads, b.formed = some (now,sel,reads) ∧ v = sel.capture b.selectors ∧
      ∃ l ∈ b.targets, locHolds tc val (formationStore s now act l.known.root) act l ts v.base = true := by
  cases eq : b.formed with
  | none => simp [RefCapture.matchesRecord, eq] at matched
  | some data =>
    obtain ⟨now, sel, reads⟩ := data
    simp only [RefCapture.matchesRecord, eq] at matched
    obtain ⟨both, same⟩ := Bool.and_eq_true_iff.mp matched
    obtain ⟨held, keys⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨now, sel, reads, rfl, ?_, List.any_eq_true.mp held⟩
    clear held
    cases v <;> cases sel <;>
      simp [Held.targets, Held.support, Held.base, Held.selectors, Sel.capture] at targets keys same ⊢ <;>
      grind

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- A consumer with the original row comparison can read the selected
capture without re-evaluating offsets in the child. The trace index is
inside that row, on the same history as the preparation. -/
theorem installedCapture [DecidableEq Ty]
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (prep : Preparation code env ms j st g)
    {x : String} {v : Held} {c : Ctx Ty} {a : AState Ty} {place : RPlace Ty}
    {root : Root} {i : Nat} {ts : List Place} (origin : Origin (ms j) x v c a place root i ts)
    {prior rest : List (String × Held)} (saved : g.point.refs = prior ++ (x,v)::rest)
    (last : x ∉ rest.map Prod.fst)
    {n : Nat} {parent : Strand SourcePt} {frame : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (earlier : n < j) (here : (ms n).strand? parent.id = some parent)
    (frames : parent.frames = frame :: fs)
    (edge : stepBy code env (ms n) parent.id = some (ms (n+1)))
    (row : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n).store [] =
      .ok store events ctl)
    {ctx : Ctx Ty} {val : Valuation} {input : AState Ty} {evs : List (Ev Ty)}
    {begun : Root → List Place → RefSupport → Bool}
    (matched : matchRefRecords ctx.tc val (ms n).store frame.act begun
      (nodeCaptures ctx val frame.act
        (Row.storeBefore parent.reach frame.point (Code.rowAt code frame.point frame.act) (ms n).store)
        input evs) events = true)
    (record : events[i - (ms n).trace.size]? = some (.refBind root ts v.support))
    (after : (ms n).trace.size ≤ i) (source : begun root ts v.support = false) :
    (n < j ∧ (ms n).strand? parent.id = some parent ∧ parent.frames = frame :: fs ∧
      stepBy code env (ms n) parent.id = some (ms (n+1)) ∧
      execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n).store [] =
        .ok store events ctl ∧ (ms n).trace.size ≤ i) ∧
    ∃ b ∈ nodeCaptures ctx val frame.act
        (Row.storeBefore parent.reach frame.point (Code.rowAt code frame.point frame.act) (ms n).store)
        input evs,
      root = .binding frame.act b.name ∧
      ∃ now sel reads, b.formed = some (now,sel,reads) ∧ v = sel.capture b.selectors ∧
        (ms (j+1)).store.root? (.binding (y,0) x) = some (sel.capture b.selectors) ∧
        Selected root ts v.support i (ms (j+1)).trace ∧
        ∃ d, Selected (.binding (y,0) x) ts v.support d (ms (j+1)).trace := by
  refine ⟨⟨earlier, here, frames, edge, row, after⟩, ?_⟩
  have emitted := List.mem_of_getElem? record
  rcases matchRefRecords_origin matched emitted with ⟨b, atCapture, eq, found⟩ | atomic
  · obtain ⟨now, sel, reads, formedAt, value, _⟩ := capturedValue origin.targets found
    obtain ⟨_, old, installed, binding⟩ := savedSelection L prep origin saved last
    exact ⟨b, atCapture, eq, now, sel, reads, formedAt, value,
      installed.trans (congrArg some value), old, binding⟩
  · rw [source] at atomic
    contradiction


end Kernel.MemberEntry

namespace Kernel.MemberEntry
variable {Ty : Type} [DecidableEq Ty]

/-- At a resolved window action keep the correspondence of the window
and selection separately. An empty list alone cannot identify the base.
The caller supplies the comparison for the particular substituted row. -/
theorem rangeAtWindow {c : Ctx Ty} {a : AState Ty} {x : RPlace Ty} {w : Ty}
    {xl l : Loc Ty} {h : Holder Ty} {change : WindowChange}
    {root : Root} {i : Nat} {t : History} {base : RunBase} {ts keys : List Place}
    {s : Store} {act : ActId} {val : Valuation}
    (path : Trail root ts ⟨some base,keys⟩ i h t a)
    (resolved : xl ∈ resolve a x) (selected : l ∈ h.targets)
    (window : locHolds c.tc val s act xl [base.toPlace] none = true)
    (range : locHolds c.tc val s act l ts (some base) = true)
    (covers : locHolds c.tc val s act xl [base.toPlace] none = true →
      locHolds c.tc val s act l ts (some base) = true → intoWindow c w xl l = true)
    (ok : h.invalid = none)
    (mem : h ∈ (endWindowRefs c a x w (callKeeps c a change)).holders) :
    Selected root ts ⟨some base,keys⟩ i t ∧
    (change = .removes → c.body.rowCalls.contains c.node = false) ∧
    windowBounds a xl l ≠ [] ∧ ∀ q ∈ windowBounds a xl l, c.after q = true := by
  have inside := covers window range
  refine ⟨(Trail.window c x w change path).selection ok mem, ?_,
    postBounds ok mem resolved selected inside⟩
  rintro rfl
  exact Bool.eq_false_iff.mpr fun direct => directRemoval c a x w xl l h direct resolved inside selected ok mem

#print axioms capturedValue
#print axioms installedCapture
#print axioms rangeAtWindow

end Kernel.MemberEntry
