import Fixtures.MemberCopies
import Fixtures.PendingRealizes
import Whitefoot.CallProof.MixedArguments

/-! # Two iterations' uses of an array their function declares [PAR-1, OWN-7]

`main` of `MemberCopies.mixed` declares an array, and each iteration of a loop
passes one element of it to a call. No parameter leads to the array, so the
iterations' uses of it are compared by the name of the binding: `compared` finds
both uses in what the loop's members declare, with the index each member had,
and shows that the array is of neither member's own. Here the two uses are taken
to the launch by `external_touch`, whatever frames below the members make them,
and the judge's answers there keep the write of one off the element the other
has still to use. -/

namespace MemberProbe.CopyCases.Exterior

open Kernel DerivedSites CallProof
open scoped MemberProbe.CopyCases.Pending

attribute [local instance] SourceNaming.naming
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-- The overlap a function that states no row judges, over the site's cells. -/
def rowless : OverlapAt String where
  tc := siteCells
  pr _ := false
  resolve := StepwisePaths.exactly Pending.placed
  opened := []

/-- The element of the array at the first or the second of two indices. -/
def side (n : Nat) : Loc String := .path ⟨.binding binder, [.index arrayCell (.at n)]⟩

theorem uncovered {w : Bool} {c : CodePath} : (w, c) ∉ comparedCovers (Boundary.outside : Boundary String Unit) :=
  fun h => absurd (show _ ∈ ([] : List (Bool × CodePath)) from h) List.not_mem_nil

theorem grounded {i j : Nat} {ans : Query String → Bool} (A : Answers i j ans) {entry now : Store} {act : ActId}
    (held : heldWellFormed now act = true) :
    Grounded rowless (joinSides (fun _ => i) (fun _ => j)) entry now act (side 0) (side 1) := by
  have covers : CoversApart (fun _ => True) (Boundary.outside : Boundary String Unit) rowless
      (joinSides (fun _ => i) (fun _ => j)) now act := by
    refine ⟨?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
    · rintro _ _ _ _ _ _ _ _ ⟨_, h, _⟩
      exact (uncovered h).elim
    · rintro _ _ _ _ _ _ _ _ ⟨_, h, _⟩
      exact (uncovered h).elim
  refine grounded_answers covers (fun _ _ _ _ h _ _ => (uncovered h).elim)
    (fun _ _ _ _ h _ _ _ => absurd (show false = true from h) Bool.false_ne_true)
    (fun _ _ _ _ _ _ one _ _ _ _ => absurd one List.not_mem_nil) siteCells_lawful held
    (fun x plain yes => A.holds x plain yes _ _ _) (fun x y yes => ?_) A.judged (fun _ _ _ _ => ⟨trivial, trivial⟩)
  rw [A.rowless x y] at yes
  cases yes

/-- A write one member's frame makes of its element and a use another's has yet
to make of its own do not meet, though neither names a parameter. `h` launched
both members, and in each frame the array's name stands for the binding it
stands for in `h`. The use need not select anything beyond the array itself. -/
theorem external_apart {i j : Nat} {ans : Query String → Bool} (A : Answers i j ans) {fr fr' h : Frame SourcePt}
    {now later later' before : Store} {w : Place} {tg : Nat × String → Option Sel}
    (home : h.home binder = fr.home binder) (home' : h.home binder = fr'.home binder)
    (array : ∀ s : Store, s = now ∨ s = later ∨ s = later' ∨ s = before →
      s.holdsReference (.binding (h.home binder) binder) = false)
    (held : heldWellFormed (h.recalled before now) h.act = true) (plain : w.root.isFrozen = false)
    (write : LocTouches true siteCells (fun _ => i) (fr.recalled later now) fr.act (fr.seenTargets tg)
      (.path arrayPath) (w.renamed fr.rooted))
    (use_ : LocTouches false siteCells (fun _ => j) (fr'.recalled later' now) fr'.act (fr'.seenTargets tg)
      (.path arrayPath) (w.renamed fr'.rooted)) : False := by
  have one := external_touch (u := joinSides (fun _ => i) (fun _ => j)) (tg' := tg) (loc' := side 0) (before := before)
    home (fun s hs => array s (by rcases hs with h | h | h <;> simp [h])) rfl
    (show (Loc.path arrayPath).ReadsAs (fun _ => i) (joinSides (fun _ => i) (fun _ => j)) tg tg (side 0) from ⟨rfl, rfl, rfl⟩) write
  have two := external_touch (u := joinSides (fun _ => i) (fun _ => j)) (tg' := tg) (loc' := side 1) (before := before)
    home' (fun s hs => array s (by rcases hs with h | h | h <;> simp [h])) rfl
    (show (Loc.path arrayPath).ReadsAs (fun _ => j) (joinSides (fun _ => i) (fun _ => j)) tg tg (side 1) from ⟨rfl, rfl, rfl⟩) use_
  exact touches_apart (o := rowless) (entry := before) ((h.rooted_isFrozen w.root).trans plain) one two (grounded A held)

/-- At the loop's launch of an execution of `mixed`: the array was there before
either iteration, neither iteration began its owner, and what one iteration's
frames write of it is apart from what the other's have still to use. -/
theorem iterations_apart {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {xs : List (SourcePt × List (String × Held))} {cs : List Cell} {next : SourcePt} {y z : StrandId} {k l : MemberKey}
    (run : RunTo code taking.unordered ms p)
    (L : MemberLaunch code taking.unordered ms p j st g xs cs next y k)
    (B : MemberLaunch code taking.unordered ms p j st g xs cs next z l)
    (ok : across (ms (j + 1)) g y z k.index l.index = true) :
    FrameStep.Allocated (ms j) ([], 0) ∧
    (¬ BegunFrom code taking.unordered ms p (y, 0) ([], 0)) ∧
    (¬ BegunFrom code taking.unordered ms p (z, 0) ([], 0)) ∧
    ∀ {fr fr' : Frame SourcePt} {now later later' : Store} {w : Place} {tg : Nat × String → Option Sel},
      g.home binder = fr.home binder → g.home binder = fr'.home binder →
      (∀ s : Store, s = now ∨ s = later ∨ s = later' ∨ s = (ms j).store →
        s.holdsReference (.binding (g.home binder) binder) = false) →
      heldWellFormed (g.recalled (ms j).store now) g.act = true → w.root.isFrozen = false →
      LocTouches true siteCells (fun _ => k.index) (fr.recalled later now) fr.act (fr.seenTargets tg)
        (.path arrayPath) (w.renamed fr.rooted) →
      LocTouches false siteCells (fun _ => l.index) (fr'.recalled later' now) fr'.act (fr'.seenTargets tg)
        (.path arrayPath) (w.renamed fr'.rooted) → False := by
  obtain ⟨old, not_, not', _, _, _, _, _, _, _, _, A⟩ := compared run L B ok
  exact ⟨old, not_, not', fun home home' array held plain write use_ =>
    external_apart A home home' array held plain write use_⟩

/-- Of one index there is no such answer: the element is one. -/
theorem same_index {i : Nat} {ans : Query String → Bool} (truth : ans (.ne (.at 0) (.at 1)) = true) : ¬ Answers i i ans :=
  fun A => absurd (A.holds _ rfl truth siteCells {} ([], 0)) (by simp [Query.holds, joinSides])

#print axioms iterations_apart

end MemberProbe.CopyCases.Exterior
