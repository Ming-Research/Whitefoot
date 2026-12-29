import Whitefoot.SiteLaunches
import Whitefoot.MemberSteps

/-! # The places a captured path selects

A formation fixes the positions of the fields and the logical offsets of
the slots. The direct subscript cell uses the offset itself. Evaluating
the path in a later store still reads each array's descriptor. In contrast,
a projection from an already selected range uses its ordered places alone.
-/

namespace Kernel.ReferenceSelection

/-- The descriptors a walk from a selected root needs in a particular store.
Their words need not retain their values. -/
def Readable (st : Store) (ds : List Place) : Prop :=
  ∀ p ∈ ds, ∃ d, descriptor st p = some d

/-- One operand step, from the places before it to those afterwards.
The last index lists the descriptors read by the site interpretation. -/
inductive Hop (v : Valuation) : Sel → StepR String → Sel → List Place → Prop
  | field (p : Place) (i : Nat) : Hop v (.one p) (.field i) (.one (p.below [i])) []
  | index (p : Place) (t : String) (i : Sym) (known : (siteRangeKind t).isSome = true) :
      Hop v (.one p) (.index t i) (.one (p.below (Layout.slotPath (v i)))) [p]
  | range (p : Place) (t : String) (l h : Sym) (known : (siteRangeKind t).isSome = true) :
      Hop v (.one p) (.range t l h)
        (.elems p.run ((offsets (v l) (v h)).map fun i => p.below (Layout.slotPath i))) [p]
  | element (b : RunBase) (ps : List Place) (t : String) (i : Sym) (p : Place)
      (known : (siteRangeKind t).isSome = true) (atIndex : ps[v i]? = some p) :
      Hop v (.elems b ps) (.index t i) (.one p) []
  | slice (b : RunBase) (ps : List Place) (t : String) (l h : Sym)
      (known : (siteRangeKind t).isSome = true) (run : b.keyed = false) :
      Hop v (.elems b ps) (.range t l h) (.elems b ((ps.drop (v l)).take (v h - v l))) []

variable {v : Valuation} {x y z : Sel} {s : StepR String} {ss ts : List (StepR String)}
  {ds es : List Place} {st : Store}

theorem Hop.kept (h : Hop v x s y ds) : isKept s = true := by
  cases h <;> simp_all [isKept, isPlain]

theorem Hop.eval (h : Hop v x s y ds) (reads : Readable st ds) :
    selStep siteCells v st x s = some y := by
  cases h with
  | field => rfl
  | index p t i _ =>
    obtain ⟨⟨n, head, cap⟩, d⟩ := reads p (by simp)
    simp only [selStep, d, Option.bind_some]
    rfl
  | range p t l u _ =>
    obtain ⟨⟨n, head, cap⟩, d⟩ := reads p (by simp)
    simp only [selStep, d, Option.map_some]
    rfl
  | element _ _ _ _ _ _ atIndex => simp [selStep, atIndex]
  | slice _ _ _ _ _ _ run => simp [selStep, run]

/-- A path can be extended at a binding, retaining the selection that
the copied part ended at. -/
inductive Walk (v : Valuation) : Sel → List (StepR String) → Sel → List Place → Prop
  | nil (x : Sel) : Walk v x [] x []
  | cons {x y z s ss ds es} (head : Hop v x s y ds) (tail : Walk v y ss z es) :
      Walk v x (s :: ss) z (ds ++ es)

theorem Walk.append (a : Walk v x ss y ds) (b : Walk v y ts z es) :
    Walk v x (ss ++ ts) z (ds ++ es) := by
  induction a with
  | nil => exact b
  | cons head _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons head (ih b)

theorem Walk.kept (a : Walk v x ss y ds) : ss.all isKept = true := by
  induction a with
  | nil => rfl
  | cons head _ ih => simp [head.kept, ih]

theorem Walk.eval (a : Walk v x ss y ds) (reads : Readable st ds) :
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st sel s) (some x) = some y := by
  induction a with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.foldl_cons, Option.bind_some, head.eval (st := st)
      (fun p hp => reads p (List.mem_append_left _ hp))]
    exact ih (fun p hp => reads p (List.mem_append_right _ hp))

variable {p : RPlace String} {act : ActId}

theorem Walk.path (a : Walk v x p.steps y ds) (root : rootSel st act p.root = some x)
    (reads : Readable st ds) : concretize siteCells v st act p = some y := by
  unfold concretize
  rw [root]
  exact a.eval reads

/-- Even when the reference is no longer valid, a later successful
selection from the same root cannot give different slots. -/
theorem Walk.identity (a : Walk v x p.steps y ds) (root : rootSel st act p.root = some x)
    (reads : Readable st ds) {later : Store} (same : rootSel later act p.root = some x)
    (success : concretize siteCells v later act p = some z) : y = z :=
  concretize_kept a.kept root same (a.path root reads) success

/-- A saved whole path determines the base of a cover. The suffix may
have acquired offsets from bindings after the header. -/
theorem header {L : Ledger} {key : String} {e : LastBound} {q : TargetPlace}
    (entry : L.headers act key = some e) (whole : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (root : rootSel st act q.place.root = some x) (walk : Walk v x q.place.steps y ds)
    (reads : Readable st ds) : headerTarget L st act key = some y := by
  simp only [headerTarget, entry, Option.bind_some, whole, numbers]
  exact walk.path root reads

theorem pathTargets {L : Ledger} {q : ResolvedPlace} (plain : q.current = none)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (root : rootSel st act q.place.root = some x) (walk : Walk v x q.place.steps y ds)
    (reads : Readable st ds) : formedTargets L st act q = some y.places := by
  simp only [formedTargets, numbers, Option.bind_some, SitePlace.loc, plain, Loc.select,
    walk.path (p := q.place) root reads, Option.map_some]

theorem coverTargets {L : Ledger} {q : ResolvedPlace} {t : CurrentTarget} (cover : q.current = some t)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (saved : headerTarget L st act (targetName t.loop t.holder) = some x)
    (walk : Walk v x t.steps y ds) (reads : Readable st ds) :
    formedTargets L st act q = some y.places := by
  simp only [formedTargets, numbers, Option.bind_some, SitePlace.loc, cover, Loc.select,
    saved, walk.eval reads, Option.map_some]

end Kernel.ReferenceSelection
