module

public import Whitefoot.Interfaces
public import Whitefoot.Realizes

/-!
# Places with their captured symbols renamed

Two members of one overlap site may name one place by one captured symbol
that has another value in each: the binder of a counted loop, or an offset
each iteration computes [PAR-2]. The judgment compares the two places under
one valuation, so each side's symbols are renamed first. What a renamed place
selects under a valuation is what the place selects under the valuation
composed with the renaming (`Loc.select_mapSyms`), and so for its bounds, its
shapes and what a call through it reaches.
-/

@[expose] public section


namespace Kernel

variable {T : Type}

/-- The step with its captured symbols renamed. -/
def StepR.mapSyms (g : Sym → Sym) : StepR T → StepR T
  | .index t i => .index t (g i)
  | .key i => .key (g i)
  | .keys i => .keys (g i)
  | .segment t i => .segment t (g i)
  | .range t lo hi => .range t (g lo) (g hi)
  | .page t k => .page t (g k)
  | s => s

def RPlace.mapSyms (g : Sym → Sym) (p : RPlace T) : RPlace T := { p with steps := p.steps.map (StepR.mapSyms g) }

def Loc.mapSyms (g : Sym → Sym) : Loc T → Loc T
  | .path p => .path (p.mapSyms g)
  | .cover a t suffix measured => .cover (a.mapSyms g) t (suffix.map (StepR.mapSyms g)) measured

/-- Renaming no symbol changes no location. -/
theorem Loc.mapSyms_id (l : Loc T) : l.mapSyms id = l := by
  have each : (StepR.mapSyms id : StepR T → StepR T) = id := by
    funext s
    cases s <;> rfl
  cases l with
  | path p => simp only [mapSyms, RPlace.mapSyms, each, List.map_id]
  | cover a t suffix measured => simp only [mapSyms, RPlace.mapSyms, each, List.map_id]

theorem stepsDuringCall_mapSyms (g : Sym → Sym) :
    ∀ ss : List (StepR T), stepsDuringCall (ss.map (StepR.mapSyms g)) = (stepsDuringCall ss).map (StepR.mapSyms g)
  | [] => rfl
  | [s] => by cases s <;> rfl
  | s :: t :: ss => by
    show s.mapSyms g :: stepsDuringCall ((t :: ss).map (StepR.mapSyms g)) = _
    rw [stepsDuringCall_mapSyms g (t :: ss)]
    rfl

theorem Loc.duringCall_mapSyms (g : Sym → Sym) (l : Loc T) : (l.mapSyms g).duringCall = l.duringCall.mapSyms g := by
  cases l with
  | path p => simp only [mapSyms, duringCall, RPlace.mapSyms, RPlace.duringCall, stepsDuringCall_mapSyms]
  | cover a t suffix measured => simp only [mapSyms, duringCall, stepsDuringCall_mapSyms]

variable {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}

theorem selStep_mapSyms (g : Sym → Sym) (sel : Sel) (s : StepR T) :
    selStep tc val st sel (s.mapSyms g) = selStep tc (val ∘ g) st sel s := by
  cases s <;> cases sel <;> rfl

theorem stepBound_mapSyms (g : Sym → Sym) (sel : Sel) (s : StepR T) :
    sel.stepBound tc val st (s.mapSyms g) = sel.stepBound tc (val ∘ g) st s := by
  cases s <;> cases sel <;> rfl

theorem stepShaped_mapSyms (g : Sym → Sym) (sel : Sel) (s : StepR T) :
    sel.stepShaped tc val st (s.mapSyms g) = sel.stepShaped tc (val ∘ g) st s := by
  cases s <;> cases sel <;> rfl

private theorem foldl_mapSyms (g : Sym → Sym) :
    ∀ (ss : List (StepR T)) (acc : Option Sel),
      (ss.map (StepR.mapSyms g)).foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) acc =
        ss.foldl (fun acc s => acc.bind fun sel => selStep tc (val ∘ g) st sel s) acc
  | [], _ => rfl
  | s :: ss, acc => by
    simp only [List.map_cons, List.foldl_cons, selStep_mapSyms]
    exact foldl_mapSyms g ss _

theorem concretize_mapSyms (g : Sym → Sym) (p : RPlace T) :
    concretize tc val st act (p.mapSyms g) = concretize tc (val ∘ g) st act p :=
  foldl_mapSyms g p.steps _

theorem RPlace.take_mapSyms (g : Sym → Sym) (p : RPlace T) (n : Nat) :
    (p.mapSyms g).take n = (p.take n).mapSyms g := by
  simp only [RPlace.take, RPlace.mapSyms, List.map_take]

private theorem lenOf_mapSyms (g : Sym → Sym) (p : RPlace T) :
    lenOf tc val st act (p.mapSyms g) = lenOf tc (val ∘ g) st act p := by
  simp only [lenOf, concretize_mapSyms]

theorem boundsHold_mapSyms (g : Sym → Sym) (p : RPlace T) :
    boundsHold tc val st act (p.mapSyms g) = boundsHold tc (val ∘ g) st act p := by
  have each : ∀ n : Nat, (match (p.mapSyms g).steps[n]? with
      | some (.index _ i) | some (.segment _ i) => (Query.ltLen i ((p.mapSyms g).take n)).holds tc val st act
      | some (.range _ _ hi) => (Query.leLen hi ((p.mapSyms g).take n)).holds tc val st act
      | some (.page t i) => (Query.ltPageCount t i ((p.mapSyms g).take n)).holds tc val st act
      | _ => true) =
      (match p.steps[n]? with
      | some (.index _ i) | some (.segment _ i) => (Query.ltLen i (p.take n)).holds tc (val ∘ g) st act
      | some (.range _ _ hi) => (Query.leLen hi (p.take n)).holds tc (val ∘ g) st act
      | some (.page t i) => (Query.ltPageCount t i (p.take n)).holds tc (val ∘ g) st act
      | _ => true) := by
    intro n
    have step : (p.mapSyms g).steps[n]? = (p.steps[n]?).map (StepR.mapSyms g) := List.getElem?_map
    rw [step, RPlace.take_mapSyms]
    cases p.steps[n]? with
    | none => rfl
    | some s =>
      cases s <;>
        first
        | rfl
        | (simp only [Option.map_some, StepR.mapSyms, Query.holds, lenOf_mapSyms, concretize_mapSyms, Function.comp_apply]; done)
        | (simp only [Option.map_some, StepR.mapSyms, Query.holds, lenOf_mapSyms, concretize_mapSyms, Function.comp_apply]; rfl)
  have length : (p.mapSyms g).steps.length = p.steps.length := List.length_map _
  unfold boundsHold boundedIn
  rw [length]
  exact congrArg (List.range p.steps.length).all (funext each)

theorem shapedAlong_mapSyms (g : Sym → Sym) (p : RPlace T) :
    shapedAlong tc val st act (p.mapSyms g) = shapedAlong tc (val ∘ g) st act p := by
  have length : (p.mapSyms g).steps.length = p.steps.length := List.length_map _
  unfold shapedAlong
  rw [length]
  refine congrArg (List.range p.steps.length).all (funext fun n => ?_)
  have step : (p.mapSyms g).steps[n]? = (p.steps[n]?).map (StepR.mapSyms g) := List.getElem?_map
  rw [step, RPlace.take_mapSyms, concretize_mapSyms]
  cases p.steps[n]? with
  | none => rfl
  | some s => simp only [Option.map_some, stepShaped_mapSyms]

variable [DecidableEq T]

theorem Loc.select_mapSyms (g : Sym → Sym) (targets : Nat × String → Option Sel) (l : Loc T) :
    (l.mapSyms g).select tc val st act targets = l.select tc (val ∘ g) st act targets := by
  cases l with
  | path p => exact concretize_mapSyms g p
  | cover a t suffix measured => exact foldl_mapSyms g suffix _

theorem stepsHeld_mapSyms (g : Sym → Sym) :
    ∀ (ss : List (StepR T)) (sel : Sel),
      stepsHeld tc val st sel (ss.map (StepR.mapSyms g)) = stepsHeld tc (val ∘ g) st sel ss
  | [], _ => rfl
  | s :: ss, sel => by
    simp only [List.map_cons, stepsHeld, stepBound_mapSyms, stepShaped_mapSyms, selStep_mapSyms]
    cases selStep tc (val ∘ g) st sel s with
    | none => rfl
    | some x => simp only [stepsHeld_mapSyms g ss x]

private theorem contains_deref (g : Sym → Sym) :
    ∀ ss : List (StepR T), (ss.map (StepR.mapSyms g)).contains .deref = ss.contains .deref
  | [] => rfl
  | s :: ss => by
    have same : (StepR.deref == s.mapSyms g) = (StepR.deref == s) := by
      cases s <;> first | rfl | simp [StepR.mapSyms]
    simp only [List.map_cons, List.contains_cons, same, contains_deref g ss]

theorem RPlace.heldAt_mapSyms (g : Sym → Sym) (p : RPlace T) :
    (p.mapSyms g).heldAt tc val st act = p.heldAt tc (val ∘ g) st act := by
  have deref : (p.mapSyms g).hasDeref = p.hasDeref := contains_deref g p.steps
  simp only [RPlace.heldAt, deref, boundsHold_mapSyms, shapedAlong_mapSyms]

theorem Loc.heldAt_mapSyms (g : Sym → Sym) (targets : Nat × String → Option Sel) (l : Loc T) :
    (l.mapSyms g).heldAt tc val st act targets = l.heldAt tc (val ∘ g) st act targets := by
  cases l with
  | path p => exact RPlace.heldAt_mapSyms g p
  | cover a t suffix measured =>
    simp only [mapSyms, heldAt, RPlace.heldAt_mapSyms, contains_deref, stepsHeld_mapSyms]

theorem Loc.targetHeld_mapSyms (g : Sym → Sym) (targets : Nat × String → Option Sel) (l : Loc T) :
    (l.mapSyms g).targetHeld tc val st act targets = l.targetHeld tc (val ∘ g) st act targets := by
  cases l with
  | path p => rfl
  | cover a t suffix measured =>
    have same : concretizesB tc val st act (.cover (a.mapSyms g) t [] measured) =
        concretizesB tc (val ∘ g) st act (.cover a t [] measured) := by
      funext q
      simp only [concretizesB, concretize_mapSyms]
    have cover : ∀ ts base, locSelects tc val st act (.cover (a.mapSyms g) t [] measured) ts base =
        locSelects tc (val ∘ g) st act (.cover a t [] measured) ts base := by
      intro ts base
      simp only [locSelects, same, concretize_mapSyms]
    simp only [mapSyms, targetHeld, cover]

end Kernel
