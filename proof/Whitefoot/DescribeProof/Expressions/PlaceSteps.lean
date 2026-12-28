import Whitefoot.DescribeProof.Expressions.TargetReads
import Whitefoot.DescribeProof.RootTypes.Selected
import Whitefoot.StatePlaces

/-!
# The part a place's steps lead to (part L8, #2200)

A row finds the parts of a place by its parameters (`TakesPart`, `RowLeads`), and an
act by the type of its base (`walkPath`). In a value of the base's type both lead
to one part (`walk_of_row`), where the setting takes each step as the rows do
(`StepsSelect`) and two facts about the value hold (`StepsHold`): each offset is
below the length of what it selects in [OP-4], and each payload step names the
variant the enum has [REF-1]. Neither follows from the part being there. A window
has slots past its length, and two variants can have a payload field at one place.
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Writes DescribeProof.ReferencesSelect

variable {σ : StateSetting} {prm : RowParams} {src : Source} {idx : String → Option Int}

/-! ## The parts a row steps to -/

/-- The row takes the place's step `s`, which the acts write as `step`, from the value
`w` to its part at `p`. A subscript finds its slot by the words the value stores. -/
def TakesPart (prm : RowParams) (src : Source) (idx : String → Option Int) (w : Owned) (s : Tree) : SStep → Path → Prop
  | .field f, p => ∃ o t i, s.kids = [.leaf o, .leaf t] ∧ wildStep s = some (.field f) ∧ prm.step src s = some i ∧ p = [i]
  | .payload v f, p => ∃ o t o' t' i, s.kids = [.leaf o, .leaf t, .leaf o', .leaf t'] ∧
      wildStep s = some (.payload v f) ∧ prm.step src s = some i ∧ p = [i]
  | .index x, p => ∃ o pr ks more sub, ∃ z h c : Int, s.kids = .leaf o :: .node pr ks :: more ∧
      wildStep s = some (.index "*") ∧ hasNode s.kids "range_tail" = false ∧ prm.subscript src s = some sub ∧
      idx x = some z ∧
      (sub.reads = true → w.at? [Layout.head] = some (.int 64 false h) ∧ w.at? [Layout.cap] = some (.int 64 false c)) ∧
      (sub.reads = false → h = 0 ∧ c = 0) ∧ p = Layout.slotPath (sub.slot h.toNat c.toNat z.toNat)

/-- The row takes the steps of a place, the acts' `path`, from the value `w` to its part
at `q`. -/
def RowLeads (prm : RowParams) (src : Source) (idx : String → Option Int) : Owned → List Tree → SPath → Path → Prop
  | _, [], path, q => path = [] ∧ q = []
  | w, s :: rest, path, q => ∃ step tail p more, path = step :: tail ∧ q = p ++ more ∧ TakesPart prm src idx w s step p ∧
      ∀ c, w.at? p = some c → RowLeads prm src idx c rest tail more

/-! ## What the value has to be -/

/-- What acceptance settles of a step from a value of the type `ty`: a subscript is an
offset below the value's length, and a payload step names the variant the value has. -/
def StepHolds (σ : StateSetting) (idx : String → Option Int) (w : Owned) (ty : σ.Ty) : SStep → Prop
  | .field _ => True
  | .payload v _ => ∃ vs, σ.variants ty = some vs ∧ w.tag?.isSome = true ∧ indexIn v vs = w.tag?
  | .index x => ∀ z, idx x = some z → 0 ≤ z ∧ ∀ n, σ.measure ty "len" w = some n → z < n

/-- The same of each step of a path, from the value the steps before it lead to. -/
def StepsHold (σ : StateSetting) (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (path : SPath) : Prop :=
  ∀ front s tail, path = front ++ s :: tail → ∀ q t c, walkPath σ idx w ty front = some (q, t) → w.at? q = some c →
    StepHolds σ idx c t s

theorem StepsHold.first {w : Owned} {ty : σ.Ty} {s : SStep} {tail : SPath} (h : StepsHold σ idx w ty (s :: tail)) :
    StepHolds σ idx w ty s :=
  h [] s tail rfl [] ty w (by simp only [walkPath]) (at_nil w)

theorem StepsHold.rest {w c : Owned} {ty el : σ.Ty} {s : SStep} {tail : SPath} {p : Path}
    (h : StepsHold σ idx w ty (s :: tail)) (one : walkPath σ idx w ty [s] = some (p, el)) (at_ : w.at? p = some c) :
    StepsHold σ idx c el tail := by
  intro front t rest split q u d walk there
  refine h (s :: front) t rest (by rw [split]; rfl) (p ++ q) u d (walk_join one at_ walk) ?_
  rw [rel_at?_append, at_, Option.bind_some]
  exact there

/-! ## One step -/

theorem walk_one {w c : Owned} {ty el : σ.Ty} {s : SStep} {o : ObservationStep} {p : Path}
    (at_ : Writes.stepAt idx s = some o) (part : ObservationStep.part σ w ty o = some (p, el)) (there : w.at? p = some c) :
    walkPath σ idx w ty [s] = some (p, el) := by
  rw [walk_cons, at_, Option.bind_some, part, Option.bind_some]
  simp only [there, walkPath, Option.map_some, List.append_nil]

/-- The setting takes a step the row takes to the same part, of the type the rest of the
place's steps are read at. A name the rows read as a measure is no field of the type, so
no path leads on by it. -/
theorem row_step {w : Owned} {ty : σ.Ty}
    {s : Tree} {rest : List Tree} {step : SStep} {p : Path} (typed : σ.typed w ty = true)
    (selects : StepsSelect prm src σ ty (s :: rest)) (row : TakesPart prm src idx w s step p)
    (leads : (pathTy σ ty [step]).isSome = true) (holds : StepHolds σ idx w ty step) :
    ∃ o el, Writes.stepAt idx step = some o ∧ ObservationStep.part σ w ty o = some (p, el) ∧ StepsSelect prm src σ el rest := by
  have after : ∀ el wild, wildStep s = some wild → hasNode s.kids "range_tail" = false → pageStep σ ty s = false →
      pathTy σ ty [wild] = some el → StepsSelect prm src σ el rest := by
    intro el wild is plain unpaged leads
    cases rest with
    | nil => rw [StepsSelect]; trivial
    | cons r rs =>
      rw [stepsSelect_cons unpaged] at selects
      obtain ⟨u, type, next⟩ := selects.2.2 plain (List.cons_ne_nil _ _) wild is
      rw [leads] at type
      cases type
      exact next
  cases step with
  | field f =>
    obtain ⟨o, t, i, kids, wild, stepped, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      cases paged : pageStep σ ty s with
      | false => rfl
      | true =>
        rw [StepsSelect, ite_eq_left paged] at selects
        rw [selects.2.1] at stepped
        cases stepped
    have here := selects
    rw [stepsSelect_cons unpaged] at here
    have here := here.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have name : t.text = f := by
      unfold wildStep at wild
      rw [kids] at wild
      dsimp only at wild
      split at wild
      · cases wild
        rfl
      · cases wild
    have none_ : (if rest.isEmpty = true then prm.measure src s else none) = none := by
      split
      · next last =>
        cases how : prm.measure src s with
        | none => rfl
        | some how_ =>
          rw [ite_eq_left last, how] at here
          have no : σ.field ty t.text = none := here.1
          rw [name] at no
          simp [pathTy, no] at leads
      · rfl
    rw [none_] at here
    obtain ⟨⟨j, el⟩, field, same⟩ := Option.map_eq_some_iff.1 (here i stepped)
    cases same
    rw [name] at field
    refine ⟨.field f, el, rfl, ?_, after el _ wild (by rw [kids]; rfl) unpaged ?_⟩
    · show (σ.field ty f).map _ = _
      rw [field]
      rfl
    · simp only [pathTy, field, Option.bind_some]
  | payload v f =>
    obtain ⟨o, t, o', t', i, kids, wild, stepped, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      unfold pageStep
      rw [wild]
      rfl
    have here := selects
    rw [stepsSelect_cons unpaged] at here
    have here := here.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have name : t.text = v ∧ t'.text = f := by
      unfold wildStep at wild
      rw [kids] at wild
      dsimp only at wild
      split at wild
      · cases wild
        exact ⟨rfl, rfl⟩
      · cases wild
    obtain ⟨⟨j, el⟩, field, same⟩ := Option.map_eq_some_iff.1 (here i stepped)
    cases same
    rw [name.1, name.2] at field
    obtain ⟨vs, listed, tagged, is_⟩ := holds
    refine ⟨.payload v f, el, rfl, ?_, after el _ wild (by rw [kids]; rfl) unpaged ?_⟩
    · simp only [ObservationStep.part, listed, field]
      rw [ite_eq_left (by rw [tagged, is_]; simp)]
    · simp only [pathTy, field, Option.bind_some]
  | index x =>
    obtain ⟨o, pr, ks, more, sub, z, h, c, kids, wild, plain, cell, offset, reads, unread, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      unfold pageStep
      rw [wild]
      rfl
    have here := selects
    rw [stepsSelect_cons unpaged] at here
    have here := here.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have here := here sub cell
    rw [plain] at here
    simp only [Bool.false_eq_true, ↓reduceIte] at here
    obtain ⟨n, h', c', long, stored, fixed, slots⟩ := here w typed
    have same : h' = h.toNat ∧ c' = c.toNat := by
      cases kind : sub.reads with
      | true =>
        obtain ⟨a, b⟩ := stored kind
        obtain ⟨a', b'⟩ := reads kind
        rw [a] at a'
        rw [b] at b'
        simp only [Option.some.injEq, Owned.int.injEq, true_and] at a' b'
        exact ⟨by omega, by omega⟩
      | false =>
        obtain ⟨rfl, rfl⟩ := fixed kind
        obtain ⟨rfl, rfl⟩ := unread kind
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨start, below⟩ := holds z offset
    obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le start
    rw [Int.toNat_natCast]
    have below : z < n := by
      have := below n long
      omega
    obtain ⟨k, slot, path⟩ := slots z below
    cases element : σ.element ty with
    | none =>
      simp [pathTy, element] at leads
    | some el =>
      refine ⟨.index z, el, ?_, ?_, after el _ wild plain unpaged ?_⟩
      · simp [Writes.stepAt, offset]
      · simp only [ObservationStep.part, element, slot]
        rw [path]
      · simp only [pathTy, element, Option.bind_some]

/-- A step the row takes leads to a type: a name the rows read as a measure is no step to
them (`measured`), and a subscript below the length selects a slot, which only a type with
elements has (`slotted`). -/
theorem step_leads (measured : ∀ s how, prm.measure src s = some how → prm.step src s = none)
    (slotted : ∀ (ty : σ.Ty) (w : Owned) (z : Int) (k : Nat), σ.slot ty w z = some k → (σ.element ty).isSome = true)
    {w : Owned} {ty : σ.Ty} {s : Tree} {rest : List Tree} {step : SStep} {p : Path} (typed : σ.typed w ty = true)
    (selects : StepsSelect prm src σ ty (s :: rest)) (row : TakesPart prm src idx w s step p)
    (holds : StepHolds σ idx w ty step) : (pathTy σ ty [step]).isSome = true := by
  cases step with
  | field f =>
    obtain ⟨_, t, i, kids, wild, stepped, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      cases paged : pageStep σ ty s with
      | false => rfl
      | true =>
        rw [StepsSelect, ite_eq_left paged] at selects
        rw [selects.2.1] at stepped
        cases stepped
    rw [stepsSelect_cons unpaged] at selects
    have here := selects.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have name : t.text = f := by
      unfold wildStep at wild
      rw [kids] at wild
      dsimp only at wild
      split at wild
      · cases wild
        rfl
      · cases wild
    have none_ : (if rest.isEmpty = true then prm.measure src s else none) = none := by
      split
      · cases how : prm.measure src s with
        | none => rfl
        | some how_ =>
          rw [measured s how_ how] at stepped
          cases stepped
      · rfl
    rw [none_] at here
    obtain ⟨⟨j, el⟩, field, _⟩ := Option.map_eq_some_iff.1 (here i stepped)
    rw [name] at field
    simp only [pathTy, field, Option.bind_some, Option.isSome_some]
  | payload v f =>
    obtain ⟨o, t, o', t', i, kids, wild, stepped, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      unfold pageStep
      rw [wild]
      rfl
    rw [stepsSelect_cons unpaged] at selects
    have here := selects.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have name : t.text = v ∧ t'.text = f := by
      unfold wildStep at wild
      rw [kids] at wild
      dsimp only at wild
      split at wild
      · cases wild
        exact ⟨rfl, rfl⟩
      · cases wild
    obtain ⟨⟨j, el⟩, field, _⟩ := Option.map_eq_some_iff.1 (here i stepped)
    rw [name.1, name.2] at field
    simp only [pathTy, field, Option.bind_some, Option.isSome_some]
  | index x =>
    obtain ⟨_, _, _, _, sub, z, _, _, kids, wild, plain, cell, offset, _, _, rfl⟩ := row
    have unpaged : pageStep σ ty s = false := by
      unfold pageStep
      rw [wild]
      rfl
    rw [stepsSelect_cons unpaged] at selects
    have here := selects.1
    unfold StepSelects at here
    rw [kids] at here
    dsimp only at here
    have here := here sub cell
    rw [plain] at here
    simp only [Bool.false_eq_true, ↓reduceIte] at here
    obtain ⟨n, _, _, long, _, _, slots⟩ := here w typed
    obtain ⟨start, below⟩ := holds z offset
    obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le start
    have below : z < n := by
      have := below n long
      omega
    obtain ⟨k, slot, _⟩ := slots z below
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 (slotted ty w z k slot)
    simp only [pathTy, element, Option.bind_some, Option.isSome_some]

/-! ## A path -/

/-- A row and an act take a place's steps from a typed value to one part, which has a
value of the type the path leads to. The place may go on by the steps `on`. -/
theorem walk_of_row (laws : StateLaws σ) {on : List Tree} :
    ∀ (steps : List Tree) {w : Owned} {ty : σ.Ty} {path : SPath} {q : Path}, σ.typed w ty = true →
      StepsSelect prm src σ ty (steps ++ on) → RowLeads prm src idx w steps path q → (pathTy σ ty path).isSome = true →
      StepsHold σ idx w ty path →
      ∃ t c, walkPath σ idx w ty path = some (q, t) ∧ w.at? q = some c ∧ σ.typed c t = true
  | [], w, ty, path, q, typed, _, row, _, _ => by
    obtain ⟨rfl, rfl⟩ := row
    exact ⟨ty, w, by simp only [walkPath], at_nil w, typed⟩
  | s :: rest, w, ty, path, q, typed, selects, row, leads, holds => by
    obtain ⟨step, tail, p, more, rfl, rfl, one, row⟩ := row
    obtain ⟨u, first, leads⟩ : ∃ u, pathTy σ ty [step] = some u ∧ (pathTy σ u tail).isSome = true := by
      cases step with
      | field f =>
        simp only [pathTy] at leads ⊢
        cases field : σ.field ty f with
        | none => simp [field] at leads
        | some e => exact ⟨e.2, by simp, by simpa [field] using leads⟩
      | payload v f =>
        simp only [pathTy] at leads ⊢
        cases field : σ.payloadField ty v f with
        | none => simp [field] at leads
        | some e => exact ⟨e.2, by simp, by simpa [field] using leads⟩
      | index x =>
        simp only [pathTy] at leads ⊢
        cases element : σ.element ty with
        | none => simp [element] at leads
        | some e => exact ⟨e, by simp, by simpa [element] using leads⟩
    obtain ⟨o, el, at_, part, next⟩ := row_step typed selects one (by rw [first]; rfl) holds.first
    obtain ⟨c, there⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w o p typed part)
    have walk := walk_one at_ part there
    have same := walk_type walk
    rw [first] at same
    cases same
    have typed' := laws.parts idx w ty [step] p u c typed walk there
    obtain ⟨t, d, walk', there', typed''⟩ :=
      walk_of_row laws rest typed' next (row c there) leads (holds.rest walk there)
    refine ⟨t, d, ?_, ?_, typed''⟩
    · exact walk_join (a := [step]) walk there walk'
    · rw [rel_at?_append, there, Option.bind_some]
      exact there'

/-- The steps a row takes of a place lead to a type. -/
theorem row_leads (laws : StateLaws σ) (measured : ∀ s how, prm.measure src s = some how → prm.step src s = none)
    (slotted : ∀ (ty : σ.Ty) (w : Owned) (z : Int) (k : Nat), σ.slot ty w z = some k → (σ.element ty).isSome = true)
    {on : List Tree} :
    ∀ (steps : List Tree) {w : Owned} {ty : σ.Ty} {path : SPath} {q : Path}, σ.typed w ty = true →
      StepsSelect prm src σ ty (steps ++ on) → RowLeads prm src idx w steps path q → StepsHold σ idx w ty path →
      (pathTy σ ty path).isSome = true
  | [], _, _, _, _, _, _, row, _ => by
    obtain ⟨rfl, _⟩ := row
    rfl
  | s :: rest, w, ty, path, q, typed, selects, row, holds => by
    obtain ⟨step, tail, p, more, rfl, rfl, one, row⟩ := row
    have first := step_leads measured slotted typed selects one holds.first
    obtain ⟨o, el, at_, part, next⟩ := row_step typed selects one first holds.first
    obtain ⟨c, there⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w o p typed part)
    have walk := walk_one at_ part there
    rw [pathTy_cons, walk_type walk, Option.bind_some]
    exact row_leads laws measured slotted rest (laws.parts idx w ty [step] p el c typed walk there) next (row c there)
      (holds.rest walk there)

/-- A row that takes each step takes it as it is written otherwise. -/
theorem RowLeads.mapped {g : Tree → Tree} : ∀ (steps : List Tree) {w : Owned} {path : SPath} {q : Path},
    (∀ s ∈ steps, ∀ idx w step p, TakesPart prm src idx w s step p → TakesPart prm src idx w (g s) step p) →
      RowLeads prm src idx w steps path q → RowLeads prm src idx w (steps.map g) path q
  | [], _, _, _, _, row => row
  | s :: rest, _, _, _, same, row => by
    obtain ⟨step, tail, p, more, path, place, one, row⟩ := row
    exact ⟨step, tail, p, more, path, place, same s List.mem_cons_self _ _ _ _ one, fun c there =>
      RowLeads.mapped rest (fun x hx => same x (List.mem_cons_of_mem _ hx)) (row c there)⟩

/-- The setting takes, from a base of the type `ty`, each step the row takes of `steps`
as the row does. The source may write the steps otherwise, over the atoms a part move
holds, and may go on by further ones, as a place does whose last step is a measure. -/
def StepsSelected (prm : RowParams) (src : Source) (σ : StateSetting) (ty : σ.Ty) (steps : List Tree) : Prop :=
  ∃ g : Tree → Tree, (∀ s ∈ steps,
      (∀ idx w step p, TakesPart prm src idx w s step p → TakesPart prm src idx w (g s) step p) ∧
        ∀ step, DescribeProof.RootTypes.StepAs s step → DescribeProof.RootTypes.StepAs (g s) step) ∧
    ∃ on, StepsSelect prm src σ ty (steps.map g ++ on)

theorem StepsSelected.nil {ty : σ.Ty} : StepsSelected prm src σ ty [] :=
  ⟨id, fun _ mem => (by cases mem), [], by
    show StepsSelect prm src σ ty []
    rw [StepsSelect]
    trivial⟩

/-- After a subscript, the setting takes the steps from an element. -/
theorem StepsSelected.tail {s : Tree} {rest : List Tree} {ty el : σ.Ty} {i : String}
    (selects : StepsSelected prm src σ ty (s :: rest)) (as_ : DescribeProof.RootTypes.StepAs s (.index i))
    (element : σ.element ty = some el) : StepsSelected prm src σ el rest := by
  obtain ⟨g, same, on, selects⟩ := selects
  refine ⟨g, fun x mem => same x (List.mem_cons_of_mem _ mem), on, ?_⟩
  obtain ⟨plain, _, wild, _⟩ := (same s List.mem_cons_self).2 _ as_
  have unpaged : pageStep σ ty (g s) = false := by
    unfold pageStep
    rw [wild]
    rfl
  have selects : StepsSelect prm src σ ty (g s :: (rest.map g ++ on)) := selects
  rw [stepsSelect_cons unpaged] at selects
  by_cases empty : rest.map g ++ on = []
  · rw [empty, StepsSelect]
    trivial
  · obtain ⟨u, reach, selects⟩ := selects.2.2 plain empty _ wild
    simp only [pathTy, element, Option.bind_some] at reach
    cases reach
    exact selects

theorem StepsSelected.walk (laws : StateLaws σ) {steps : List Tree} {w : Owned} {ty : σ.Ty} {path : SPath} {q : Path}
    (selects : StepsSelected prm src σ ty steps) (typed : σ.typed w ty = true) (row : RowLeads prm src idx w steps path q)
    (leads : (pathTy σ ty path).isSome = true) (holds : StepsHold σ idx w ty path) :
    ∃ t c, walkPath σ idx w ty path = some (q, t) ∧ w.at? q = some c ∧ σ.typed c t = true := by
  obtain ⟨g, same, on, selects⟩ := selects
  exact walk_of_row laws (steps.map g) typed selects (row.mapped steps fun s mem => (same s mem).1) leads holds

theorem StepsSelected.leads (laws : StateLaws σ) (measured : ∀ s how, prm.measure src s = some how → prm.step src s = none)
    (slotted : ∀ (ty : σ.Ty) (w : Owned) (z : Int) (k : Nat), σ.slot ty w z = some k → (σ.element ty).isSome = true)
    {steps : List Tree} {w : Owned} {ty : σ.Ty} {path : SPath} {q : Path}
    (selects : StepsSelected prm src σ ty steps) (typed : σ.typed w ty = true) (row : RowLeads prm src idx w steps path q)
    (holds : StepsHold σ idx w ty path) : (pathTy σ ty path).isSome = true := by
  obtain ⟨g, same, on, selects⟩ := selects
  exact row_leads laws measured slotted (steps.map g) typed selects (row.mapped steps fun s mem => (same s mem).1) holds

end FormsProof

end Kernel
