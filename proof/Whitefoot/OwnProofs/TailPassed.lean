module

public import Whitefoot.OwnProofs.TailArguments
public import Whitefoot.OwnProofs.RowFormedStep

/-!
# What the parameters of a self-tail transfer receive

Each reference a self-tail transfer passes selects, where the row ends, a part
of its parameter's type that holds a fitting value, or a descriptor word where
the row does not write through the parameter (`RowDone.tailValues`). The
argument's own store checks its formation (`eventSources`). What it selects
lies outside the activation (`tail_outside`), and the operands of the call
change nothing there (`RowOperands.Agree`), so the formation selects the same
before the call's event, where the holder it starts from is known to fit
(`RowBoundarySelected`), and at the row's end.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A place under no binding of an activation lies outside it. -/
theorem outsideAct_of_free {act : ActId} {q : Place} (h : ∀ y, q.root ≠ .binding act y) :
    outsideAct act q = true := by
  unfold outsideAct
  split
  · rename_i a y eq
    refine bne_iff_ne.mpr ?_
    rintro rfl
    exact h y eq
  · rfl

/-! ## What a place holds under an unchanged root -/

section SameRoot
variable {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}

omit [DecidableEq Ty] in
private theorem present_of_fit (bound : FrameStep.Bound u) {w : Owned} (get : u.get? q = some (.owned w)) :
    u.placeExists q = true := by
  refine (rel_placeExists_of_get ?_ get).1
  intro r hr
  cases r with
  | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
  | _ => rfl

theorem TargetAt.sameRoot (h : TargetAt tc s rt t q) (bound : FrameStep.Bound u)
    (same : u.root? q.root = s.root? q.root) : TargetAt tc u rt t q := by
  have get : u.get? q = s.get? q := StateProof.get?_of_same_root q same
  have fits : holdsFitExcept tc u t q [] = true := (holdsFitExcept_same get).trans h.fits
  obtain ⟨_, value⟩ := FirstEvent.owned_fit fits
  exact ⟨present_of_fit bound value, fits, (CallFill.typed_root same).trans h.typed⟩

theorem WordAt.sameRoot (h : WordAt tc s rt t q) (bound : FrameStep.Bound u)
    (same : u.root? q.root = s.root? q.root) : WordAt tc u rt t q := by
  have get : u.get? q = s.get? q := StateProof.get?_of_same_root q same
  have fits : holdsFitExcept tc u t q [] = true := (holdsFitExcept_same get).trans h.fits
  obtain ⟨_, value⟩ := FirstEvent.owned_fit fits
  exact ⟨present_of_fit bound value, fits,
    (wordTyped_congr rfl (StateProof.get?_of_same_root (⟨q.root, []⟩ : Place) same)).trans h.word⟩

theorem PlacedAt.sameRoot {sel : Sel} {r : Root} (h : PlacedAt tc s rt t sel) (under : RowOperands.under r sel)
    (bound : FrameStep.Bound u) (same : u.root? r = s.root? r) : PlacedAt tc u rt t sel := by
  rcases h with part | ⟨q, rfl, word⟩
  · left
    cases sel with
    | one q =>
      have root : q.root = r := under
      exact TargetAt.sameRoot part bound (by rw [root]; exact same)
    | elems b es =>
      obtain ⟨ok, e, elem, all⟩ := part
      exact ⟨ok, e, elem, fun q hq => (all q hq).sameRoot bound (by rw [under.2 q hq]; exact same)⟩
  · have root : q.root = r := under
    exact .inr ⟨q, rfl, word.sameRoot bound (by rw [root]; exact same)⟩

theorem ReferenceAt.sameRoot {v : Held} {sel : Sel} {r : Root} (h : ReferenceAt tc s rt t v)
    (picked : v.sel? = some sel) (under : RowOperands.under r sel) (bound : FrameStep.Bound u)
    (same : u.root? r = s.root? r) : ReferenceAt tc u rt t v := by
  cases v with
  | owned => cases picked
  | ref q =>
    obtain rfl : Sel.one q = sel := Option.some.inj picked
    have root : q.root = r := under
    have here : u.root? q.root = s.root? q.root := by rw [root]; exact same
    rcases h with part | word
    · exact Or.inl (part.sameRoot bound here)
    · exact Or.inr (word.sameRoot bound here)
  | range b es =>
    obtain rfl : Sel.elems b es = sel := Option.some.inj picked
    obtain ⟨ok, e, elem, all⟩ := h
    exact ⟨ok, e, elem, fun q hq => (all q hq).sameRoot bound (by rw [under.2 q hq]; exact same)⟩

omit [DecidableEq Ty] in
/-- A reference a store holds selects under one root. -/
theorem Held.selects_under (ranges : rangesWellFormed s = true) {r : Root} {v : Held} {sel : Sel}
    (held : s.root? r = some v) (picked : v.sel? = some sel) :
    RowOperands.under (RowOperands.anchor sel).root sel := by
  cases v with
  | owned => cases picked
  | ref q =>
    obtain rfl : Sel.one q = sel := Option.some.inj picked
    exact rfl
  | range b es =>
    obtain rfl : Sel.elems b es = sel := Option.some.inj picked
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨k, rfl⟩ := (ov_root_range ranges held).1 e he
    rfl

end SameRoot

/-! ## Where a passed reference is formed -/

section Formation
open RowOperands
variable {d : RowDone C P Ty} {sa : AState Ty} {p : RPlace Ty} {z : Sel}

/-- What a passed reference that selects outside the activation starts at. -/
inductive OuterStart (d : RowDone C P Ty) (sa : AState Ty) : RPlace Ty → Prop where
  | constant (x : String) (xs : List (StepR Ty)) (nd : .deref ∉ xs) : OuterStart d sa ⟨.constant x, xs⟩
  | holder (g : Holder Ty) (t : Ty) (xs : List (StepR Ty)) (mem : g ∈ sa.holders) (valid : g.invalid = none)
      (decl : d.b.decl? g.name = some (t, .ref)) (nd : .deref ∉ xs) :
      OuterStart d sa ⟨.binding g.name, .deref :: xs⟩

/-- No handle that a formation of `p` where the row ends records lies in the
activation. -/
def CrossesOutside (d : RowDone C P Ty) (p : RPlace Ty) : Prop :=
  ∀ q ∈ crossedHandle d.context.tc d.context.body (d.R.val d.m d.f) d.store d.store d.f.act [] p, ∀ y,
    q.root ≠ .binding d.f.act y

/-- Then no handle it crosses does. -/
private theorem crossed_away (cross : CrossesOutside d p) {xs : List (StepR Ty)} {x mid : Sel} {R : Root}
    (written : (writtenSteps d.context p).2 = xs) (nd : .deref ∉ xs)
    (start : startSel d.context d.store d.f.act [] p = some x) (below : under R x)
    (steps : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z) {n : Nat} (here : xs[n]? = some .content)
    (reach : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x (xs.take n) = some mid) :
    ∀ y, (anchor mid).root ≠ .binding d.f.act y := by
  subst written
  intro y eq
  rcases FrozenBindings.crossings (c := d.context) nd start below steps here reach with frozen | recorded
  · rw [eq] at frozen
    cases frozen
  · exact cross _ recorded y eq

/-- Nor any it crosses in a store that holds the same outside the activation. -/
private theorem crossed_there {xs : List (StepR Ty)} {x mid : Sel} (nd : .deref ∉ xs) {u : Store}
    (agree : Agree d.b d.f.act u d.store)
    (steps : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z)
    (cross : ∀ n, xs[n]? = some .content → ∀ m, stepsFrom d.R.tc (d.R.val d.m d.f) d.store x (xs.take n) = some m →
      ∀ y, (anchor m).root ≠ .binding d.f.act y) {n : Nat} (here : xs[n]? = some .content)
    (reach : stepsFrom d.R.tc (d.R.val d.m d.f) u x (xs.take n) = some mid) :
    ∀ y, (anchor mid).root ≠ .binding d.f.act y := by
  cases whole : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x (xs.take n) with
  | none =>
    unfold stepsFrom at whole steps
    rw [← List.take_append_drop n xs, List.foldl_append, whole,
      foldl_none (formationStep d.R.tc (d.R.val d.m d.f) d.store)] at steps
    cases steps
  | some m =>
    have there : stepsFrom d.R.tc (d.R.val d.m d.f) u x (xs.take n) = some m := by
      refine fold_congr (xs.take n) x m (fun h => nd (List.mem_of_mem_take h)) whole (fun k at_ md reach => ?_)
        (agree _ fun y _ => cross n here m whole y).symm
      rw [List.getElem?_take] at at_
      split at at_
      · rename_i lt
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at reach
        exact (agree _ fun y _ => cross k at_ md reach y).symm
      · cases at_
    obtain rfl := Option.some.inj (there.symm.trans reach)
    exact cross n here m whole

private theorem direct_start {r : SRoot} {xs : List (StepR Ty)} (nd : .deref ∉ xs) :
    (writtenSteps d.context ⟨r, xs⟩).2 = xs ∧
      startSel d.context d.store d.f.act [] ⟨r, xs⟩ = rootSel d.store d.f.act r := by
  have hh : holderOf d.context ⟨r, xs⟩ = none := holder_none nd
  exact ⟨by simp only [writtenSteps, hh], by simp only [startSel, hh]⟩

/-- No such reference is formed from a binding of the activation. -/
theorem ArgumentOrigin.outer (origin : ArgumentOrigin d.b sa p)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) (cross : CrossesOutside d p) : OuterStart d sa p := by
  cases origin with
  | own x t xs _ _ nd =>
    exfalso
    unfold resolveFormation at formed
    rw [RowBinding.direct_resolution (p := ⟨.binding x, xs⟩) nd] at formed
    have formed : stepsFrom d.R.tc (d.R.val d.m d.f) d.store (.one (Place.binding d.f.act x)) xs = some z := formed
    rcases fold_inside (R := .binding d.f.act x) xs (.one (Place.binding d.f.act x)) z rfl nd formed with
      ⟨_, below⟩ | ⟨mem, _⟩
    · exact away x (under_anchor below)
    · obtain ⟨n, here, first⟩ := first_content xs mem
      cases reach : stepsFrom d.R.tc (d.R.val d.m d.f) d.store (.one (Place.binding d.f.act x)) (xs.take n) with
      | none =>
        unfold stepsFrom at reach formed
        rw [← List.take_append_drop n xs, List.foldl_append, reach,
          foldl_none (formationStep d.R.tc (d.R.val d.m d.f) d.store)] at formed
        cases formed
      | some mid =>
        obtain ⟨written, start⟩ := direct_start (d := d) (r := .binding x) nd
        exact crossed_away cross written nd start (R := .binding d.f.act x) rfl formed here reach x
          (under_anchor (fold_under (R := .binding d.f.act x) (xs.take n) (.one (Place.binding d.f.act x)) mid rfl
            (fun m => nd (List.mem_of_mem_take m)) first reach))
  | constant x _ xs _ nd => exact .constant x xs nd
  | holder g t xs decl mem valid nd _ => exact .holder g t xs mem valid decl nd

/-- The activation's operands leave its reference variables as they are. -/
private theorem reference_kept {u w : Store} (agree : Agree d.b d.f.act u w) {name : String} {t : Ty}
    (decl : d.b.decl? name = some (t, .ref)) :
    u.root? (.binding d.f.act name) = w.root? (.binding d.f.act name) :=
  agree _ fun y written eq => ref_not_written decl (by
    obtain ⟨_, rfl⟩ := Root.binding.inj eq
    exact written)

omit [Code C P] [DecidableEq Ty] in
private theorem isRef_of_decl {b : Body Ty} {name : String} {t : Ty} (decl : b.decl? name = some (t, .ref)) :
    b.isRef name = true := by
  simp [Body.isRef, decl]

/-- What the holder a passed reference starts from selects at the row's end,
from which the formation goes on under the same root. -/
theorem holderStart {g : Holder Ty} {t : Ty} {xs : List (StepR Ty)} (decl : d.b.decl? g.name = some (t, .ref))
    (nd : .deref ∉ xs)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] ⟨.binding g.name, .deref :: xs⟩ =
      some z) :
    ∃ v x, d.store.root? (.binding d.f.act g.name) = some v ∧ v.sel? = some x ∧
      stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z ∧
      (writtenSteps d.context ⟨.binding g.name, .deref :: xs⟩).2 = xs ∧
      startSel d.context d.store d.f.act [] ⟨.binding g.name, .deref :: xs⟩ = some x ∧ under (anchor x).root x ∧
      (x.inFrozen = false → z.inFrozen = false → under (anchor z).root x) := by
  have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
  simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup] at formed
  cases he : (d.store.root? (.binding d.f.act g.name)).bind Held.sel? with
  | none =>
    rw [he, ov_formation_none] at formed
    contradiction
  | some x =>
    rw [he] at formed
    obtain ⟨v, held, picked⟩ := Option.bind_eq_some_iff.mp he
    have ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2
    have here := Held.selects_under ranges held picked
    have own : under (anchor x).root x := by rw [under_anchor here]; exact here
    have hh : holderOf d.context ⟨.binding g.name, .deref :: xs⟩ = some g.name := by simp [holderOf, hr]
    refine ⟨v, x, held, picked, formed, by simp [writtenSteps, hh], ?_, own, fun _ outside => ?_⟩
    · unfold startSel
      rw [hh]
      exact he
    · rcases fold_inside xs x z own nd formed with ⟨_, last⟩ | ⟨_, o, last⟩
      · rw [under_anchor last]
        exact own
      · have root := under_anchor last
        have outside : (anchor z).root.isFrozen = false := by cases z <;> exact outside
        rw [root] at outside
        cases outside

/-- Where the stores agree, the reference is formed the same. -/
theorem OuterStart.formedAt (start : OuterStart d sa p) {u : Store} (agree : Agree d.b d.f.act u d.store)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) (cross : CrossesOutside d p) :
    resolveFormation d.context (d.R.val d.m d.f) u d.f.act [] p = some z := by
  have root := (agree _ fun y _ => away y).symm
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed ⊢
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed ⊢
    obtain ⟨written, start⟩ := direct_start (d := d) (r := .constant x) nd
    exact fold_congr xs (.one ⟨.constant x, []⟩) z nd formed (fun _ here _ reach => (agree _ fun y _ =>
      crossed_away cross written nd start (R := .constant x) rfl formed here reach y).symm) root
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, held, picked, steps, written, start, own, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have before : (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
      rw [reference_kept agree decl, held]
      exact picked
    simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup, before]
    exact fold_congr xs x z nd steps (fun _ here _ reach => (agree _ fun y _ =>
      crossed_away cross written nd start own steps here reach y).symm) root

/-- The argument's own check in the store `now` selects what is passed, and
each step it takes from there is checked in that store. So it is at the
boundary before the call. -/
theorem OuterStart.checkedAt (start : OuterStart d sa p) {pre : List (Ev Ty)} {s now : Store}
    {prior : List RowEvent} {y : Sel} {rt : Root → Option Ty} (cut : d.boundary pre s prior)
    (early : Agree d.b d.f.act s d.store) (late : Agree d.b d.f.act now d.store)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store now rt d.f.act (d.captures pre).refs p = some y)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (away : ∀ y, (anchor z).root ≠ .binding d.f.act y) (cross : CrossesOutside d p) :
    y = z ∧ CallReplay.Checked d.R.tc (d.R.val d.m d.f) now rt d.f.act p z ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) s s rt d.f.act [] p = some z := by
  have root := (late _ fun y _ => away y).symm
  have path {xs : List (StepR Ty)} {x : Sel} {R : Root} (nd : .deref ∉ xs) (own : under R x)
      (steps : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z)
      (crosses : ∀ n, xs[n]? = some .content → ∀ m,
        stepsFrom d.R.tc (d.R.val d.m d.f) d.store x (xs.take n) = some m → ∀ y, (anchor m).root ≠ .binding d.f.act y)
      (checked : xs.foldl (fun (o : Option Sel) a => o.bind fun w =>
        RowEdit.freshStep d.R.tc (d.R.val d.m d.f) now rt w a) (some x) = some y) :
      y = z ∧ CallReplay.Walk d.R.tc (d.R.val d.m d.f) now rt x xs z ∧
        xs.foldl (fun (o : Option Sel) a => o.bind fun w => RowEdit.freshStep d.R.tc (d.R.val d.m d.f) s rt w a)
          (some x) = some z := by
    have walk := CallReplay.Walk.of_fresh checked
    have here : stepsFrom d.R.tc (d.R.val d.m d.f) now x xs = some z :=
      fold_congr xs x z nd steps (fun n here m reach => (late _ fun y _ => crosses n here m reach y).symm) root
    obtain rfl := Option.some.inj (walk.steps.symm.trans here)
    have back : ∀ r : Root, (∀ y, r ≠ .binding d.f.act y) → now.root? r = s.root? r := fun r out =>
      (late r fun y _ => out y).trans (early r fun y _ => out y).symm
    exact ⟨rfl, walk, freshFold_congr xs x y R own nd checked
      (fun n here m reach => back _ (crossed_there nd late steps crosses here reach)) (back _ away)⟩
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed
    unfold RowEdit.fresh at fresh
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed fresh
    obtain ⟨written, start⟩ := direct_start (d := d) (r := .constant x) nd
    obtain ⟨eq, walk, there⟩ := path (x := .one ⟨.constant x, []⟩) (R := .constant x) nd rfl formed
      (fun _ here _ reach => crossed_away cross written nd start (R := .constant x) rfl formed here reach) fresh
    refine ⟨eq, walk.checked (p := ⟨.constant x, []⟩) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ no => by cases no⟩, ?_⟩
    unfold RowEdit.fresh
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd]
    exact there
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, held, picked, steps, written, start, own, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have at_ {u : Store} (agree : Agree d.b d.f.act u d.store) :
        (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
      rw [reference_kept agree decl, held]
      exact picked
    have middle := at_ late
    have checked : xs.foldl (fun (o : Option Sel) a => o.bind fun w =>
        RowEdit.freshStep d.R.tc (d.R.val d.m d.f) now rt w a) (some x) = some y := by
      rcases RowBinding.boundary_lookup (d := d.toRowContext.toInput) cut (at_ early) with absent | captured
      · simp only [RowEdit.fresh, resolvePlaceWith, formationStore, hr, ↓reduceIte, absent, middle] at fresh
        exact fresh
      · simp only [RowEdit.fresh, resolvePlaceWith, hr, ↓reduceIte, captured] at fresh
        exact fresh
    obtain ⟨eq, walk, there⟩ := path nd own steps
      (fun _ here _ reach => crossed_away cross written nd start own steps here reach) checked
    refine ⟨eq, walk.checked (CallReplay.held_start d.R.tc (d.R.val d.m d.f) rt d.f.act middle), ?_⟩
    have before := at_ early
    simp only [RowEdit.fresh, resolvePlaceWith, formationStore, hr, ↓reduceIte, List.lookup, before]
    exact there

/-- A prefix that leads to a handle at the row's end leads there where the
stores agree. -/
private theorem prefix_back {xs front rest : List (StepR Ty)} {x : Sel} (nd : .deref ∉ xs) {u : Store}
    (agree : Agree d.b d.f.act u d.store)
    (steps : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some z)
    (cross : ∀ n, xs[n]? = some .content → ∀ m, stepsFrom d.R.tc (d.R.val d.m d.f) d.store x (xs.take n) = some m →
      ∀ y, (anchor m).root ≠ .binding d.f.act y) (cut : xs = front ++ .content :: rest) :
    front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep d.R.tc (d.R.val d.m d.f) u w a) (some x) =
    front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep d.R.tc (d.R.val d.m d.f) d.store w a) (some x) := by
  subst cut
  have here : (front ++ .content :: rest)[front.length]? = some .content := by simp
  have whole : (front ++ .content :: rest).take front.length = front := by simp
  cases there : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x front with
  | none =>
    unfold stepsFrom at there steps
    rw [List.foldl_append, there, foldl_none (formationStep d.R.tc (d.R.val d.m d.f) d.store)] at steps
    cases steps
  | some m =>
    have same : stepsFrom d.R.tc (d.R.val d.m d.f) u x front = some m := by
      refine fold_congr front x m (fun h => nd (List.mem_append_left _ h)) there (fun k at_ md reach => ?_)
        (agree _ fun y _ => cross _ here _ (by rw [whole]; exact there) y).symm
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine (agree _ fun y _ => cross k ?_ md ?_ y).symm
      · rw [List.getElem?_append_left lt]
        exact at_
      · rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
        exact reach
    exact (RowBinding.formation_raw front (some x) same).trans (RowBinding.formation_raw front (some x) there).symm

/-- Where the stores agree, the reference records the same key sets and
handles. -/
theorem OuterStart.keysAt (start : OuterStart d sa p) {u : Store} (agree : Agree d.b d.f.act u d.store)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (cross : CrossesOutside d p) {q : Place}
    (key : q ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p) :
    q ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) u d.f.act p := by
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed
    obtain ⟨written, start⟩ := direct_start (d := d) (r := .constant x) nd
    have there : startSel d.context u d.f.act [] ⟨.constant x, xs⟩ = some (.one ⟨.constant x, []⟩) := by
      have hh : holderOf d.context ⟨.constant x, xs⟩ = none := holder_none nd
      simp only [startSel, hh]
      rfl
    rcases List.mem_append.mp key with own | crossed
    · rw [direct_selectors nd (fun _ eq => by cases eq)] at own
      cases own
    · exact List.mem_append_right _ (crossed_back (c := d.context) (x := .one ⟨.constant x, []⟩)
        (by rw [written]; exact nd) start there
        (fun front rest _ cut raw => (prefix_back nd agree formed
          (fun _ here _ reach => crossed_away cross written nd start (R := .constant x) rfl formed here reach)
          (written.symm.trans cut)).trans raw) crossed)
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, held, picked, steps, written, start, own, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have hh : holderOf d.context ⟨.binding g.name, .deref :: xs⟩ = some g.name := by simp [holderOf, hr]
    have there : startSel d.context u d.f.act [] ⟨.binding g.name, .deref :: xs⟩ = some x := by
      unfold startSel
      rw [hh]
      show (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x
      rw [reference_kept agree decl, held]
      exact picked
    rcases List.mem_append.mp key with inherited | crossed
    · refine List.mem_append_left _ ?_
      show q ∈ ((u.root? (.binding d.f.act g.name)).map Held.selectors).getD []
      rw [reference_kept agree decl]
      exact inherited
    · exact List.mem_append_right _ (crossed_back (c := d.context) (x := x) (by rw [written]; exact nd) start there
        (fun front rest _ cut raw => (prefix_back nd agree steps
          (fun _ here _ reach => crossed_away cross written nd start own steps here reach)
          (written.symm.trans cut)).trans raw) crossed)

/-- A self-tail argument records every ordinary candidate for its frozen
head, including selectors captured earlier in the same row. -/
theorem OuterStart.selectorsAt (start : OuterStart d sa p) {pre : List (Ev Ty)} {s now : Store}
    {prior : List RowEvent} (cut : d.boundary pre s prior)
    (early : Agree d.b d.f.act s d.store) (late : Agree d.b d.f.act now d.store)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some z)
    (cross : CrossesOutside d p) :
    let u := formationStore d.m.store now d.f.act p.root
    pathSelectors u d.f.act (d.captures pre).selectors p ++
      crossedHandle d.R.tc d.b (d.R.val d.m d.f) u now d.f.act (d.captures pre).refs p =
      formedSelectors d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p := by
  cases start with
  | constant x xs nd =>
    unfold resolveFormation at formed
    rw [RowBinding.direct_resolution (p := ⟨.constant x, xs⟩) nd] at formed
    obtain ⟨written, start⟩ := direct_start (d := d) (r := .constant x) nd
    simp only [formationStore, formedSelectors, pathSelectors, crossedHandle]
    cases h : beforeContent xs with
    | none => rfl
    | some front =>
      obtain ⟨_, split⟩ := beforeContent_split h
      have plain : StepR.deref ∉ front := by
        rw [split] at nd
        exact fun mem => nd (List.mem_append_left _ mem)
      have eq := prefix_back (x := .one ⟨.constant x, []⟩) nd late formed
        (fun _ here _ reach => crossed_away cross written nd start (R := .constant x) rfl formed here reach) split
      simp only [Option.bind_some, RowBinding.direct_resolution (p := ⟨.constant x, front⟩) plain, rootSel, eq]
  | holder g t xs _ _ decl nd =>
    obtain ⟨v, x, get, sel, steps, written, start, own, _⟩ := holderStart decl nd formed
    have hr : d.context.body.isRef g.name = true := isRef_of_decl decl
    have at_ {u : Store} (agree : Agree d.b d.f.act u d.store) :
        (u.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
      rw [reference_kept agree decl, get]
      exact sel
    have he := at_ (u := d.store) (fun _ _ => rfl)
    have mid := at_ late
    have middle := (reference_kept late decl).trans get
    have old := (reference_kept early decl).trans get
    have keys : pathSelectors now d.f.act (d.captures pre).selectors
        (⟨.binding g.name, .deref :: xs⟩ : RPlace Ty) = v.selectors := by
      simp only [pathSelectors, CaptureState.selectors, middle]
      cases newest : (d.captures pre).rev.find? (·.name == g.name) with
      | none => rfl
      | some b =>
        exact (RowFormedStep.captured_selectors d.toRowContext.toInput _ pre rfl cut newest old
          (OuterEntry.sel_targets sel)).symm
    have hr' : d.b.isRef g.name = true := hr
    simp only [formationStore, formedSelectors, keys]
    have atEnd : pathSelectors d.store d.f.act (fun _ => none)
        (⟨.binding g.name, .deref :: xs⟩ : RPlace Ty) = v.selectors := by simp [pathSelectors, get]
    rw [atEnd]
    apply congrArg (List.append v.selectors)
    simp only [crossedHandle, beforeContent]
    cases h : beforeContent xs with
    | none => rfl
    | some front =>
      obtain ⟨_, split⟩ := beforeContent_split h
      have eq := prefix_back nd late steps
        (fun _ here _ reach => crossed_away cross written nd start own steps here reach) split
      rcases RowBinding.boundary_lookup (d := d.toRowContext.toInput) cut (at_ early) with absent | captured
      · simp only [Option.map_some, Option.bind_some, resolvePlaceWith, hr', ↓reduceIte, absent, mid,
          List.lookup, he, eq]
      · simp only [Option.map_some, Option.bind_some, resolvePlaceWith, hr', ↓reduceIte, captured,
          List.lookup, he, eq]

end Formation

/-! ## The holders at a boundary -/

/-- A valid holder whose selection lies outside the activation selects, at an
event boundary, what its declared type says, holding a fitting value. -/
theorem RowDone.heldPlaced (d : RowDone C P Ty) (selected : RowBoundarySelected) {pre : List (Ev Ty)}
    {before : Store} {prior : List RowEvent} (cut : d.boundary pre before prior)
    (waits : d.ctl.waitingBinder d.node = []) (none_ : d.ctl.pendingDest = [])
    (agree : RowOperands.Agree d.b d.f.act before d.store) {g : Holder Ty}
    (mem : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none) :
    ∃ v x t, before.root? (.binding d.f.act g.name) = some v ∧ v.sel? = some x ∧
      d.b.decl? g.name = some (t, .ref) ∧ (x.inFrozen = false → (∀ q ∈ x.places, outsideAct d.f.act q = true) →
        PlacedAt d.R.tc before (d.R.rootTy d.st.frames before) t x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨w, sel, _⟩ := (selected C P Ty d _ _ _ cut).2 g mem valid
  rcases sel.2 with ⟨into, isRef⟩ | ⟨qualified, _⟩
  · obtain ⟨t, decl⟩ : ∃ t, d.b.decl? g.name = some (t, .ref) := by
      unfold Body.isRef at isRef
      obtain ⟨⟨t, mode⟩, decl, eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp isRef)
      exact ⟨t, by rw [decl]; exact congrArg (fun m => some (t, m)) eq⟩
    obtain ⟨x, picked, side⟩ : ∃ x, w.held.sel? = some x ∧ x.inFrozen = true := by
      generalize w.held = saved at into
      cases saved with
      | owned => cases into
      | ref | range => exact ⟨_, rfl, into⟩
    exact ⟨w.held, x, t, sel.root, picked, decl, fun outside => by rw [side] at outside; cases outside⟩
  obtain ⟨t, x, decl, picked, placed⟩ := qualified_placed qualified
  have lookup : (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x := by
    rw [sel.root]
    exact picked
  have ranges : rangesWellFormed before = true := (d.comparisonAt cut).1.ranges
  have values := d.holderReady selected cut law ranges waits
    (fun E hole out => d.entryTarget (fun H hH => by rw [none_] at hH; cases hH) hole out
      (RowOperands.rootTy_agree d.toRowContext.toInput agree.symm) (agree _ fun y _ => outside_root out y).symm)
    (fun H hH => by rw [none_] at hH; cases hH) mem valid lookup
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (d.running.1.1.inv).bound
  refine ⟨w.held, x, t, sel.root, picked, decl, fun outside out => ?_⟩
  have values := values outside
  by_cases typed : RowEdit.selectionTyped d.R.tc before (d.R.rootTy d.st.frames before) t x = true
  · refine Or.inl (SelectionAt.of_fit bound typed ?_)
    intro q target u addr
    have evidence := (values q target).1 u addr
    cases constant : q.root.isConstant with
    | true =>
      rw [constant, ite_eq_right (by simp)] at evidence
      exact (RowDone.constantTarget (d := d) cut law constant addr
        (slotsReady_of_exists evidence.1 evidence.2)).1.fits
    | false =>
      rw [constant, out q target, ite_eq_left (by simp)] at evidence
      exact evidence
  -- a descriptor word fits as the storage it belongs to
  cases x with
  | elems base es =>
    rw [selectionPlaced_elems] at placed
    exact absurd placed typed
  | one q =>
    rcases selectionPlaced_one.mp placed with addr | ⟨ty, word⟩
    · exact absurd (by simp [RowEdit.selectionTyped, addr]) typed
    subst ty
    obtain ⟨there, outer⟩ := (values q List.mem_cons_self).2 word
    refine PlacedAt.of_word word there ?_
    have outq := out q List.mem_cons_self
    obtain ⟨z, ws, T, rfl, path, addr⟩ := wordPos_iff.mp word
    cases constant : z.root.isConstant with
    | true =>
      exact RowHeldFit.word_fit law path
        (RowDone.constantTarget (d := d) cut law constant addr (slotsReady_parent (wordPath_ne path) there)).1.fits
    | false => exact outer outq constant

/-! ## What the parameters receive -/

/-- What a self-tail transfer passes lies outside the activation it replaces:
the root its selection is anchored at is none of its bindings. -/
theorem RowDone.tailAway (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) {n : String} {v : Held}
    (mem : (n, v) ∈ bindings) {z : Sel} (picked : v.sel? = some z) :
    ∀ y, (RowOperands.anchor z).root ≠ .binding d.f.act y := by
  have outside := StackOrder.tail_outside d.toRowWhole ctl (n, v) mem
  cases v with
  | owned => cases picked
  | ref q ks =>
    obtain rfl : Sel.one q = z := Option.some.inj picked
    exact outside_root (List.all_eq_true.mp (outside [q] rfl).1 q List.mem_cons_self)
  | range b es ks =>
    obtain rfl : Sel.elems b es = z := Option.some.inj picked
    exact outside_root (List.all_eq_true.mp (outside es rfl).2 b.toPlace List.mem_cons_self)

/-- Nor does a key set or handle it depends on lie there. -/
theorem RowDone.tailSelectors (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) {n : String} {v : Held}
    (mem : (n, v) ∈ bindings) {z : Sel} (picked : v.sel? = some z) :
    ∀ q ∈ v.selectors, ∀ y, q.root ≠ .binding d.f.act y := by
  intro q hq
  have places : ∃ ts, v.targets = some ts := by
    cases v with
    | owned => cases picked
    | ref | range => exact ⟨_, rfl⟩
  obtain ⟨ts, places⟩ := places
  exact outside_root (List.all_eq_true.mp (StackOrder.tail_outside d.toRowWhole ctl (n, v) mem ts places).2 q
    (by simp [RefSupport.places, Held.support, hq]))

/-- At the boundary before the transfer a passed reference is formed as it is
passed, with each key set and handle it depends on, and the steps of its
formation are checked there. -/
theorem RowDone.tailFormed (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) {pre post : List (Ev Ty)}
    {eargs : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : List String}
    (events : d.node.evs = pre ++ .call d.fn eargs ws dest true :: post) (exits : ∀ y ∈ post, y.isScopeExit = true)
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act (d.captures pre).input d.b bindings
      eargs 0) {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) {n : String} {v : Held}
    (hv : (n, v) ∈ bindings) {k : Nat} {p : RPlace Ty} {t : Ty} (actual : eargs[k]? = some (.ref p))
    (tyAt : (paramTys d.R.prog d.fn)[k]? = some t) (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act (d.captures pre).input p v) :
    ∃ rt z, (∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames s r) ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) s s rt d.f.act [] p = some z ∧
      ∀ q ∈ v.selectors, q ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) s d.f.act p := by
  have early := d.tailAgree events exits cut
  have total : (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call d.fn eargs ws dest true)).length :=
    RowOperands.tail_total d.toRowContext.toInput events exits
  have start := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  have final := RowPrefixReferencesProof.final_snapshot d.toRowContext.toInput
  have sources : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames) d.f.act
      d.snapshot (d.captures pre) (d.captures pre).accesses (paramTys d.R.prog d.fn) eargs = true :=
    d.event_source_checks events
  obtain ⟨z, picked, _⟩ := arg.walk.concrete
  have away := d.tailAway ctl hv picked
  have formed := arg.formed.trans picked
  have cross : CrossesOutside d p := fun q hq => d.tailSelectors ctl hv picked q (by
    rw [arg.keys]
    exact List.mem_append_right _ hq)
  have outer := (call.origin actual typed arg).outer formed away cross
  obtain ⟨now, atNow, typedNow⟩ :=
    any_witness (RowOperands.argument_at eargs _ _ k p t sources actual tyAt)
  replace atNow : d.snapshot ((d.captures pre).accesses +
      ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length) =
        some now := atNow
  have takeLe := RowOperands.flatMap_take_le (RowOperands.argAccesses d.widths d.context (d.captures pre).input) eargs k
  have limit : (d.captures pre).accesses +
      ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length ≤
        (RowEvent.accesses d.events).length := by
    rw [total, RowOperands.call_accesses]
    omega
  have first := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_refl _) (Nat.le_add_right _ _) limit
    start atNow
  have late := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_add_right _ _) limit (Nat.le_refl _)
    atNow final
  obtain ⟨y, fresh, _⟩ := any_witness typedNow
  obtain ⟨rfl, _, before⟩ := outer.checkedAt cut early late fresh formed away cross
  refine ⟨_, y, fun r nf => ?_, before, fun q hq => ?_⟩
  · rw [RowOperands.rootTy_agree d.toRowContext.toInput first]
    exact d.toRowRun.typesIn_of nf
  · rw [arg.keys] at hq
    exact outer.keysAt early formed cross hq

/-- The supporting head is either a recorded selector or a caller
binding outside the activation that the tail transfer discards. -/
def RowDone.TailHead (d : RowDone C P Ty) (v : Held) (t : Ty) (z : Sel) : Prop :=
  z.inFrozen = true → ∃ q k a,
    EntriesTyped.PositionAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) q k a t z ∧
      (q ∈ v.selectors ∨ ∃ name, q.root = .binding ([], 0) name ∧ d.f.act ≠ ([], 0))

/-- What each parameter of a self-tail transfer receives, where the row ends:
an owned value of its type's shape, or a reference that selects what the
parameter may receive, holding a fitting value, with its key sets live. -/
theorem RowDone.tailEvidence (d : RowDone C P Ty) (selected : RowBoundarySelected) {entry : P}
    {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b bindings
        (LiveSupport d.R.lent d.store) ∧
      ∀ x t, (x, t, BindMode.ref) ∈ d.b.params → ∀ v, (x, v) ∈ bindings → ∃ z, v.sel? = some z ∧
        argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t z = true ∧ d.TailHead v t z := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, ⟨_, bind⟩, call, _⟩ := d.checkedTail ctl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
  have early := d.tailAgree events exits cut
  have mem : Ev.call d.fn eargs ws dest true ∈ d.node.evs := by rw [events]; simp
  have total : (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call d.fn eargs ws dest true)).length :=
    RowOperands.tail_total d.toRowContext.toInput events exits
  have start := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  have final := RowPrefixReferencesProof.final_snapshot d.toRowContext.toInput
  have sources : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames) d.f.act
      d.snapshot (d.captures pre) (d.captures pre).accesses (paramTys d.R.prog d.fn) eargs = true :=
    d.event_source_checks events
  have known : ∀ x t, (x, t, BindMode.ref) ∈ d.b.params → ∀ v, (x, v) ∈ bindings →
      ReferenceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t v ∧
      (v.base.isNone || (d.R.tc.rangeElem? t).isSome) = true ∧ ∃ z, v.sel? = some z ∧
        argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t z = true ∧ d.TailHead v t z := by
    intro x t param v hv
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨w, hw, i, p, eq, actual, typed, arg, kind⟩ := call.atParam bind hk
    obtain rfl := Option.some.inj ((bind.lookup hw).symm.trans (bind.lookup hv))
    obtain rfl : k = i := eq
    obtain ⟨z, picked, _⟩ := arg.walk.concrete
    have away := d.tailAway ctl hw picked
    have formed := arg.formed.trans picked
    have cross : CrossesOutside d p := fun q hq => d.tailSelectors ctl hw picked q (by
      rw [arg.keys]
      exact List.mem_append_right _ hq)
    have outer := (call.origin actual typed arg).outer formed away cross
    -- the argument's own check
    have tyAt : (paramTys d.R.prog d.fn)[k]? = some t := by simp [paramTys, d.body, hk]
    obtain ⟨now, atNow, typedNow⟩ :=
      any_witness (RowOperands.argument_at eargs _ _ k p t sources actual tyAt)
    replace atNow : d.snapshot ((d.captures pre).accesses +
        ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length) =
          some now := atNow
    have takeLe := RowOperands.flatMap_take_le (RowOperands.argAccesses d.widths d.context (d.captures pre).input) eargs k
    have limit : (d.captures pre).accesses +
        ((eargs.take k).flatMap (RowOperands.argAccesses d.widths d.context (d.captures pre).input)).length ≤
          (RowEvent.accesses d.events).length := by
      rw [total, RowOperands.call_accesses]
      exact Nat.add_le_add_left takeLe _
    have first := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_refl _) (Nat.le_add_right _ _) limit
      start atNow
    have late := RowOperands.agree_between d.toRowContext.toInput events total (Nat.le_add_right _ _) limit (Nat.le_refl _)
      atNow final
    obtain ⟨y, fresh, source⟩ := any_witness typedNow
    have placed := placed_of_source source
    obtain ⟨rfl, checked, freshBefore⟩ := outer.checkedAt cut early late fresh formed away cross
    have supported : d.TailHead w t y := by
      intro frozen
      change y.storage.root.isFrozen = true at frozen
      obtain ⟨o, root⟩ : ∃ o, y.storage.root = .frozen o := by
        cases hr : y.storage.root <;> simp [hr, Root.isFrozen] at frozen
        exact ⟨_, rfl⟩
      let c := d.captures pre
      obtain ⟨q, member, j, a, head, replay⟩ := RowFormedStep.replay_position
        (hs := RowEdit.writtenHeads d.context (d.R.val d.m d.f) d.m.store now d.f.act c.refs c.selectors p)
        (RowDone.contentsAt (d := d) atNow limit) placed root
      have origin : q ∈ w.selectors ∨ ∃ name, q.root = .binding ([], 0) name ∧ d.f.act ≠ ([], 0) := by
        unfold RowEdit.writtenHeads at member
        rcases List.mem_append.mp member with ordinary | caller
        · left
          rw [arg.keys]
          change q ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p
          rw [← outer.selectorsAt cut early late formed cross]
          exact ordinary
        · right
          split at caller
          case isFalse => cases caller
          rename_i inherited
          obtain ⟨⟨r, h⟩, _, atPath⟩ := List.mem_flatMap.mp caller
          split at atPath
          · obtain ⟨path, _, rfl⟩ := List.mem_map.mp atPath
            exact ⟨_, rfl, inherited.1⟩
          · cases atPath
      have outside : ∀ n, q.root ≠ .binding d.f.act n := by
        rcases origin with sel | ⟨name, binding, distinct⟩
        · exact d.tailSelectors ctl hw picked q sel
        · intro n eq
          exact distinct (Root.binding.inj (eq.symm.trans binding)).1
      have pos : EntriesTyped.PositionAt d.R.tc now (d.R.rootTy d.st.frames now) q j a t y := ⟨head, replay⟩
      refine ⟨q, j, a, pos.kept_root (.of_all fun _ => (late _ fun _ _ no => by cases no).symm)
        (late _ fun n _ => outside n).symm ?_, origin⟩
      rw [RowOperands.rootTy_agree d.toRowContext.toInput late]
    -- the reference it forms, in that store
    obtain ⟨u, taken, row, count, path, _⟩ := d.toRowRun.cut _ limit
    obtain rfl : u = now := by
      have here := path.storeBefore (point := d.f.point)
      rw [count] at here
      exact Option.some.inj (here.symm.trans atNow)
    have bounded := d.running.1.1.inv
    have bound := path.boundAt bounded.bound
    obtain ⟨_, whole, _⟩ := d.finalBoundary.2.2
    have boundEnd := whole.boundAt bounded.bound
    have typesNow := RowOperands.rootTy_agree d.toRowContext.toInput first
    have typesEnd := RowOperands.rootTy_agree d.toRowContext.toInput late
    have lies {st : Store} {rt : Root → Option Ty} (ref : ReferenceAt d.R.tc st rt t w) :
        RowOperands.under (RowOperands.anchor y).root y := by
      cases y with
      | one => exact rfl
      | elems b es =>
        refine ⟨rfl, fun e he => ?_⟩
        cases w with
        | range b' es' =>
          have whole := ref
          unfold ReferenceAt at whole
          obtain ⟨rfl, rfl⟩ := Sel.elems.inj (Option.some.inj picked)
          obtain ⟨n, rfl⟩ := (ov_range_ok whole.1).1 e he
          rfl
        | _ => simp [Held.sel?] at picked
    cases side : y.inFrozen with
    | true =>
      -- what it selects in a frozen value has the type the value was created at
      refine ⟨?_, kind, y, picked, Bool.or_eq_true_iff.mpr (.inl side), supported⟩
      have ref : ReferenceAt d.R.tc s (d.R.rootTy d.st.frames s) t w := by
        refine frozen_reference (d := d) picked freshBefore (fun o T top => ?_) ?_ side cut (call.formation actual).1
          (fun _ start => (call.origin actual typed arg).starts start) fun g hg hv => ?_
        · obtain ⟨v, value, fit⟩ := (RowDone.contentsAt (d := d) atNow limit).of_reachTy _ o T top
          exact ⟨v, (first _ fun _ _ no => by cases no).trans value, fit⟩
        · rw [RowOperands.placed_congr (u := u) (first _ fun n _ => away n)]
          exact placed
        · obtain ⟨v, sel, _, _, _, fits⟩ := (selected C P Ty d _ _ _ cut).2 g hg hv
          exact ⟨v, sel, fits⟩
      rw [← RowOperands.rootTy_agree d.toRowContext.toInput early]
      exact ref.sameRoot picked (lies ref) boundEnd (early _ fun n _ => away n).symm
    | false =>
    rw [RowEdit.selectionPlaced_root (z := y) (RowEdit.writtenTy_of side)] at placed
    have roots : ArgumentRoots d.context u (d.R.rootTy d.st.frames u) d.f.act (d.captures pre).input
        [.ref p] := by
      have only {j : Nat} {q : RPlace Ty} (h : [Arg.ref p][j]? = some (.ref q)) : p = q := by
        cases j with
        | zero => exact Arg.ref.inj (Option.some.inj h)
        | succ => cases h
      constructor
      · intro j n _ xs here _ _ nd
        obtain rfl := only here
        cases outer with
        | holder => exact absurd List.mem_cons_self nd
      · intro j g u' xs here decl gm valid nd
        obtain rfl := only here
        obtain ⟨held, sel, atEnd, pick, _, _, _, _, under⟩ := holderStart decl nd formed
        obtain ⟨held', sel', t', atCut, pick', decl', ready⟩ :=
          d.heldPlaced selected cut (by simp [ctl, Control.waitingBinder]) (by simp [ctl, Control.pendingDest])
            early gm valid
        have kept : ∀ {a b : Store}, RowOperands.Agree d.b d.f.act a b →
            a.root? (.binding d.f.act g.name) = b.root? (.binding d.f.act g.name) :=
          fun agree => agree _ fun y written eq => RowOperands.ref_not_written decl (by
            obtain ⟨_, rfl⟩ := Root.binding.inj eq
            exact written)
        obtain rfl : held' = held := Option.some.inj (atCut.symm.trans ((kept early).trans atEnd))
        obtain rfl : sel' = sel := Option.some.inj (pick'.symm.trans pick)
        obtain rfl : t' = u' := congrArg Prod.fst (Option.some.inj (decl'.symm.trans decl))
        refine ⟨held', sel', (kept late).trans atEnd, pick, fun outside => ?_⟩
        have under := under outside side
        have before := ready outside fun q hq => outsideAct_of_free fun y => by
          rw [RowOperands.under_places under hq]
          exact away y
        rw [← typesNow]
        exact before.sameRoot under bound (first _ fun y _ => away y).symm
    have ranges : rangesWellFormed u = true := (Bool.and_eq_true_iff.mp
      (show (passedRefsOutside u d.f.act && rangesWellFormed u) = true from
        RowPrefixReferencesProof.held_at_cut d.toRowContext.toInput (rowPrefixBindings C P Ty d.toRowContext).1 limit atNow)).2
    have constants : constantsHeld d.R.tc [d.b] u = true :=
      constantsHeld_same (fun n => (first _ fun _ _ no => by cases no).symm)
        (RowDone.constantsBefore (d := d) cut (List.mem_of_getElem? d.body))
    have ref := call.reference law roots constants (j := 0) actual rfl typed arg
      (ArgumentWalk.of_checked checked picked) (LengthsPlaced.of_held (d := d) bound (fun _ nf => d.toRowRun.typesIn_of nf) checked.lengths)
      ranges fun x hx => by
        rw [← Option.some.inj (picked.symm.trans hx)]
        exact side
    have ref : ReferenceAt d.R.tc u (d.R.rootTy d.st.frames u) t w := ref
    have under := lies ref
    refine ⟨?_, kind, y, picked, ?_, supported⟩
    · rw [← typesEnd]
      exact ref.sameRoot picked under boundEnd (late _ fun n _ => away n).symm
    -- a written parameter receives no descriptor word
    have atNow' : argPlaced d.R.tc u (d.R.rootTy d.st.frames u) d.b x t y = true := by
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      cases written : d.b.writesParam x with
      | false => exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp [written], placed⟩))
      | true =>
        refine Bool.or_eq_true_iff.mpr (.inl ?_)
        cases y with
        | elems b es => rwa [selectionPlaced_elems] at placed
        | one q =>
          rcases selectionPlaced_one.mp placed with addr | ⟨_, word⟩
          · exact beq_iff_eq.mpr addr
          exfalso
          have strict := d.argument_strict events (.inl ⟨d.fn, ws, dest, true, rfl, rfl, d.body⟩) actual hk
            written cut (RowOperands.holder_valid d.toRowContext.toInput events (List.mem_of_getElem? actual)) limit atNow
            fresh side (outer.formedAt early formed away cross) fun word => by
              rw [typesNow]
              exact (wordPos_root (show s.root? q.root = u.root? q.root from first _ fun n _ => away n)).trans word
          cases strict.symm.trans word
    have same := late _ fun n _ => away n
    unfold argPlaced argSelection at atNow' ⊢
    rw [← typesEnd, ← RowOperands.typed_congr same, ← RowOperands.placed_congr same]
    exact atNow'
  refine ⟨⟨?_, fun x t param v hv => ⟨(known x t param v hv).1, (known x t param v hv).2.1⟩, ?_, ?_⟩,
    fun x t param v hv => (known x t param v hv).2.2⟩
  · intro x t param
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨_, hw, w, rfl, fits⟩ := call.atParam bind hk
    exact ⟨w, hw, fits⟩
  · intro x t _ v hv
    refine d.tailKeys ctl (fun pre before prior _ cut g hg valid => ?_) x v hv
    obtain ⟨w, sel, _, _, live, _⟩ := (selected C P Ty d _ _ _ cut).2 g hg valid
    exact ⟨w, sel, live⟩
  · intro x t param written q ks hv
    obtain ⟨ref, _, z, picked, placed, _⟩ := known x t param _ hv
    rcases ref with part | word
    · exact part
    by_cases const : ∃ c, q.root = .constant c
    · obtain ⟨c, root⟩ := const
      exact ⟨word.present, word.fits, by simp [typedAt, root]⟩
    cases side : q.root.isFrozen with
    | true => exact ⟨word.present, word.fits, RowEdit.typedAt_frozen (fun _ => rfl) side⟩
    | false =>
    obtain rfl : Sel.one q = z := Option.some.inj picked
    have none := RowEdit.wordPos_untyped
      (RowHeldFit.wordPos_of_typed (fun c root => const ⟨c, root⟩) word.word)
    simp [argPlaced, argSelection, Sel.storage, side, written, RowEdit.selectionTyped, none] at placed

/-- What each parameter of a self-tail transfer receives, where the row ends:
an owned value of its type's shape, or a reference that selects what the
parameter may receive, holding a fitting value, with its key sets live. -/
theorem RowDone.tailValues (d : RowDone C P Ty) (selected : RowBoundarySelected) {entry : P}
    {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b bindings
        (LiveSupport d.R.lent d.store) ∧
      ∀ x t, (x, t, BindMode.ref) ∈ d.b.params → ∀ v, (x, v) ∈ bindings → ∃ z, v.sel? = some z ∧
        argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b x t z = true := by
  obtain ⟨values, evidence⟩ := d.tailEvidence selected ctl
  refine ⟨values, fun x t param v hv => ?_⟩
  obtain ⟨z, pick, placed, _⟩ := evidence x t param v hv
  exact ⟨z, pick, placed⟩

end Kernel
