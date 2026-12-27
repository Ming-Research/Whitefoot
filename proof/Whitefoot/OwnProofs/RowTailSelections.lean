import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowEditFacts
import Whitefoot.OwnProofs.HandleCount

/-!
# Part L4, block D, part 4d: a self-call's reference arguments

`RowTailSelections`, #1572. At a self-tail call, each reference argument
selects one selection in four stores: the store at the event's input, the
store at its own operand, the store after the operands and the store the row
leaves, where its argument temporary holds that selection.

The proof reads the selection off the temporary in the store the row leaves.
There every reference an argument temporary holds has its targets and base
outside the activation (`passedRefsOutside`, which `RowPrefixReferences`
gives). Between the event's input and the row's end, the row reads the
operands, consumes moved own-mode bindings of the activation and writes the
argument temporaries, and the scope exits after the call make no access
(`tailCallEnds`). So the stores of those positions agree at every root but
the activation's own-mode bindings and argument temporaries (`Agree`). The
resolution of an argument starts at a reference variable or a root that no
such write reaches, and every step after its start keeps the start's root, so
it selects the same in each of those stores. The resolution at the operand
starts from the node's earlier bindings: a binding the node made is the
reference the variable holds (`prefix_newest`, `written_lookup`).
-/

namespace Kernel

variable {kw : ReadWidths}
namespace RowTail

section Selections

variable {Ty : Type} [DecidableEq Ty]

/-- The place a selection is anchored at: its one place, or its base. -/
def anchor : Sel → Place
  | .one q => q
  | .elems b _ => b

/-- All of a selection's places, and its base, lie under root `R`. -/
def under (R : Root) : Sel → Prop
  | .one q => q.root = R
  | .elems b es => b.root = R ∧ ∀ e ∈ es, e.root = R

theorem under_anchor {R : Root} {x : Sel} (h : under R x) : (anchor x).root = R := by
  cases x with
  | one q => exact h
  | elems b es => exact h.1

theorem under_places {R : Root} {x : Sel} (h : under R x) {q : Place} (hq : q ∈ x.places) :
    q.root = R := by
  cases x with
  | one p =>
    have same : q = p := List.mem_singleton.mp hq
    subst same
    exact h
  | elems b es => exact h.2 q hq

theorem slots_root {sub : Subscript} {q : Place} {h c : Nat} {offs : List Nat} :
    ∀ e ∈ slotPlaces sub q h c offs, e.root = q.root := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem under_slots {R : Root} {sub : Subscript} {q : Place} {h c : Nat} {offs : List Nat}
    (hq : q.root = R) : under R (.elems q.run (slotPlaces sub q h c offs)) :=
  ⟨hq, fun e he => (slots_root e he).trans hq⟩

/-- The entries a key set selects in a map lie under the map's root. -/
theorem entriesAt_under {R : Root} {q : Place} {code : Nat} {y : Sel} (hq : q.root = R)
    (h : entriesAt q code = some y) : under R y := by
  unfold entriesAt at h
  cases hk : Prelude.KeySet.capturedKeys code with
  | none => simp [hk] at h
  | some keys =>
    simp only [hk] at h
    by_cases nd : (keys.map q.entry).Nodup
    · simp only [nd, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨hq, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact hq
    · simp [nd] at h

omit [DecidableEq Ty] in
/-- A step other than a referent step or one into a frozen value selects under the
root it starts at. -/
theorem selStep_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {R : Root} {z y : Sel}
    {a : StepR Ty} (hz : under R z) (ha : a ≠ .deref) (hc : a ≠ .content) (h : selStep tc val st z a = some y) :
    under R y := by
  cases z with
  | one q =>
    have hq : q.root = R := hz
    cases a
    case deref => exact absurd rfl ha
    case content => exact absurd rfl hc
    case field i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      exact hq
    case payload v i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      exact hq
    case measure m =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      exact hq
    case key i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | (simp only [Option.some.injEq] at h
           subst h
           exact hq)
        | cases h
    case keys i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | exact entriesAt_under hq h
        | cases h
    case index t i =>
      simp only [selStep] at h
      cases hd : descriptor st q with
      | none => simp [hd] at h
      | some w =>
        obtain ⟨n, hh, cc⟩ := w
        simp only [hd, Option.bind_some] at h
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        have mem : e ∈ slotPlaces (tc.subscript t) q hh cc [val i] := by
          first
          | exact List.mem_of_mem_head? he
          | (simp only [slotPlaces, List.map_cons, List.map_nil, List.head?_cons,
              Option.some.injEq] at he
             subst he
             simp [slotPlaces])
        exact (slots_root e mem).trans hq
    case range t lo hi =>
      simp only [selStep] at h
      cases hd : descriptor st q with
      | none => simp [hd] at h
      | some w =>
        obtain ⟨n, hh, cc⟩ := w
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h
        exact under_slots hq
    case page t k =>
      simp only [selStep] at h
      cases hd : descriptor st q with
      | none => simp [hd] at h
      | some w =>
        obtain ⟨n, hh, cc⟩ := w
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h
        exact under_slots hq
    case segAll t =>
      simp only [selStep] at h
      cases hd : descriptor st q with
      | none => simp [hd] at h
      | some w =>
        obtain ⟨n, hh, cc⟩ := w
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h
        exact under_slots hq
    case part t w =>
      simp only [selStep] at h
      cases hd : descriptor st q with
      | none => simp [hd] at h
      | some d =>
        obtain ⟨n, hh, cc⟩ := d
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h
        exact under_slots hq
    case segment t i =>
      simp only [selStep] at h
      cases hg : st.get? q with
      | none => simp [hg] at h
      | some v =>
        cases v with
        | owned v =>
          cases hd : descriptor st q with
          | none => simp [hg, hd] at h
          | some w =>
            obtain ⟨n, hh, cc⟩ := w
            simp only [hg, hd] at h
            obtain ⟨⟨lo, hi⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
            exact under_slots hq
        | ref p => simp [hg] at h
        | range b es => simp [hg] at h
  | elems b es =>
    obtain ⟨hb, hes⟩ := hz
    cases a
    case index t i =>
      simp only [selStep] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hes e (List.mem_of_getElem? he)
    case range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · obtain rfl := Option.some.inj h
        exact ⟨hb, fun e he => hes e (List.mem_of_mem_drop (List.mem_of_mem_take he))⟩
    case measure m =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact hb
      · cases h
    all_goals first
      | exact absurd rfl ha
      | simp [selStep] at h

omit [DecidableEq Ty] in
theorem formation_sel {tc : TypeCells Ty} {val : Valuation} {st : Store} {z y : Sel} {a : StepR Ty}
    (h : formationStep tc val st z a = some y) : selStep tc val st z a = some y := by
  unfold formationStep at h
  split at h
  · exact h
  · cases h

omit [DecidableEq Ty] in
/-- A step reads the store only at the place it steps from. -/
theorem formationStep_congr {tc : TypeCells Ty} {val : Valuation} {s u : Store} {z : Sel}
    (a : StepR Ty) (h : ∀ q, z = .one q → s.root? q.root = u.root? q.root) :
    formationStep tc val s z a = formationStep tc val u z a := by
  cases z with
  | one q =>
    have hr : s.root? q.root = u.root? q.root := h q rfl
    have hq : s.get? q = u.get? q := get_congr hr
    have hw : ∀ i, wordAt s q i = wordAt u q i := fun i => by
      unfold wordAt
      rw [get_congr (p := q.below [i]) hr]
    have hd : descriptor s q = descriptor u q := by
      simp only [descriptor, hw]
    cases a <;> simp only [formationStep, Sel.stepBound, Sel.stepShaped, Sel.len?, Sel.pageBound,
      Sel.lenShaped, selStep, hw, hd, hq] <;> rfl
  | elems b es => cases a <;> rfl

omit [DecidableEq Ty] in
theorem foldl_none (step : Sel → StepR Ty → Option Sel) (steps : List (StepR Ty)) :
    steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a) none = none := by
  induction steps with
  | nil => rfl
  | cons a steps ih => exact ih

omit [DecidableEq Ty] in
/-- A step into a frozen value selects the whole of one. -/
theorem selStep_enters {tc : TypeCells Ty} {val : Valuation} {st : Store} {z y : Sel}
    (h : selStep tc val st z (.content : StepR Ty) = some y) : ∃ o, y = .one ⟨.frozen o, []⟩ := by
  cases z with
  | elems => cases h
  | one q =>
    simp only [selStep] at h
    split at h
    · exact ⟨_, (Option.some.inj h).symm⟩
    · cases h

omit [DecidableEq Ty] in
/-- Steps other than a referent step select under one root, the root they start
at or, past a step into a frozen value, a frozen value's. -/
theorem fold_inside {tc : TypeCells Ty} {val : Valuation} {st : Store} {R : Root} :
    ∀ (steps : List (StepR Ty)) (z x : Sel), under R z → .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val st sel a)
        (some z) = some x →
      (.content ∉ steps ∧ under R x) ∨ (.content ∈ steps ∧ ∃ o, under (.frozen o) x)
  | [], z, x, hz, _, h => by
    have same : z = x := Option.some.inj h
    subst same
    exact .inl ⟨List.not_mem_nil, hz⟩
  | a :: rest, z, x, hz, hd, h => by
    have ha : a ≠ .deref := fun e => hd (by rw [← e]; exact List.mem_cons_self)
    have hrest : .deref ∉ rest := fun m => hd (List.mem_cons_of_mem _ m)
    simp only [List.foldl_cons, Option.bind_some] at h
    cases hy : formationStep tc val st z a with
    | none =>
      rw [hy, foldl_none (formationStep tc val st)] at h
      cases h
    | some y =>
      rw [hy] at h
      by_cases hc : a = .content
      · subst hc
        obtain ⟨o, rfl⟩ := selStep_enters (formation_sel hy)
        refine .inr ⟨List.mem_cons_self, ?_⟩
        rcases fold_inside rest (.one ⟨.frozen o, []⟩) x (R := .frozen o) rfl hrest h with ⟨_, inner⟩ | ⟨_, inner⟩
        · exact ⟨o, inner⟩
        · exact inner
      · rcases fold_inside rest y x (selStep_under hz ha hc (formation_sel hy)) hrest h with ⟨no, inner⟩ | ⟨mem, inner⟩
        · exact .inl ⟨fun m => (List.mem_cons.mp m).elim (fun e => hc e.symm) no, inner⟩
        · exact .inr ⟨List.mem_cons_of_mem _ mem, inner⟩

omit [DecidableEq Ty] in
theorem fold_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {R : Root} :
    ∀ (steps : List (StepR Ty)) (z x : Sel), under R z → .deref ∉ steps → .content ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val st sel a)
        (some z) = some x →
      under R x
  | steps, z, x, hz, hd, hc, h =>
    ((fold_inside steps z x hz hd h).resolve_right fun k => hc k.1).2

omit [DecidableEq Ty] in
/-- The first step into a frozen value has none before it. -/
theorem first_content : ∀ steps : List (StepR Ty), .content ∈ steps →
    ∃ n, steps[n]? = some .content ∧ .content ∉ steps.take n
  | [], mem => absurd mem List.not_mem_nil
  | a :: rest, mem => by
    by_cases hc : a = .content
    · exact ⟨0, by rw [hc]; rfl, by simp⟩
    · obtain ⟨n, here, first⟩ := first_content rest ((List.mem_cons.mp mem).resolve_left fun e => hc e.symm)
      refine ⟨n + 1, here, fun m => ?_⟩
      rw [List.take_succ_cons] at m
      exact (List.mem_cons.mp m).elim (fun e => hc e.symm) first

omit [DecidableEq Ty] in
/-- Resolution steps without a referent step select the same in two stores
that hold the same at the root of what they select, and at the root of each
handle they step into a frozen value from. -/
theorem fold_congr {tc : TypeCells Ty} {val : Valuation} {s u : Store} :
    ∀ (steps : List (StepR Ty)) (z x : Sel), .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a)
        (some z) = some x →
      (∀ n, steps[n]? = some .content → ∀ mid,
        (steps.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a)
          (some z) = some mid → s.root? (anchor mid).root = u.root? (anchor mid).root) →
      s.root? (anchor x).root = u.root? (anchor x).root →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val u sel a)
        (some z) = some x
  | [], _, _, _, h, _, _ => h
  | a :: rest, z, x, hd, h, cross, hr => by
    have hrest : .deref ∉ rest := fun m => hd (List.mem_cons_of_mem _ m)
    have same : formationStep tc val s z a = formationStep tc val u z a := by
      apply formationStep_congr
      intro q hq
      subst hq
      by_cases hc : .content ∈ a :: rest
      · obtain ⟨n, here, first⟩ := first_content (a :: rest) hc
        cases mid : ((a :: rest).take n).foldl
            (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some (.one q)) with
        | none =>
          rw [← List.take_append_drop n (a :: rest), List.foldl_append, mid,
            foldl_none (formationStep tc val s)] at h
          cases h
        | some y =>
          have at_ := under_anchor (fold_under (R := q.root) _ (.one q) y rfl
            (fun m => hd (List.mem_of_mem_take m)) first mid)
          have same := cross n here y mid
          rwa [at_] at same
      · have hx := under_anchor (fold_under (R := q.root) (a :: rest) (.one q) x rfl hd hc h)
        rw [hx] at hr
        exact hr
    simp only [List.foldl_cons, Option.bind_some] at h ⊢
    rw [← same]
    cases hy : formationStep tc val s z a with
    | none =>
      rw [hy, foldl_none (formationStep tc val s)] at h
      cases h
    | some y =>
      rw [hy] at h
      exact fold_congr rest y x hrest h (fun n here mid hm => cross (n + 1) here mid (by
        rw [List.take_succ_cons, List.foldl_cons, Option.bind_some, hy]
        exact hm)) hr

/-- What a step leaves is told by the store at its root alone. -/
theorem parentFits_congr {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {z : Sel} {a : StepR Ty}
    (h : s.root? (anchor z).root = u.root? (anchor z).root) :
    RowEdit.parentFits tc s rt z a = RowEdit.parentFits tc u rt z a := by
  cases z with
  | one q =>
    have get : s.get? q = u.get? q := get_congr h
    have addr : RowEdit.addressTy tc s rt q = RowEdit.addressTy tc u rt q := addressTy_congr h rfl
    have storage : RowEdit.storageAt tc s rt q = RowEdit.storageAt tc u rt q := storageAt_congr h rfl
    cases a <;> simp only [RowEdit.parentFits, RowEdit.slotBase, get, addr, storage]
  | elems b es =>
    have h : s.root? b.root = u.root? b.root := h
    have storage : RowEdit.storageAt tc s rt b = RowEdit.storageAt tc u rt b := storageAt_congr h rfl
    have length : ∀ q : Place, q.root = b.root → RowEdit.lengthPlace tc s rt q = RowEdit.lengthPlace tc u rt q := by
      intro q root
      have here : s.root? q.root = u.root? q.root := by rw [root]; exact h
      have parts (path : Path) : RowEdit.storageAt tc s rt ⟨q.root, path⟩ = RowEdit.storageAt tc u rt ⟨q.root, path⟩ :=
        storageAt_congr here rfl
      unfold RowEdit.lengthPlace
      simp only [parts, get_congr here]
    have length (n : Nat) := length (b.below [Layout.lengths, n]) rfl
    cases a <;> simp only [RowEdit.parentFits, RowEdit.slotBase, length, storage]

/-- `fold_congr` of the checked steps, from a selection under one root. -/
theorem freshFold_congr {tc : TypeCells Ty} {val : Valuation} {s u : Store} {rt : Root → Option Ty} :
    ∀ (steps : List (StepR Ty)) (z x : Sel) (R : Root), under R z → .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep tc val s rt sel a)
        (some z) = some x →
      (∀ n, steps[n]? = some .content → ∀ mid,
        (steps.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a)
          (some z) = some mid → s.root? (anchor mid).root = u.root? (anchor mid).root) →
      s.root? (anchor x).root = u.root? (anchor x).root →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep tc val u rt sel a)
        (some z) = some x
  | [], _, _, _, _, _, h, _, _ => h
  | a :: rest, z, x, R, hz, hd, h, cross, hr => by
    have hrest : .deref ∉ rest := fun m => hd (List.mem_cons_of_mem _ m)
    have walk := RowEdit.fresh_fold _ _ h
    have same : s.root? (anchor z).root = u.root? (anchor z).root := by
      rw [under_anchor hz]
      by_cases hc : .content ∈ a :: rest
      · obtain ⟨n, here, first⟩ := first_content (a :: rest) hc
        cases mid : ((a :: rest).take n).foldl
            (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a) (some z) with
        | none =>
          rw [← List.take_append_drop n (a :: rest), List.foldl_append, mid,
            foldl_none (formationStep tc val s)] at walk
          cases walk
        | some y =>
          have at_ := under_anchor (fold_under (R := R) _ z y hz (fun m => hd (List.mem_of_mem_take m)) first mid)
          have same := cross n here y mid
          rwa [at_] at same
      · have hx := under_anchor (fold_under (R := R) (a :: rest) z x hz hd hc walk)
        rw [hx] at hr
        exact hr
    have step : RowEdit.freshStep tc val s rt z a = RowEdit.freshStep tc val u rt z a := by
      unfold RowEdit.freshStep
      rw [parentFits_congr same, formationStep_congr a (fun q hq => by subst hq; exact same)]
    simp only [List.foldl_cons, Option.bind_some] at h ⊢
    rw [← step]
    cases hy : RowEdit.freshStep tc val s rt z a with
    | none =>
      rw [hy, foldl_none (RowEdit.freshStep tc val s rt)] at h
      cases h
    | some y =>
      rw [hy] at h
      have formed : formationStep tc val s z a = some y := by
        unfold RowEdit.freshStep at hy
        split at hy
        · exact hy
        · cases hy
      have next : ∃ R', under R' y := by
        by_cases hc : a = .content
        · subst hc
          obtain ⟨o, rfl⟩ := selStep_enters (formation_sel formed)
          exact ⟨.frozen o, rfl⟩
        · exact ⟨R, selStep_under hz (fun e => hd (e ▸ List.mem_cons_self)) hc (formation_sel formed)⟩
      obtain ⟨R', hy'⟩ := next
      exact freshFold_congr rest y x R' hy' hrest h (fun n here mid hm => cross (n + 1) here mid (by
        rw [List.take_succ_cons, List.foldl_cons, Option.bind_some, formed]
        exact hm)) hr

omit [DecidableEq Ty] in
/-- A place starts in the current store where it starts at its formation there. -/
theorem start_same (c : Ctx Ty) (st : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty) :
    startSel c (formationStore st st act p.root) act refs p = startSel c st act refs p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam name =>
    show rootSel (st.setRoot (.binding act (entryName name)) (st.root? (.binding act (entryName name)))) act
      (.refParam name) = rootSel st act (.refParam name)
    simp only [rootSel, Store.root?_setRoot_self]
  | _ => rfl

omit [DecidableEq Ty] in
/-- What a place starts at lies under one root. -/
theorem start_under {c : Ctx Ty} {st : Store} {act : ActId} {p : RPlace Ty} {z : Sel}
    (wf : rangesWellFormed st = true) (start : startSel c st act [] p = some z) : ∃ R, under R z := by
  have sibs : SibsO (some z) := by
    unfold startSel at start
    split at start
    · exact RowComparison.stored_sibs wf start
    · exact start ▸ (ov_root_sibs wf p.root).1
  cases z with
  | one q => exact ⟨q.root, rfl⟩
  | elems b es =>
    exact ⟨b.root, rfl, fun e he => by
      obtain ⟨k, rfl⟩ := sibs e he
      rfl⟩

theorem freshStep_deref {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty}
    (z : Sel) : RowEdit.freshStep tc val s rt z .deref = none := by
  cases z <;> first | rfl | simp [RowEdit.freshStep, RowEdit.parentFits]

theorem fresh_fold_deref {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty} :
    ∀ (steps : List (StepR Ty)) (start : Option Sel), .deref ∈ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep tc val s rt sel a)
        start = none
  | [], _, h => by simp at h
  | a :: rest, start, h => by
    simp only [List.foldl_cons]
    by_cases ha : a = .deref
    · subst ha
      have gone : (start.bind fun sel => RowEdit.freshStep tc val s rt sel .deref) = none := by
        cases start <;> simp [freshStep_deref]
      rw [gone]
      exact foldl_none _ rest
    · have hm : .deref ∈ rest := by
        rcases List.mem_cons.mp h with e | m
        · exact absurd e.symm ha
        · exact m
      exact fresh_fold_deref rest _ hm

/-- A fresh resolution has no referent step among its written steps. -/
theorem fresh_noDeref {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty}
    {act : ActId} {refs : List (String × Option Sel)} {p : RPlace Ty} {y : Sel}
    (h : RowEdit.fresh c val entry now rt act refs p = some y) : .deref ∉ (writtenSteps c p).2 := by
  intro m
  unfold RowEdit.fresh at h
  rw [resolve_split, fresh_fold_deref _ _ m] at h
  cases h

omit [DecidableEq Ty] in
theorem holder_none {c : Ctx Ty} {p : RPlace Ty} (hd : .deref ∉ p.steps) : holderOf c p = none := by
  rcases p with ⟨root, steps⟩
  unfold holderOf
  cases root
  case binding r =>
    cases steps with
    | nil => rfl
    | cons a rest =>
      cases a
      case deref => exact absurd List.mem_cons_self hd
      all_goals rfl
  all_goals rfl

omit [DecidableEq Ty] in
theorem holder_some {c : Ctx Ty} {p : RPlace Ty} {r : String} (h : holderOf c p = some r) :
    c.body.isRef r = true ∧ p.root = .binding r ∧ ∃ rest, p.steps = .deref :: rest := by
  rcases p with ⟨root, steps⟩
  unfold holderOf at h
  cases root
  case binding x =>
    cases steps with
    | nil => simp at h
    | cons a rest =>
      cases a
      case deref =>
        dsimp only at h
        split at h
        · rename_i hx
          cases h
          exact ⟨hx, rfl, rest, rfl⟩
        · cases h
      all_goals simp at h
  all_goals simp at h

theorem ownRoot_some {c : Ctx Ty} {p : RPlace Ty} {y : String} (h : ownRoot c p = some y) :
    p.root = .binding y ∧ c.body.isOwn y = true ∧ .deref ∉ p.steps := by
  rcases p with ⟨root, steps⟩
  cases root
  case binding x =>
    simp only [ownRoot] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      refine ⟨rfl, h1, fun m => ?_⟩
      have hm : steps.contains .deref = true := List.contains_iff_mem.mpr m
      rw [hm] at h2
      cases h2
    · cases h
  all_goals simp [ownRoot] at h

/-- The start and written steps of an own-mode binding's place. -/
theorem own_start {c : Ctx Ty} {p : RPlace Ty} {y : String} (h : ownRoot c p = some y) (st : Store)
    (act : ActId) (refs : List (String × Option Sel)) :
    writtenSteps c p = (0, p.steps) ∧ startSel c st act refs p = some (.one (Place.binding act y)) := by
  obtain ⟨root, _, nd⟩ := ownRoot_some h
  have hh := holder_none (c := c) nd
  refine ⟨?_, ?_⟩
  · simp only [writtenSteps, hh]
  · simp only [startSel, hh, root, rootSel]

/-- A selection's type reads the store only at its anchor's root. -/
theorem typed_congr {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {t : Ty} {x : Sel}
    (h : s.root? (anchor x).root = u.root? (anchor x).root) :
    RowEdit.selectionTyped tc s rt t x = RowEdit.selectionTyped tc u rt t x := by
  cases x with
  | one q =>
    simp only [RowEdit.selectionTyped, addressTy_congr (rt := rt) (rt' := rt) (q := q) h rfl]
  | elems q es =>
    simp only [RowEdit.selectionTyped, storageAt_congr (rt := rt) (rt' := rt) (q := q) h rfl]

/-- Where a selection is placed reads the store only at its anchor's root. -/
theorem placed_congr {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {t : Ty} {x : Sel}
    (h : s.root? (anchor x).root = u.root? (anchor x).root) :
    RowEdit.selectionPlaced tc s rt t x = RowEdit.selectionPlaced tc u rt t x := by
  unfold RowEdit.selectionPlaced
  rw [typed_congr h]
  cases x with
  | one q =>
    simp only [wordPos_congr (q := q) fun z (root : z.root = q.root) =>
      addressTy_congr (tc := tc) (s := s) (u := u) (rt := rt) (rt' := rt) (q := z) (by rw [root]; exact h) rfl]
  | elems => rfl

omit [DecidableEq Ty] in
theorem bindingLoc_place {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {y : String}
    {q : Place} (h : concretizesB tc val st act (bindingLoc y : Loc Ty) q = true) :
    q = Place.binding act y := by
  simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places] at h
  first | exact h | exact h.symm

/-- The temporary's reference, which `passedRefsOutside` puts outside the
activation, anchors its selection outside it. -/
theorem anchor_outside {st : Store} {act : ActId} {i : Nat} {v : Held} {x : Sel}
    (wf : passedRefsOutside st act = true) (hv : st.root? (.binding act (tempName "arg" i)) = some v)
    (hx : v.sel? = some x) (y : String) : (anchor x).root ≠ .binding act y := by
  unfold Store.root? at hv
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hv
  have key : e.1 = .binding act (tempName "arg" i) := by simpa using List.find?_some found
  have pass := List.all_eq_true.mp wf e (List.mem_of_find?_eq_some found)
  obtain ⟨r, held⟩ := e
  simp only at key
  subst key
  have ne : ∀ q : Place, outsideAct act q = true → q.root ≠ .binding act y := by
    intro q hq eq
    simp [outsideAct, eq] at hq
  simp only [passedOutside, bne_self_eq_false, Creation.argument_name, Bool.or_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true] at pass
  cases held with
  | owned w => simp [Held.sel?] at hx
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at hx
    subst hx
    exact ne q (by simpa [Held.targets] using pass.1)
  | range b es ks =>
    simp only [Held.sel?, Option.some.injEq] at hx
    subst hx
    have hb : b.toPlace ∈ (Held.range b es ks).support.places := by
      simp [Held.support, Held.base, RefSupport.places]
    exact ne b.toPlace (List.all_eq_true.mp pass.2 b.toPlace hb)

omit [DecidableEq Ty] in
theorem selects_sel {h : Held} {x : Sel} (hs : h.selects x = true) : h.sel? = some x := by
  cases h <;> cases x <;> simp_all [Held.selects, Held.sel?]

omit [DecidableEq Ty] in
theorem held_of {h : Held} {z : Sel} (hz : h.sel? = some z) : h = z.capture h.selectors := by
  cases h with
  | owned w => simp [Held.sel?] at hz
  | ref q ks => cases hz; rfl
  | range b es ks => cases hz; rfl

omit [DecidableEq Ty] in
/-- A written place past a handle starts where its part up to the handle does. -/
theorem cut_steps {c : Ctx Ty} {r : SRoot} {front rest : List (StepR Ty)}
    (nd : .deref ∉ (writtenSteps c ⟨r, front ++ .content :: rest⟩).2) :
    .deref ∉ (.content :: rest : List (StepR Ty)) ∧
    holderOf c ⟨r, front ++ .content :: rest⟩ = holderOf c ⟨r, front⟩ ∧
    (writtenSteps c ⟨r, front ++ .content :: rest⟩).2 = (writtenSteps c ⟨r, front⟩).2 ++ .content :: rest := by
  have tail : .deref ∉ (.content :: rest : List (StepR Ty)) := by
    intro m
    refine nd ?_
    unfold writtenSteps
    split
    · rename_i head tail _ eq
      have eq' : front ++ .content :: rest = head :: tail := eq
      cases front with
      | nil =>
        have eq'' := (List.cons.inj eq').2
        rw [← eq'']
        exact (List.mem_cons.mp m).resolve_left (by simp)
      | cons b front =>
        rw [← (List.cons.inj eq').2]
        exact List.mem_append_right _ m
    · exact List.mem_append_right _ m
  have holder : holderOf c ⟨r, front ++ .content :: rest⟩ = holderOf c ⟨r, front⟩ :=
    FirstEvent.holder_extend c ⟨r, front⟩ _ tail
  have steps : (writtenSteps c ⟨r, front ++ .content :: rest⟩).2 =
      (writtenSteps c ⟨r, front⟩).2 ++ .content :: rest := by
    unfold writtenSteps
    rw [holder]
    cases hh : holderOf c ⟨r, front⟩ with
    | none => rfl
    | some x =>
      obtain ⟨more, eq, _⟩ := RowBinding.holder_shape hh
      cases eq
      rfl
  exact ⟨tail, holder, steps⟩

omit [DecidableEq Ty] in
theorem beforeContent_split : ∀ {steps front : List (StepR Ty)}, beforeContent steps = some front →
    ∃ rest, steps = front ++ .content :: rest
  | [], _, h => by cases h
  | a :: steps, front, h => by
    by_cases hc : a = .content
    · subst hc
      cases h
      exact ⟨steps, rfl⟩
    · have step : beforeContent (a :: steps) = (beforeContent steps).map (a :: ·) := by
        cases a <;> first | rfl | exact absurd rfl hc
      rw [step] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rest, eq⟩ := beforeContent_split ht
      exact ⟨rest, by rw [eq]; rfl⟩

theorem split_at {α : Type} : ∀ (l : List α) (m : Nat) (h : m < l.length),
    l = l.take m ++ l[m] :: l.drop (m + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, m + 1, h => by
    have ih := split_at xs m (Nat.lt_of_succ_lt_succ h)
    rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) ih

/-- Where resolution steps leave a place outside every frozen value to enter
one, they enter it from the handle the place crosses. -/
theorem crossed_first {c : Ctx Ty} {val : Valuation} {st : Store} {act : ActId} {p : RPlace Ty} {z : Sel} {n : Nat}
    {q : Place} (wf : rangesWellFormed st = true) (nd : .deref ∉ (writtenSteps c p).2)
    (start : startSel c st act [] p = some z) (here : (writtenSteps c p).2[n]? = some .content)
    (walk : ((writtenSteps c p).2.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
      formationStep c.tc val st sel a) (some z) = some (.one q)) (nf : q.root.isFrozen = false) :
    q ∈ crossedHandle c.tc c.body val st st act [] p := by
  obtain ⟨m, at_, first⟩ := first_content _ (List.mem_of_getElem? here)
  have len := (List.getElem?_eq_some_iff.mp here).1
  have lenM := (List.getElem?_eq_some_iff.mp at_).1
  rcases Nat.lt_trichotomy m n with lt | rfl | gt
  · exfalso
    have within : m < ((writtenSteps c p).2.take n).length := by rw [List.length_take]; omega
    have cut := split_at ((writtenSteps c p).2.take n) m within
    have get : ((writtenSteps c p).2.take n)[m] = .content := by
      rw [List.getElem_take]
      exact (List.getElem?_eq_some_iff.mp at_).2
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt), get] at cut
    have tail : .deref ∉ ((writtenSteps c p).2.take n).drop (m + 1) :=
      fun h => nd (List.mem_of_mem_take (List.mem_of_mem_drop h))
    rw [cut, List.foldl_append, List.foldl_cons] at walk
    cases mid : ((writtenSteps c p).2.take m).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
        formationStep c.tc val st sel a) (some z) with
    | none =>
      rw [mid, Option.bind_none, foldl_none (formationStep c.tc val st)] at walk
      cases walk
    | some y =>
      rw [mid, Option.bind_some] at walk
      cases next : formationStep c.tc val st y .content with
      | none =>
        rw [next, foldl_none (formationStep c.tc val st)] at walk
        cases walk
      | some w =>
        obtain ⟨o, rfl⟩ := selStep_enters (formation_sel next)
        rw [next] at walk
        have inner := RowComparison.formation_frozen (z := .one ⟨.frozen o, []⟩) wf tail trivial rfl walk
        rw [show (Sel.one q).inFrozen = false from nf] at inner
        cases inner
  · have cut := split_at (writtenSteps c p).2 m lenM
    rw [(List.getElem?_eq_some_iff.mp at_).2] at cut
    generalize (writtenSteps c p).2.take m = front at cut first walk
    generalize (writtenSteps c p).2.drop (m + 1) = rest at cut
    rcases p with ⟨r, ps⟩
    obtain ⟨front0, rfl, free⟩ : ∃ front0, ps = front0 ++ .content :: rest ∧ .content ∉ front0 := by
      cases hh : holderOf c ⟨r, ps⟩ with
      | none => exact ⟨front, by simpa [writtenSteps, hh] using cut, first⟩
      | some x =>
        obtain ⟨more, eq, _⟩ := RowBinding.holder_shape hh
        cases eq
        refine ⟨.deref :: front, ?_, fun h => (List.mem_cons.mp h).elim (fun e => by cases e) first⟩
        have rest : more = front ++ .content :: rest := by simpa [writtenSteps, hh] using cut
        rw [rest]
        rfl
    obtain ⟨_, holder, written⟩ := cut_steps nd
    have same : (writtenSteps c ⟨r, front0⟩).2 = front := List.append_cancel_right (written.symm.trans cut)
    have begin_ : startSel c st act [] ⟨r, front0⟩ = some z := by
      rw [← start]
      unfold startSel
      rw [holder]
    have found : resolvePlaceWith (selStep c.tc val st) c.body st act [] ⟨r, front0⟩ = some (.one q) := by
      rw [resolve_split, same, begin_]
      exact RowBinding.formation_raw _ _ walk
    unfold crossedHandle
    simp only [beforeContent_at free, Option.bind_some, found, nf]
    simp
  · refine absurd (List.mem_of_getElem? (i := n) ?_) first
    rw [List.getElem?_take_of_lt gt]
    exact here

omit [DecidableEq Ty] in
/-- The handle a place crosses in one store, it crosses in another where the
place starts the same and each place the first store leads it to by a prefix of
its steps the other leads it to. -/
theorem crossed_back {c : Ctx Ty} {val : Valuation} {s u : Store} {act : ActId} {p : RPlace Ty} {x : Sel}
    (nd : .deref ∉ (writtenSteps c p).2) (start : startSel c u act [] p = some x)
    (start' : startSel c s act [] p = some x)
    (back : ∀ (front rest : List (StepR Ty)) (q : Place), (writtenSteps c p).2 = front ++ .content :: rest →
      front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep c.tc val u w a) (some x) = some (.one q) →
      front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep c.tc val s w a) (some x) = some (.one q))
    {q : Place} (h : q ∈ crossedHandle c.tc c.body val u u act [] p) :
    q ∈ crossedHandle c.tc c.body val s s act [] p := by
  rcases p with ⟨r, steps⟩
  unfold crossedHandle at h ⊢
  cases cut : beforeContent steps with
  | none => simp [cut] at h
  | some front =>
    obtain ⟨rest, rfl⟩ := beforeContent_split cut
    obtain ⟨_, holder, written⟩ := cut_steps nd
    have same (st : Store) : startSel c st act [] ⟨r, front⟩ = startSel c st act [] ⟨r, front ++ .content :: rest⟩ := by
      unfold startSel
      rw [holder]
    simp only [cut, Option.bind_some] at h ⊢
    cases found : resolvePlaceWith (selStep c.tc val u) c.body u act [] ⟨r, front⟩ with
    | none => simp [found] at h
    | some m =>
      cases m with
      | elems => simp [found] at h
      | one q' =>
        rw [found] at h
        have now : resolvePlaceWith (selStep c.tc val s) c.body s act [] ⟨r, front⟩ = some (.one q') := by
          rw [resolve_split, same, start]  at found
          rw [resolve_split, same, start']
          exact back _ rest q' written found
        rw [now]
        exact h

/-- The key sets and handles an argument temporary keeps lie outside the
activation. -/
theorem selectors_outside {st : Store} {act : ActId} {i : Nat} {v : Held} (wf : passedRefsOutside st act = true)
    (hv : st.root? (.binding act (tempName "arg" i)) = some v) {q : Place} (hq : q ∈ v.selectors) (y : String) :
    q.root ≠ .binding act y := by
  have pass := List.all_eq_true.mp wf _ (ov_root?_mem hv)
  simp only [passedOutside, bne_self_eq_false, Creation.argument_name, Bool.or_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true] at pass
  have out := List.all_eq_true.mp pass.2 q (List.mem_append_right _ hq)
  intro eq
  simp [outsideAct, eq] at out

omit [DecidableEq Ty] in
/-- What a self-call's preparation checks of one reference argument. -/
theorem prepared_at {c : Ctx Ty} {val : Valuation} {act : ActId} {args : List (Arg Ty)}
    {source prepared : Store} (h : preparedRefsMatch c val act args source prepared = true) {i : Nat}
    {p : RPlace Ty} (hi : args[i]? = some (.ref p)) :
    ∃ v x, prepared.root? (.binding act (tempName "arg" i)) = some v ∧
      resolveFormation c val source act [] p = some x ∧ v.selects x = true ∧
      v.selectors = formedSelectors c.tc c.body val source act p := by
  have lt : i < args.length := (List.getElem?_eq_some_iff.mp hi).1
  have one := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  rw [hi] at one
  cases hv : prepared.root? (.binding act (tempName "arg" i)) with
  | none => simp [hv] at one
  | some v =>
    rw [hv] at one
    obtain ⟨x, hx, sel⟩ := any_witness (Bool.and_eq_true_iff.mp one).1
    exact ⟨v, x, rfl, hx, sel, beq_iff_eq.mp (Bool.and_eq_true_iff.mp one).2⟩

/-- The static accesses of a call's argument: its operand's, or its
reference's resolution. -/
def argAccesses (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) : Arg Ty → List (SAccess Ty)
  | .own l => leafAccesses kw c st l
  | .ref p => resolveAccesses kw c st p

theorem call_accesses (c : Ctx Ty) (st : AState Ty) (k fn : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (dest : List String) :
    evAccesses kw c st k (.call fn args writes dest true) = args.flatMap (argAccesses kw c st) ++
      (List.range args.length).map
        (fun j => (⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩ : SAccess Ty)) :=
  rfl

/-- The source check of a reference argument, at the store after the
accesses of the arguments before it. -/
theorem argument_at {c : Ctx Ty} {val : Valuation} {entry : Store} {rt : Store → Root → Option Ty}
    {act : ActId} {before : Nat → Option Store} {s : CaptureState Ty} :
    ∀ (args : List (Arg Ty)) (ts : List Ty) (n i : Nat) (p : RPlace Ty) (t : Ty),
      argumentSources c val entry rt act before s n ts args = true →
      args[i]? = some (.ref p) → ts[i]? = some t →
      (before (n + ((args.take i).flatMap (argAccesses (keyWidths val) c s.input)).length)).any
        (fun now => sourceTyped c val entry now (rt now) act s.refs s.selectors p t) = true
  | [], _, _, _, _, _, _, ha, _ => by simp at ha
  | a :: as, [], _, _, _, _, h, _, _ => by cases a <;> simp [argumentSources] at h
  | a :: as, t0 :: ts, n, 0, p, t, h, ha, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ht
    subst ha
    subst ht
    simp only [argumentSources, Bool.and_eq_true] at h
    simpa using h.1
  | a :: as, t0 :: ts, n, i + 1, p, t, h, ha, ht => by
    simp only [List.getElem?_cons_succ] at ha ht
    cases a with
    | own l =>
      have rest := argument_at as ts (n + (leafAccesses (keyWidths val) c s.input l).length) i p t h ha ht
      simpa [List.take_succ_cons, List.flatMap_cons, argAccesses, Nat.add_assoc] using rest
    | ref q =>
      simp only [argumentSources, Bool.and_eq_true] at h
      have rest := argument_at as ts (n + (resolveAccesses (keyWidths val) c s.input q).length) i p t h.2 ha ht
      simpa [List.take_succ_cons, List.flatMap_cons, argAccesses, Nat.add_assoc] using rest

theorem flatMap_take_le {α β : Type} (f : α → List β) (xs : List α) (i : Nat) :
    ((xs.take i).flatMap f).length ≤ (xs.flatMap f).length := by
  have h : ((xs.take i ++ xs.drop i).flatMap f).length = (xs.flatMap f).length := by
    rw [List.take_append_drop]
  rw [List.flatMap_append, List.length_append] at h
  omega

omit [DecidableEq Ty] in
/-- The events after a node's first self-tail call are scope exits. -/
theorem tailCallEnds_tail {x : Ev Ty} (hx : x.isTailCall = true) (l : List (Ev Ty)) :
    tailCallEnds (x :: l) = l.all Ev.isScopeExit := by
  unfold tailCallEnds
  rw [List.findIdx?_cons, hx]
  simp

omit [DecidableEq Ty] in
theorem tailCallEnds_cons {x : Ev Ty} (hx : x.isTailCall = false) (l : List (Ev Ty)) :
    tailCallEnds (x :: l) = tailCallEnds l := by
  unfold tailCallEnds
  rw [List.findIdx?_cons, hx]
  cases h : List.findIdx? Ev.isTailCall l <;> simp

omit [DecidableEq Ty] in
theorem tail_split {e : Ev Ty} {post : List (Ev Ty)} (he : e.isTailCall = true) :
    ∀ (pre : List (Ev Ty)), tailCallEnds (pre ++ e :: post) = true →
      (∀ x ∈ pre, x.isTailCall = false) ∧ ∀ x ∈ post, x.isScopeExit = true
  | [], h => by
    rw [List.nil_append, tailCallEnds_tail he] at h
    exact ⟨fun x hx => by simp at hx, fun x hx => List.all_eq_true.mp h x hx⟩
  | x :: xs, h => by
    rw [List.cons_append] at h
    cases hx : x.isTailCall with
    | true =>
      rw [tailCallEnds_tail hx] at h
      have last := List.all_eq_true.mp h e (List.mem_append_right _ List.mem_cons_self)
      cases e <;> simp [Ev.isTailCall, Ev.isScopeExit] at he last
    | false =>
      rw [tailCallEnds_cons hx] at h
      obtain ⟨hpre, hpost⟩ := tail_split he xs h
      refine ⟨fun y hy => ?_, hpost⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hpre y hy

theorem exits_none (c : Ctx Ty) : ∀ (post : List (Ev Ty)) (k : Nat) (st : AState Ty),
    (∀ e ∈ post, e.isScopeExit = true) → nodeAccessesFrom kw c k st post = []
  | [], _, _, _ => rfl
  | e :: es, k, st, h => by
    have he := h e List.mem_cons_self
    cases e
    case scopeExit g =>
      simp only [nodeAccessesFrom, evAccesses, List.nil_append]
      exact exits_none c es _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    all_goals simp [Ev.isScopeExit] at he

theorem last_cons {α : Type} : ∀ (l : List α) (a : α), ∃ x, (a :: l).getLast? = some x ∧ (x = a ∨ x ∈ l)
  | [], a => ⟨a, rfl, .inl rfl⟩
  | b :: l, a => by
    obtain ⟨x, hx, mem⟩ := last_cons l b
    refine ⟨x, hx, .inr ?_⟩
    rcases mem with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ m

theorem last_append {α : Type} (l : List α) (a : α) :
    ∀ (pre : List α), (pre ++ a :: l).getLast? = (a :: l).getLast?
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => last_append l a (y :: ys)

omit [DecidableEq Ty] in
theorem last_event {pre post : List (Ev Ty)} {e : Ev Ty} (he : e.isTailCall = true)
    (hpost : ∀ x ∈ post, x.isScopeExit = true) :
    ∃ x, (pre ++ e :: post).getLast? = some x ∧ (x.isTailCall = true ∨ x.isScopeExit = true) := by
  obtain ⟨x, hx, mem⟩ := last_cons post e
  refine ⟨x, (last_append post e pre).trans hx, ?_⟩
  rcases mem with rfl | m
  · exact .inl he
  · exact .inr (hpost x m)

/-- A step whose node ends with a self-tail call or a scope exit leaves no
place to a later step. -/
theorem pending_empty {P : Type} {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P} {e : Ev Ty}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true)
    (last : evs.getLast? = some e) (kind : e.isTailCall = true ∨ e.isScopeExit = true) :
    ctl.pendingDest = [] := by
  have shape : (∃ f as ws dd, e = Ev.call f as ws dd true) ∨ ∃ g, e = Ev.scopeExit g := by
    rcases kind with k | k
    · cases e
      case call f as ws dd tl =>
        cases tl
        · simp [Ev.isTailCall] at k
        · exact .inl ⟨f, as, ws, dd, rfl⟩
      all_goals simp [Ev.isTailCall] at k
    · cases e
      case scopeExit g => exact .inr ⟨g, rfl⟩
      all_goals simp [Ev.isScopeExit] at k
  simp only [controlMatches] at h
  generalize nodeReleases c st0 evs = pr at h
  obtain ⟨rels, ends⟩ := pr
  cases ctl
  case create kind walk value dst next =>
    cases kind <;> rcases shape with ⟨f, as, ws, dd, rfl⟩ | ⟨g, rfl⟩ <;> simp [last] at h
  all_goals first
    | rfl
    | (rcases shape with ⟨f, as, ws, dd, rfl⟩ | ⟨g, rfl⟩ <;> simp [last] at h)

/-- The roots of the activation a self-call's operands and argument
temporaries write: own-mode bindings and argument temporaries. -/
def Written (b : Body Ty) (y : String) : Prop :=
  (∃ t, b.decl? y = some (t, .own)) ∨ ∃ j, y = tempName "arg" j

/-- Two stores hold the same at every root but the activation's `Written`
bindings. -/
def Agree (b : Body Ty) (act : ActId) (s u : Store) : Prop :=
  ∀ R, (∀ y, Written b y → R ≠ .binding act y) → s.root? R = u.root? R

omit [DecidableEq Ty] in
theorem Agree.symm {b : Body Ty} {act : ActId} {s u : Store} (h : Agree b act s u) : Agree b act u s :=
  fun R hR => (h R hR).symm

omit [DecidableEq Ty] in
theorem advance_root {P : Type} {reach : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (h : RowAdvance reach row s a added next t) (R : Root)
    (other : a.kind ≠ .read → a.place.root ≠ R) : t.root? R = s.root? R := by
  rcases h.storeEffect with ⟨rfl, _⟩ | ⟨v, hp, hk, _⟩
  · rfl
  · obtain ⟨w, rfl, _⟩ := HandleCount.put_root_value hp
    exact Store.root?_setRoot_other s w (fun e => other hk e.symm)

/-- The steps a call's analysis makes through its arguments up to one, and
that argument's own check, when no argument is rejected. -/
theorem argsFrom_split (c : Ctx Ty) : ∀ (xs : List (Arg Ty)) (y : Arg Ty) (ys : List (Arg Ty))
    (s : AState Ty) (rs : List OwnRejection),
    (RowEditEvents.argsFrom c (xs ++ y :: ys) s rs).2 = [] →
      ∃ s' evs, RowEditEvents.Steps c s s' evs ∧
        (match y with
         | .own l => (useLeaf c s' l).2 = []
         | .ref p => formationRejection c s' p = none)
  | [], y, ys, s, rs, h => by
    refine ⟨s, [], .refl, ?_⟩
    cases y with
    | own l =>
      rw [List.nil_append, RowEditEvents.argsFrom_own] at h
      exact (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c ys _ _ h)).2
    | ref p =>
      rw [List.nil_append, RowEditEvents.argsFrom_ref] at h
      have clean := (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c ys _ _ h)).2
      show formationRejection c s p = none
      cases hf : formationRejection c s p with
      | none => rfl
      | some r => simp [hf] at clean
  | x :: xs, y, ys, s, rs, h => by
    cases x with
    | own l =>
      rw [List.cons_append, RowEditEvents.argsFrom_own] at h
      obtain ⟨s', evs, steps, last⟩ := argsFrom_split c xs y ys _ _ h
      have clean : (useLeaf c s l).2 = [] :=
        (List.append_eq_nil_iff.mp (RowEditEvents.argsFrom_rs c (xs ++ y :: ys) _ _ h)).2
      obtain ⟨e1, s1, _⟩ := RowEditEvents.useLeaf_steps c s l clean
      exact ⟨s', e1 ++ evs, s1.trans steps, last⟩
    | ref q =>
      rw [List.cons_append, RowEditEvents.argsFrom_ref] at h
      exact argsFrom_split c xs y ys _ _ h

theorem useLeaf_move_clean {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    (h : (useLeaf c st (.use p .move)).2 = []) : consumeRejection c p = none := by
  cases ha : accessRejection c st p <;> cases hc : consumeRejection c p <;>
    simp [useLeaf, ha, hc] at h ⊢

theorem consume_none {c : Ctx Ty} {p : RPlace Ty} (h : consumeRejection c p = none) :
    (∃ y, ownRoot c p = some y) ∨ ∃ z, p.root = .state z := by
  unfold consumeRejection at h
  cases ho : ownRoot c p with
  | some y => exact .inl ⟨y, rfl⟩
  | none =>
    right
    rw [ho] at h
    cases hr : p.root with
    | state z => exact ⟨z, rfl⟩
    | binding x => rw [hr] at h; simp at h
    | refParam x => rw [hr] at h; simp at h
    | constant x => rw [hr] at h; simp at h

/-- A consumption outside an opened state takes from an owned binding
without entering a frozen value [OWN-15, SHARE-1]. -/
theorem consumed_owner {c : Ctx Ty} {p : RPlace Ty} (root : ∀ z, p.root ≠ .state z)
    (ok : consumeRejection c p = none) : (∃ y, ownRoot c p = some y) ∧ .content ∉ p.steps := by
  obtain ⟨y, owner⟩ := (consume_none ok).resolve_right fun ⟨z, hz⟩ => root z hz
  refine ⟨⟨y, owner⟩, fun mem => ?_⟩
  have hit : p.steps.any StepR.isContent = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
  unfold consumeRejection at ok
  rw [owner] at ok
  cases hs : p.steps.any StepR.isSlot <;> simp [hs, hit] at ok

/-- A formation the analysis accepts reads through a valid holder. -/
theorem formation_holder {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty}
    (h : formationRejection c st p = none) :
    (holderOf c p).all (fun r => (st.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  have ha : accessRejection c st p = none := by
    unfold formationRejection at h
    cases hr : refToRefRejection c p with
    | some x => simp [hr] at h
    | none =>
      cases ha : accessRejection c st p with
      | none => rfl
      | some x => simp [hr, ha] at h
  replace ha := access_placed ha
  unfold placeRejection at ha
  split at ha
  · cases ha
  · cases hh : holderOf c p with
    | none => rfl
    | some r =>
      rw [hh] at ha
      cases hf : st.holders.find? (·.name == r) with
      | none => simp [hf] at ha
      | some hd =>
        cases hi : hd.invalid with
        | some why => simp [hf, hi] at ha
        | none => simp [hf, hi]

omit [DecidableEq Ty] in
theorem find_valid_map {hs : List (Holder Ty)} {f : Holder Ty → Holder Ty} {r : String}
    (h : ((hs.map f).find? (·.name == r)).any (·.invalid.isNone) = true)
    (name : ∀ x, (f x).name = x.name)
    (valid : ∀ x, (f x).invalid.isNone = true → x.invalid.isNone = true) :
    (hs.find? (·.name == r)).any (·.invalid.isNone) = true := by
  induction hs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, name] at h ⊢
    cases hx : (x.name == r)
    · first
      | (simp only [hx] at h ⊢; exact ih h)
      | (simp only [hx, Bool.false_eq_true, ite_false] at h ⊢; exact ih h)
    · first
      | (simp only [hx] at h ⊢; exact valid x h)
      | (simp only [hx, ite_true, Option.any_some] at h ⊢; exact valid x h)

/-- A holder valid after an event's judgment steps was valid before them. -/
theorem steps_valid {c : Ctx Ty} {a b : AState Ty} {evs : List (InvEv (Loc Ty) String)}
    (s : RowEditEvents.Steps c a b evs) (r : String)
    (h : (b.holders.find? (·.name == r)).any (·.invalid.isNone) = true) :
    (a.holders.find? (·.name == r)).any (·.invalid.isNone) = true := by
  induction s with
  | refl => exact h
  | invalidate s e why ih =>
    apply ih
    dsimp only [AState.invalidate] at h
    refine find_valid_map h (fun x => by split <;> rfl) (fun x hx => ?_)
    split at hx
    · simp at hx
    · exact hx
  | bind s x ih => exact ih h
  | kill s x ih => exact ih h
  | withBoundWrites s writes ih => exact ih h

end Selections

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A declared name is none of the machine's. -/
theorem declared_name {prog : OwnProgram Ty} (names : namesFormed prog = true) {b : Body Ty} (mem : b ∈ prog) {y : String}
    {m : Ty × BindMode} (h : b.decl? y = some m) : machineName y = false := by
  have body := List.all_eq_true.mp names b mem
  unfold Body.decl? at h
  obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp h
  have same : e.1 = y := by simpa using List.find?_some found
  have inList : y ∈ (b.params ++ b.locals).map (·.1) :=
    List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some found, same⟩
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 y
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl inList))))

theorem decl_not_machine (d : RowRun C P Ty) {y : String} {m : Ty × BindMode} (h : d.b.decl? y = some m) :
    machineName y = false := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  exact declared_name names (List.mem_of_getElem? d.body) h

theorem ref_not_written (d : RowRun C P Ty) {y : String} {t : Ty} (h : d.b.decl? y = some (t, .ref)) :
    ¬ Written d.b y := by
  rintro (⟨t', h'⟩ | ⟨j, rfl⟩)
  · rw [h] at h'
    cases h'
  · have machine := decl_not_machine d h
    rw [Creation.argument_machine] at machine
    cases machine

theorem entry_not_written (d : RowRun C P Ty) (z : String) : ¬ Written d.b (entryName z) := by
  rintro (⟨t, h⟩ | ⟨j, hj⟩)
  · have machine := decl_not_machine d h
    rw [Creation.entry_machine] at machine
    cases machine
  · exact entry_ne_argument z j hj

omit [Code C P] [DecidableEq Ty] in
theorem isRef_decl {b : Body Ty} {r : String} (h : b.isRef r = true) : ∃ t, b.decl? r = some (t, .ref) := by
  unfold Body.isRef at h
  cases hd : b.decl? r with
  | none => simp [hd] at h
  | some m =>
    obtain ⟨t, mode⟩ := m
    cases mode
    case ref => exact ⟨t, rfl⟩
    all_goals simp [hd] at h

theorem rootSel_agree (d : RowRun C P Ty) {s u : Store} (agree : Agree d.b d.f.act s u) {r : SRoot}
    (notState : ∀ z, r ≠ .state z) : rootSel s d.f.act r = rootSel u d.f.act r := by
  cases r with
  | binding y => rfl
  | constant c => rfl
  | refParam z =>
    simp only [rootSel]
    rw [agree _ (fun y hy e => entry_not_written d z (by obtain ⟨_, rfl⟩ := Root.binding.inj e; exact hy))]
  | state z => exact absurd rfl (notState z)

omit [Code C P] in
theorem rootSel_formationStore (entry now : Store) (act : ActId) (z : String) :
    rootSel (formationStore entry now act (.refParam z)) act (.refParam z) = rootSel entry act (.refParam z) := by
  simp only [formationStore, rootSel, Store.root?_setRoot_self]

/-- No place an event of the node names is rooted at an object's state. -/
theorem place_not_state (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {p : RPlace Ty}
    (hp : p ∈ e.places) (z : String) : p.root ≠ .state z := by
  intro hz
  have form := d.reached.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  have shape := List.all_eq_true.mp form.2.2.1 d.b (List.mem_of_getElem? d.body)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  have node := List.all_eq_true.mp shape.1.1.2 d.whole (List.mem_of_getElem? d.atWhole)
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp node e (d.mem_whole he))).1
  have one := List.all_eq_true.mp check p (List.mem_append.mpr (.inl hp))
  rw [hz] at one
  simp at one

omit [Code C P] [DecidableEq Ty] in
theorem ref_place {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : List String}
    {tl : Bool} {p : RPlace Ty} (mem : Arg.ref p ∈ args) : p ∈ (Ev.call fn args writes dest tl).places :=
  List.mem_append_right writes (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)

omit [Code C P] [DecidableEq Ty] in
theorem moved_place {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : List String}
    {tl : Bool} {p : RPlace Ty} {sp : Spell} (mem : Arg.own (.use p sp) ∈ args) :
    p ∈ (Ev.call fn args writes dest tl).places :=
  List.mem_append_right writes (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)

theorem call_typed (d : RowContext C P Ty) {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : List String} (he : Ev.call fn args writes dest true ∈ d.node.evs) :
    fn = d.fn ∧ argsTyped d.R.tc d.b d.b args 0 = true := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  simp only [evTyped] at typed
  cases hf : d.R.prog[fn]? with
  | none => simp [hf] at typed
  | some cb =>
    simp only [hf, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at typed
    obtain ⟨⟨hargs, hfn⟩, _⟩ := typed
    subst hfn
    rw [d.body] at hf
    cases hf
    exact ⟨rfl, hargs⟩

omit [Code C P] in
theorem ref_arg {tc : TypeCells Ty} {b cb : Body Ty} {args : List (Arg Ty)}
    (h : argsTyped tc b cb args 0 = true) {i : Nat} {name : String} {t : Ty}
    (hp : cb.params[i]? = some (name, t, .ref)) : ∃ p, args[i]? = some (.ref p) := by
  simp only [argsTyped, Bool.and_eq_true, beq_iff_eq, Nat.add_zero] at h
  have lt : i < args.length := by
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega
  have one := List.all_eq_true.mp h.2 i (List.mem_range.mpr lt)
  simp only [hp] at one
  cases ha : args[i]? with
  | none => rw [ha] at one; simp at one
  | some arg =>
    cases arg with
    | ref p => exact ⟨p, rfl⟩
    | own l => rw [ha] at one; simp at one

theorem args_clean (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) :
    (RowEditEvents.argsFrom d.context args (pre.foldl (fun s e => (evStep d.context s e).1) d.input) []).2
      = [] := by
  let st := pre.foldl (fun s e => (evStep d.context s e).1) d.input
  have clean : (callStep d.context st args writes dest).2 = [] :=
    event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split hsplit)
  have rs : (callStep d.context st args writes dest).2 =
      (RowEditEvents.argsFrom d.context args st []).2 ++
        (countedRejection d.context d.context.counted
          ((writes.flatMap (resolve (RowEditEvents.argsFrom d.context args st []).1)).map Loc.root)).toList :=
    rfl
  rw [rs] at clean
  exact (List.append_eq_nil_iff.mp clean).1

/-- A moved operand of a self-call is a place of an own-mode binding. -/
theorem moved_owner (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) {p : RPlace Ty}
    (mem : Arg.own (.use p .move) ∈ args) : (∃ y, ownRoot d.context p = some y) ∧ .content ∉ p.steps := by
  have clean := args_clean d hsplit
  have callMem : Ev.call fn args writes dest true ∈ d.node.evs := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  have places : p ∈ (Ev.call fn args writes dest true).places := moved_place mem
  obtain ⟨xs, ys, hxs⟩ := List.append_of_mem mem
  rw [hxs] at clean
  obtain ⟨_, _, _, leaf⟩ := argsFrom_split d.context xs _ ys _ [] clean
  exact consumed_owner (place_not_state d.toRowRun callMem places) (useLeaf_move_clean leaf)

/-- The holder of a self-call's reference argument is valid at the event's input. -/
theorem holder_valid (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) {p : RPlace Ty}
    (mem : Arg.ref p ∈ args) :
    (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  have clean := args_clean d hsplit
  obtain ⟨xs, ys, hxs⟩ := List.append_of_mem mem
  rw [hxs] at clean
  obtain ⟨s', evs, steps, last⟩ := argsFrom_split d.context xs (.ref p) ys _ [] clean
  have valid := formation_holder last
  rw [(d.capturePositions pre).2.2.1]
  cases hh : holderOf d.context p with
  | none => rfl
  | some r =>
    rw [hh] at valid
    exact steps_valid steps r valid

/-- One access of a self-call's event reads, consumes an own-mode binding of
the activation or writes an argument temporary. -/
theorem call_access (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) (x : RowAccess d.toRowRun)
    (lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length)
    (hi : (RowEvent.accesses x.prior).length < (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length) :
    x.access.kind = .read ∨ ∃ y, Written d.b y ∧ x.access.place.root = .binding d.f.act y := by
  obtain ⟨m, hk⟩ := Nat.exists_eq_add_of_le lo
  have hm : m < (evAccesses d.widths d.context (d.captures pre).input pre.length
      (.call fn args writes dest true)).length := by
    omega
  have here : x.atEvent pre (.call fn args writes dest true)
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true))[m] := by
    refine ⟨post, _, _, hsplit, split_at _ m hm, ?_⟩
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)]
    exact hk
  obtain ⟨_, matched, _, operand⟩ := x.positions.2 _ _ _ here
  simp only [accessMatches, Bool.and_eq_true] at matched
  have kind := beq_iff_eq.mp matched.1.1.1
  have locs := matched.2
  have mem : (evAccesses d.widths d.context (d.captures pre).input pre.length
      (.call fn args writes dest true))[m] ∈ args.flatMap (argAccesses d.widths d.context (d.captures pre).input) ++
        (List.range args.length).map
          (fun j => (⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩ : SAccess Ty)) := by
    rw [← call_accesses]
    exact List.getElem_mem hm
  rcases List.mem_append.mp mem with op | tmp
  · obtain ⟨arg, hargs, hin⟩ := List.mem_flatMap.mp op
    cases arg with
    | ref q => exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
    | own l =>
      cases l with
      | lit w => simp [argAccesses, leafAccesses] at hin
      | use q sp =>
        cases sp with
        | bare =>
          simp only [argAccesses, leafAccesses, List.mem_append] at hin
          rcases hin with hin | hin
          · exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
          · exact .inl (kind.trans (valueRead_read hin))
        | move =>
          simp only [argAccesses, leafAccesses, List.mem_append, List.mem_singleton] at hin
          rcases hin with hin | hsa
          · exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
          · right
            obtain ⟨sel, resolved, placed, _⟩ := operand q (by rw [hsa])
            obtain ⟨⟨y, owner⟩, nc⟩ := moved_owner d hsplit hargs
            obtain ⟨_, own, nd⟩ := ownRoot_some owner
            obtain ⟨written, start⟩ := own_start owner
              (formationStore d.m.store x.before d.f.act q.root) d.f.act (boundSoFar d.f.act x.prior)
            have walk := (resolve_split _ d.context _ _ _ q).symm.trans resolved
            rw [written, start] at walk
            have inside := fold_under (R := .binding d.f.act y) q.steps (.one (Place.binding d.f.act y)) sel
              rfl nd nc walk
            exact ⟨y, .inl (RowEditEvents.isOwn_decl own), under_places inside placed⟩
  · obtain ⟨j, _, hj⟩ := List.mem_map.mp tmp
    rw [← hj] at locs
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at locs
    exact .inr ⟨tempName "arg" j, .inr ⟨j, rfl⟩, congrArg Place.root (bindingLoc_place locs.1)⟩

theorem tail_total (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (hpost : ∀ x ∈ post, x.isScopeExit = true) :
    (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length := by
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [d.access_count, hsplit, splitAt, List.length_append, ← hn, hi, nodeAccessesFrom,
    List.length_append, exits_none d.context post _ _ hpost, List.length_nil, Nat.add_zero]

theorem tail_stop (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) :
    (d.captures (pre ++ [e])).accesses = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
  have hi := (d.capturePositions pre).1
  have finish : (d.captures (pre ++ [e])).accesses = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index e).length := by
    unfold RowRun.captures capturesThrough
    rw [List.foldl_append]
    rfl
  rw [finish, hi]

/-- The stores from the event's input to the row's end agree but at the
activation's `Written` bindings. -/
theorem agree_chain (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (total : (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length)
    {k : Nat} {s1 : Store} (lo : (d.captures pre).accesses ≤ k) (h1 : d.snapshot k = some s1) :
    ∀ (n : Nat) (s2 : Store), k + n ≤ (RowEvent.accesses d.events).length → d.snapshot (k + n) = some s2 →
      Agree d.b d.f.act s1 s2
  | 0, s2, _, h2 => by
    rw [Nat.add_zero, h1] at h2
    cases h2
    exact fun _ _ => rfl
  | n + 1, s2, hle, h2 => by
    obtain ⟨x, hx⟩ := d.access_at (k + n) (by omega)
    have before : d.snapshot (k + n) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have after : d.snapshot (k + n + 1) = some x.after := by
      rw [← hx]
      exact x.snapshot_after
    have prev := agree_chain d hsplit total lo h1 n x.before (by omega) before
    rw [← Nat.add_assoc, after] at h2
    cases h2
    intro R hR
    rw [prev R hR]
    refine (advance_root x.advance R ?_).symm
    intro hk
    rcases call_access d hsplit x (by omega) (by omega) with read | ⟨y, written, root⟩
    · exact absurd read hk
    · rw [root]
      exact fun e => hR y written e.symm

theorem agree_between (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (total : (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length)
    {k k' : Nat} {s1 s2 : Store} (lo : (d.captures pre).accesses ≤ k) (le : k ≤ k')
    (hi : k' ≤ (RowEvent.accesses d.events).length) (h1 : d.snapshot k = some s1)
    (h2 : d.snapshot k' = some s2) : Agree d.b d.f.act s1 s2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  exact agree_chain d hsplit total lo h1 n s2 hi h2

theorem pending_of_step (d : RowDone C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (hpost : ∀ x ∈ post, x.isScopeExit = true) : d.ctl.pendingDest = [] := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨e, last, kind⟩ := last_event (pre := pre) (e := .call fn args writes dest true) rfl hpost
  rw [← hsplit] at last
  exact pending_empty acts.2 last kind

omit [Code C P] in
theorem findSome_congr {α β : Type} {f g : α → Option β} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?_cons, same x List.mem_cons_self,
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

omit [Code C P] in
theorem find_congr {α : Type} {f g : α → Bool} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.find?_cons, same x List.mem_cons_self,
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

/-- The declared types of a stack's roots agree in stores that agree but at
the running activation's `Written` bindings: an atomic statement's binding,
which types an object's state, is a reference variable. -/
theorem rootTy_agree (d : RowContext C P Ty) {s u : Store} (agree : Agree d.b d.f.act s u) :
    d.R.rootTy d.st.frames s = d.R.rootTy d.st.frames u := by
  have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
  funext r
  cases r <;> try rfl
  case state o =>
    unfold Realized.rootTy stackRootTy
    apply findSome_congr
    intro g hg
    cases hb : (d.R.nodeOf g.point).bind (fun (fn, _) => d.R.prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply find_congr
        intro x atomic
        rw [agree (.binding g.act x)]
        intro y written eq
        obtain ⟨act, same⟩ := Root.binding.inj eq
        have frame := unique g hg act
        subst g
        have body : b = d.b := by simpa [d.point, d.body] using hb.symm
        subst b
        obtain ⟨t, decl⟩ := RowEditEvents.atomic_ref d.toRowRun atomic
        exact ref_not_written d.toRowRun decl (by rw [same]; exact written)
      rw [eq]

omit [DecidableEq Ty] in
theorem lookup_names {f : RefCapture Ty → Option Sel} :
    ∀ (l : List (RefCapture Ty)) (r : String) (o : Option Sel),
      (l.map fun b => (b.name, f b)).lookup r = some o → r ∈ l.map RefCapture.name
  | [], _, _, h => by simp at h
  | b :: bs, r, o, h => by
    by_cases hb : r = b.name
    · subst hb
      exact List.mem_cons_self
    · have ne : (r == b.name) = false := by
        cases h' : (r == b.name)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hb
      have rest : (bs.map fun b => (b.name, f b)).lookup r = some o := by
        simpa [List.lookup, ne] using h
      exact List.mem_cons_of_mem _ (lookup_names bs r o rest)

theorem capture_names (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store) :
    ∀ (pre : List (Ev Ty)) (s : CaptureState Ty) (r : String),
      r ∈ (pre.foldl (captureEvent c val act before) s).rev.map RefCapture.name →
      r ∈ s.rev.map RefCapture.name ∨ r ∈ pre.flatMap Ev.boundRefs
  | [], _, _, h => .inl h
  | e :: es, s, r, h => by
    rcases capture_names c val act before es (captureEvent c val act before s e) r h with h | h
    · have step : (captureEvent c val act before s e).rev.map RefCapture.name =
          e.boundRefs.reverse ++ s.rev.map RefCapture.name := by
        simp [captureEvent, List.map_reverse, Function.comp_def]
      rw [step, List.mem_append, List.mem_reverse] at h
      rcases h with h | h
      · exact .inr (List.mem_flatMap.mpr ⟨e, List.mem_cons_self, h⟩)
      · exact .inl h
    · rw [List.flatMap_cons]
      exact .inr (List.mem_append_right _ h)

/-- A name the node's earlier events bound is one of its source binders. -/
theorem bound_of_lookup (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (hsplit : d.node.evs = pre ++ e :: post) {r : String} {o : Option Sel}
    (h : (d.captures pre).refs.lookup r = some o) : r ∈ d.node.evs.flatMap Ev.boundRefs := by
  have names := lookup_names _ r o h
  rcases capture_names d.context (d.R.val d.m d.f) d.f.act d.snapshot pre ⟨d.input, 0, 0, []⟩ r names
    with h | h
  · simp at h
  · rw [hsplit, List.flatMap_append]
    exact List.mem_append_left _ h

/-- The start of an argument's resolution, in the stores of the event's
input and of the end of its operands. -/
theorem start_agree (d : RowContext C P Ty) {s u : Store} (agree : Agree d.b d.f.act s u) {p : RPlace Ty}
    (notState : ∀ z, p.root ≠ .state z) :
    startSel d.context s d.f.act [] p = startSel d.context u d.f.act [] p := by
  unfold startSel
  cases hh : holderOf d.context p with
  | some r =>
    obtain ⟨isRef, _, _⟩ := holder_some hh
    obtain ⟨tr, decl⟩ := isRef_decl isRef
    simp only [List.lookup]
    rw [agree _ (fun y hy e => ref_not_written d.toRowRun decl
      (by obtain ⟨_, rfl⟩ := Root.binding.inj e; exact hy))]
  | none =>
    dsimp only
    exact rootSel_agree d.toRowRun agree notState

/-- The start of an argument's fresh resolution at its operand, from the
node's earlier bindings and the entry's targets, is its start after the
operands. -/
theorem start_now (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s source now : Store}
    {prior : List RowEvent} {p : RPlace Ty}
    (hsplit : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (sSource : Agree d.b d.f.act s source) (nowSource : Agree d.b d.f.act now source)
    (sourceEnd : Agree d.b d.f.act source d.store)
    (entryEnd : ∀ name, rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
    (notState : ∀ z, p.root ≠ .state z) (started : startSel d.context source d.f.act [] p ≠ none) :
    startSel d.context (formationStore d.m.store now d.f.act p.root) d.f.act (d.captures pre).refs p =
      startSel d.context source d.f.act [] p := by
  unfold startSel at started ⊢
  cases hh : holderOf d.context p with
  | some r =>
    obtain ⟨isRef, root, _⟩ := holder_some hh
    obtain ⟨tr, decl⟩ := isRef_decl isRef
    have notW : ∀ y, Written d.b y → Root.binding d.f.act r ≠ .binding d.f.act y :=
      fun y hy eq => ref_not_written d.toRowRun decl (by obtain ⟨_, rfl⟩ := Root.binding.inj eq; exact hy)
    rw [hh] at started
    simp only [List.lookup] at started ⊢
    rw [root]
    simp only [formationStore]
    cases hl : (d.captures pre).refs.lookup r with
    | none =>
      dsimp only
      rw [nowSource _ notW]
    | some o =>
      dsimp only
      cases hsr : source.root? (.binding d.f.act r) with
      | none => simp [hsr] at started
      | some held =>
        cases hz : held.sel? with
        | none => simp [hsr, hz] at started
        | some z =>
          have atS : s.root? (.binding d.f.act r) = some (z.capture held.selectors) :=
            (sSource _ notW).trans (hsr.trans (congrArg some (held_of hz)))
          rcases id cut with ⟨_, _, row, path, _⟩
          have newest := RowBinding.prefix_newest path (d.cut_claims cut) d.f.act r atS
          have lookupEq := d.written_lookup (x := r) cut (bound_of_lookup d.toRowRun hsplit hl)
            (decl_not_machine d.toRowRun decl)
          rw [lookupEq, hl] at newest
          rcases newest with bad | good
          · cases bad
          · simp only [Option.bind_some, hz]
            exact Option.some.inj good
  | none =>
    dsimp only
    generalize p.root = root at notState ⊢
    cases root with
    | binding y => rfl
    | constant c => rfl
    | refParam z =>
      rw [rootSel_formationStore, ← entryEnd z]
      exact (rootSel_agree d.toRowRun sourceEnd (r := .refParam z) (fun _ h => by cases h)).symm
    | state z => exact absurd rfl (notState z)

end Row

end RowTail

open RowTail in
/-- Part 4d, #1572. Each reference argument of a self-call selects the
selection its argument temporary holds in the store the row leaves: at the
event's input, at its operand with the node's earlier bindings, and after the
operands. -/
theorem rowTailSelections : RowTailSelections := by
  intro C P Ty _ _ d pre fn args writes dest post s prior
  dsimp only
  intro hsplit cut
  -- Only scope exits follow the call.
  have formed := d.binding_formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  have ends := formed.2.2.1
  rw [hsplit] at ends
  obtain ⟨_, hpost⟩ := tail_split (post := post) (e := .call fn args writes dest true) rfl pre ends
  -- The positions: the preparation's store is the one the row leaves.
  have total := tail_total d.toRowContext hsplit hpost
  have stopEq := tail_stop d.toRowRun pre (.call fn args writes dest true)
  have final := RowPrefixReferencesProof.final_snapshot d.toRowContext
  obtain ⟨count, source, prepared, hsource, hprepared, matchArgs⟩ :=
    d.preparation_positions d.savedSelections pre fn args writes dest post hsplit
  have stopTotal : (d.captures (pre ++ [.call fn args writes dest true])).accesses =
      (RowEvent.accesses d.events).length := by
    rw [stopEq, total]
  rw [stopTotal, final] at hprepared
  cases hprepared
  obtain ⟨_, entryEnd, wfEnd⟩ := rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1
  have outside : passedRefsOutside d.store d.f.act = true :=
    (Bool.and_eq_true_iff.mp
      (show (passedRefsOutside d.store d.f.act && rangesWellFormed d.store) = true from wfEnd)).1
  have hs : d.snapshot (d.captures pre).accesses = some s :=
    (d.position_of_boundary pre s prior cut).2.2.2.1
  refine ⟨pending_of_step d hsplit hpost, ?_⟩
  intro i name t param
  have callMem : Ev.call fn args writes dest true ∈ d.node.evs := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨fnEq, typedArgs⟩ := call_typed d.toRowContext callMem
  subst fnEq
  obtain ⟨p, hp⟩ := ref_arg typedArgs param
  have hmem : Arg.ref p ∈ args := List.mem_of_getElem? hp
  -- The selection the temporary holds after the operands and at the end.
  obtain ⟨v, x, hv, hx, sel, keys⟩ := prepared_at matchArgs hp
  have hvx : v.sel? = some x := selects_sel sel
  have away : ∀ y, (anchor x).root ≠ .binding d.f.act y := anchor_outside outside hv hvx
  have anchorEq : ∀ {u w : Store}, Agree d.b d.f.act u w → u.root? (anchor x).root = w.root? (anchor x).root :=
    fun h => h _ (fun y _ => away y)
  -- The check at the argument's operand.
  have sources : argumentSources d.context (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames) d.f.act
      d.snapshot (d.captures pre) (d.captures pre).accesses (paramTys d.R.prog d.fn) args = true :=
    d.event_source_checks hsplit
  have tyAt : (paramTys d.R.prog d.fn)[i]? = some t := by
    simp [paramTys, d.body, param]
  obtain ⟨now, hnow, typedNow⟩ := any_witness (argument_at args _ _ i p t sources hp tyAt)
  replace hnow : d.snapshot ((d.captures pre).accesses +
      ((args.take i).flatMap (argAccesses d.widths d.context (d.captures pre).input)).length) = some now := hnow
  obtain ⟨y, hy, ty⟩ := any_witness typedNow
  have ty := placed_of_source ty
  have nd := fresh_noDeref hy
  have notState : ∀ z, p.root ≠ .state z := place_not_state d.toRowRun callMem (ref_place hmem)
  -- The stores agree between the positions.
  have takeLe := flatMap_take_le (argAccesses d.widths d.context (d.captures pre).input) args i
  have hsource' : d.snapshot ((d.captures pre).accesses +
      (args.flatMap (argAccesses d.widths d.context (d.captures pre).input)).length) = some source := hsource
  have count' : (d.captures (pre ++ [.call d.fn args writes dest true])).accesses =
      (d.captures pre).accesses + (args.flatMap (argAccesses d.widths d.context (d.captures pre).input)).length +
        args.length := count
  have A1 := agree_between d.toRowContext hsplit total (Nat.le_refl _) (Nat.le_add_right _ _) (by omega) hs hsource'
  have A2 := agree_between d.toRowContext hsplit total (Nat.le_add_right _ _) (Nat.add_le_add_left takeLe _)
    (by omega) hnow hsource'
  have A3 := agree_between d.toRowContext hsplit total (Nat.le_add_right _ _) (by omega) (Nat.le_refl _) hnow final
  have A4 := agree_between d.toRowContext hsplit total (Nat.le_add_right _ _) (by omega) (Nat.le_refl _) hsource' final
  -- The resolution after the operands, from its start.
  have srcFold : (writtenSteps d.context p).2.foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
      formationStep d.context.tc (d.R.val d.m d.f) source sel a) (startSel d.context source d.f.act [] p) =
        some x := by
    have h := hx
    unfold resolveFormation at h
    rw [resolve_split] at h
    exact h
  cases hz : startSel d.context source d.f.act [] p with
  | none =>
    rw [hz, foldl_none] at srcFold
    cases srcFold
  | some z =>
    rw [hz] at srcFold
    -- The handles the resolution crosses lie outside the activation, or in a frozen value.
    have sourceRanges := (RowPrefixReferencesProof.held_at_cut d.toRowContext
      (rowPrefixBindings C P Ty d.toRowContext).1 (by rw [total]; omega) hsource')
    have sourceRanges : rangesWellFormed source = true := (Bool.and_eq_true_iff.mp
      (show (passedRefsOutside source d.f.act && rangesWellFormed source) = true from sourceRanges)).2
    have cross : ∀ n, (writtenSteps d.context p).2[n]? = some .content → ∀ mid,
        ((writtenSteps d.context p).2.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
          formationStep d.context.tc (d.R.val d.m d.f) source sel a) (some z) = some mid →
        ∀ y, (anchor mid).root ≠ .binding d.f.act y := by
      intro n here mid walk y eq
      cases mid with
      | elems b es =>
        have whole := srcFold
        rw [← List.take_append_drop n (writtenSteps d.context p).2, List.foldl_append, walk,
          List.drop_eq_getElem?_toList_append, here] at whole
        simp only [Option.toList_some, List.singleton_append, List.foldl_cons, Option.bind_some] at whole
        rw [show formationStep d.context.tc (d.R.val d.m d.f) source (.elems b es) .content = none from rfl,
          foldl_none (formationStep d.context.tc (d.R.val d.m d.f) source)] at whole
        cases whole
      | one q =>
        have nf : q.root.isFrozen = false := by rw [show q.root = .binding d.f.act y from eq]; rfl
        refine selectors_outside outside hv (q := q) ?_ y eq
        rw [keys]
        exact List.mem_append_right _ (crossed_first sourceRanges nd hz here walk nf)
    -- At the event's input.
    have atS : resolveFormation d.context (d.R.val d.m d.f) s d.f.act [] p = some x := by
      unfold resolveFormation
      rw [resolve_split, start_agree d.toRowContext A1 notState, hz]
      exact fold_congr _ z x nd srcFold (fun n here mid walk => A1.symm _ fun y _ => cross n here mid walk y)
        (anchorEq A1.symm)
    -- At the argument's operand, with the node's earlier bindings.
    have freshNow := RowEdit.fresh_resolves hy
    rw [resolve_split, start_now d.toRowContext hsplit cut A1 A2 A4 entryEnd notState (by rw [hz]; simp)] at freshNow
    rw [hz] at freshNow
    have toNow := fold_congr _ z x nd srcFold (fun n here mid walk => A2.symm _ fun y _ => cross n here mid walk y)
      (anchorEq A2.symm)
    have yx : y = x := Option.some.inj (freshNow.symm.trans toNow)
    rw [yx] at hy ty
    -- Each prefix up to a handle selects the same in each store.
    have prefixes (w : Store) (A : Agree d.b d.f.act source w) (n : Nat)
        (here : (writtenSteps d.context p).2[n]? = some .content) :
        ∃ m, ((writtenSteps d.context p).2.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
            formationStep d.context.tc (d.R.val d.m d.f) source sel a) (some z) = some m ∧
          ((writtenSteps d.context p).2.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
            formationStep d.context.tc (d.R.val d.m d.f) w sel a) (some z) = some m ∧
          ∀ y, (anchor m).root ≠ .binding d.f.act y := by
      cases src : ((writtenSteps d.context p).2.take n).foldl (fun (acc : Option Sel) a => acc.bind fun sel =>
          formationStep d.context.tc (d.R.val d.m d.f) source sel a) (some z) with
      | none =>
        have whole := srcFold
        rw [← List.take_append_drop n (writtenSteps d.context p).2, List.foldl_append, src,
          foldl_none (formationStep d.context.tc (d.R.val d.m d.f) source)] at whole
        cases whole
      | some m =>
        have out := cross n here m src
        refine ⟨m, rfl, fold_congr _ z m (fun h => nd (List.mem_of_mem_take h)) src (fun k at_ mid walk => ?_)
          (A _ fun y _ => out y), out⟩
        have inside : k < n ∧ (writtenSteps d.context p).2[k]? = some .content := by
          rw [List.getElem?_take] at at_
          split at at_
          · exact ⟨‹_›, at_⟩
          · cases at_
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt inside.1)] at walk
        exact A _ fun y _ => cross k inside.2 mid walk y
    -- The checked formation, and the handle it crosses, at the event's input.
    have freshAtS : RowEdit.fresh d.context (d.R.val d.m d.f) s s (d.typesIn now (d.captures pre) p) d.f.act [] p =
        some x := by
      have checked := hy
      unfold RowEdit.fresh at checked ⊢
      rw [resolve_split, start_now d.toRowContext hsplit cut A1 A2 A4 entryEnd notState (by rw [hz]; simp), hz]
        at checked
      rw [resolve_split, start_same, start_agree d.toRowContext A1 notState, hz]
      obtain ⟨R, under⟩ := start_under sourceRanges hz
      refine freshFold_congr _ z x R under nd checked (fun n here mid walk => ?_)
        ((anchorEq A2).trans (anchorEq A1).symm)
      obtain ⟨m, _, atNow, out⟩ := prefixes now A2.symm n here
      obtain rfl : m = mid := Option.some.inj (atNow.symm.trans walk)
      exact (A2 _ fun y _ => out y).trans (A1 _ fun y _ => out y).symm
    have keysAtS : ∀ k ∈ v.selectors, k ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) s d.f.act p := by
      intro k hk
      rw [keys] at hk
      rcases List.mem_append.mp hk with own | crossed
      · refine List.mem_append_left _ ?_
        suffices same : pathSelectors source d.f.act (fun _ => none) p = pathSelectors s d.f.act (fun _ => none) p from
          same ▸ own
        rcases p with ⟨root, steps⟩
        cases root with
        | binding r =>
          cases steps with
          | nil => rfl
          | cons a rest =>
            cases a with
            | deref =>
              have isRef : d.context.body.isRef r = true := by
                cases h : d.context.body.isRef r with
                | true => rfl
                | false =>
                  exfalso
                  apply nd
                  simp [writtenSteps, holderOf, h]
              obtain ⟨_, decl⟩ := isRef_decl isRef
              show ((source.root? (.binding d.f.act r)).map Held.selectors).getD [] =
                ((s.root? (.binding d.f.act r)).map Held.selectors).getD []
              rw [A1 (.binding d.f.act r) (fun y hy e => ref_not_written d.toRowRun decl (by
                obtain ⟨_, rfl⟩ := Root.binding.inj e
                exact hy))]
            | _ => rfl
        | refParam r =>
          show ((source.root? (.binding d.f.act (entryName r))).map Held.selectors).getD [] =
            ((s.root? (.binding d.f.act (entryName r))).map Held.selectors).getD []
          rw [A1 (.binding d.f.act (entryName r)) (fun y hy e => entry_not_written d.toRowRun r (by
            obtain ⟨_, rfl⟩ := Root.binding.inj e
            exact hy))]
        | constant _ | state _ => rfl
      · refine List.mem_append_right _ (crossed_back (c := d.context) nd hz
          ((start_agree d.toRowContext A1 notState).trans hz) (fun front rest q split mid => ?_) crossed)
        have here : (writtenSteps d.context p).2[front.length]? = some .content := by simp [split]
        have cut : (writtenSteps d.context p).2.take front.length = front := by simp [split]
        obtain ⟨m, atSource, atS, _⟩ := prefixes s A1.symm front.length here
        rw [cut] at atSource atS
        obtain rfl : m = .one q := Option.some.inj ((RowBinding.formation_raw front (some z) atSource).symm.trans mid)
        exact RowBinding.formation_raw front (some z) atS
    -- The type in the store the row leaves.
    have typedEnd : x.inFrozen = true ∨
        RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t x = true := by
      cases side : x.inFrozen with
      | true => exact .inl rfl
      | false =>
        rw [← rootTy_agree d.toRowContext A3, ← placed_congr (anchorEq A3)]
        exact .inr ((RowEdit.selectionPlaced_root (z := x) (RowEdit.reachTy_of side)).symm.trans ty)
    refine ⟨p, v, x, hp, hv, hvx, atS, nd, holder_valid d.toRowContext hsplit hmem, typedEnd, now, source, d.store,
      hnow, hy, hsource, hx, ?_, hv, keysAtS, freshAtS,
      (rootTy_agree d.toRowContext A2).trans (rootTy_agree d.toRowContext A1).symm⟩
    rw [stopTotal]
    exact final

/-- A step whose node makes no self-tail call leaves no argument temporary of
its activation holding a reference [FN-10]. -/
theorem RowDone.noPreparedRefs_of_noTail {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (d : RowDone C P Ty) (none : d.node.evs.any Ev.isTailCall = false) :
    noPreparedRefs d.store d.f.act = true := by
  have h := (stepLeaves_parts d.stepChecks.2).noPreparedRefs
  rw [none, Bool.false_or] at h
  exact h

end Kernel
