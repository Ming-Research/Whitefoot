import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowEditFacts
import Whitefoot.OwnProofs.HandleCount

/-!
# Part L4, block D: a self-call's operands

Between the event's input and the row's end, a self-call's row reads the
operands and consumes moved own-mode bindings of the activation, and the scope
exit after the call makes no access (`tailCallEnds`). So the stores of those
positions agree at every root but the activation's own-mode bindings (`Agree`).
The resolution of an argument starts at a reference variable or a root that no
such write reaches, and every step after its start keeps the start's root, so
it selects the same in each of those stores.
-/

namespace Kernel

variable {kw : KeyWidths}
namespace RowOperands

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

theorem get_congr {s u : Store} {p : Place} (h : s.root? p.root = u.root? p.root) :
    s.get? p = u.get? p := by
  unfold Store.get?
  rw [h]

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
/-- A step other than a referent step selects under the root it starts at. -/
theorem selStep_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {R : Root} {z y : Sel}
    {a : StepR Ty} (hz : under R z) (ha : a ≠ .deref) (h : selStep tc val st z a = some y) :
    under R y := by
  cases z with
  | one q =>
    have hq : q.root = R := hz
    cases a
    case deref => exact absurd rfl ha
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
theorem fold_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {R : Root} :
    ∀ (steps : List (StepR Ty)) (z x : Sel), under R z → .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val st sel a)
        (some z) = some x →
      under R x
  | [], z, x, hz, _, h => by
    have same : z = x := Option.some.inj h
    subst same
    exact hz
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
      exact fold_under rest y x (selStep_under hz ha (formation_sel hy)) hrest h

omit [DecidableEq Ty] in
/-- Resolution steps without a referent step select the same in two stores
that hold the same at the root of what they select. -/
theorem fold_congr {tc : TypeCells Ty} {val : Valuation} {s u : Store} :
    ∀ (steps : List (StepR Ty)) (z x : Sel), .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val s sel a)
        (some z) = some x →
      s.root? (anchor x).root = u.root? (anchor x).root →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => formationStep tc val u sel a)
        (some z) = some x
  | [], _, _, _, h, _ => h
  | a :: rest, z, x, hd, h, hr => by
    have hrest : .deref ∉ rest := fun m => hd (List.mem_cons_of_mem _ m)
    have same : formationStep tc val s z a = formationStep tc val u z a := by
      apply formationStep_congr
      intro q hq
      subst hq
      have hx := under_anchor (fold_under (R := q.root) (a :: rest) (.one q) x rfl hd h)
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
      exact fold_congr rest y x hrest h hr

/-- Where the resolution of a written place starts: the selection its
reference variable holds, an earlier binding of the node first, or its root's. -/
def startSel (c : Ctx Ty) (st : Store) (act : ActId) (refs : List (String × Option Sel))
    (p : RPlace Ty) : Option Sel :=
  match holderOf c p with
  | some r =>
    match refs.lookup r with
    | some sel => sel
    | none => (st.root? (.binding act r)).bind Held.sel?
  | none => rootSel st act p.root

omit [DecidableEq Ty] in
/-- A resolution is its start followed by the steps written below it. -/
theorem resolve_split (step : Sel → StepR Ty → Option Sel) (c : Ctx Ty) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) :
    resolvePlaceWith step c.body st act refs p =
      (writtenSteps c p).2.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a)
        (startSel c st act refs p) := by
  rcases p with ⟨root, steps⟩
  cases root
  case binding r =>
    cases steps with
    | nil => rfl
    | cons a rest =>
      cases a
      case deref =>
        cases hr : c.body.isRef r <;>
          simp [resolvePlaceWith, writtenSteps, holderOf, startSel, hr] <;>
          first | rfl | (cases List.lookup r refs <;> rfl)
      all_goals rfl
  all_goals rfl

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

omit [DecidableEq Ty] in
theorem route_congr {tc : TypeCells Ty} {s u : Store} {R : Root} (h : s.root? R = u.root? R) :
    ∀ (l : Path) (q : Place) (t : Ty), q.root = R → RowEdit.route tc s q t l = RowEdit.route tc u q t l
  | [], _, _, _ => rfl
  | i :: rest, q, t, hq => by
    have hg : s.get? q = u.get? q := get_congr (by rw [hq]; exact h)
    have r1 : ∀ a, RowEdit.route tc s (q.below [i]) a rest = RowEdit.route tc u (q.below [i]) a rest :=
      fun a => route_congr h rest (q.below [i]) a hq
    rw [RowEdit.route, RowEdit.route]
    cases rest with
    | nil => simp only [hg, r1]
    | cons j tail =>
      have r2 : ∀ e, RowEdit.route tc s (q.below [i, j]) e tail =
          RowEdit.route tc u (q.below [i, j]) e tail :=
        fun e => route_congr h tail (q.below [i, j]) e hq
      simp only [hg, r1, r2]
termination_by l => l.length

omit [DecidableEq Ty] in
theorem addressTy_congr {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.addressTy tc s rt q = RowEdit.addressTy tc u rt' q := by
  unfold RowEdit.addressTy
  rw [ht]
  congr 1
  funext t
  exact route_congr h q.path ⟨q.root, []⟩ t rfl

omit [DecidableEq Ty] in
theorem storageAt_congr {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.storageAt tc s rt q = RowEdit.storageAt tc u rt' q := by
  unfold RowEdit.storageAt
  rw [addressTy_congr h ht]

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

omit [DecidableEq Ty] in
theorem selects_sel {h : Held} {x : Sel} (hs : h.selects x = true) : h.sel? = some x := by
  cases h <;> cases x <;> simp_all [Held.selects, Held.sel?]

omit [DecidableEq Ty] in
theorem held_of {h : Held} {z : Sel} (hz : h.sel? = some z) : h = z.capture h.selectors := by
  cases h with
  | owned w => simp [Held.sel?] at hz
  | ref q ks => cases hz; rfl
  | range b es ks => cases hz; rfl

/-- The static accesses of a call's argument: its operand's, or its
reference's resolution. -/
def argAccesses (kw : KeyWidths) (c : Ctx Ty) (st : AState Ty) : Arg Ty → List (SAccess Ty)
  | .own l => leafAccesses kw c st l
  | .ref p => resolveAccesses kw c st p

theorem call_accesses (c : Ctx Ty) (st : AState Ty) (k fn : Nat) (args : List (Arg Ty))
    (writes : List (RPlace Ty)) (dest : Option String) :
    evAccesses kw c st k (.call fn args writes dest true) = args.flatMap (argAccesses kw c st) :=
  rfl

/-- The source check of a reference argument, at the store after the
accesses of the arguments before it. -/
theorem argument_at {c : Ctx Ty} {val : Valuation} {entry : Store} {rt : Store → Root → Option Ty}
    {act : ActId} {before : Nat → Option Store} {s : CaptureState Ty} :
    ∀ (args : List (Arg Ty)) (ts : List Ty) (n i : Nat) (p : RPlace Ty) (t : Ty),
      argumentSources c val entry rt act before s n ts args = true →
      args[i]? = some (.ref p) → ts[i]? = some t →
      (before (n + ((args.take i).flatMap (argAccesses (keyWidths val) c s.input)).length)).any
        (fun now => sourceTyped c val entry now (rt now) act s.refs p t) = true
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

theorem split_at {α : Type} : ∀ (l : List α) (m : Nat) (h : m < l.length),
    l = l.take m ++ l[m] :: l.drop (m + 1)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, m + 1, h => by
    have ih := split_at xs m (Nat.lt_of_succ_lt_succ h)
    rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) ih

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

/-- The roots of the activation a self-call's operands write: its own-mode
bindings. -/
def Written (b : Body Ty) (y : String) : Prop :=
  ∃ t, b.decl? y = some (t, .own)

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

theorem decl_not_machine (d : RowRun C P Ty) {y : String} {m : Ty × BindMode} (h : d.b.decl? y = some m) :
    machineName y = false := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  unfold Body.decl? at h
  obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp h
  have same : e.1 = y := by simpa using List.find?_some found
  have inList : y ∈ (d.b.params ++ d.b.locals).map (·.1) :=
    List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some found, same⟩
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 y
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl inList))))

omit [Code C P] [DecidableEq Ty] in
theorem ref_not_written {b : Body Ty} {y : String} {t : Ty} (h : b.decl? y = some (t, .ref)) :
    ¬ Written b y := by
  rintro ⟨t', h'⟩
  rw [h] at h'
  cases h'

theorem entry_not_written (d : RowRun C P Ty) (z : String) : ¬ Written d.b (entryName z) := by
  rintro ⟨t, h⟩
  have machine := decl_not_machine d h
  rw [Creation.entry_machine] at machine
  cases machine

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
theorem ref_place {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : Option String}
    {tl : Bool} {p : RPlace Ty} (mem : Arg.ref p ∈ args) : p ∈ (Ev.call fn args writes dest tl).places :=
  List.mem_append_right writes (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)

omit [Code C P] [DecidableEq Ty] in
theorem moved_place {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : Option String}
    {tl : Bool} {p : RPlace Ty} {sp : Spell} (mem : Arg.own (.use p sp) ∈ args) :
    p ∈ (Ev.call fn args writes dest tl).places :=
  List.mem_append_right writes (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)

theorem call_typed (d : RowContext C P Ty) {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : Option String} (he : Ev.call fn args writes dest true ∈ d.node.evs) :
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
    {writes : List (RPlace Ty)} {dest : Option String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) :
    (RowEditEvents.argsFrom d.context args (pre.foldl (fun s e => (evStep d.context s e).1) d.input) []).2
      = [] := by
  let st := pre.foldl (fun s e => (evStep d.context s e).1) d.input
  have clean : (callStep d.context st args writes dest).2 = [] :=
    event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split hsplit)
  have rs : (callStep d.context st args writes dest).2 =
      (RowEditEvents.argsFrom d.context args st []).2 ++
        (countedRejection d.context d.context.counted
          ((writes.flatMap (resolve (RowEditEvents.argsFrom d.context args st []).1)).map Loc.root)).toList := by
    cases dest <;> rfl
  rw [rs] at clean
  exact (List.append_eq_nil_iff.mp clean).1

/-- A moved operand of a self-call is a place of an own-mode binding. -/
theorem moved_owner (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : Option String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post) {p : RPlace Ty}
    (mem : Arg.own (.use p .move) ∈ args) : ∃ y, ownRoot d.context p = some y := by
  have clean := args_clean d hsplit
  have callMem : Ev.call fn args writes dest true ∈ d.node.evs := by
    rw [hsplit]
    exact List.mem_append_right _ List.mem_cons_self
  have places : p ∈ (Ev.call fn args writes dest true).places := moved_place mem
  obtain ⟨xs, ys, hxs⟩ := List.append_of_mem mem
  rw [hxs] at clean
  obtain ⟨_, _, _, leaf⟩ := argsFrom_split d.context xs _ ys _ [] clean
  rcases consume_none (useLeaf_move_clean leaf) with owner | ⟨z, hz⟩
  · exact owner
  · exact absurd hz (place_not_state d.toRowRun callMem places z)

/-- The holder of a self-call's reference argument is valid at the event's input. -/
theorem holder_valid (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : Option String}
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

/-- One access of a self-call's event reads or consumes an own-mode binding of
the activation. -/
theorem call_access (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : Option String}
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
  have mem : (evAccesses d.widths d.context (d.captures pre).input pre.length
      (.call fn args writes dest true))[m] ∈ args.flatMap (argAccesses d.widths d.context (d.captures pre).input) := by
    rw [← call_accesses]
    exact List.getElem_mem hm
  obtain ⟨arg, hargs, hin⟩ := List.mem_flatMap.mp mem
  cases arg with
  | ref q => exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
  | own l =>
    cases l with
    | lit w => simp [argAccesses, leafAccesses] at hin
    | use q sp =>
      cases sp with
      | bare =>
        simp only [argAccesses, leafAccesses, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | hin
        · exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
        · rw [hin] at kind
          exact .inl kind
      | move =>
        simp only [argAccesses, leafAccesses, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | hsa
        · exact .inl (kind.trans (RowEditEvents.allRead_resolveAccesses _ _ _ _ hin))
        · right
          obtain ⟨sel, resolved, placed, _⟩ := operand q (by rw [hsa])
          obtain ⟨y, owner⟩ := moved_owner d hsplit hargs
          obtain ⟨_, own, nd⟩ := ownRoot_some owner
          obtain ⟨written, start⟩ := own_start owner
            (formationStore d.m.store x.before d.f.act q.root) d.f.act (boundSoFar d.f.act x.prior)
          have walk := (resolve_split _ d.context _ _ _ q).symm.trans resolved
          rw [written, start] at walk
          have inside := fold_under (R := .binding d.f.act y) q.steps (.one (Place.binding d.f.act y)) sel
            rfl nd walk
          exact ⟨y, RowEditEvents.isOwn_decl own, under_places inside placed⟩

theorem tail_total (d : RowContext C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : Option String}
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
    {writes : List (RPlace Ty)} {dest : Option String}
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
    {writes : List (RPlace Ty)} {dest : Option String}
    (hsplit : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (total : (RowEvent.accesses d.events).length = (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length)
    {k k' : Nat} {s1 s2 : Store} (lo : (d.captures pre).accesses ≤ k) (le : k ≤ k')
    (hi : k' ≤ (RowEvent.accesses d.events).length) (h1 : d.snapshot k = some s1)
    (h2 : d.snapshot k' = some s2) : Agree d.b d.f.act s1 s2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  exact agree_chain d hsplit total lo h1 n s2 hi h2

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
        exact ref_not_written decl (by rw [same]; exact written)
      rw [eq]

end Row

end RowOperands

end Kernel
