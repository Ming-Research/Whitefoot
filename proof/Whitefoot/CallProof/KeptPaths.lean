module

public import Whitefoot.ArgumentStatements
public import Whitefoot.CallProof.Walks
public import Whitefoot.OwnProofs.FormedFit

/-!
# One path in two stores [REF-1, REF-4]

Where the storages a path steps through select alike in a later store
(`Store.KeepsStorage`), a path that stands there within its bounds and shapes
still does, and selects what it did or, through a page that gained elements,
what that begins (`location_keeps`). Each step reads the storage it steps from
and no other (`formation_keeps`), and a step after a page goes on from the
elements the page had.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {s u : Store} {act : ActId}

/-! ## Lengths that grow -/

theorem prefix_trans {x y z : Sel} (h : x.IsPrefix y) (k : y.IsPrefix z) : x.IsPrefix z := by
  cases x <;> cases y <;> cases z <;> simp only [Sel.IsPrefix] at h k ⊢
  · exact h.trans k
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun e => (h.2.2 e).trans (k.2.2 (h.1 ▸ e))⟩

theorem offsets_prefix {lo hi hi' : Nat} (h : hi ≤ hi') : offsets lo hi <+: offsets lo hi' := by
  have grown : List.range (hi - lo) <+: List.range (hi' - lo) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_right h lo)
    rw [hk, List.range_add]
    exact List.prefix_append _ _
  exact grown.map _

theorem pageCount_mono {b n n' : Nat} (h : n ≤ n') : pageCount b n ≤ pageCount b n' :=
  Nat.div_le_div_right (by omega)

/-- A descriptor is read of a value. -/
theorem desc_owned {q : Place} {x : Nat × Nat × Nat} (h : descriptor s q = some x) :
    ∃ v, s.get? q = some (.owned v) := by
  have word := (ov_desc_words (n := x.1) (hh := x.2.1) (c := x.2.2) h).1
  have here : ∀ held, s.get? q = some held → held.targets = none := by
    intro held hg
    obtain ⟨root, path⟩ := q
    cases path with
    | nil =>
      have hr : s.root? root = some held := hg
      cases held with
      | owned v => rfl
      | _ => simp [wordAt, Place.below, Store.get?, hr] at word
    | cons i path =>
      cases hr : s.root? root with
      | none => simp [Store.get?, hr] at hg
      | some k =>
        cases k with
        | owned v =>
          simp only [Store.get?, hr] at hg
          obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp hg
          rfl
        | _ => simp [Store.get?, hr] at hg
  cases hg : s.get? q with
  | none =>
    have some_ := FormedFit.desc_holds h
    simp [Store.holds, hg] at some_
  | some held =>
    cases held with
    | owned v => exact ⟨v, rfl⟩
    | _ => cases here _ hg

omit [DecidableEq T] in
/-- Two stores that agree at a place's root keep its storage alike. -/
theorem keeps_congr {s' u' : Store} {w : Place} (h : Store.KeepsStorage tc s u w)
    (hs : s'.root? w.root = s.root? w.root) (hu : u'.root? w.root = u.root? w.root) :
    Store.KeepsStorage tc s' u' w := by
  have desc : ∀ {a b : Store}, a.root? w.root = b.root? w.root → descriptor a w = descriptor b w := by
    intro a b e
    have word : ∀ i, wordAt a w i = wordAt b w i := fun i => by
      unfold wordAt
      rw [get_congr (p := w.below [i]) e]
    simp only [descriptor, word]
  unfold Store.KeepsStorage at h ⊢
  rw [desc hs, desc hu, get_congr hs, get_congr hu]
  exact h

/-! ## One step -/

omit [DecidableEq T] in
theorem formation_parts {a : StepR T} {z y : Sel} (h : formationStep tc val s z a = some y) :
    z.stepBound tc val s a = true ∧ z.stepShaped tc val s a = true ∧ selStep tc val s z a = some y := by
  unfold formationStep at h
  split at h
  · rename_i both
    obtain ⟨b, sh⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨b, sh, h⟩
  · cases h

omit [DecidableEq T] in
theorem formation_of {a : StepR T} {z y : Sel} (b : z.stepBound tc val s a = true)
    (sh : z.stepShaped tc val s a = true) (h : selStep tc val s z a = some y) :
    formationStep tc val s z a = some y := by
  unfold formationStep
  rw [b, sh]
  exact h

omit [DecidableEq T] in
/-- A step that is formed where its storage is kept is formed later, from the
elements it had and those placed since. -/
theorem formation_keeps {a : StepR T} {z y : Sel} (nd : a ≠ .deref) (plain : a.isNamed = false)
    (kept : ∀ w, z = .one w → a.readsStorage = true → Store.KeepsStorage tc s u w)
    (h : formationStep tc val s z a = some y) :
    ∃ y', formationStep tc val u z a = some y' ∧ y.IsPrefix y' := by
  cases z with
  | elems b es =>
    exact ⟨y, (formationStep_congr a fun q e => by cases e).symm.trans h, Sel.IsPrefix.refl y⟩
  | one w =>
    obtain ⟨b, sh, sel⟩ := formation_parts h
    -- What a storage that a subscript or a part steps from keeps of its descriptor.
    have desc : a.readsStorage = true → ∀ {n hd c}, descriptor s w = some (n, hd, c) →
        ∃ n', descriptor u w = some (n', hd, c) ∧ n ≤ n' ∧ (n ≤ c → n' ≤ c) :=
      fun reads {n hd c} d => (kept w rfl reads).1 n hd c d
    cases a with
    | deref => exact absurd rfl nd
    | part => cases plain
    | measure => cases plain
    | field i => exact ⟨y, formation_of rfl rfl (formation_sel h), Sel.IsPrefix.refl y⟩
    | payload v i => exact ⟨y, formation_of rfl rfl (formation_sel h), Sel.IsPrefix.refl y⟩
    | content =>
      simp only [selStep] at sel
      split at sel
      · rename_i o here
        have same := (kept w rfl rfl).2.2.2 o here
        refine ⟨y, formation_of rfl rfl ?_, Sel.IsPrefix.refl y⟩
        simp only [selStep, same]
        exact sel
      · cases sel
    | key i =>
      simp only [selStep] at sel
      split at sel
      · rename_i k t ps e
        obtain ⟨k', t', ps', e'⟩ := (kept w rfl rfl).2.1 _ _ _ e
        refine ⟨y, formation_of rfl rfl ?_, Sel.IsPrefix.refl y⟩
        simp only [selStep, e']
        exact sel
      · cases sel
    | keys i =>
      simp only [selStep] at sel
      split at sel
      · rename_i k t ps e
        obtain ⟨k', t', ps', e'⟩ := (kept w rfl rfl).2.1 _ _ _ e
        refine ⟨y, formation_of rfl rfl ?_, Sel.IsPrefix.refl y⟩
        simp only [selStep, e']
        exact sel
      · cases sel
    | index t i =>
      simp only [selStep] at sel
      obtain ⟨⟨n, hd, c⟩, d, eq⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨n', d', le, cap⟩ := desc rfl d
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words d).1, Option.any_some, decide_eq_true_eq] at b
      simp only [Sel.stepShaped, Sel.lenShaped, d, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at sh
      refine ⟨y, formation_of ?_ ?_
        (by simp only [selStep]; exact Option.bind_eq_some_iff.mpr ⟨_, d', eq⟩), Sel.IsPrefix.refl y⟩
      · simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq]
        exact Nat.lt_of_lt_of_le b le
      · simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨sh.1, cap sh.2⟩
    | range t lo hi =>
      simp only [selStep] at sel
      obtain ⟨⟨n, hd, c⟩, d, eq⟩ := Option.map_eq_some_iff.mp sel
      obtain ⟨n', d', le, cap⟩ := desc rfl d
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words d).1, Option.any_some, decide_eq_true_eq] at b
      simp only [Sel.stepShaped, Sel.lenShaped, d, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at sh
      refine ⟨y, formation_of ?_ ?_
        (by simp only [selStep]; exact Option.map_eq_some_iff.mpr ⟨_, d', eq⟩), Sel.IsPrefix.refl y⟩
      · simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq]
        exact Nat.le_trans b le
      · simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨sh.1.1, cap sh.1.2⟩, sh.2⟩
    | page t k =>
      simp only [selStep] at sel
      obtain ⟨⟨n, hd, c⟩, d, eq⟩ := Option.map_eq_some_iff.mp sel
      obtain ⟨n', d', le, cap⟩ := desc rfl d
      simp only [Sel.stepBound, Sel.pageBound, (ov_desc_words d).1, Option.any_some, Bool.and_eq_true,
        decide_eq_true_eq] at b
      simp only [Sel.stepShaped, Sel.lenShaped, d, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at sh
      refine ⟨.elems (w.run.advance (val k * tc.pageSize t)) (slotPlaces (tc.subscript t) w hd c
          (offsets (val k * tc.pageSize t) (min ((val k + 1) * tc.pageSize t) n'))), formation_of ?_ ?_
        (by simp only [selStep]; exact Option.map_eq_some_iff.mpr ⟨_, d', rfl⟩), ?_⟩
      · simp only [Sel.stepBound, Sel.pageBound, (ov_desc_words d').1, Option.any_some, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨b.1, Nat.lt_of_lt_of_le b.2 (pageCount_mono le)⟩
      · simp only [Sel.stepShaped, Sel.lenShaped, d', Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨sh.1.1, cap sh.1.2⟩, sh.2⟩
      · subst eq
        have more : min ((val k + 1) * tc.pageSize t) n ≤ min ((val k + 1) * tc.pageSize t) n' :=
          Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) le⟩
        exact ⟨rfl, (offsets_prefix more).map _, fun e => by cases (show false = true from e)⟩
    | segAll t =>
      simp only [selStep] at sel
      obtain ⟨⟨n, hd, c⟩, d, eq⟩ := Option.map_eq_some_iff.mp sel
      obtain ⟨n', d', _, _⟩ := desc rfl d
      exact ⟨y, formation_of rfl sh
        (by simp only [selStep]; exact Option.map_eq_some_iff.mpr ⟨_, d', eq⟩), Sel.IsPrefix.refl y⟩
    | segment t i =>
      simp only [selStep] at sel
      split at sel
      · rename_i v n hd c hv d
        obtain ⟨n', d', le, _⟩ := desc rfl d
        obtain ⟨v', hv'⟩ := desc_owned d'
        have extent := (kept w rfl rfl).2.2.1 t (val i) v v' hv hv'
        simp only [Sel.stepBound, Sel.len?, (ov_desc_words d).1, Option.any_some, decide_eq_true_eq] at b
        refine ⟨y, formation_of ?_ ?_ ?_, Sel.IsPrefix.refl y⟩
        · simp only [Sel.stepBound, Sel.len?, (ov_desc_words d').1, Option.any_some, decide_eq_true_eq]
          exact Nat.lt_of_lt_of_le b le
        · simp only [Sel.stepShaped, hv, d] at sh
          simp only [Sel.stepShaped, hv', d', extent]
          exact sh
        · simp only [selStep, hv', d', extent]
          exact sel
      · cases sel

/-! ## The steps of a path -/

omit [DecidableEq T] in
theorem steps_keeps {ts : List (StepR T)} {z x : Sel} (plain : PlainSteps ts) (nd : .deref ∉ ts)
    (kept : ∀ as a bs w, ts = as ++ a :: bs → stepsFrom tc val s z as = some (.one w) → a.readsStorage = true →
      Store.KeepsStorage tc s u w)
    (h : stepsFrom tc val s z ts = some x) : ∃ x', stepsFrom tc val u z ts = some x' ∧ x.IsPrefix x' := by
  induction ts generalizing z with
  | nil => exact ⟨x, h, Sel.IsPrefix.refl x⟩
  | cons a ts ih =>
    obtain ⟨y, formed, rest⟩ := from_cons h
    have rest' : .deref ∉ ts := fun m => nd (List.mem_cons_of_mem _ m)
    obtain ⟨y', formed', py⟩ := formation_keeps (fun e => nd (e ▸ List.mem_cons_self))
      (plain a List.mem_cons_self)
      (fun w e reads => kept [] a ts w rfl (congrArg some e) reads) formed
    obtain ⟨x₁, one, px⟩ := ih (fun b hb => plain b (List.mem_cons_of_mem _ hb)) rest'
      (fun as b bs w e hw reads => kept (a :: as) b bs w (congrArg (List.cons a) e) (cons_from formed hw) reads) rest
    obtain ⟨x₂, two, px'⟩ := steps_prefix py rest' one
    exact ⟨x₂, cons_from formed' two, prefix_trans px px'⟩

/-- A resolved place that stands, and whose storages are kept, stands later. -/
theorem place_keeps {p : RPlace T} {x : Sel} (plain : PlainSteps p.steps)
    (root : rootSel u act p.root = rootSel s act p.root)
    (kept : ∀ as a bs w, p.steps = as ++ a :: bs → concretize tc val s act ⟨p.root, as⟩ = some (.one w) →
      a.readsStorage = true → Store.KeepsStorage tc s u w)
    (h : p.Stands tc val s act x) : ∃ x', p.Stands tc val u act x' ∧ x.IsPrefix x' := by
  obtain ⟨r, ts⟩ := p
  obtain ⟨nd, z, hz, steps⟩ := steps_of_stands h
  obtain ⟨x', steps', pre⟩ := steps_keeps plain nd
    (fun as a bs w e hw reads => kept as a bs w e
      (stands_of_steps (fun m => nd (by
        have e : ts = as ++ a :: bs := e
        rw [e]
        exact List.mem_append_left _ m)) hz hw).2 reads) steps
  exact ⟨x', stands_of_steps nd (root.trans hz) steps', pre⟩

theorem encloses_prefix {y y' : Sel} {ts : List Place} {base : Option RunBase} (pre : y.IsPrefix y')
    (h : EnclosesIn s (some y) ts base) : EnclosesIn s (some y') ts base := by
  have under : ∀ q, Covered s (some y) q → Covered s (some y') q := by
    rintro q (⟨p, hp, cov⟩ | ⟨p, hp, chain⟩)
    · exact .inl ⟨p, prefix_cell pre hp, cov⟩
    · exact .inr ⟨p, prefix_reach pre hp, chain⟩
  refine ⟨fun q hq => under q (h.1 q hq), fun q hq => ?_⟩
  rcases h.2 q hq with low | ⟨_, es, eq, hp, hk⟩
  · exact .inl (under q low)
  · cases eq
    cases y' with
    | one => cases pre
    | elems b es' =>
      cases pre.1
      exact .inr ⟨_, es', rfl, hp, hk⟩

/-- A target beyond the anchor may depend on a handle hidden by the
cover. Keep the recorded handle's value and the intermediate objects of
one chain from it. Other fields of the anchor may change. -/
def ChainKept (s u : Store) (y : Sel) (q : Place) : Prop :=
  ∃ p ∈ y.reach, ∃ h o xs x, p.covers h = true ∧ s.get? h = some (.owned (.handle o)) ∧
    u.get? h = s.get? h ∧ q.root = .frozen x ∧ Leads s h xs x ∧
    ∀ z ∈ xs, u.root? (.frozen z) = s.root? (.frozen z)

/-- Only the intermediate objects are traversed. The last step identifies
the target without reading its contents. -/
theorem leads_kept {p : Place} {xs : List ObjId} {x : ObjId} (h : Leads s p xs x)
    (same : u.get? p = s.get? p) (roots : ∀ z ∈ xs, u.root? (.frozen z) = s.root? (.frozen z)) :
    Leads u p xs x := by
  induction h with
  | last here =>
    obtain ⟨v, get, mem⟩ := here
    exact .last ⟨v, same.trans get, mem⟩
  | past here _ ih =>
    obtain ⟨v, get, mem⟩ := here
    exact .past ⟨v, same.trans get, mem⟩
      (ih (roots _ List.mem_cons_self) (fun z hz => roots z (List.mem_cons_of_mem _ hz)))

theorem chain_entered {y : Sel} {q : Place} (h : ChainKept s u y q) : EnteredO u (some y) q := by
  obtain ⟨p, hp, _, _, xs, x, cover, _, same, root, leads, roots⟩ := h
  exact ⟨p, hp, xs, x, root, (leads_kept leads same roots).above cover⟩

/-- The physical part of enclosure is independent of store contents.
A frozen target outside it needs the chain for that particular target. -/
theorem kept_enclosure {y : Sel} {sel : Sel} (enc : EnclosesIn s (some y) sel.places sel.base?)
    (chains : ∀ q, (q ∈ sel.places ∨ ∃ b, sel.base? = some b ∧ q = b.toPlace) → ¬ Under (some y) q →
      EnteredO s (some y) q → ChainKept s u y q) : EnclosesIn u (some y) sel.places sel.base? := by
  have carry : ∀ q, (q ∈ sel.places ∨ ∃ b, sel.base? = some b ∧ q = b.toPlace) →
      Covered s (some y) q → Covered u (some y) q := by
    intro q mem h
    by_cases physical : Under (some y) q
    · exact .inl physical
    · exact .inr (chain_entered (chains q mem physical (h.resolve_left physical)))
  refine ⟨fun q hq => carry q (.inl hq) (enc.1 q hq), fun b hb => ?_⟩
  exact (enc.2 b hb).imp_left (carry b (.inr ⟨b, hb, rfl⟩))

/-- A location that meets its bounds and shapes, and whose storages are kept,
does later, and selects what it did or what that begins. -/
theorem location_keeps {l : Loc T} {targets : Nat × String → Option Sel} {x : Sel} (plain : PlainSteps l.allSteps)
    (root : rootSel u act l.known.root = rootSel s act l.known.root)
    (kept : ∀ (l' : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) → step.readsStorage = true →
      l'.select tc val s act targets = some (.one w) → Store.KeepsStorage tc s u w)
    (held : l.heldAt tc val s act targets = true) (target : l.targetHeld tc val s act targets = true)
    (hx : l.select tc val s act targets = some x)
    (hidden : ∀ a t suffix crossed sel y, l = .cover a t suffix crossed → targets t = some sel →
      concretize tc val s act a = some y → ∀ q, (q ∈ sel.places ∨ ∃ b, sel.base? = some b ∧ q = b.toPlace) →
      ¬ Under (some y) q → EnteredO s (some y) q → ChainKept s u y q) :
    l.heldAt tc val u act targets = true ∧ l.targetHeld tc val u act targets = true ∧
      ∃ x', l.select tc val u act targets = some x' ∧ x.IsPrefix x' := by
  -- The known prefix, whole.
  have prefix_ : PlainSteps l.known.steps → ∀ {y : Sel}, l.known.Stands tc val s act y →
      ∃ y', l.known.Stands tc val u act y' ∧ y.IsPrefix y' := fun plain {y} h =>
    place_keeps plain root (fun as a bs w e hw reads => kept (.path ⟨l.known.root, as⟩) a bs w (.inr (by
      show Loc.path ⟨l.known.root, (as ++ [a]) ++ bs⟩ = .path l.known
      rw [List.append_assoc]
      exact congrArg (fun ss => Loc.path ⟨l.known.root, ss⟩) e.symm)) reads hw) h
  cases l with
  | path p =>
    obtain ⟨x', ⟨held', sel⟩, pre⟩ := prefix_ plain (show p.Stands tc val s act x from ⟨held, hx⟩)
    exact ⟨held', rfl, x', sel, pre⟩
  | cover a t suffix measured =>
    have cut := ViewsProof.cut_of_held held target hx a.steps.length
    rw [show (Loc.cover a t suffix measured).known.take a.steps.length = a from ViewsProof.take_whole a] at cut
    obtain ⟨y, sy, _⟩ := cut_stands cut
    obtain ⟨y', sy', py⟩ := prefix_ (fun b hb => plain b (List.mem_append_left _ hb)) sy
    simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    obtain ⟨⟨_, no⟩, steps⟩ := held
    have nd : .deref ∉ suffix := fun mem => by
      rw [List.contains_iff_mem.mpr mem] at no
      cases no
    cases e : targets t with
    | none => simp [Loc.targetHeld, e] at target
    | some sel =>
      simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true] at target
      simp only [e, Option.all_some] at steps
      simp only [Loc.select, e] at hx
      obtain ⟨x', walk, pre⟩ := steps_keeps (u := u) (fun b hb => plain b (List.mem_append_right _ hb)) nd
        (fun as b bs w eq hw reads => kept (.cover a t as measured) b bs w
          (.inl (by
            show Loc.cover a t ((as ++ [b]) ++ bs) measured = .cover a t suffix measured
            rw [List.append_assoc]
            exact congrArg (fun ss => Loc.cover a t ss measured) eq.symm)) reads
          (by simp only [Loc.select, e]; exact fold_steps hw)) (ViewsProof.stepsFrom_of_held steps hx)
      refine ⟨?_, ?_, x', ?_, pre⟩
      · simp only [Loc.heldAt, Bool.and_eq_true, Bool.not_eq_true', e, Option.all_some]
        exact ⟨⟨sy'.1, no⟩, held_steps walk⟩
      · simp only [Loc.targetHeld, e, Option.any_some, Bool.and_eq_true]
        refine ⟨target.1, cover_iff.mpr ?_⟩
        rw [show concretize tc val u act a = some y' from sy'.2]
        have enc := cover_iff.mp target.2
        rw [show concretize tc val s act a = some y from sy.2] at enc
        exact encloses_prefix py (kept_enclosure enc (hidden a t suffix measured sel y rfl e sy.2))
      · simp only [Loc.select, e]
        exact fold_steps walk

/-- A location that selects outside every frozen value reached none through its
target, so its storages alone keep it. -/
theorem location_keeps_ordinary {l : Loc T} {targets : Nat × String → Option Sel} {x : Sel}
    (hwf : rangesWellFormed s = true) (plain : PlainSteps l.allSteps)
    (root : rootSel u act l.known.root = rootSel s act l.known.root)
    (kept : ∀ (l' : Loc T) (step : StepR T) (ts : List (StepR T)) (w : Place),
      ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) → step.readsStorage = true →
      l'.select tc val s act targets = some (.one w) → Store.KeepsStorage tc s u w)
    (held : l.heldAt tc val s act targets = true) (target : l.targetHeld tc val s act targets = true)
    (hx : l.select tc val s act targets = some x) (nf : x.inFrozen = false) :
    l.heldAt tc val u act targets = true ∧ l.targetHeld tc val u act targets = true ∧
      ∃ x', l.select tc val u act targets = some x' ∧ x.IsPrefix x' := by
  refine location_keeps plain root kept held target hx ?_
  intro a t suffix crossed sel y eq ht _ q mem _ entered
  obtain ⟨_, _, _, o, frozen, _⟩ := entered
  rw [eq] at held target hx
  obtain ⟨sel', F⟩ := ViewsProof.fromTarget held target hx
  obtain rfl := Option.some.inj (ht.symm.trans F.target)
  have sibs := (ViewsProof.formed_sibs F.formed).1
  have inside : sel.inFrozen = true := by
    rcases mem with mem | ⟨b, hb, at_⟩
    · exact (ov_place_frozen sibs mem).symm.trans (congrArg Root.isFrozen frozen)
    · cases sel with
      | one => cases hb
      | elems c es =>
        cases hb
        exact (congrArg (fun p : Place => p.root.isFrozen) at_).symm.trans (congrArg Root.isFrozen frozen)
  exact absurd (ov_fold_frozen hwf sibs F.noDeref F.walk (.inl inside)) (by simp [nf])

end CallProof
end Kernel
