import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Overlap

/-!
# Part L4, block E (#926): joins and loop heads keep the frame invariant, and the start agrees

The forward pass reads only earlier outputs. Its final tables therefore give
the inputs used at every node. At a loop head the settled summary also
accounts for every backedge, including one back to node zero.
-/

namespace Kernel

namespace Joins

variable {Ty : Type} [DecidableEq Ty]

abbrev Summaries (Ty : Type) := List (Nat × List (Holder Ty))

variable {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
  {extra : Summaries Ty} {po : PassOut Ty}

def incoming (b : Body Ty) (po : PassOut Ty) (j : Nat) :=
  (preds b j).filterMap fun i => (po.outs[i]?).bind id

def input (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passInput (ctxAt tc pr b j) (incoming b po j) (summaryAt extra j)

def output (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passEvents (ctxAt tc pr b j) (input tc pr b extra po j).1 ((b.nodes[j]?).getD {}).evs

structure Recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) : Prop where
  before : po.ins[j]? = some (some (input tc pr b extra po j).1)
  after : po.outs[j]? = some (some (output tc pr b extra po j).1)
  clean : po.rejections = [] → (input tc pr b extra po j).2 = []

omit [DecidableEq Ty] in
theorem earlier {i j : Nat} (hi : i ∈ preds b j) : i < j :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem read_old {α : Type} (xs : List α) (x : α) {i j : Nat} (h : i < j) :
    (xs.set j x)[i]? = xs[i]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons a xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem read_new {α : Type} (xs : List α) (x : α) {j : Nat} (h : j < xs.length) :
    (xs.set j x)[j]? = some x := by
  induction xs generalizing j with
  | nil => simp at h
  | cons a xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem filter_eq {α β : Type} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem input_step {j k : Nat} (h : j ≤ k) :
    input tc pr b extra (passStep tc pr b extra po k) j = input tc pr b extra po j := by
  unfold input incoming
  congr 1
  apply filter_eq
  intro i hi
  simp only [passStep, read_old _ _ (Nat.lt_of_lt_of_le (earlier hi) h)]

def firstNodes (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) : PassOut Ty :=
  (List.range n).foldl (passStep tc pr b extra)
    { ins := List.replicate b.nodes.length none, outs := List.replicate b.nodes.length none, rejections := [] }

theorem recorded_first (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) (hn : n ≤ b.nodes.length) :
    let p := firstNodes tc pr b extra n
    p.ins.length = b.nodes.length ∧ p.outs.length = b.nodes.length ∧
      ∀ j < n, Recorded tc pr b extra p j := by
  induction n with
  | zero => simp [firstNodes]
  | succ k ih =>
    have heq : firstNodes tc pr b extra (k + 1) =
        passStep tc pr b extra (firstNodes tc pr b extra k) k := by
      simp [firstNodes, List.range_succ]
    rw [heq]
    obtain ⟨hi, ho, prev⟩ := ih (by omega)
    let p := firstNodes tc pr b extra k
    refine ⟨by simp only [passStep, List.length_set, hi], by simp only [passStep, List.length_set, ho], ?_⟩
    intro j hj
    have he := input_step (tc := tc) (pr := pr) (b := b) (extra := extra) (po := p) (Nat.le_of_lt_succ hj)
    have hout : output tc pr b extra (passStep tc pr b extra p k) j = output tc pr b extra p j := by
      unfold output
      rw [he]
    have clean : (passStep tc pr b extra p k).rejections = [] →
        p.rejections = [] ∧ (input tc pr b extra p k).2 = [] := by
      change p.rejections ++ (input tc pr b extra p k).2 ++ (output tc pr b extra p k).2 = [] → _
      simp only [List.append_eq_nil_iff]
      exact fun h => h.1
    by_cases hjk : j = k
    · subst j
      constructor
      · rw [he]
        exact read_new p.ins _ (by rw [show p.ins.length = _ from hi]; omega)
      · rw [hout]
        exact read_new p.outs _ (by rw [show p.outs.length = _ from ho]; omega)
      · rw [he]
        exact fun h => (clean h).2
    · have lt : j < k := by omega
      have recj := prev j lt
      constructor
      · rw [he]
        exact (read_old p.ins (some (input tc pr b extra p k).1) lt).trans recj.before
      · rw [hout]
        exact (read_old p.outs (some (output tc pr b extra p k).1) lt).trans recj.after
      · rw [he]
        exact fun h => recj.clean (clean h).1

theorem recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) {j : Nat} (hj : j < b.nodes.length) :
    Recorded tc pr b extra (runPass tc pr b extra) j :=
  (recorded_first tc pr b extra _ (Nat.le_refl _)).2.2 j hj

theorem settle_pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (n : Nat) (extra : Summaries Ty) :
    (settle tc pr b n extra).1 = runPass tc pr b (settle tc pr b n extra).2.1 := by
  induction n generalizing extra with
  | zero => rfl
  | succ n ih =>
    rw [settle]
    split
    · rfl
    · exact ih _

theorem entry_empty (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (hp : b.params = []) (hn : 0 < b.nodes.length) :
    (analyzeBody tc pr b).pass.ins[0]? = some (some ({} : AState Ty)) := by
  change (settle tc pr b (summaryFuel b) []).1.ins[0]? = _
  rw [settle_pass, (recorded tc pr b _ hn).before]
  simp [input, passInput, entryState, hp, ctxAt, enterHolders]

theorem empty_agrees (tc : TypeCells Ty) (val : Valuation) (rt : Root → Option Ty)
    (b : Body Ty) (hp : b.params = []) :
    frameAgrees tc val { acts := [([], 0)] } #[] rt b ([], 0) [] [] {} = true := by
  have hr : rowsApartHeld { acts := [([], 0)] } b ([], 0) = true := by
    simp [rowsApartHeld, List.all_eq_true, hp, Store.root?]
  simp [frameAgrees, hr, fitsIn, ownersLive, refsTyped, heldWellFormed, entryTargetsOutside,
    rangesWellFormed, Store.activationRoots, hp]

end Joins

theorem startAgrees : StartAgrees := by
  intro C P Ty code dec R hr
  have he : R.nodeOf (Code.entry R.code) = some (0, 0) := hr.2.2.2.2.2.2.2.2.2.2.1
  have hp : entryTakesNothing R.prog = true := hr.2.2.2.2.2.2.2.2.2.2.2.1
  let f : Frame P := { point := Code.entry R.code, act := ([], 0), origin := [] }
  let st : Strand P := { id := [], frames := [f] }
  have hrun : RunningFrame R.code R.env (Machine.start R.code) [] st f :=
    ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩
  obtain ⟨fn, j, hpoint, hs⟩ := realizes_at hr hrun
  change R.nodeOf (Code.entry R.code) = _ at hpoint
  rw [he] at hpoint
  cases hpoint
  unfold stepRealizes at hs
  cases ha : nodeAt? R.tc R.prog R.pr 0 0 with
  | none => rw [ha] at hs; contradiction
  | some triple =>
    unfold nodeAt? at ha
    cases hb : R.prog[0]? with
    | none => simp [hb] at ha
    | some b =>
      have hem : b.params = [] := by simpa [entryTakesNothing, hb] using hp
      have hn : 0 < b.nodes.length := by
        cases h : b.nodes with
        | nil => simp [hb, h] at ha
        | cons => simp
      have hin := Realized.stateAt_of (R := R) hb (Joins.entry_empty R.tc (R.pr 0) b hem hn)
      refine ⟨rfl, ?_⟩
      intro _ s strand hst
      have hx : strand ∈ [st] := List.mem_of_find?_eq_some (show [st].find? (·.id == s) = _ from hst)
      have heq := List.mem_singleton.mp hx
      subst strand
      exact ⟨⟨0, 0, b, {}, he, hb, hin, Joins.empty_agrees _ _ _ b hem⟩, trivial⟩

namespace Joins

variable {Ty : Type} [DecidableEq Ty]

/-! ## What a shorter anchor still selects -/

def Under (o : Option Sel) (q : Place) : Prop := ∃ p ∈ ovPlaces o, p.covers q = true

def UnderBase (o : Option Sel) (q : Place) : Prop := Under o q ∨ ∃ es, o = some (.elems q es)

def Encloses (o : Option Sel) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, Under o q) ∧ ∀ q, base = some q → UnderBase o q

def Resolved (l : Loc Ty) : Prop := ∀ s ∈ l.known.steps, s ≠ .deref

section
variable {tc : TypeCells Ty} {v : Valuation} {st : Store} {act : ActId}
  {a : RPlace Ty} {ts : List Place} {base : Option Place}

omit [DecidableEq Ty] in
theorem under_iff {t : Nat × String} {s : List (StepR Ty)} {q : Place} :
    concretizesB tc v st act (.cover a t s) q = true ↔ Under (concretize tc v st act a) q := by
  unfold concretizesB Under
  rw [List.any_eq_true]
  cases concretize tc v st act a <;> rfl

omit [DecidableEq Ty] in
theorem cover_iff {t : Nat × String} {s : List (StepR Ty)} :
    locSelects tc v st act (.cover a t s) ts base = true ↔
      Encloses (concretize tc v st act a) ts base := by
  simp only [locSelects, Encloses, UnderBase, Bool.and_eq_true, List.all_eq_true, under_iff]
  cases base with
  | none => simp
  | some b =>
    simp only [Bool.or_eq_true, under_iff, Option.some.injEq, forall_eq']
    cases concretize tc v st act a with
    | none => simp
    | some sel => cases sel <;> simp

omit [DecidableEq Ty] in
theorem encloses_of_selects {l : Loc Ty} (hs : locSelects tc v st act l ts base = true) :
    Encloses (concretize tc v st act l.known) ts base := by
  cases l with
  | cover => exact cover_iff.mp hs
  | path p =>
    simp only [Loc.known]
    cases h : concretize tc v st act p with
    | none => simp [locSelects, h] at hs
    | some sel =>
      cases sel with
      | one q =>
        simp [locSelects, h] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨fun x hx => ⟨x, hx, ov_covers_refl x⟩, fun _ e => by cases e⟩
      | elems b es =>
        simp [locSelects, h] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨fun x hx => ⟨x, hx, ov_covers_refl x⟩, ?_⟩
        intro q hq
        cases hq
        exact .inr ⟨_, rfl⟩

theorem under_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place}
    (h : Under (ovStep tc v st o s) q) : Under o q := by
  obtain ⟨x, hx, hxq⟩ := h
  obtain ⟨y, hy, hyx⟩ := ov_step_covers o s (.inl hs) x hx
  exact ⟨y, hy, ov_covers_trans hyx hxq⟩

/-- A new range starts at a selected place. A subrange retains its base
even if it selects no elements. -/
theorem base_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place}
    (h : UnderBase (ovStep tc v st o s) q) : UnderBase o q := by
  rcases h with h | ⟨xs, e⟩
  · exact .inl (under_step hs h)
  cases o with
  | none => cases e
  | some sel =>
    rw [ov_step_some] at e
    cases sel with
    | one p =>
      rcases ov_one_shape (tc := tc) (val := v) (st := st) p s hs with
        h | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> rw [h] at e <;> cases e
      exact .inl ⟨_, ov_mem_one.mpr rfl, ov_covers_refl _⟩
    | elems p ps =>
      rcases ov_elems_shape (tc := tc) (val := v) (st := st) p ps s hs with
        h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at e <;> cases e
      exact .inr ⟨_, rfl⟩

theorem enclose_prefix (ss : List (StepR Ty)) (o : Option Sel)
    (hd : ∀ s ∈ ss, s ≠ .deref)
    (h : Encloses (ss.foldl (ovStep tc v st) o) ts base) : Encloses o ts base := by
  induction ss generalizing o with
  | nil => exact h
  | cons s ss ih =>
    have h' := ih (ovStep tc v st o s) (fun x hx => hd x (by simp [hx])) h
    have hs := hd s (by simp)
    exact ⟨fun q hq => under_step hs (h'.1 q hq), fun q hq => base_step hs (h'.2 q hq)⟩

omit [DecidableEq Ty] in
theorem bounded_prefix {p : RPlace Ty} {pr : Query Ty → Bool}
    (hr : a.root = p.root) (hp : a.steps <+: p.steps)
    (hb : boundedIn pr p = true) : boundedIn pr a = true := by
  obtain ⟨rest, he⟩ := hp
  simp only [boundedIn, List.all_eq_true, List.mem_range] at hb ⊢
  intro i hi
  have h := hb i (by rw [← he, List.length_append]; omega)
  have ht : p.take i = a.take i := by
    simp [RPlace.take, hr, ← he, List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hi' : p.steps[i]? = a.steps[i]? := by
    rw [← he, List.getElem?_append_left hi]
  rw [hi', ht] at h
  exact h

/-- A location predicate that survives shortening to a cover. -/
def Stable (P : Loc Ty → Prop) : Prop :=
  ∀ {l : Loc Ty} {p : RPlace Ty} {t : Nat × String}, P l → p.root = l.known.root →
    p.steps <+: l.known.steps → P (.cover p t [])

theorem stable_holds (tc : TypeCells Ty) (v : Valuation) (st : Store) (act : ActId)
    (ts : List Place) (base : Option Place) :
    Stable (fun l => Resolved l ∧ locHolds tc v st act l ts base = true) := by
  intro l p t h hr hp
  have hd := h.1
  obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp h.2
  have hen := encloses_of_selects hs
  have hbp := bounded_prefix hr hp (pr := fun q => q.holds tc v st act) hb
  obtain ⟨rest, he⟩ := hp
  unfold Resolved at hd
  rw [← he] at hd
  refine ⟨fun s hx => hd s (List.mem_append.mpr (.inl hx)), Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr ?_, hbp⟩⟩
  unfold concretize at hen
  rw [← he, List.foldl_append, ← hr] at hen
  exact enclose_prefix (tc := tc) (v := v) (st := st) rest (concretize tc v st act p)
    (fun s hx => hd s (List.mem_append.mpr (.inr hx))) hen

end

/-! ## A contribution keeps a witness from either input -/

def Has (P : Loc Ty → Prop) (xs : List (Loc Ty)) : Prop := ∃ l ∈ xs, P l

theorem common_pre (xs ys : List (StepR Ty)) :
    commonPrefix xs ys <+: xs ∧ commonPrefix xs ys <+: ys := by
  induction xs generalizing ys with
  | nil => simp [commonPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [commonPrefix]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        obtain ⟨⟨us, hu⟩, ⟨vs, hv⟩⟩ := ih ys
        simp only [commonPrefix, beq_self_eq_true, ↓reduceIte]
        exact ⟨⟨us, by simp only [List.cons_append, hu]⟩, ⟨vs, by simp only [List.cons_append, hv]⟩⟩
      · simp [commonPrefix, h]

def anchor (xs : List (Loc Ty)) (steps : List (StepR Ty)) :=
  xs.foldl (fun pre l => commonPrefix pre l.known.steps) steps

theorem anchor_pre (xs : List (Loc Ty)) (steps : List (StepR Ty)) :
    anchor xs steps <+: steps ∧ ∀ l ∈ xs, anchor xs steps <+: l.known.steps := by
  induction xs generalizing steps with
  | nil => simp [anchor]
  | cons x xs ih =>
    obtain ⟨hl, hr⟩ := common_pre steps x.known.steps
    obtain ⟨hp, h⟩ := ih (commonPrefix steps x.known.steps)
    refine ⟨hp.trans hl, ?_⟩
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp.trans hr
    · exact h l hm

omit [DecidableEq Ty] in
theorem known_root (l : Loc Ty) : l.known.root = l.root := by cases l <;> rfl

theorem contribute_has {P : Loc Ty → Prop} (hs : Stable P) (t : Nat × String)
    (xs : List (Loc Ty)) (l : Loc Ty) (h : Has P xs ∨ P l) : Has P (contribute t xs l) := by
  unfold contribute
  split
  · exact h.elim id (fun hl => ⟨l, by simpa using ‹xs.contains l = true›, hl⟩)
  let same := xs.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
  change Has P (if same.isEmpty then xs ++ [l] else
    if same == [cov] then xs else xs.filter (·.root != l.root) ++ [cov])
  split
  · rcases h with ⟨x, hx, hpx⟩ | hl
    · exact ⟨x, List.mem_append.mpr (.inl hx), hpx⟩
    · exact ⟨l, by simp, hl⟩
  have hc : P cov ∨ ∃ x ∈ xs, x.root ≠ l.root ∧ P x := by
    obtain ⟨ha, hall⟩ := anchor_pre same l.known.steps
    rcases h with ⟨x, hx, hpx⟩ | hl
    · by_cases he : x.root = l.root
      · have hm : x ∈ same := List.mem_filter.mpr ⟨hx, by simp [he]⟩
        exact .inl (hs hpx (by simp [known_root, he]) (hall x hm))
      · exact .inr ⟨x, hx, he, hpx⟩
    · exact .inl (hs hl (known_root l).symm ha)
  split
  · rename_i he
    rcases hc with hcov | ⟨x, hx, _, hpx⟩
    · have hm : cov ∈ same := by rw [eq_of_beq he]; simp
      exact ⟨cov, (List.mem_filter.mp hm).1, hcov⟩
    · exact ⟨x, hx, hpx⟩
  · rcases hc with hcov | ⟨x, hx, hne, hpx⟩
    · exact ⟨cov, by simp, hcov⟩
    · exact ⟨x, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx, by simp [hne]⟩)), hpx⟩

theorem fold_has {P : Loc Ty → Prop} (hs : Stable P) (t : Nat × String)
    (xs ys : List (Loc Ty)) (h : Has P xs ∨ Has P ys) : Has P (ys.foldl (contribute t) xs) := by
  induction ys generalizing xs with
  | nil => simpa [Has] using h
  | cons y ys ih =>
    apply ih
    rcases h with h | ⟨x, hx, hp⟩
    · exact .inl (contribute_has hs t xs y (.inl h))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (contribute_has hs t xs _ (.inr hp))
    · exact .inr ⟨x, hx, hp⟩

end Joins

namespace Joins

/-! ## Facts of the states built by the pass -/

variable {Ty : Type}

theorem fold_inv {α β : Type} {xs : List α} {f : β → α → β} (I : β → Prop) {init : β}
    (hi : I init) (step : ∀ y, I y → ∀ x ∈ xs, I (f y x)) : I (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (step init hi x (by simp)) (fun y hy z hz => step y hy z (by simp [hz]))

def Paths (xs : List (Loc Ty)) := ∀ l ∈ xs, Resolved l

structure Holders (xs : List (Holder Ty)) : Prop where
  unique : ∀ x ∈ xs, ∀ y ∈ xs, x.name = y.name → x = y
  paths : ∀ x ∈ xs, Paths x.targets

def Scoped (a : AState Ty) := ∀ x ∈ a.live, x ∈ a.scope

structure Good (a : AState Ty) : Prop where
  liveScope : Scoped a
  holders : Holders a.holders

variable {xs ys : List (Holder Ty)} {a : AState Ty}

theorem no_holders : Holders ([] : List (Holder Ty)) :=
  ⟨by simp, by simp⟩

theorem Holders.lookup (hx : Holders xs) {x : Holder Ty} (hm : x ∈ xs) :
    xs.find? (·.name == x.name) = some x := by
  cases h : xs.find? (·.name == x.name) with
  | none => have hn := List.find?_eq_none.mp h x hm; simp at hn
  | some y => exact congrArg some (hx.unique y (List.mem_of_find?_eq_some h) x hm
      (by simpa using List.find?_some h))

theorem Holders.filter (hx : Holders xs) (p : Holder Ty → Bool) : Holders (xs.filter p) :=
  ⟨fun x h y g => hx.unique x (List.mem_filter.mp h).1 y (List.mem_filter.mp g).1,
   fun x h => hx.paths x (List.mem_filter.mp h).1⟩

theorem Holders.map (hx : Holders xs) {f : Holder Ty → Holder Ty}
    (hf : ∀ x ∈ xs, (f x).name = x.name ∧ Paths (f x).targets) : Holders (xs.map f) := by
  constructor
  · intro x h y g he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp g
    rw [(hf u hu).1, (hf w hw).1] at he
    exact congrArg f (hx.unique u hu w hw he)
  · intro x h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact (hf u hu).2

theorem Holders.append (hx : Holders xs) (hy : Holders ys)
    (hd : ∀ x ∈ xs, ∀ y ∈ ys, x.name ≠ y.name) : Holders (xs ++ ys) := by
  constructor
  · intro x h y g he
    rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp g with g | g
    · exact hx.unique x h y g he
    · exact absurd he (hd x h y g)
    · exact absurd he.symm (hd y g x h)
    · exact hy.unique x h y g he
  · intro x h
    exact (List.mem_append.mp h).elim (hx.paths x) (hy.paths x)

theorem empty_good : Good ({} : AState Ty) := ⟨by simp [Scoped], no_holders⟩

theorem Good.bind (ha : Good a) (x : String) : Good (a.bind x) := by
  refine ⟨?_, ha.holders⟩
  intro y hy
  have h := ha.liveScope y
  by_cases hl : x ∈ a.live <;> by_cases hs : x ∈ a.scope <;>
    simp [AState.bind, hl, hs] at hy ⊢ <;> grind

theorem Good.kill (ha : Good a) (x : String) : Good (a.kill x) :=
  ⟨fun y h => ha.liveScope y (List.mem_of_mem_erase h), ha.holders⟩

theorem Good.exit (ha : Good a) (ns : List String) : Good (a.exit ns) := by
  refine ⟨?_, ha.holders.filter _⟩
  intro x hx
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨ha.liveScope x hm, hn⟩

theorem Good.bindRef (ha : Good a) (x : String) {ls : List (Loc Ty)} (hl : Paths ls) :
    Good (a.bindRef x ls) := by
  refine ⟨ha.liveScope, (ha.holders.filter _).append ?_ ?_⟩
  · exact ⟨by simp, by simpa using hl⟩
  · intro u hu v hv
    have he := (List.mem_filter.mp hu).2
    rw [List.mem_singleton.mp hv]
    simpa using he

theorem entry_good (b : Body Ty) : Good (entryState b) := by
  unfold entryState
  apply fold_inv Good empty_good
  rintro st hs ⟨x, t, m⟩ _
  cases m with
  | own => exact hs.bind x
  | ref => exact hs.bindRef x (by simp [Paths, Resolved, Loc.known])

variable [DecidableEq Ty]

theorem Good.invalidate (ha : Good a) (c : Ctx Ty) (e : InvEv (Loc Ty) String) (why : String) :
    Good (a.invalidate c e why) := by
  refine ⟨ha.liveScope, ha.holders.map ?_⟩
  intro x hx
  split <;> exact ⟨rfl, ha.holders.paths x hx⟩

theorem Good.write (ha : Good a) (c : Ctx Ty) (p : RPlace Ty) : Good (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv Good ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.consume (ha : Good a) (c : Ctx Ty) (p : RPlace Ty) : Good (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact (ha.invalidate _ _ _).kill _
  · exact fold_inv Good ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.leaf (ha : Good a) (c : Ctx Ty) (l : Leaf Ty) : Good (useLeaf c a l).1 := by
  cases l with
  | lit => exact ha
  | use p sp =>
    simp only [useLeaf]
    split
    · exact ha
    · cases sp with
      | bare => exact ha
      | move => split <;> first | exact ha | exact ha.consume c p

theorem Good.leaves (ha : Good a) (c : Ctx Ty) (ls : List (Leaf Ty)) : Good (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => Good pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact Good.leaf hs c l

theorem Good.window (ha : Good a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty) (k : Loc Ty → Loc Ty → Bool) :
    Good (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  exact fold_inv Good ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.call (ha : Good a) (c : Ctx Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : Option String) : Good (callStep c a args ws d).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : Good z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => Good pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact Good.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : Good (ws.foldl (writeEffect c) s) :=
      fold_inv Good (show Good s from hz) (fun _ h _ _ => h.write _ _)
    cases d <;> simp only
    · exact fold_inv Good hw (fun _ h _ _ => h.window _ _ _ _)
    · apply Good.bind
      apply Good.write
      exact fold_inv Good hw (fun _ h _ _ => h.window _ _ _ _)

theorem Good.pop (ha : Good a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    Good (popStep c a p x).1 := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · exact ((ha.invalidate _ _ _).write _ _).bind _

omit [DecidableEq Ty] in
theorem resolved_extend {l : Loc Ty} {ss : List (StepR Ty)} (hl : Resolved l)
    (hs : ∀ s ∈ ss, s ≠ .deref) : Resolved (l.extend ss) := by
  cases l with
  | cover => exact hl
  | path p =>
    intro s h
    exact (List.mem_append.mp h).elim (hl s) (hs s)

theorem Good.resolve (ha : Good a) {c : Ctx Ty} {p : RPlace Ty}
    (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hok : accessRejection c a p = none) : Paths (Kernel.resolve a p) := by
  have nd : ∀ s ∈ (writtenSteps c p).2, s ≠ .deref := by
    intro s hs e
    subst s
    simp [hs] at hd
  unfold Kernel.resolve
  split
  · rename_i r rest hr he
    have hnd : ∀ s ∈ rest, s ≠ .deref := by
      intro s hs
      apply nd
      unfold writtenSteps
      rw [he]
      cases holderOf c p <;> simp [hs]
    split
    · rename_i g hg
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact resolved_extend (ha.holders.paths g (List.mem_of_find?_eq_some hg) x hx) hnd
    · rename_i hg
      by_cases h : c.body.isRef r = true
      · unfold accessRejection at hok
        split at hok
        · contradiction
        · simp [holderOf, hr, he, h, hg] at hok
      · have : .deref ∈ (writtenSteps c p).2 := by simp [writtenSteps, holderOf, hr, he, h]
        exact absurd rfl (nd _ this)
  · rename_i other
    have hh : holderOf c p = none := by
      unfold holderOf
      split
      · exact False.elim (other _ _ ‹p.root = _› ‹p.steps = _›)
      · rfl
    intro l hl
    rw [List.mem_singleton.mp hl]
    simpa [Resolved, Loc.known, writtenSteps, hh] using nd

theorem Good.form (ha : Good a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (hd : (!(writtenSteps c p).2.contains .deref) = true) : Good (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · rename_i hok
    apply ha.bindRef
    apply ha.resolve hd
    unfold formationRejection at hok
    split at hok
    · contradiction
    · split at hok
      · contradiction
      · assumption

theorem Good.range (ha : Good a) {c : Ctx Ty} {p : RPlace Ty} (x : String) (lo hi : Sym)
    (hd : (!(writtenSteps c p).2.contains .deref) = true) : Good (formRange c a x p lo hi).1 := by
  unfold formRange
  split
  · exact ha
  · rename_i t ht
    apply ha.form
    cases p with
    | mk root steps =>
      cases steps with
      | nil => cases root <;> simp [writtenSteps, holderOf, RPlace.extend]
      | cons first rest =>
        have he : holderOf c (RPlace.extend ⟨root, first :: rest⟩ [.range t lo hi]) =
            holderOf c ⟨root, first :: rest⟩ := by cases root <;> cases first <;> rfl
        unfold writtenSteps at hd ⊢
        rw [he]
        cases hh : holderOf c ⟨root, first :: rest⟩ <;>
          simpa [hh, RPlace.extend, List.contains_append] using hd

theorem Good.event (ha : Good a) (c : Ctx Ty) (e : Ev Ty) (he : e.referentFormed c = true) :
    Good (evStep c a e).1 := by
  cases e with
  | init => exact ((ha.leaves _ _).write _ _).bind _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws none
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | test | storeRef | branch | transfer => exact ha
  | formRef => exact ha.form _ he
  | formRange => exact ha.range _ _ _ he
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · rename_i hok
      unfold selectRef
      apply fold_inv Good ha
      rintro s hs ⟨x,i⟩ _
      apply hs.bindRef
      intro l hl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact resolved_extend (ha.resolve (c := c) he hok y hy) (by simp)
  | select | destructure =>
    simp only [evStep]
    apply fold_inv Good (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c ((s.map Src.leaves).getD [])
  | pop => exact ha.pop _ _ _
  | share => exact ((ha.leaves _ _).write _ _).bind _
  | scopeExit => exact (ha.invalidate _ _ _).exit _

end Joins

namespace Joins

variable {Ty : Type} {xs ys : List (Holder Ty)} {x : Holder Ty}

theorem absent {name : String} (h : xs.find? (·.name == name) = none) :
    (!xs.any (·.name == name)) = true := by
  have := List.find?_eq_none.mp h
  simpa [List.any_eq_true] using this

theorem Holders.keep (hx : Holders xs) (hy : Holders ys) : Holders (keepHolders xs ys) := by
  let f := fun x : Holder Ty => (ys.find? (·.name == x.name)).getD x
  have hf : ∀ x ∈ xs, (f x).name = x.name ∧ Paths (f x).targets := by
    intro x hm
    unfold f
    cases h : ys.find? (·.name == x.name) with
    | none => exact ⟨rfl, hx.paths _ hm⟩
    | some y => exact ⟨eq_of_beq (List.find?_some h), hy.paths _ (List.mem_of_find?_eq_some h)⟩
  apply (hx.map hf).append (hy.filter _)
  intro u hu y hm he
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
  have ha : xs.any (·.name == y.name) = true :=
    List.any_eq_true.mpr ⟨x, h, by rw [← he, (hf x h).1]; simp⟩
  have := (List.mem_filter.mp hm).2
  simp [ha] at this

theorem kept (hy : Holders ys) (hm : x ∈ ys) : x ∈ keepHolders xs ys := by
  unfold keepHolders
  cases h : xs.find? (·.name == x.name) with
  | none => exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hm, absent h⟩))
  | some u =>
    have he : u.name = x.name := eq_of_beq (List.find?_some h)
    exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨u, List.mem_of_find?_eq_some h, by simp only [he, hy.lookup hm, Option.getD_some]⟩))

variable [DecidableEq Ty]

theorem stable_resolved : Stable (Resolved (Ty := Ty)) := by
  intro l p t h _ hp s hs
  obtain ⟨tail, ht⟩ := hp
  exact h s (by rw [← ht]; exact List.mem_append.mpr (.inl hs))

theorem Paths.add {ls : List (Loc Ty)} (hl : Paths ls) {l : Loc Ty} (h : Resolved l)
    (t : Nat × String) : Paths (contribute t ls l) := by
  unfold contribute
  split
  · exact hl
  split
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact hl z hm
    · rwa [List.mem_singleton.mp hm]
  split
  · exact hl
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact hl z (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      exact stable_resolved h (known_root l).symm (anchor_pre _ _).1

theorem Paths.fold {ls rs : List (Loc Ty)} (hl : Paths ls) (hr : Paths rs) (t : Nat × String) :
    Paths (rs.foldl (contribute t) ls) :=
  fold_inv Paths hl (fun _ h x hx => h.add (hr x hx) t)

theorem Holders.join (hx : Holders xs) (hy : Holders ys) : Holders (joinHolders xs ys) := by
  let f := fun a : Holder Ty => match ys.find? (·.name == a.name) with
    | some b => mergeHolder a b
    | none => unboundOnEdge a
  have hf : ∀ a ∈ xs, (f a).name = a.name ∧ Paths (f a).targets := by
    intro a ha
    unfold f
    cases h : ys.find? (·.name == a.name) with
    | none => exact ⟨rfl, hx.paths a ha⟩
    | some b =>
      refine ⟨rfl, ?_⟩
      intro l hm
      change l ∈ (a.targets ++ b.targets).eraseDups at hm
      exact (List.mem_append.mp (List.mem_eraseDups.mp hm)).elim (hx.paths _ ha l)
        (hy.paths b (List.mem_of_find?_eq_some h) l)
  let p := fun g : Holder Ty => !xs.any (·.name == g.name)
  have hys : Holders ((ys.filter p).map unboundOnEdge) :=
    (hy.filter p).map (fun g h => ⟨rfl, hy.paths g (List.mem_filter.mp h).1⟩)
  apply (hx.map hf).append hys
  intro x h y g he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp g
  have ha : xs.any (·.name == w.name) = true :=
    List.any_eq_true.mpr ⟨u, hu, by rw [← (hf u hu).1]; exact beq_iff_eq.mpr he⟩
  have := (List.mem_filter.mp hw).2
  simp [p, ha] at this

theorem holders_join {es : List (List (Holder Ty))} (h : ∀ xs ∈ es, Holders xs) :
    Holders (joinEdges es) := by
  cases es with
  | nil => exact no_holders
  | cons xs es =>
    exact fold_inv Holders (h xs (by simp)) (fun _ g ys hy => g.join (h ys (by simp [hy])))

theorem Holders.enter (hx : Holders xs) (hy : Holders ys) (j : Nat) :
    Holders (enterHolders j xs ys) := by
  apply hx.map
  intro e he
  split
  · rename_i g hg
    exact ⟨rfl, (hx.paths e he).fold (hy.paths g (List.mem_of_find?_eq_some hg)) _⟩
  · exact ⟨rfl, hx.paths e he⟩

theorem Holders.header (hx : Holders xs) (hy : Holders ys) (j : Nat)
    {bs : List (AState Ty)} (hb : ∀ b ∈ bs, Good b) : Holders (headerHolders xs ys j bs) := by
  apply hy.map
  intro g _
  unfold summarizeHolder
  apply fold_inv (fun acc : Holder Ty => acc.name = g.name ∧ Paths acc.targets)
  · cases h : xs.find? (·.name == g.name) with
    | none => exact ⟨rfl, by simp [Paths, unboundOnEdge]⟩
    | some u => exact ⟨eq_of_beq (List.find?_some h), hx.paths u (List.mem_of_find?_eq_some h)⟩
  · intro acc ha b hm
    refine ⟨ha.1, ha.2.fold ?_ _⟩
    intro l hl
    have hl' := (List.mem_filter.mp hl).1
    cases h : b.holders.find? (·.name == g.name) with
    | none => simp [h, unboundOnEdge] at hl'
    | some u =>
      rw [h] at hl'
      exact (hb b hm).holders.paths u (List.mem_of_find?_eq_some h) l hl'

theorem scoped_join (c : Ctx Ty) {ps : List (AState Ty)} (h : ∀ a ∈ ps, Good a) :
    Scoped (joinLive c ps).1 := by
  cases ps with
  | nil => exact empty_good.liveScope
  | cons a ps =>
    simp only [joinLive]
    apply fold_inv (fun p : AState Ty × List OwnRejection => Scoped p.1) (h a (by simp)).liveScope
    rintro ⟨s, rs⟩ hs b hb x hm
    obtain ⟨hx, hy⟩ := List.mem_filter.mp hm
    have hy' := (h b (by simp [hb])).liveScope x (by simpa using hy)
    exact List.mem_filter.mpr ⟨hs x hx, by simpa using hy'⟩

theorem input_good (c : Ctx Ty) {ps : List (AState Ty)} (h : ∀ a ∈ ps, Good a)
    (hex : Holders xs) : Good (passInput c ps xs).1 := by
  unfold passInput
  split
  · exact ⟨(entry_good _).liveScope, (entry_good _).holders.enter hex _⟩
  · have hj : Holders (joinEdges (ps.map (·.holders))) := by
      apply holders_join
      intro ls hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact (h s hs).holders
    refine ⟨scoped_join c h, ?_⟩
    split
    · exact hj.enter hex _
    · exact hj

end Joins

end Kernel
