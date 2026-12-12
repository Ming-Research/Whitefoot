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
theorem cover_iff {t : Nat × String} {s : List (StepR Ty)} :
    locSelects tc v st act (.cover a t s) ts base = true ↔
      Encloses (concretize tc v st act a) ts base := by
  unfold locSelects concretizesB Encloses UnderBase Under
  cases base <;> cases ho : concretize tc v st act a with
  | none => simp [ovPlaces]
  | some sel => cases sel <;> simp [ovPlaces, eq_comm]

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

omit [DecidableEq Ty] in
theorem under_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place}
    (h : Under (ovStep tc v st o s) q) : Under o q := by
  obtain ⟨x, hx, hxq⟩ := h
  obtain ⟨y, hy, hyx⟩ := ov_step_covers o s (.inl hs) x hx
  exact ⟨y, hy, ov_covers_trans hyx hxq⟩

/-- A new range starts at a selected place. A subrange retains its base
even if it selects no elements. -/
omit [DecidableEq Ty] in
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
      exact .inl ⟨p, ov_mem_one.mpr rfl, ov_covers_refl p⟩
    | elems p ps =>
      rcases ov_elems_shape (tc := tc) (val := v) (st := st) p ps s hs with
        h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at e <;> cases e
      exact .inr ⟨_, rfl⟩

omit [DecidableEq Ty] in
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
    simp [RPlace.take, hr, ← he, List.take_append_of_le_length hi.le]
  have hi' : p.steps[i]? = a.steps[i]? := by
    rw [← he, List.getElem?_append_left hi]
  rw [hi', ht] at h
  exact h

/-- A location predicate that survives shortening to a cover. -/
def Stable (P : Loc Ty → Prop) : Prop :=
  ∀ {l : Loc Ty} {p : RPlace Ty} {t : Nat × String}, P l → p.root = l.known.root →
    p.steps <+: l.known.steps → P (.cover p t [])

omit [DecidableEq Ty] in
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

end Kernel
