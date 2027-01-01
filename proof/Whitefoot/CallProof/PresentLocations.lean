module

public import Whitefoot.CallProof.PresentApart
public import Whitefoot.CallProof.Walks

/-!
# What two compared places and locations select during a call lies apart [OWN-7, WIN-2, EFF-5]

`CallProof/PresentApart.lean` compares two lists of steps taken of one selection.
Here the comparison is of two places, each from what its root selects
(`place_walks`), and of two locations, one of which may be a loop-header summary
(`locations_walk`). Two places of different roots are apart by their roots, or
where the function's row says so (`RowWalks`).

A callee's path goes on from an argument's location as the steps the call put for
it do. `argument_walk` takes a walk of the callee's steps to one of the caller's:
the steps are read alike (`walk_alike`), and the argument may select more elements
than the parameter was passed (`walk_prefix`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val v w : Valuation} {entry st s u : Store} {act : ActId}
  {targets : Nat × String → Option Sel} {pr : Query T → Bool} {x y z : Sel} {more : Bool}

/-! ## A walk in two parts -/

omit [DecidableEq T] in
theorem walk_join {bs : List (StepR T)} : ∀ {as : List (StepR T)} {x : Sel},
    WalkNow tc val st (more || !bs.isEmpty) x as y → WalkNow tc val st more y bs z →
      WalkNow tc val st more x (as ++ bs) z
  | [], x, one, two => by
    have eq : y = x := one
    rw [← eq]
    exact two
  | a :: as, x, ⟨q, here, one⟩, two => by
    refine ⟨q, ?_, walk_join one two⟩
    have flag : (more || !(as ++ bs).isEmpty) = ((more || !bs.isEmpty) || !as.isEmpty) := by
      cases as <;> cases bs <;> cases more <;> rfl
    rw [← flag] at here
    exact here

omit [DecidableEq T] in
theorem walk_split {bs : List (StepR T)} : ∀ {as : List (StepR T)} {x : Sel},
    WalkNow tc val st more x (as ++ bs) z →
      ∃ y, WalkNow tc val st (more || !bs.isEmpty) x as y ∧ WalkNow tc val st more y bs z
  | [], x, walk => ⟨x, rfl, walk⟩
  | a :: as, x, ⟨q, here, rest⟩ => by
    obtain ⟨y, one, two⟩ := walk_split rest
    refine ⟨y, ⟨q, ?_, one⟩, two⟩
    have flag : (more || !(as ++ bs).isEmpty) = ((more || !bs.isEmpty) || !as.isEmpty) := by
      cases as <;> cases bs <;> cases more <;> rfl
    rw [← flag]
    exact here

omit [DecidableEq T] in
/-- Steps a reference is formed by select now what they select within their bounds,
whether the path goes on or not. -/
theorem walk_of_plain {ts : List (StepR T)} (plain : PlainSteps ts) (h : stepsFrom tc val st x ts = some y) :
    WalkNow tc val st more x ts y := by
  refine walk_now_of_steps (fun front t p rest eq _ => ?_) h
  have named := plain (.part t p) (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)
  cases named

/-- What a beginning of a place selects encloses what the place does. -/
theorem walks_take {p : RPlace T} (h : p.WalksTo tc val st act more x) (n : Nat) :
    ∃ m y, (p.take n).WalksTo tc val st act m y ∧ Encloses (some y) x.places x.base? := by
  obtain ⟨nd, q, root, walk⟩ := h
  rw [← List.take_append_drop n p.steps] at walk
  obtain ⟨y, one, two⟩ := walk_split walk
  exact ⟨_, y, ⟨fun m => nd (List.mem_of_mem_take m), q, root, one⟩,
    walk_encloses (fun m => nd (List.mem_of_mem_drop m)) two (encloses_self y)⟩

/-- A place whose steps a reference is formed by selects during a call what it
selects within its bounds. -/
theorem walks_of_stands {p : RPlace T} (plain : PlainSteps p.steps) (h : p.Stands tc val st act x) :
    p.WalksTo tc val st act more x := by
  obtain ⟨nd, q, root, steps⟩ := steps_of_stands (r := p.root) (ts := p.steps) h
  exact ⟨nd, q, root, walk_of_plain plain steps⟩

/-! ## Two places -/

/-- What the answers say of two places of different roots, of what the places
select during a whole call. -/
def RowWalks (tc : TypeCells T) (pr : Query T → Bool) (val : Valuation) (st : Store) (act : ActId) : Prop :=
  ∀ p q, pr (.apart p q) = true ∨ pr (.apart q p) = true → WalksApart tc val st act p q

/-- Places under two roots that select apart are apart. -/
theorem walks_under {p q : RPlace T} (far : ∀ a b, rootSel st act p.root = some a → rootSel st act q.root = some b →
    a.Apart b) : WalksApart tc val st act p q := by
  intro m y ⟨nq, b, hb, wy⟩
  have apart : ∀ {k : Nat} {m' : Bool} {x : Sel}, (p.take k).WalksTo tc val st act m' x → x.Apart y := by
    intro k m' x ⟨np, a, ha, wx⟩
    exact apart_under (far a b ha hb) (walk_encloses np wx (encloses_self a)) (walk_encloses nq wy (encloses_self b))
  refine ⟨fun m' x hx => ?_, fun k z _ hz => clears_of_apart (apart hz).swap⟩
  refine apart (k := p.steps.length) (m' := m') ?_
  rw [ViewsProof.take_whole]
  exact hx

omit [DecidableEq T] in
/-- Two places are apart where they are once both their roots select something. -/
theorem walks_rooted {p q : RPlace T} (h : ∀ a b, rootSel st act p.root = some a → rootSel st act q.root = some b →
    WalksApart tc val st act p q) : WalksApart tc val st act p q := by
  intro m y hy
  obtain ⟨_, b, hb, _⟩ := id hy
  refine ⟨fun m' x hx => ?_, fun k z short hz => ?_⟩
  · obtain ⟨_, a, ha, _⟩ := id hx
    exact (h a b ha hb m y hy).1 m' x hx
  · obtain ⟨_, a, ha, _⟩ := id hz
    exact (h a b ha hb m y hy).2 k z short hz

/-- Two roots the program holds apart select apart. -/
theorem roots_far (cells : LawfulCells tc) (held : heldWellFormed st act = true) {r r' : SRoot} (ne : r ≠ r')
    (far : rootsApart r r' = true) {a b : Sel} (ha : rootSel st act r = some a) (hb : rootSel st act r' = some b) :
    a.Apart b := by
  have facts := truth_facts (tc := tc) (val := fun _ => 0) (entry := st) (act := act) cells held
  have one : (⟨r, []⟩ : RPlace T).Stands tc (fun _ => 0) st act a := stands_of_steps List.not_mem_nil ha rfl
  have two : (⟨r', []⟩ : RPlace T).Stands tc (fun _ => 0) st act b := stands_of_steps List.not_mem_nil hb rfl
  have judged : judgeLoc tc (truth tc (fun _ => 0) st act) (.path ⟨r, []⟩) (.path ⟨r', []⟩) = .disjoint := by
    have apart : rootsApartFor (⟨r, []⟩ : RPlace T) ⟨r', []⟩ = true := by
      simp [rootsApartFor, far, RPlace.hasDeref]
    have no : ¬(r == r') = true := fun e => ne (eq_of_beq e)
    show judge tc _ (⟨r, []⟩ : RPlace T) ⟨r', []⟩ = .disjoint
    unfold judge
    exact (ite_eq_right no).trans (ite_eq_left apart)
  exact ViewsProof.locationsApart (targets := fun _ => none) facts judged one.1 two.1 rfl rfl one.2 two.2

/-- What two places judged disjoint select during a call is apart. -/
theorem place_walks (cells : LawfulCells tc) (held : heldWellFormed st act = true)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true) (R : RowWalks tc pr val st act)
    {p q : RPlace T} (judged : judge tc pr p q = .disjoint ∨ judge tc pr q p = .disjoint) :
    WalksApart tc val st act p q := by
  obtain ⟨r, as⟩ := p
  obtain ⟨r', bs⟩ := q
  by_cases same : r = r'
  · subst same
    have steps : judgeSteps tc pr ⟨r, []⟩ as bs true = .disjoint ∨ judgeSteps tc pr ⟨r, []⟩ bs as true = .disjoint := by
      simpa only [judge, beq_self_eq_true, ite_true] using judged
    have ranges : rangesWellFormed st = true := (Bool.and_eq_true_iff.mp held).2
    intro m y ⟨nb, b, hb, wy⟩
    have root := ov_root_sibs (act := act) ranges r
    rw [hb] at root
    have nb : .deref ∉ bs := nb
    refine ⟨fun m' x ⟨na, a, ha, wx⟩ => ?_, fun k z _ ⟨na, a, ha, wz⟩ => ?_⟩
    · obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
      exact walks_apart cells yes ranges steps na nb root.1 (fun _ => root.2) wx wy
    · obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
      refine walk_clears (base := ⟨r, []⟩) (same := true) (tail := as.drop k) cells yes ranges ?_ nb na root.1 (fun _ => root.2) wy wz
      show judgeSteps tc pr ⟨r, []⟩ bs (as.take k ++ as.drop k) true = .disjoint ∨
        judgeSteps tc pr ⟨r, []⟩ (as.take k ++ as.drop k) bs true = .disjoint
      rw [List.take_append_drop]
      exact steps.symm
  · have grounds : ∀ {p q : RPlace T}, p.root ≠ q.root → judge tc pr p q = .disjoint →
        rootsApartFor p q = true ∨ pr (.apart p q) = true := by
      intro p q ne h
      have no : ¬(p.root == q.root) = true := fun e => ne (eq_of_beq e)
      unfold judge at h
      rw [ite_eq_right no] at h
      split at h
      · rename_i far
        exact .inl far
      · split at h
        · rename_i says
          exact .inr says
        · cases h
    rcases judged with h | h
    · rcases grounds (p := ⟨r, as⟩) (q := ⟨r', bs⟩) same h with far | says
      · exact walks_under fun a b ha hb => roots_far cells held same (ov_rootsApartFor far).1 ha hb
      · exact R _ _ (.inl says)
    · rcases grounds (p := ⟨r', bs⟩) (q := ⟨r, as⟩) (fun e => same e.symm) h with far | says
      · exact walks_under fun a b ha hb =>
          (roots_far cells held (fun e => same e.symm) (ov_rootsApartFor far).1 hb ha).swap
      · exact R _ _ (.inr says)

/-! ## Two locations -/

/-- A beginning of a location's known prefix encloses what the location selects. -/
theorem walks_known {l : Loc T} (h : l.WalksTo tc val st act targets more x) (n : Nat) :
    ∃ m y, (l.known.take n).WalksTo tc val st act m y ∧ Encloses (some y) x.places x.base? := by
  cases l with
  | path p => exact walks_take (p := p) h n
  | cover a t suffix measured =>
    obtain ⟨held, plain, target, nd, sel, here, walk⟩ := h
    have stands : LocStands tc val st act targets (.cover a t [] measured) sel := by
      refine ⟨?_, target, here⟩
      simp [Loc.heldAt, held, here, stepsHeld]
    obtain ⟨y, hy, enc⟩ := stands.cut n
    exact ⟨false, y, walks_of_stands (fun b hb => plain b (List.mem_of_mem_take hb)) hy, walk_encloses nd walk enc⟩

/-- What two locations judged disjoint select during a call is apart. -/
theorem locations_walk (cells : LawfulCells tc) (held : heldWellFormed st act = true)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true) (R : RowWalks tc pr val st act)
    {l r : Loc T} (judged : judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint) :
    Loc.WalksApart tc val st act targets l r := by
  have ranges : rangesWellFormed st = true := (Bool.and_eq_true_iff.mp held).2
  have cutAt : ∀ (p : RPlace T) (tail : List (StepR T)), (p.extend tail).take p.steps.length = p := fun p tail =>
    congrArg (RPlace.mk p.root) List.take_left
  -- Two known prefixes separated before either ends.
  have known : (separatedBefore tc pr l.known r.known = true ∨ separatedBefore tc pr r.known l.known = true) →
      Loc.WalksApart tc val st act targets l r := by
    intro sep m y hy
    obtain ⟨n, le, both⟩ : ∃ n, n ≤ l.known.steps.length ∧
        (judge tc pr (l.known.take n) (r.known.take n) = .disjoint ∨
          judge tc pr (r.known.take n) (l.known.take n) = .disjoint) := by
      rcases sep with h | h
      · exact ⟨_, Nat.min_le_left _ _, .inl (eq_of_beq (Bool.and_eq_true_iff.mp h).2)⟩
      · exact ⟨_, Nat.min_le_right _ _, .inr (eq_of_beq (Bool.and_eq_true_iff.mp h).2)⟩
    obtain ⟨mv, b, hb, eb⟩ := walks_known hy n
    obtain ⟨one, two⟩ := place_walks cells held yes R both mv b hb
    have whole : ∀ {c : Loc T} {m' : Bool} {x : Sel}, c.known.take n = l.known.take n →
        c.WalksTo tc val st act targets m' x → x.Apart y := by
      intro c m' x same hx
      obtain ⟨ma, a, ha, ea⟩ := walks_known hx n
      rw [same] at ha
      exact apart_under (one ma a ha) ea eb
    refine ⟨fun m' x hx => whole (c := l) rfl hx, fun c tail z _ eq hz => ?_⟩
    subst eq
    cases c with
    | cover a t suffix measured => exact clears_of_apart (whole (c := .cover a t suffix measured) rfl hz).swap
    | path p =>
      rcases Nat.lt_or_ge p.steps.length n with lt | ge
      · have short : (((p.extend tail).take n).take p.steps.length) = p := by
          rw [ViewsProof.take_shorter _ (Nat.le_of_lt lt), cutAt]
        have inside : p.steps.length < ((p.extend tail).take n).steps.length := by
          have le : n ≤ (p.extend tail).steps.length := le
          show p.steps.length < ((p.extend tail).steps.take n).length
          rw [List.length_take, Nat.min_eq_left le]
          exact lt
        refine clears_under (two p.steps.length z inside ?_) eb
        rw [show (Loc.extend (.path p) tail).known.take n = (p.extend tail).take n from rfl, short]
        exact hz
      · refine clears_of_apart (whole ?_ hz).swap
        exact congrArg (RPlace.mk p.root) (List.take_append_of_le_length ge).symm
  cases l with
  | path p =>
    cases r with
    | path q =>
      intro m y hy
      obtain ⟨one, two⟩ := place_walks (p := p) (q := q) cells held yes R judged m y hy
      refine ⟨one, fun c tail z some_ eq hz => ?_⟩
      cases c with
      | cover => cases eq
      | path p' =>
        obtain rfl : p = p'.extend tail := Loc.path.inj eq
        refine two p'.steps.length z ?_ (by rw [cutAt]; exact hz)
        show p'.steps.length < (p'.steps ++ tail).length
        have := List.length_pos_iff.mpr some_
        rw [List.length_append]
        omega
    | cover b u suffix measured =>
      exact known (.inr (judged.elim (fun h => before_verdict h) fun h => before_verdict h))
  | cover a t suffix measured =>
    cases r with
    | path q => exact known (.inl (judged.elim (fun h => before_verdict h) fun h => before_verdict h))
    | cover b u suffix' measured' =>
      by_cases same : t = u
      · subst same
        simp only [judgeLoc, beq_self_eq_true, ite_true] at judged
        intro m y ⟨_, _, target, nb, sel, here, wy⟩
        have formed : sel.wellFormed = true := by
          simp only [Loc.targetHeld, here, Option.any_some, Bool.and_eq_true] at target
          exact target.1
        obtain ⟨sibs, nodup⟩ := ViewsProof.formed_sibs formed
        refine ⟨fun m' x ⟨_, _, _, na, sel', here', wx⟩ => ?_, fun c tail z some_ eq hz => ?_⟩
        · obtain rfl : sel' = sel := Option.some.inj (here'.symm.trans here)
          rcases judged with h | h
          · exact walks_apart cells yes ranges (.inl h) na nb sibs (fun _ => nodup) wx wy
          · exact walks_apart cells yes ranges (.inr h) na nb sibs (fun _ => nodup) wx wy
        · cases c with
          | path => cases eq
          | cover a' t' front measured'' =>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := Loc.cover.inj eq
            obtain ⟨_, _, _, na, sel', here', wz⟩ := hz
            obtain rfl : sel' = sel := Option.some.inj (here'.symm.trans here)
            rcases judged with h | h
            · exact walk_clears cells yes ranges (.inr h) nb na sibs (fun _ => nodup) wy wz
            · exact walk_clears cells yes ranges (.inl h) nb na sibs (fun _ => nodup) wy wz
      · have ne : ¬(t == u) = true := fun e => same (eq_of_beq e)
        have ne' : ¬(u == t) = true := fun e => same (eq_of_beq e).symm
        refine known (judged.imp (fun h => ?_) fun h => ?_)
        · simp only [judgeLoc] at h
          rw [ite_eq_right ne] at h
          exact before_verdict h
        · simp only [judgeLoc] at h
          rw [ite_eq_right ne'] at h
          exact before_verdict h

/-! ## A walk read in two stores -/

/-- A step selects now under the roots it starts from. -/
theorem now_roots {ok : Root → Prop} {a : StepR T} (hz : z.RootsIn ok) (nd : a ≠ .deref)
    (h : StepNow tc val st more z a y) : y.RootsIn ok := by
  obtain ⟨w, a', q, formed, ne, part, _⟩ := now_step h
  have under := step_roots hz (ne nd) (formation_sel formed)
  rcases part with rfl | ⟨e, he, rfl⟩
  · exact under
  · refine ⟨fun p hp => ?_, fun _ hb => by cases hb⟩
    rw [List.mem_singleton.mp hp]
    exact under.1 e he

omit [DecidableEq T] in
theorem rangeBelow_elems {t : T} {lo hi : Nat} (h : z.rangeBelow tc st t lo hi = some y) : ∃ b es, y = .elems b es := by
  cases z with
  | one q =>
    simp only [Sel.rangeBelow] at h
    obtain ⟨⟨n, d, c⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact ⟨_, _, (Option.some.inj h).symm⟩
    · cases h
  | elems b es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · exact ⟨_, _, (Option.some.inj h).symm⟩

omit [DecidableEq T] in
/-- What a step to a range or a set selects now. -/
theorem now_many {a : StepR T} (many : a.many = true) (h : StepNow tc val st more z a y) : ∃ b es, y = .elems b es := by
  cases a with
  | range t lo hi => exact rangeBelow_elems (show z.rangeBelow tc st t (val lo) (val hi) = some y from h)
  | part t p =>
    have one : p.oneSlot = false := by simpa [StepR.many] using many
    have h : if (more && p.oneSlot) = true then
        ∃ q, formationStep tc val st z (.part t p.duringCall) = some q ∧ ∃ e ∈ q.places, y = .one e
      else formationStep tc val st z (.part t p) = some y := h
    rw [one, Bool.and_false, ite_eq_right Bool.false_ne_true] at h
    exact many_elems (a := .part t p) many (formation_sel h)
  | _ =>
    exact many_elems many (formation_sel
      ((now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp h))

omit [DecidableEq T] in
theorem rangeBelow_same {t t' : T} {lo hi : Nat} (same : t = t' ∨ ∃ b es, z = .elems b es)
    (roots : z.RootsIn fun R => s.root? R = u.root? R) :
    z.rangeBelow tc s t lo hi = z.rangeBelow tc u t' lo hi := by
  cases z with
  | one q =>
    obtain rfl : t = t' := same.resolve_right fun ⟨_, _, e⟩ => by cases e
    have root := roots.1 q List.mem_cons_self
    have words : ∀ i, wordAt s q i = wordAt u q i := fun i => by
      unfold wordAt
      rw [get_congr (p := q.below [i]) root]
    have desc : descriptor s q = descriptor u q := by simp only [descriptor, words]
    simp only [Sel.rangeBelow]
    rw [desc]
  | elems b es => rfl

omit [DecidableEq T] in
/-- A step read alike, whose positions have the same values, selects the same in
two stores that agree at the roots it starts from. -/
theorem now_alike {many : Bool} {a b : StepR T} (here : a.shape = b.shape ∨ many = true ∧ a.bothSlice b = true)
    (vals : a.syms.map v = b.syms.map w) (elems : many = true → ∃ c es, z = .elems c es)
    (hz : z.RootsIn fun R => s.root? R = u.root? R) (h : StepNow tc v s more z a y) : StepNow tc w u more z b y := by
  have store : ∀ c : StepR T, formationStep tc v s z c = formationStep tc v u z c := fun c =>
    formationStep_congr c fun q hq => hz.1 q (by rw [hq]; exact List.mem_cons_self)
  have plain : (∀ t lo hi, a ≠ .range t lo hi) → (∀ t p, a ≠ .part t p) → (∀ t lo hi, b ≠ .range t lo hi) →
      (∀ t p, b ≠ .part t p) → StepNow tc w u more z b y := by
    intro ra pa rb pb
    refine (now_plain rb pb).mpr ?_
    have formed := (now_plain ra pa).mp h
    rw [store] at formed
    rcases here with shape | ⟨many, both⟩
    · rw [← formation_alike shape vals]
      exact formed
    · obtain ⟨c, es, rfl⟩ := elems many
      rw [← slice_alike both vals]
      exact formed
  cases a with
  | range t lo hi =>
    cases b with
    | range t' lo' hi' =>
      simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
      have same : t = t' ∨ ∃ c es, z = .elems c es := by
        rcases here with shape | ⟨many, _⟩
        · simp only [StepR.shape, StepR.range.injEq, and_true] at shape
          exact .inl shape
        · exact .inr (elems many)
      show z.rangeBelow tc u t' (w lo') (w hi') = some y
      rw [← rangeBelow_same same hz, ← vals.1, ← vals.2]
      exact h
    | _ =>
      exfalso
      rcases here with shape | ⟨_, both⟩
      · simp only [StepR.shape, reduceCtorEq] at shape
      · cases both
  | part t p =>
    cases b with
    | part t' p' =>
      have shape : StepR.shape (.part t p) = StepR.shape (.part t' p') := here.resolve_right fun h => by cases h.2
      simp only [StepR.shape, StepR.part.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      have like (p : WinPart) : formationStep tc w u z (.part t p) = formationStep tc v s z (.part t p) := by
        rw [store]
        exact (formation_alike (v := v) (w := w) (a := .part t p) (b := .part t p) rfl rfl).symm
      show if (more && p.oneSlot) = true then
          ∃ q, formationStep tc w u z (.part t p.duringCall) = some q ∧ ∃ e ∈ q.places, y = .one e
        else formationStep tc w u z (.part t p) = some y
      rw [like, like]
      exact h
    | _ =>
      exfalso
      rcases here with shape | ⟨_, both⟩
      · simp only [StepR.shape, reduceCtorEq] at shape
      · cases both
  | _ =>
    refine plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e) ?_ ?_
    · rintro _ _ _ rfl
      rcases here with shape | ⟨_, both⟩
      · simp only [StepR.shape, reduceCtorEq] at shape
      · cases both
    · rintro _ _ rfl
      rcases here with shape | ⟨_, both⟩
      · simp only [StepR.shape, reduceCtorEq] at shape
      · cases both

/-- `steps_alike` of what the steps select now. -/
theorem walk_alike {many : Bool} {ts us : List (StepR T)} (shapes : SameFrom many ts us)
    (vals : SamePositions v w ts us) (elems : many = true → ∃ c es, z = .elems c es) (nd : .deref ∉ ts)
    (hz : z.RootsIn fun R => s.root? R = u.root? R) (h : WalkNow tc v s more z ts y) : WalkNow tc w u more z us y := by
  unfold SamePositions at vals
  induction ts generalizing us z many with
  | nil =>
    cases us with
    | nil => exact h
    | cons => cases shapes
  | cons a ts ih =>
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      simp only [List.map_cons, List.cons.injEq] at vals
      obtain ⟨q, one, rest⟩ := h
      have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      have flag : ts.isEmpty = us.isEmpty := by
        cases ts <;> cases us <;> first | rfl | cases after
      refine ⟨q, ?_, ih after vals.2 (fun many => now_many many one) (fun m => nd (List.mem_cons_of_mem _ m))
        (now_roots hz ne one) rest⟩
      rw [← flag]
      exact now_alike here vals.1 elems hz one

omit [DecidableEq T] in
/-- What a range holds below the length, taken of a selection or of one that
begins with it, in two stores that agree at its roots. -/
theorem rangeBelow_alike {y y' x : Sel} {t t' : T} {lo hi : Nat} (same : t = t' ∨ ∃ b es, y = .elems b es)
    (roots : y.RootsIn fun R => s.root? R = u.root? R) (pre : y.IsPrefix y')
    (h : y.rangeBelow tc s t lo hi = some x) :
    ∃ x', y'.rangeBelow tc u t' lo hi = some x' ∧ x.IsPrefix x' := by
  cases y with
  | one q =>
    cases y' with
    | elems => exact pre.elim
    | one q' =>
      obtain rfl : q = q' := pre
      obtain rfl : t = t' := same.resolve_right fun ⟨_, _, e⟩ => by cases e
      have root := roots.1 q List.mem_cons_self
      have words : ∀ i, wordAt s q i = wordAt u q i := fun i => by
        unfold wordAt
        rw [get_congr (p := q.below [i]) root]
      have desc : descriptor s q = descriptor u q := by simp only [descriptor, words]
      refine ⟨x, ?_, Sel.IsPrefix.refl x⟩
      simp only [Sel.rangeBelow] at h ⊢
      rw [← desc]
      exact h
  | elems b es =>
    cases y' with
    | one => exact pre.elim
    | elems b' es' =>
      obtain ⟨rfl, ⟨rest, rfl⟩, _⟩ := pre
      simp only [Sel.rangeBelow] at h ⊢
      split at h
      · cases h
      · rename_i plain
        cases h
        refine ⟨_, ite_eq_right plain, rfl, ?_, fun h => (plain h).elim⟩
        show (es.drop lo).take (hi - lo) <+: ((es ++ rest).drop lo).take (hi - lo)
        rw [List.drop_append, List.take_append]
        exact List.prefix_append _ _

omit [DecidableEq T] in
/-- What steps select now from a selection, they select, or begin, from one that
begins with it. -/
theorem walk_prefix {z' : Sel} {ts : List (StepR T)} (pre : z.IsPrefix z') (nd : .deref ∉ ts)
    (h : WalkNow tc val st more z ts y) : ∃ y', WalkNow tc val st more z' ts y' ∧ y.IsPrefix y' := by
  induction ts generalizing z z' with
  | nil =>
    have eq : y = z := h
    subst eq
    exact ⟨z', rfl, pre⟩
  | cons a ts ih =>
    obtain ⟨q, one, rest⟩ := h
    have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
    have formed : ∀ {c : StepR T} {k : Sel}, c ≠ .deref → formationStep tc val st z c = some k →
        formationStep tc val st z' c = some k := fun ne h => formationStep_prefix pre ne h
    obtain ⟨q', one', pre'⟩ : ∃ q', StepNow tc val st (more || !ts.isEmpty) z' a q' ∧ q.IsPrefix q' := by
      cases a with
      | range t lo hi =>
        exact rangeBelow_alike (s := st) (u := st) (.inl rfl) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ pre
          (show z.rangeBelow tc st t (val lo) (val hi) = some q from one)
      | part t p =>
        have one : if ((more || !ts.isEmpty) && p.oneSlot) = true then
            ∃ k, formationStep tc val st z (.part t p.duringCall) = some k ∧ ∃ e ∈ k.places, q = .one e
          else formationStep tc val st z (.part t p) = some q := one
        refine ⟨q, ?_, .refl q⟩
        show if ((more || !ts.isEmpty) && p.oneSlot) = true then
            ∃ k, formationStep tc val st z' (.part t p.duringCall) = some k ∧ ∃ e ∈ k.places, q = .one e
          else formationStep tc val st z' (.part t p) = some q
        split
        · rename_i slot
          rw [ite_eq_left slot] at one
          obtain ⟨k, hk, here⟩ := one
          exact ⟨k, formed (by intro e; cases e) hk, here⟩
        · rename_i slot
          rw [ite_eq_right slot] at one
          exact formed (by intro e; cases e) one
      | _ =>
        exact ⟨q, (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mpr
          (formed ne ((now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp one)), .refl q⟩
    obtain ⟨y', rest', pre''⟩ := ih pre' (fun m => nd (List.mem_cons_of_mem _ m)) rest
    exact ⟨y', ⟨q', one', rest'⟩, pre''⟩

/-! ## From a callee's path to the caller's -/

/-- Steps from a location that stands, formed as a reference is, are steps of the
longer location. -/
theorem location_walk {l : Loc T} {us : List (StepR T)} (plain : PlainSteps l.allSteps)
    (held : l.heldAt tc val st act targets = true) (target : l.targetHeld tc val st act targets = true)
    (sel : l.select tc val st act targets = some x) (nd : .deref ∉ us) (walk : WalkNow tc val st more x us y) :
    (l.extend us).WalksTo tc val st act targets more y := by
  cases l with
  | path p =>
    obtain ⟨np, q, root, steps⟩ := steps_of_stands (r := p.root) (ts := p.steps) ⟨held, sel⟩
    exact ⟨fun m => (List.mem_append.mp m).elim np nd, q, root, walk_join (walk_of_plain plain steps) walk⟩
  | cover a t suffix measured =>
    cases here : targets t with
    | none => simp [Loc.targetHeld, here] at target
    | some q =>
      simp only [Loc.heldAt, here, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at held
      simp only [Loc.select, here] at sel
      have ns : .deref ∉ suffix := by
        intro mem
        rw [List.contains_iff_mem.mpr mem] at held
        exact absurd held.1.2 (by simp)
      refine ⟨held.1.1, fun b hb => plain b (List.mem_append_left _ hb), target,
        fun m => (List.mem_append.mp m).elim ns nd, q, here, ?_⟩
      exact walk_join (walk_of_plain (fun b hb => plain b (List.mem_append_right _ hb))
        (ViewsProof.stepsFrom_of_held held.2 sel)) walk

/-- What the callee's steps select during a call from what a parameter was passed,
the steps the call put for them select, or begin, from the argument's location. -/
theorem argument_walk {ts us : List (StepR T)} {a b : Sel} {l : Loc T} (plain : PlainSteps l.allSteps)
    (roots : a.RootsIn fun R => s.root? R = u.root? R) (nd : .deref ∉ ts) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v w ts us) (held : l.heldAt tc w u act targets = true)
    (target : l.targetHeld tc w u act targets = true) (sel : l.select tc w u act targets = some b)
    (pre : a.IsPrefix b) (walk : WalkNow tc v s more a ts x) :
    ∃ x', (l.extend us).WalksTo tc w u act targets more x' ∧ x.IsPrefix x' := by
  have elems : l.endsMany = true → ∃ c es, a = .elems c es := fun many => by
    obtain ⟨c, es, rfl⟩ := location_many many sel
    cases a with
    | one => cases pre
    | elems c' es' => exact ⟨c', es', rfl⟩
  have nu := from_deref shapes nd
  obtain ⟨x', walk', pre'⟩ := walk_prefix pre nu (walk_alike shapes vals elems nd roots walk)
  exact ⟨x', location_walk plain held target sel nu walk', pre'⟩

end CallProof
end Kernel
