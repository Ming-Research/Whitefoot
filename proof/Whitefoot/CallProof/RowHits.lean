module

public import Whitefoot.CallProof.RowWalks
public import Whitefoot.CallProof.Covers
public import Whitefoot.WrittenPaths

/-!
# A callee's row carried to the path its caller's call names [EFF-2, EFF-5]

`hits_call`: where each cut of an entry of the callee's row covers a place in
the callee's view, each cut of the path the call substitutes for the entry does
in the caller's view: the argument's path selects what the parameter refers to,
or what that begins, and the entry's steps go on from it with the values the
caller gave. `covers_back` reads a cover of a store in an earlier one, and
`covers_alike_at` in another view of the same function.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands StrandLocal

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val v w : Valuation} {st s S E : Store} {d : Place}

/-- The walk of steps from a selection ends at one over `d`. -/
def Walks (tc : TypeCells T) (val : Valuation) (st : Store) (write : Bool) (d : Place) (o : Option Sel)
    (ss : List (StepR T)) : Prop :=
  ∃ y, ss.foldl (ovStep tc val st) o = some y ∧ ∃ z ∈ y.accessed write, z.covers d = true

/-- A location selects a place over `d`. -/
def Hit (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId) (targets : Nat × String → Option Sel)
    (write : Bool) (d : Place) (l : Loc T) : Prop :=
  ∃ y, l.select tc val st act targets = some y ∧ ∃ z ∈ y.accessed write, z.covers d = true

theorem Walks.start (nf : d.root.isFrozen = false) {write : Bool} {o : Option Sel} {ss : List (StepR T)} (h : Walks tc val st write d o ss)
    (nd : .deref ∉ ss) (named : ss.any StepR.isMeasure = false) : Walks tc val st write d o [] := by
  obtain ⟨y, hy, hit⟩ := h
  cases write with
  | false =>
    cases o with
    | none =>
      rw [walk_sees.foldl_none] at hy
      cases hy
    | some x => exact ⟨x, rfl, over_start nf nd hy (over_accessed hit)⟩
  | true =>
    have nc := no_cross nf nd hy (over_accessed hit)
    obtain ⟨z, hz, cov⟩ := hit
    have hz : z ∈ ovPlaces (ss.foldl (ovStep tc val st) o) := by
      rw [hy]
      exact hz
    have plain : ss.any StepR.isContent = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨r, hr, yes⟩ := List.any_eq_true.mp bad
      cases r <;> first | exact nc hr | cases yes
    obtain ⟨x, hx, le⟩ := ov_fold_stored ss (fun s hs e => nd (e ▸ hs)) o (leavesStorage_plain o named plain) z hz
    cases o with
    | none => cases hx
    | some u => exact ⟨u, rfl, x, hx, ov_covers_trans le cov⟩

theorem Walks.cut (nf : d.root.isFrozen = false) {write : Bool} {o : Option Sel} {as ss : List (StepR T)} (h : Walks tc val st write d o ss)
    (pre : as <+: ss) (nd : .deref ∉ ss) (named : ss.any StepR.isMeasure = false) : Walks tc val st write d o as := by
  obtain ⟨bs, rfl⟩ := pre
  obtain ⟨y, hy, hit⟩ := h
  rw [List.foldl_append] at hy
  rw [List.any_append, Bool.or_eq_false_iff] at named
  exact Walks.start nf ⟨y, hy, hit⟩ (fun m => nd (List.mem_append_right _ m)) named.2

omit [DecidableEq T] in
theorem plain_named {ss : List (StepR T)} (h : PlainSteps ss) : ss.any StepR.isMeasure = false := by
  refine Bool.eq_false_iff.mpr fun crosses => ?_
  obtain ⟨a, ha, is⟩ := List.any_eq_true.mp crosses
  have no := h a ha
  cases a <;> first
    | (cases no; done)
    | (cases is; done)

omit [DecidableEq T] in
theorem plain_during {ss : List (StepR T)} (h : PlainSteps ss) : stepsDuringCall ss = ss := by
  rcases during_cases ss with ⟨rfl, _⟩ | ⟨as, a, rfl, eq⟩
  · rfl
  · rw [eq]
    have no := h a (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    cases a <;> first
      | rfl
      | cases no

omit [DecidableEq T] in
theorem plain_append_during {as : List (StepR T)} (h : PlainSteps as) (bs : List (StepR T)) :
    stepsDuringCall (as ++ bs) = as ++ stepsDuringCall bs := by
  cases bs with
  | nil =>
    rw [List.append_nil, plain_during h]
    exact (List.append_nil as).symm
  | cons b bs => exact during_append (List.cons_ne_nil b bs) as

/-! ## Two lists of steps read alike -/

omit [DecidableEq T] in
/-- A step reads the store only at the place it steps from. -/
theorem sel_store {z : Sel} (a : StepR T) (h : ∀ q, z = .one q → s.root? q.root = S.root? q.root) :
    selStep tc val s z a = selStep tc val S z a := by
  cases z with
  | one q =>
    have hr : s.root? q.root = S.root? q.root := h q rfl
    have hq : s.get? q = S.get? q := get_congr hr
    have hw : ∀ i, wordAt s q i = wordAt S q i := fun i => by
      unfold wordAt
      rw [get_congr (p := q.below [i]) hr]
    have hd : descriptor s q = descriptor S q := by
      simp only [descriptor, hw]
    cases a <;> simp only [selStep, hd, hq] <;> rfl
  | elems b es => cases a <;> rfl

omit [DecidableEq T] in
/-- Steps of one shape whose positions have the same values select alike. -/
theorem sel_alike {a b : StepR T} {z : Sel} (shape : a.shape = b.shape) (vals : a.syms.map v = b.syms.map w) :
    selStep tc v st z a = selStep tc w st z b := by
  cases a with
  | index t i =>
    cases b <;> simp only [StepR.shape, StepR.index.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | key i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | keys i =>
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | segment t i =>
    cases b <;> simp only [StepR.shape, StepR.segment.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | page t i =>
    cases b <;> simp only [StepR.shape, StepR.page.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals]
  | range t lo hi =>
    cases b <;> simp only [StepR.shape, StepR.range.injEq, and_true, reduceCtorEq] at shape
    subst shape
    simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
    cases z <;> simp only [selStep, vals.1, vals.2]
  | _ =>
    -- A step with no position is its own shape.
    cases b <;> simp only [StepR.shape, reduceCtorEq] at shape
    all_goals first
      | (cases shape
         cases z <;> rfl)
      | (cases z <;> rfl)

omit [DecidableEq T] in
/-- From a range's elements a subscript or a part reads no base type. -/
theorem sel_slice {a b : StepR T} {q : RunBase} {es : List Place} (both : a.bothSlice b = true)
    (vals : a.syms.map v = b.syms.map w) :
    selStep tc v st (.elems q es) a = selStep tc w st (.elems q es) b := by
  cases a with
  | index t i =>
    cases b with
    | index t' j => exact (show selStep tc v st (.elems q es) (.index t i) = selStep tc v st (.elems q es) (.index t' i)
        from rfl).trans (sel_alike rfl vals)
    | _ => cases both
  | range t lo hi =>
    cases b with
    | range t' lo' hi' => exact (show selStep tc v st (.elems q es) (.range t lo hi) =
        selStep tc v st (.elems q es) (.range t' lo hi) from rfl).trans (sel_alike rfl vals)
    | _ => cases both
  | _ => cases b <;> cases both

omit [DecidableEq T] in
/-- A step of the first list and the one at its place in the second. -/
theorem step_alike {many : Bool} {a b : StepR T} {z : Sel}
    (here : a.shape = b.shape ∨ many = true ∧ a.bothSlice b = true) (vals : a.syms.map v = b.syms.map w)
    (elems : many = true → ∃ b es, z = .elems b es) (hz : z.RootsIn fun R => s.root? R = S.root? R) :
    selStep tc v s z a = selStep tc w S z b := by
  rw [sel_store (S := S) a fun q hq => by
    subst hq
    exact hz.1 q List.mem_cons_self]
  rcases here with shape | ⟨many, both⟩
  · exact sel_alike shape vals
  · obtain ⟨q, es, rfl⟩ := elems many
    exact sel_slice both vals

omit [DecidableEq T] in
/-- Steps read alike (`SameFrom`) whose positions have the same values select
the same from one selection in two stores that agree at its roots. -/
theorem fold_alike {many : Bool} {ts us : List (StepR T)} {z x : Sel} (shapes : SameFrom many ts us)
    (vals : SamePositions v w ts us) (elems : many = true → ∃ b es, z = .elems b es)
    (nd : .deref ∉ ts) (nc : .content ∉ ts) (hz : z.RootsIn fun R => s.root? R = S.root? R)
    (h : ts.foldl (ovStep tc v s) (some z) = some x) : us.foldl (ovStep tc w S) (some z) = some x := by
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
      have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      have h : ts.foldl (ovStep tc v s) (selStep tc v s z a) = some x := h
      show us.foldl (ovStep tc w S) (selStep tc w S z b) = some x
      have same := step_alike (tc := tc) here vals.1 elems hz
      cases first : selStep tc v s z a with
      | none =>
        rw [first, walk_sees.foldl_none] at h
        cases h
      | some y =>
        rw [first] at h
        rw [← same, first]
        exact ih after vals.2 (fun many => many_elems many first) (fun mem => nd (List.mem_cons_of_mem _ mem))
          (fun mem => nc (List.mem_cons_of_mem _ mem))
          (step_roots_of hz ne first fun eq => (nc (eq ▸ List.mem_cons_self)).elim) h

omit [DecidableEq T] in
/-- A walk from a selection is one from each selection it begins. -/
theorem fold_prefix {ts : List (StepR T)} {z z' x : Sel} (pre : z.IsPrefix z')
    (h : ts.foldl (ovStep tc val st) (some z) = some x) :
    ∃ x', ts.foldl (ovStep tc val st) (some z') = some x' ∧ x.IsPrefix x' := by
  induction ts generalizing z z' with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨z', rfl, pre⟩
  | cons a ts ih =>
    have h : ts.foldl (ovStep tc val st) (selStep tc val st z a) = some x := h
    cases first : selStep tc val st z a with
    | none =>
      rw [first, walk_sees.foldl_none] at h
      cases h
    | some y =>
      rw [first] at h
      obtain ⟨y', hy', pre'⟩ := selStep_prefix pre first
      obtain ⟨x', hx', out⟩ := ih pre' h
      refine ⟨x', ?_, out⟩
      show ts.foldl (ovStep tc val st) (selStep tc val st z' a) = some x'
      rw [hy']
      exact hx'

omit [DecidableEq T] in
theorem prefix_accessed {x x' : Sel} {write : Bool} (h : x.IsPrefix x') (hit : ∃ z ∈ x.accessed write, z.covers d = true) :
    ∃ z ∈ x'.accessed write, z.covers d = true := by
  obtain ⟨z, hz, cov⟩ := hit
  refine ⟨z, ?_, cov⟩
  cases write with
  | false => exact prefix_reach h hz
  | true =>
    cases x with
    | one p =>
      cases x' with
      | one q =>
        obtain rfl : p = q := h
        exact hz
      | elems => exact h.elim
    | elems b es =>
      cases x' with
      | one => exact h.elim
      | elems b' es' =>
        obtain ⟨_, pre, _⟩ := h
        exact pre.subset hz

omit [DecidableEq T] in
theorem same_append {many : Bool} {ts us : List (StepR T)} (c : StepR T) (h : SameFrom many ts us) :
    SameFrom many (ts ++ [c]) (us ++ [c]) := by
  induction ts generalizing us many with
  | nil =>
    cases us with
    | nil => exact ⟨.inl rfl, trivial⟩
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us => exact ⟨h.1, ih h.2⟩

omit [DecidableEq T] in
theorem during_syms (v : Valuation) (ss : List (StepR T)) :
    (stepsDuringCall ss).map (fun a => a.syms.map v) = ss.map fun a => a.syms.map v := by
  rcases during_cases ss with ⟨rfl, _⟩ | ⟨as, a, rfl, eq⟩
  · rfl
  · rw [eq, List.map_append, List.map_append]
    congr 1
    cases a <;> rfl

omit [DecidableEq T] in
theorem positions_during {ts us : List (StepR T)} (h : SamePositions v w ts us) :
    SamePositions v w (stepsDuringCall ts) (stepsDuringCall us) := by
  unfold SamePositions
  rw [during_syms, during_syms]
  exact h

omit [DecidableEq T] in
theorem positions_append {ts us : List (StepR T)} (m : Nat) (h : SamePositions v w ts us) :
    SamePositions v w (ts ++ [.measure m]) (us ++ [.measure m]) := by
  unfold SamePositions at h ⊢
  rw [List.map_append, List.map_append, h]
  rfl

omit [DecidableEq T] in
theorem words_shape {a b : StepR T} {last : Bool} (h : a.shape = b.shape) :
    a.positionWords tc last = b.positionWords tc last := by
  cases a <;> cases b <;> simp_all [StepR.shape, StepR.positionWords]

omit [DecidableEq T] in
/-- The word a step reads is no length of a range's entries. -/
theorem word_none {a : StepR T} {last : Bool} {m : Nat} (h : m ∈ a.positionWords tc last) : m ≠ Layout.len := by
  rintro rfl
  cases a <;> simp only [StepR.positionWords] at h <;> (try split at h) <;>
    simp [Layout.len, Layout.cap, Layout.head, Layout.bounds, Layout.slots] at h

omit [DecidableEq T] in
/-- A word that a step of the first list reads, where it is found, the step at
its place in the second reads too. -/
theorem word_alike {many : Bool} {ts us : List (StepR T)} {z x : Sel} {k m : Nat} {a : StepR T} {last : Bool}
    (shapes : SameFrom many ts us) (elems : many = true → ∃ b es, z = .elems b es) (ha : ts[k]? = some a)
    (hm : m ∈ a.positionWords tc last)
    (h : (ts.take k ++ [StepR.measure m]).foldl (ovStep tc v s) (some z) = some x) :
    ∃ b, us[k]? = some b ∧ m ∈ b.positionWords tc last := by
  induction ts generalizing us z many k with
  | nil => cases ha
  | cons a' ts ih =>
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      cases k with
      | zero =>
        obtain rfl := Option.some.inj ha
        refine ⟨b, rfl, ?_⟩
        rcases here with shape | ⟨many, _⟩
        · rw [← words_shape shape]
          exact hm
        · obtain ⟨q, es, rfl⟩ := elems many
          have h : selStep tc v s (.elems q es) (.measure m) = some x := h
          have no := word_none hm
          simp [selStep, no] at h
      | succ k =>
        have h : (ts.take k ++ [StepR.measure m]).foldl (ovStep tc v s) (selStep tc v s z a') = some x := h
        cases first : selStep tc v s z a' with
        | none =>
          rw [first, walk_sees.foldl_none] at h
          cases h
        | some y =>
          rw [first] at h
          have ha : ts[k]? = some a := ha
          have next := ih (us := us) (k := k) after (fun many => many_elems many first) ha h
          exact next

/-! ## The path a call substitutes for an entry of the callee's row -/

section
variable {o og : OverlapAt T} {vg : Valuation} {a ga : ActId} {to tg : Nat × String → Option Sel} {write : Bool}
  {x : String} {es qs : List RStep} {p : CodePath} {ts us : List (StepR T)} {l : Loc T} {u u' : Sel}

/-- What a location selects goes on by the steps appended to it. -/
theorem extend_during (sel : l.select tc val st a tg = some u') (plain : PlainSteps l.allSteps) (bs : List (StepR T)) :
    (l.extend bs).duringCall.select tc val st a tg = (stepsDuringCall bs).foldl (ovStep tc val st) (some u') := by
  cases l with
  | path q =>
    have sel : q.steps.foldl (ovStep tc val st) (rootSel st a q.root) = some u' := sel
    show (stepsDuringCall (q.steps ++ bs)).foldl (ovStep tc val st) (rootSel st a q.root) = _
    rw [plain_append_during (show PlainSteps q.steps from plain), List.foldl_append, sel]
  | cover k t suffix measured =>
    have sel : suffix.foldl (ovStep tc val st) (tg t) = some u' := sel
    show (stepsDuringCall (suffix ++ bs)).foldl (ovStep tc val st) (tg t) = _
    rw [plain_append_during (fun b hb => plain b (List.mem_append_right _ hb)), List.foldl_append, sel]

omit [DecidableEq T] in
/-- The word a step appended to a location reads is one the location reads. -/
theorem extend_word {k m : Nat} {b : StepR T} (hb : us[k]? = some b) (hm : m ∈ b.positionWords tc (k + 1 == us.length)) :
    l.extend (us.take k ++ [.measure m]) ∈ (l.extend us).positionReads tc := by
  cases l with
  | path q =>
    refine List.mem_map.mpr ⟨_, ViewsProof.position_append q.steps hb hm, ?_⟩
    show Loc.path _ = Loc.path _
    rw [List.append_assoc]
    rfl
  | cover c t suffix measured =>
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, ViewsProof.position_append suffix hb hm, ?_⟩)
    show Loc.cover _ _ _ _ = Loc.cover _ _ _ _
    rw [List.append_assoc]

/-- Where a location of steps a reference is formed by selects a place over `d`,
so does each beginning of it, a beginning of a loop-header summary's known
prefix where the summary's target is storage under the prefix. -/
theorem cut_hits (nf : d.root.isFrozen = false) (sel : l.select tc val st a tg = some u') (hit : ∃ z ∈ u'.accessed write, z.covers d = true)
    (plain : PlainSteps l.allSteps) (nd : .deref ∉ l.allSteps) (target : l.targetHeld tc val st a tg = true)
    (stored : write = true → l.targetStored tc val st a tg = true) {l' : Loc T} (cut : l'.CutOf l) :
    Hit tc val st a tg write d l'.duringCall := by
  have named := plain_named plain
  have same : ∀ {as ss : List (StepR T)}, as <+: ss → PlainSteps ss → stepsDuringCall as = as :=
    fun pre h => plain_during fun b hb => h b (pre.subset hb)
  cases l with
  | path q =>
    cases l' with
    | cover => exact cut.elim
    | path q' =>
      obtain ⟨r', ss'⟩ := q'
      obtain ⟨rfl, pre⟩ : r' = q.root ∧ ss' <+: q.steps := cut
      have walk : Walks tc val st write d (rootSel st a q.root) q.steps := ⟨u', sel, hit⟩
      obtain ⟨y, hy, over⟩ := walk.cut nf pre nd named
      refine ⟨y, ?_, over⟩
      show (stepsDuringCall ss').foldl (ovStep tc val st) (rootSel st a q.root) = some y
      rw [same pre plain]
      exact hy
  | cover c t suffix measured =>
    have both : c.steps.any StepR.isMeasure = false ∧ suffix.any StepR.isMeasure = false := by
      have all : (c.steps ++ suffix).any StepR.isMeasure = false := named
      rwa [List.any_append, Bool.or_eq_false_iff] at all
    have nds : .deref ∉ suffix := fun m => nd (List.mem_append_right _ m)
    have walk : Walks tc val st write d (tg t) suffix := ⟨u', sel, hit⟩
    cases l' with
    | cover c' t' suffix' measured' =>
      obtain ⟨rfl, rfl, pre⟩ : c' = c ∧ t' = t ∧ suffix' <+: suffix := cut
      obtain ⟨y, hy, over⟩ := walk.cut nf pre nds both.2
      refine ⟨y, ?_, over⟩
      show (stepsDuringCall suffix').foldl (ovStep tc val st) (tg t') = some y
      rw [same pre fun b hb => plain b (List.mem_append_right _ hb)]
      exact hy
    | path q' =>
      obtain ⟨r', ss'⟩ := q'
      obtain ⟨rfl, pre⟩ : r' = c.root ∧ ss' <+: c.steps := cut
      obtain ⟨sel₀, target₀, z, hz, cov⟩ := walk.start nf nds both.2
      have target₀ : tg t = some sel₀ := target₀
      have whole : Walks tc val st write d (rootSel st a c.root) c.steps := by
        cases write with
        | true =>
          have held := stored rfl
          simp only [Loc.targetStored, target₀, Option.map_some, Option.getD_some, List.all_eq_true] at held
          obtain ⟨under, _⟩ := Bool.and_eq_true_iff.mp (held z hz)
          obtain ⟨y, hy, le⟩ := List.any_eq_true.mp under
          have hy : y ∈ ((concretize tc val st a c).map Sel.places).getD [] := hy
          cases e : concretize tc val st a c with
          | none =>
            rw [e] at hy
            cases hy
          | some k =>
            rw [e] at hy
            exact ⟨k, e, y, hy, ov_covers_trans le cov⟩
        | false =>
          simp only [Loc.targetHeld, target₀, Option.any_some, Bool.and_eq_true] at target
          have enc := cover_iff.mp target.2
          obtain ⟨k, e⟩ := RowComparison.present enc
          rw [e] at enc
          obtain ⟨y, hy, le⟩ := RowComparison.reach_under enc.outside z hz ((ov_frozen_covers cov).symm.trans nf)
          exact ⟨k, e, y, hy, ov_covers_trans le cov⟩
      obtain ⟨y, hy, over⟩ := whole.cut nf pre (fun m => nd (List.mem_append_left _ m)) both.1
      refine ⟨y, ?_, over⟩
      show (stepsDuringCall ss').foldl (ovStep tc val st) (rootSel st a c.root) = some y
      rw [same pre fun b hb => plain b (List.mem_append_left _ hb)]
      exact hy

/-- Each cut of the path a call substitutes for an entry of its callee's row
covers what each cut of the entry covers in the callee's view. The entry's bare
root may resolve to `k₀` steps, none where the path passed has steps of its
own. -/
theorem hits_call (nf : d.root.isFrozen = false) {k₀ : Nat} (cells : o.tc = og.tc) (hu : rootSel s a (.refParam x) = some u)
    (roots : u.RootsIn fun R => s.root? R = S.root? R) (pre : u.IsPrefix u')
    (sel : l.select og.tc vg S ga tg = some u') (plain : PlainSteps l.allSteps) (nd : .deref ∉ l.allSteps)
    (target : l.targetHeld og.tc vg S ga tg = true) (stored : write = true → l.targetStored og.tc vg S ga tg = true)
    (shapes : SameFrom l.endsMany ts us) (vals : SamePositions v vg ts us) (ndt : .deref ∉ ts)
    (len : qs.length = es.length) (off : p.steps = [] ∨ k₀ = 0)
    (cutE : ∀ m, o.resolve ⟨.refParam x, es.take m⟩ = some (.path ⟨.refParam x, ts.take (k₀ + m)⟩))
    (cutP : ∀ n < p.steps.length, ∃ l', og.resolve ⟨p.root, p.steps.take n⟩ = some l' ∧ l'.CutOf l)
    (cutQ : ∀ m, og.resolve ⟨p.root, p.steps ++ qs.take m⟩ = some (l.extend (us.take (k₀ + m))))
    (h : o.CoversDuring v s a to write ⟨.refParam x, es⟩ d) :
    og.CoversDuring vg S ga tg write ⟨p.root, p.steps ++ qs⟩ d := by
  -- An argument that ends in a range is a range, and so is the parameter's referent.
  have elems : l.endsMany = true → ∃ b es, u = .elems b es := fun many => by
    obtain ⟨b, es, rfl⟩ := location_many many sel
    cases u with
    | one => cases pre
    | elems b' es' => exact ⟨b', es', rfl⟩
  have carry : ∀ {as bs : List (StepR T)}, SameFrom l.endsMany as bs → SamePositions v vg as bs → .deref ∉ as →
      Walks o.tc v s write d (some u) as → Walks og.tc vg S write d (some u') bs := by
    rintro as bs shapes vals ndt ⟨y, hy, hit⟩
    have hy := fold_alike shapes vals elems ndt (no_cross nf ndt hy (over_accessed hit)) roots hy
    rw [cells] at hy
    obtain ⟨y', hy', pre'⟩ := fold_prefix pre hy
    exact ⟨y', hy', prefix_accessed pre' hit⟩
  have ndd : ∀ m, .deref ∉ ts.take m := fun m mem => ndt (List.mem_of_mem_take mem)
  intro n le
  have le : n ≤ (p.steps ++ qs).length := le
  rcases Nat.lt_or_ge n p.steps.length with lt | beyond
  · have inside := Nat.le_of_lt lt
    obtain rfl : k₀ = 0 := off.resolve_left fun e => by
      rw [e] at lt
      cases lt
    obtain ⟨l', res', cut⟩ := cutP n lt
    have path : (⟨p.root, p.steps ++ qs⟩ : CodePath).upTo n = ⟨p.root, p.steps.take n⟩ := by
      unfold CodePath.upTo
      rw [List.take_append_of_le_length inside]
    rw [path]
    refine ⟨l', ?_, cut_hits nf sel ?_ plain nd target stored cut⟩
    · unfold OverlapAt.reached
      rw [res']
      exact List.mem_cons_self
    obtain ⟨l₀, mem, y, hy, hit⟩ := h 0 (Nat.zero_le _)
    have res : o.resolve ⟨.refParam x, []⟩ = some (.path ⟨.refParam x, []⟩) := cutE 0
    unfold OverlapAt.reached CodePath.upTo at mem
    rw [List.take_zero, res] at mem
    have only : l₀ = .path ⟨.refParam x, []⟩ := by
      rcases List.mem_cons.mp mem with e | mem
      · exact e
      · cases write with
        | true => cases mem
        | false => cases mem
    subst only
    have hy : rootSel s a (.refParam x) = some y := hy
    obtain rfl := Option.some.inj (hu.symm.trans hy)
    exact prefix_accessed pre hit
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le beyond
    have small : m ≤ es.length := by
      rw [List.length_append] at le
      omega
    have path : (⟨p.root, p.steps ++ qs⟩ : CodePath).upTo (p.steps.length + m) = ⟨p.root, p.steps ++ qs.take m⟩ := by
      unfold CodePath.upTo
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [path]
    obtain ⟨l₀, mem, y, hy, hit⟩ := h m small
    unfold OverlapAt.reached CodePath.upTo at mem
    rw [cutE m] at mem
    unfold OverlapAt.reached
    rw [cutQ m]
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨_, List.mem_cons_self, ?_⟩
      have hy : (stepsDuringCall (ts.take (k₀ + m))).foldl (ovStep o.tc v s) (rootSel s a (.refParam x)) = some y :=
        hy
      rw [hu] at hy
      have ndm : .deref ∉ stepsDuringCall (ts.take (k₀ + m)) := by
        rcases during_cases (ts.take (k₀ + m)) with ⟨_, e⟩ | ⟨as, b, eq, e⟩
        · rw [e]
          exact List.not_mem_nil
        · rw [e]
          intro mem
          refine ndd (k₀ + m) ?_
          rw [eq]
          rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ mem
          · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
            have mem := List.mem_singleton.mp mem
            cases b <;> first
              | rfl
              | cases mem
      obtain ⟨y', hy', hit'⟩ := carry (from_during (from_take shapes (k₀ + m)))
        (positions_during (positions_take vals (k₀ + m))) ndm ⟨y, hy, hit⟩
      exact ⟨y', (extend_during sel plain _).trans hy', hit'⟩
    · cases write with
      | true => cases mem
      | false =>
        obtain ⟨ss, hs, rfl⟩ := List.mem_map.mp mem
        obtain ⟨k, b, word, hb, hw, rfl⟩ := ViewsProof.mem_positionSteps.mp hs
        have during : ∀ as : List (StepR T), stepsDuringCall (as ++ [.measure word]) = as ++ [.measure word] :=
          during_append (List.cons_ne_nil _ [])
        have hy : (stepsDuringCall ((ts.take (k₀ + m)).take k ++ [.measure word])).foldl (ovStep o.tc v s)
            (rootSel s a (.refParam x)) = some y := hy
        rw [during, hu] at hy
        obtain ⟨b', hb', hw'⟩ := word_alike (from_take shapes (k₀ + m)) elems hb hw hy
        rw [from_length (from_take shapes (k₀ + m)), cells] at hw'
        refine ⟨_, List.mem_cons_of_mem _ (extend_word hb' hw'), ?_⟩
        obtain ⟨y', hy', hit'⟩ := carry (same_append (.measure word) (from_take (from_take shapes (k₀ + m)) k))
          (positions_append word (positions_take (positions_take vals (k₀ + m)) k)) (fun mem => by
            rcases List.mem_append.mp mem with mem | mem
            · exact ndd (k₀ + m) (List.mem_of_mem_take mem)
            · cases List.mem_singleton.mp mem) ⟨y, hy, hit⟩
        refine ⟨y', (extend_during sel plain _).trans ?_, hit'⟩
        rw [during]
        exact hy'

/-- Each cut of an entry covers in one view of its function what it covers in
another, where the parameter has the same referent and the positions the same
values. -/
theorem covers_alike_at (nf : d.root.isFrozen = false) {k₀ : Nat} (cells : o.tc = og.tc) (hu : rootSel s a (.refParam x) = some u)
    (hu' : rootSel S ga (.refParam x) = some u) (roots : u.RootsIn fun R => s.root? R = S.root? R)
    (shapes : SameShapes ts us) (vals : SamePositions v vg ts us) (ndt : .deref ∉ ts)
    (cutE : ∀ m, o.resolve ⟨.refParam x, es.take m⟩ = some (.path ⟨.refParam x, ts.take (k₀ + m)⟩))
    (cutQ : ∀ m, og.resolve ⟨.refParam x, es.take m⟩ = some (.path ⟨.refParam x, us.take (k₀ + m)⟩))
    (h : o.CoversDuring v s a to write ⟨.refParam x, es⟩ d) :
    og.CoversDuring vg S ga tg write ⟨.refParam x, es⟩ d := by
  refine hits_call nf (p := ⟨.refParam x, []⟩) (l := .path ⟨.refParam x, []⟩) cells hu roots (Sel.IsPrefix.refl u) hu'
    (fun _ mem => nomatch mem) List.not_mem_nil rfl (fun _ => rfl) (from_shapes shapes _) vals ndt rfl
    (.inl rfl) cutE (fun _ lt => absurd lt (Nat.not_lt_zero _)) cutQ h

omit [DecidableEq T] in
/-- A shorter beginning of a list of steps asks no more of the stores. -/
theorem StepsAlike.take {Tch : Place → Prop} {start : Option Sel} {ss : List (StepR T)}
    (h : StepsAlike tc val E S Tch start ss) (n : Nat) : StepsAlike tc val E S Tch start (ss.take n) := by
  refine ⟨fun mem => h.plain (List.mem_of_mem_take mem), fun b hb => h.part b ?_, fun k step w hk hw => ?_⟩
  · rw [List.dropLast_eq_take, List.length_take, List.take_take] at hb
    rw [List.dropLast_eq_take]
    exact (List.take_prefix_take_left (by omega)).subset hb
  · have lt : k < n := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt lt] at hk
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at hw
    exact h.alike k step w hk hw

omit [DecidableEq T] in
private theorem before_last {ss : List (StepR T)} {k : Nat}
    (part : ∀ s ∈ ss.dropLast, ∀ t w, s ≠ .part t w) (lt : k < ss.length) :
    stepsDuringCall (ss.take k) = ss.take k := by
  have sub : ss.take k <+: ss.dropLast := by
    rw [List.dropLast_eq_take]
    exact List.take_prefix_take_left (by omega)
  rcases during_cases (ss.take k) with ⟨eq, e⟩ | ⟨as, a, eq, e⟩
  · exact e.trans eq.symm
  have mem : a ∈ ss.dropLast := sub.subset (by rw [eq]; simp)
  rw [e, eq]
  cases a with
  | part t w => exact (part _ mem t w rfl).elim
  | _ => rfl

/-- Read a hit back through a sequence of stores, even across writes covering
`d`. At a transition with such a write, it suffices to protect the bases over
`d` selected by the same cut at launch and on both sides of the transition.
Only parts and pages also need their length protected there. -/
theorem StepsAlike.backToLaunch (nf : d.root.isFrozen = false) {stores : Nat → Store} {touch : Nat → Place → Prop}
    {start : Option Sel} {ss : List (StepR T)} {n : Nat} {y : Sel} {write : Bool}
    (alike : ∀ i < n, StepsAlike tc val (stores i) (stores (i + 1)) (touch i) start ss)
    (stable : ∀ i < n, (∃ z, touch i z ∧ z.covers d = true) →
      ∀ (k : Nat) (step : StepR T) (w : Place), ss[k]? = some step → w.covers d = true →
        (ss.take k).foldl (ovStep tc val (stores 0)) start = some (.one w) →
        (ss.take k).foldl (ovStep tc val (stores i)) start = some (.one w) →
        (ss.take k).foldl (ovStep tc val (stores (i + 1))) start = some (.one w) →
        ¬ touch i w ∧ (((∃ t j, step = .page t j) ∨ (∃ t p, step = .part t p)) →
          wordAt (stores i) w Layout.len = wordAt (stores (i + 1)) w Layout.len))
    (wide : stepsDuringCall ss = ss)
    (sel : ss.foldl (ovStep tc val (stores n)) start = some y)
    (hit : ∃ z ∈ y.accessed write, z.covers d = true) :
    ∃ x, ss.foldl (ovStep tc val (stores 0)) start = some x ∧
      (∃ z ∈ x.accessed write, z.covers d = true) ∧ (∀ w, y = .one w → x = .one w) := by
  induction n generalizing ss y with
  | zero => exact ⟨y, sel, hit, fun _ e => e⟩
  | succ n ih =>
    have h := alike n (Nat.lt_succ_self n)
    have back : ∃ x, ss.foldl (ovStep tc val (stores n)) start = some x ∧
        (∃ z ∈ x.accessed write, z.covers d = true) ∧ (∀ w, y = .one w → x = .one w) := by
      by_cases touched : ∃ z, touch n z ∧ z.covers d = true
      · refine ⟨y, ?_, hit, fun _ e => e⟩
        apply Classical.byContradiction
        intro diff
        obtain ⟨k, step, w, here, now, old, cause⟩ := h.changed sel (no_cross nf h.plain sel (over_accessed hit)) diff
        have lt := (List.getElem?_eq_some_iff.mp here).1
        have cov : w.covers d = true := by
          have tail := sel
          rw [← List.take_append_drop k ss, List.foldl_append, now] at tail
          obtain ⟨q, hq, under⟩ := over_start nf (fun m => h.plain (List.mem_of_mem_drop m)) tail (over_accessed hit)
          obtain rfl := List.mem_singleton.mp (show q ∈ [w] from hq)
          exact under
        have wh : ∃ z ∈ (Sel.one w).accessed write, z.covers d = true :=
          ⟨w, by cases write <;> exact List.mem_singleton.mpr rfl, cov⟩
        obtain ⟨x, first, _, same⟩ := ih (ss := ss.take k)
          (fun i hi => (alike i (by omega)).take k) (by
            intro i hi got j b q hj
            have small : j < k := by
              have := (List.getElem?_eq_some_iff.mp hj).1
              rw [List.length_take] at this
              omega
            rw [List.getElem?_take_of_lt small] at hj
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt small)]
            exact stable i (by omega) got j b q hj)
          (before_last h.part lt) old wh
        obtain rfl := same w rfl
        obtain ⟨spared, len⟩ := stable n (Nat.lt_succ_self n) touched k step w here cov first old now
        rcases cause with base | ⟨part, changed⟩
        · exact spared base
        · exact changed (len part)
      · have clear : ∀ z, touch n z → z.covers d = false :=
          fun z hz => Bool.eq_false_iff.mpr fun e => touched ⟨z, hz, e⟩
        cases start with
        | none =>
          rw [walk_sees.foldl_none] at sel
          cases sel
        | some a =>
          have got := walk_sees nf clear ss a a y h.plain h.part (sees_refl a) sel h.alike hit
          rwa [wide] at got
    obtain ⟨x, prev, hx, keep⟩ := back
    obtain ⟨z, first, hz, keeps⟩ := ih (fun i hi => alike i (by omega))
      (fun i hi => stable i (by omega)) wide prev hx
    exact ⟨z, first, hz, fun w hw => keeps w (keep w hw)⟩

/-- A cover of a place in a store is one in an earlier store, where the storage
the path steps through selects alike there and nothing touched since covers the
place. The cuts may be read in the later store as written. -/
theorem covers_back (nf : d.root.isFrozen = false) {Tch : Place → Prop} {targets : Nat × String → Option Sel} (during : Bool)
    (cutE : ∀ m, ∃ k, o.resolve ⟨.refParam x, es.take m⟩ = some (.path ⟨.refParam x, ts.take k⟩))
    (root : rootSel E a (.refParam x) = rootSel S a (.refParam x))
    (alike : StepsAlike o.tc val E S Tch (rootSel S a (.refParam x)) ts) (nt : ∀ z, Tch z → z.covers d = false)
    (h : ∀ n ≤ es.length, ∃ l ∈ o.reached write ⟨.refParam x, es.take n⟩,
      Hit o.tc val S a targets write d (if during then l.duringCall else l)) :
    o.CoversDuring val E a targets write ⟨.refParam x, es⟩ d := by
  intro n le
  obtain ⟨l, mem, y, sel, hit⟩ := h n le
  obtain ⟨k, res⟩ := cutE n
  exact reached_back nf res ⟨root, alike.take k, fun _ _ _ _ e => nomatch e⟩ nt mem during sel hit

end

end CallProof
end Kernel
