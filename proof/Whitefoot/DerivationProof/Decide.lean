module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationProof.DomainValues
public import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1 step 4 and of the basis

The proof of `DerDecisionSound`, that the decision refutes no completed
problem a valuation makes true where the theory step is sound, and of
`DerBasisWithinDerivation`, from `DerContradictionMonotone`,
`DerTheorySetMonotone` and `DerSolveExact`, that what the basis decides the
derivation proves.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The decision keeps one invariant: a valuation that makes the completed
problem true makes every literal of the set true. One of the cases a source
leaves holds (`left_sound`): a premise or its negation, the conclusion of an
instance whose premises hold, a case of a definition, of a join's choice or
of an item, none of which the theory step or a trial at a lower level refutes.
So a source that leaves one case adds what holds, none leaves no case, and no
level refutes the set (`refutes_sound`). The cases of each item cover every
valuation, an exclusion's gaps by the first member of its set above the
value, sorted or not (`gaps_cover`).

The basis's literals are, with the combinations left out, the completed
problem's, and its reads the first of that problem's (`complete_grows`). A
set the decision settles without refuting is settled (`Settled`). Where the
basis finds each way the obligation's negation holds contradictory, the one
literal that negation is, or the definition of the truth value it is, would
leave no case at such a set, so there is none (`refuted_of_basis`). A literal
the basis finds contradictory by its members is so by the theory step at that
set (`dead_sides`): every case of its definition but one is refuted, each by a
trial at the level below, so the set holds the case left, that its truth value
holds the other variant.
-/

@[expose] public section


namespace Kernel.Der.Decide

open NamesProof

/-! ## Lists -/

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc x, P acc → P (f acc x)) :
    ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc)
  | [], _, h => h
  | x :: l, acc, h => foldl_inv P f hf l (f acc x) (hf acc x h)

theorem foldl_inv_eq {α β : Type} (P : β → Prop) {f : β → α → β} {l : List α} {acc res : β}
    (heq : l.foldl f acc = res) (h0 : P acc) (hf : ∀ a x, P a → P (f a x)) : P res := by
  rw [← heq]
  exact foldl_inv P f hf l acc h0

theorem all_false_of {α : Type} {l : List α} {p : α → Bool} {x : α} (hx : x ∈ l)
    (hp : p x = false) : l.all p = false :=
  List.all_eq_false.2 ⟨x, hx, by rw [hp]; exact Bool.false_ne_true⟩

/-- What `below` gives is its first argument. -/
theorem below_val {α : Type} {f : α → Nat} {a b : α} {x : {x : α // f x < f b}}
    (h : below f a b = some x) : x.1 = a := by
  unfold below at h
  by_cases hf : f a < f b
  · rw [dite_eq_left hf] at h
    cases h
    rfl
  · rw [dite_eq_right hf] at h
    cases h

theorem firstOf_some {α β : Type} {f : α → β} {p : β → Bool} {b : β} :
    ∀ {l : List α}, firstOf f p l = some b → ∃ a ∈ l, f a = b ∧ p b = true
  | [], h => by simp [firstOf] at h
  | x :: l, h => by
    unfold firstOf at h
    split at h
    · rename_i hp
      cases h
      exact ⟨x, List.mem_cons_self, rfl, hp⟩
    · obtain ⟨a, ha, h1⟩ := firstOf_some h
      exact ⟨a, List.mem_cons_of_mem _ ha, h1⟩

theorem firstOf_none {α β : Type} {f : α → β} {p : β → Bool} :
    ∀ {l : List α}, firstOf f p l = none → ∀ a ∈ l, p (f a) = false
  | [], _, _, ha => absurd ha List.not_mem_nil
  | x :: l, h, a, ha => by
    unfold firstOf at h
    split at h
    · cases h
    · rename_i hp
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Bool.eq_false_iff.2 hp
      · exact firstOf_none h a ha

theorem mem_rotate {α : Type} (k : Nat) (l : List α) (a : α) : a ∈ rotate k l ↔ a ∈ l := by
  unfold rotate
  rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

theorem sub_append {α : Type} {a b c : List α} (h : ∀ x ∈ a, x ∈ c) (h' : ∀ x ∈ b, x ∈ c) :
    ∀ x ∈ a ++ b, x ∈ c :=
  fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

/-- A stricter predicate that leaves out one element of the list keeps fewer. -/
theorem filter_lt {α : Type} {p q : α → Bool} (hpq : ∀ x, q x = true → p x = true) :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → q x = false → (l.filter q).length < (l.filter p).length
  | y :: l, x, hx, hp, hq => by
    have hle : ∀ l : List α, (l.filter q).length ≤ (l.filter p).length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons z l ih =>
        by_cases h1 : q z = true
        · rw [List.filter_cons_of_pos h1, List.filter_cons_of_pos (hpq z h1), List.length_cons,
            List.length_cons]
          omega
        · rw [List.filter_cons_of_neg h1]
          by_cases h2 : p z = true
          · rw [List.filter_cons_of_pos h2, List.length_cons]
            omega
          · rw [List.filter_cons_of_neg h2]
            exact ih
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.filter_cons_of_neg (by rw [hq]; exact Bool.false_ne_true), List.filter_cons_of_pos hp,
        List.length_cons]
      have := hle l
      omega
    · have ih := filter_lt hpq hx hp hq
      by_cases h1 : q y = true
      · rw [List.filter_cons_of_pos h1, List.filter_cons_of_pos (hpq y h1), List.length_cons,
          List.length_cons]
        omega
      · rw [List.filter_cons_of_neg h1]
        by_cases h2 : p y = true
        · rw [List.filter_cons_of_pos h2, List.length_cons]
          omega
        · rw [List.filter_cons_of_neg h2]
          exact ih

/-! ## One step of settling -/

theorem close_eq (c : Ctx) (t : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    c.close t lower ls =
      if c.clash ls = true then none
      else
        match c.next t lower ls with
        | none => some ls
        | some [] => none
        | some (w :: _) =>
          if _h : c.room (ls ++ w) < c.room ls then c.close t lower (ls ++ w) else some ls := by
  rw [Ctx.close]
  rcases c.clash ls with _ | _
  · rcases c.next t lower ls with _ | ⟨_ | ⟨w, rest⟩⟩ <;> rfl
  · rfl

/-- What settling a set does: it refutes the set, by the theory step or a
source that leaves no case, stops where no source changes it, or goes on with
the one case a source leaves. -/
theorem close_step (c : Ctx) (t : Bool) (lower : List Lit → Bool) (ls : List Lit) :
    (c.clash ls = true ∧ c.close t lower ls = none) ∨
      (c.clash ls = false ∧
        ((c.next t lower ls = none ∧ c.close t lower ls = some ls) ∨
          (c.next t lower ls = some [] ∧ c.close t lower ls = none) ∨
          (∃ w rest, c.next t lower ls = some (w :: rest) ∧ c.room (ls ++ w) < c.room ls ∧
            c.close t lower ls = c.close t lower (ls ++ w)) ∨
          (∃ w rest, c.next t lower ls = some (w :: rest) ∧ ¬ c.room (ls ++ w) < c.room ls ∧
            c.close t lower ls = some ls))) := by
  have e := close_eq c t lower ls
  by_cases h : c.clash ls = true
  · rw [ite_eq_left h] at e
    exact Or.inl ⟨h, e⟩
  · rw [ite_eq_right h] at e
    refine Or.inr ⟨Bool.eq_false_iff.2 h, ?_⟩
    rcases hn : c.next t lower ls with _ | ⟨_ | ⟨w, rest⟩⟩
    · rw [hn] at e
      exact Or.inl ⟨rfl, e⟩
    · rw [hn] at e
      exact Or.inr (Or.inl ⟨rfl, e⟩)
    · rw [hn] at e
      dsimp only at e
      by_cases hr : c.room (ls ++ w) < c.room ls
      · rw [dite_eq_left hr] at e
        exact Or.inr (Or.inr (Or.inl ⟨w, rest, rfl, hr, e⟩))
      · rw [dite_eq_right hr] at e
        exact Or.inr (Or.inr (Or.inr ⟨w, rest, rfl, hr, e⟩))

theorem next_some {c : Ctx} {t : Bool} {lower : List Lit → Bool} {ls : List Lit}
    {left : List (List Lit)} (h : c.next t lower ls = some left) :
    ∃ src ∈ c.sources t ls, c.left lower ls src = left ∧ c.changes ls left = true := by
  obtain ⟨src, hs, h1, h2⟩ := firstOf_some h
  exact ⟨src, (mem_rotate _ _ _).1 hs, h1, h2⟩

theorem next_none {c : Ctx} {t : Bool} {lower : List Lit → Bool} {ls : List Lit}
    (h : c.next t lower ls = none) :
    ∀ src ∈ c.sources t ls, c.changes ls (c.left lower ls src) = false :=
  fun src hs => firstOf_none h src ((mem_rotate _ _ _).2 hs)

/-- A source's cases change a set where it leaves one, whose literals are of
the universe and one of which the set does not hold, or none. -/
theorem changes_true {c : Ctx} {ls : List Lit} {left : List (List Lit)}
    (h : c.changes ls left = true) :
    left = [] ∨ ∃ w, left = [w] ∧ (∀ l ∈ w, l ∈ c.gains) ∧ ∃ l ∈ w, l ∉ ls := by
  rcases left with _ | ⟨w, _ | ⟨v, rest⟩⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨w, rfl, ?_⟩
    have h' : (w.all (fun l => c.gains.contains l) && !w.all (fun l => ls.contains l)) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h'
    refine ⟨fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 h1 l hl), ?_⟩
    apply Classical.byContradiction
    intro hno
    have h3 : w.all (fun l => ls.contains l) = true := List.all_eq_true.2 (fun l hl => by
      refine List.contains_iff_mem.2 (Classical.byContradiction fun hl' => hno ⟨l, hl, hl'⟩))
    rw [h3] at h2
    cases h2
  · exact absurd (show false = true from h) (by decide)

theorem room_lt {c : Ctx} {ls w : List Lit} (hu : ∀ l ∈ w, l ∈ c.gains) (hw : ∃ l ∈ w, l ∉ ls) :
    c.room (ls ++ w) < c.room ls := by
  obtain ⟨l, hl, hn⟩ := hw
  unfold Ctx.room
  refine filter_lt (p := fun l => !ls.contains l) (q := fun l => !(ls ++ w).contains l) ?_ (hu l hl) ?_ ?_
  · intro x hx
    have h1 : (ls ++ w).contains x = false := by simpa using hx
    have h2 : ls.contains x = false := by
      refine Bool.eq_false_iff.2 (fun h3 => ?_)
      rw [List.contains_iff_mem.2 (List.mem_append_left w (List.contains_iff_mem.1 h3))] at h1
      cases h1
    show (!ls.contains x) = true
    rw [h2]
    rfl
  · have h2 : ls.contains l = false :=
      Bool.eq_false_iff.2 (fun h3 => hn (List.contains_iff_mem.1 h3))
    show (!ls.contains l) = true
    rw [h2]
    rfl
  · show (!(ls ++ w).contains l) = false
    rw [List.contains_iff_mem.2 (List.mem_append_right ls hl)]
    rfl

/-- Nothing adds a literal to the set, and the theory step does not find it
contradictory. -/
structure Settled (c : Ctx) (t : Bool) (lower : List Lit → Bool) (ls : List Lit) : Prop where
  clash : c.clash ls = false
  still : ∀ src ∈ c.sources t ls, c.changes ls (c.left lower ls src) = false

/-- Settling that does not refute a set ends in a settled one that holds its
literals. -/
theorem close_settled {c : Ctx} {t : Bool} {lower : List Lit → Bool} :
    ∀ (n : Nat) (ls : List Lit), c.room ls < n → ∀ N, c.close t lower ls = some N →
      (∀ l ∈ ls, l ∈ N) ∧ Settled c t lower N
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, ls, hn, N, h => by
    rcases close_step c t lower ls with ⟨_, e⟩ | ⟨hc, ⟨hx, e⟩ | ⟨_, e⟩ | ⟨w, rest, _, hr, e⟩ | ⟨w, rest, hx, hr, _⟩⟩
    · rw [e] at h
      cases h
    · rw [e] at h
      cases h
      exact ⟨fun _ hl => hl, hc, next_none hx⟩
    · rw [e] at h
      cases h
    · rw [e] at h
      obtain ⟨h1, h2⟩ := close_settled n (ls ++ w) (by omega) N h
      exact ⟨fun l hl => h1 l (List.mem_append_left _ hl), h2⟩
    · obtain ⟨_, _, _, hch⟩ := next_some hx
      rcases changes_true hch with h1 | ⟨v, h1, h2, h3⟩
      · cases h1
      · cases h1
        exact absurd (room_lt h2 h3) hr

/-- A source leaves a settled set two cases or more, or one the set holds. -/
theorem Settled.keeps {c : Ctx} {t : Bool} {lower : List Lit → Bool} {ls : List Lit}
    (h : Settled c t lower ls) {src : Source} (hs : src ∈ c.sources t ls) :
    c.left lower ls src ≠ [] ∧
      ∀ w, c.left lower ls src = [w] → (∀ l ∈ w, l ∈ c.gains) → ∀ l ∈ w, l ∈ ls := by
  have h1 := h.still src hs
  constructor
  · intro h2
    rw [h2] at h1
    exact absurd (show true = false from h1) (by decide)
  · intro w h2 hu l hl
    apply Classical.byContradiction
    intro hn
    rw [h2] at h1
    have h3 : (w.all (fun l => c.gains.contains l) && !w.all (fun l => ls.contains l)) = false := h1
    rw [List.all_eq_true.2 (fun l hl => List.contains_iff_mem.2 (hu l hl)), Bool.true_and,
      Bool.not_eq_false'] at h3
    exact hn (List.contains_iff_mem.1 (List.all_eq_true.1 h3 l hl))

/-- A set the theory step finds contradictory is refuted at every level. -/
theorem close_of_clash {c : Ctx} {t : Bool} {lower : List Lit → Bool} {ls : List Lit}
    (h : c.clash ls = true) : c.close t lower ls = none := by
  rw [close_eq, ite_eq_left h]

theorem refutes_of_clash {c : Ctx} {ls : List Lit} (h : c.clash ls = true) :
    ∀ n, c.refutes n ls = true
  | 0 => by
    show (c.close false (fun _ => false) ls).isNone = true
    rw [close_of_clash h]
    rfl
  | n + 1 => by
    show (c.close true (c.refutes n) ls).isNone = true
    rw [close_of_clash h]
    rfl

/-! ## The invariant of the decision -/

/-- `I` makes what the decision reads of the completed problem true: its
reads are the contents of their versions, its bounds hold, its facts and
instances hold where their conditions and premises do, and some case of each definition and
join choice holds. -/
structure CtxSat (c : Ctx) (I : Interp) : Prop where
  reads : ReadsCoherent I c.reads
  bounds : ∀ l ∈ c.bounds, l.holds I
  facts : ∀ i ∈ c.facts, Imp I i
  insts : ∀ i ∈ c.insts, Imp I i
  defs : ∀ d ∈ c.defs, Has I d
  choices : ∀ ch ∈ c.choices, Has I ch.cases

theorem all_append {I : Interp} {ls w : List Lit} (h : ∀ l ∈ ls, l.holds I) (h' : ∀ l ∈ w, l.holds I) :
    ∀ l ∈ ls ++ w, l.holds I :=
  fun l hl => (List.mem_append.1 hl).elim (h l) (h' l)

/-- Where the theory step is sound, it finds no set of true literals
contradictory with the bounds. -/
theorem clash_false (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {ls : List Lit} (hls : ∀ l ∈ ls, l.holds I) : c.clash ls = false := by
  cases h : c.clash ls with
  | false => rfl
  | true => exact (hT c.strat.theory c.reads (c.bounds ++ ls) I h hc.reads (all_append hc.bounds hls)).elim

theorem contra_false (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {ls w : List Lit} (hls : ∀ l ∈ ls, l.holds I) (hw : ∀ l ∈ w, l.holds I) : c.contra ls w = false := by
  unfold Ctx.contra
  exact clash_false hT hc (all_append hls hw)

/-- Some case of a premise that does not hold holds. -/
theorem failing_cover {I : Interp} {l : Lit} (h : ¬ l.holds I) : Has I (failing l) := by
  cases l with
  | eq e => exact sides_cover (l := .ne e) h
  | excl e s =>
    have h' : e.eval I.val ∈ s := Classical.not_not.1 h
    refine ⟨_, List.mem_map.2 ⟨_, h', rfl⟩, fun m hm => ?_⟩
    rw [List.mem_singleton] at hm
    subst hm
    show (e - Affine.ofConst (e.eval I.val)).eval I.val = 0
    rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst]
    omega
  | _ =>
    refine ⟨_, List.mem_singleton.2 rfl, fun m hm => ?_⟩
    rw [List.mem_singleton.1 hm]
    exact (Lit.holds_neg I _).2 h

/-- What true literals entail holds. -/
theorem entails_holds (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {ls : List Lit} (hls : ∀ l ∈ ls, l.holds I) {l : Lit} (he : c.entails ls l = true) :
    l.holds I := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨w, hw, hh⟩ := failing_cover hn
  have h1 := List.all_eq_true.1 he w hw
  rw [contra_false hT hc hls hh] at h1
  cases h1

/-! ## The cases of an item cover every valuation -/

/-- The last member of `x :: t`. -/
def lastOf (x : Int) : List Int → Int
  | [] => x
  | y :: t => lastOf y t

theorem lastOf_mem : ∀ (x : Int) (t : List Int), lastOf x t ∈ x :: t
  | _, [] => List.mem_cons_self
  | _, y :: t => List.mem_cons_of_mem _ (lastOf_mem y t)

theorem getLast?_getD (x : Int) : ∀ (t : List Int), t.getLast?.getD x = lastOf x t
  | [] => rfl
  | y :: t => by
    rw [List.getLast?_cons]
    exact getLast?_getD y t

/-- A value above the first member of a list and below its last lies
strictly between two adjacent members, where it is no member. -/
theorem cross (v : Int) : ∀ (x : Int) (t : List Int), x < v → v ∉ t → v < lastOf x t →
    ∃ a b, (a, b) ∈ (x :: t).zip t ∧ a < v ∧ v < b
  | x, [], hx, _, hl => absurd hl (by show ¬ v < x; omega)
  | x, y :: t, hx, hv, hl => by
    rw [List.zip_cons_cons]
    by_cases hy : v < y
    · exact ⟨x, y, List.mem_cons_self, hx, hy⟩
    · have hyv : y ≠ v := fun h => hv (by rw [h]; exact List.mem_cons_self)
      obtain ⟨a, b, hab, ha, hb⟩ :=
        cross v y t (by omega) (fun h => hv (List.mem_cons_of_mem y h)) hl
      exact ⟨a, b, List.mem_cons_of_mem _ hab, ha, hb⟩

/-- The gap between two adjacent members of an exclusion's set. -/
def gapOf (e : Affine) (ab : Int × Int) : Option (List Lit) :=
  if ab.2 - ab.1 ≥ 2 then
    some [Lit.le (Affine.ofConst ab.1 - e + 1), Lit.le (e - Affine.ofConst ab.2 + 1)]
  else none

theorem gapOf_some (e : Affine) {a b : Int} (h : b - a ≥ 2) :
    gapOf e (a, b) = some [Lit.le (Affine.ofConst a - e + 1), Lit.le (e - Affine.ofConst b + 1)] := by
  unfold gapOf
  exact ite_eq_left h

theorem gaps_cons (e : Affine) (s0 : Int) (t : List Int) :
    gaps e (s0 :: t) = [[Lit.le (e - Affine.ofConst s0 + 1)]] ++
      ((s0 :: t).zip t).filterMap (gapOf e) ++
      [[Lit.le (Affine.ofConst ((s0 :: t).getLast?.getD s0) - e + 1)]] := rfl

/-- The gaps of an exclusion cover every value outside its set, whether the
set is sorted or not: below its first member, above its last, or between
the two adjacent members that the first member above the value and the one
before it are. -/
theorem gaps_cover (I : Interp) (e : Affine) (s : List Int) (hv : e.eval I.val ∉ s) :
    ∃ cs ∈ gaps e s, ∀ l ∈ cs, l.holds I := by
  cases s with
  | nil => exact ⟨[], List.mem_singleton.2 rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons s0 t =>
    rw [gaps_cons, getLast?_getD, show lastOf s0 (s0 :: t) = lastOf s0 t from rfl]
    have hne0 : e.eval I.val ≠ s0 := fun h => hv (by rw [h]; exact List.mem_cons_self)
    by_cases h1 : e.eval I.val < s0
    · refine ⟨[Lit.le (e - Affine.ofConst s0 + 1)],
        List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_singleton.2 rfl)))), ?_⟩
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      show (e - Affine.ofConst s0 + 1).eval I.val ≤ 0
      simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
        Affine.eval_sub, Affine.eval_ofConst]
      omega
    · by_cases h2 : lastOf s0 t < e.eval I.val
      · refine ⟨[Lit.le (Affine.ofConst (lastOf s0 t) - e + 1)],
          List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)), ?_⟩
        intro l hl
        rw [List.mem_singleton] at hl
        subst hl
        show (Affine.ofConst (lastOf s0 t) - e + 1).eval I.val ≤ 0
        simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
          Affine.eval_sub, Affine.eval_ofConst]
        omega
      · have hneL : e.eval I.val ≠ lastOf s0 t :=
          fun h => hv (by rw [h]; exact lastOf_mem s0 t)
        have hnt : e.eval I.val ∉ t := fun h => hv (List.mem_cons_of_mem s0 h)
        obtain ⟨a, b, hab, ha, hb⟩ := cross (e.eval I.val) s0 t (by omega) hnt (by omega)
        refine ⟨[Lit.le (Affine.ofConst a - e + 1), Lit.le (e - Affine.ofConst b + 1)],
          List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
            (List.mem_filterMap.2 ⟨(a, b), hab, gapOf_some e (by omega)⟩)))), ?_⟩
        intro l hl
        rcases List.mem_cons.1 hl with hl | hl
        · subst hl
          show (Affine.ofConst a - e + 1).eval I.val ≤ 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
            Affine.eval_sub, Affine.eval_ofConst]
          omega
        · rw [List.mem_singleton] at hl
          subst hl
          show (e - Affine.ofConst b + 1).eval I.val ≤ 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add,
            Affine.eval_sub, Affine.eval_ofConst]
          omega

theorem implCases_cover {I : Interp} {i : Impl} (h : (∀ q ∈ i.prem, q.holds I) → i.concl.holds I) :
    Has I (implCases i) := by
  unfold implCases
  by_cases hp : ∀ q ∈ i.prem, q.holds I
  · refine ⟨_, List.mem_cons_self, all_append hp (fun l hl => ?_)⟩
    rw [List.mem_singleton.1 hl]
    exact h hp
  · have hex : ∃ q ∈ i.prem, ¬ q.holds I := by
      apply Classical.byContradiction
      intro hno
      exact hp (fun q hq => Classical.byContradiction fun h1 => hno ⟨q, hq, h1⟩)
    obtain ⟨q, hq, h1⟩ := hex
    obtain ⟨w, hw, hh⟩ := failing_cover h1
    exact ⟨w, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, hw⟩), hh⟩

theorem pairCases_cover (I : Interp) (pr : Read × Read) : Has I (pairCases pr) := by
  unfold pairCases
  generalize subDiffs pr.1 pr.2 = ds
  by_cases hall : ∀ d ∈ ds, d.eval I.val = 0
  · refine ⟨ds.map Lit.eq, List.mem_cons_self, ?_⟩
    intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
    exact hall d hd
  · have hex : ∃ d ∈ ds, d.eval I.val ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      exact hall (fun d hd => Classical.byContradiction fun hd0 => hno ⟨d, hd, hd0⟩)
    obtain ⟨d, hd, hd0⟩ := hex
    refine ⟨[Lit.ne d], List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hd, rfl⟩), ?_⟩
    intro l hl
    rw [List.mem_singleton.1 hl]
    exact hd0

theorem litCases_cover {I : Interp} {l : Lit} (h : l.holds I) {cs : List (List Lit)}
    (hc : litCases l = some cs) : Has I cs := by
  cases l with
  | excl e s =>
    rw [← Option.some.inj (show some (gaps e s) = some cs from hc)]
    exact gaps_cover I e s h
  | inSet e s =>
    rw [← Option.some.inj (show some (failing (.excl e s)) = some cs from hc)]
    exact failing_cover (l := .excl e s) (fun h1 => h1 h)
  | ne e =>
    rw [← Option.some.inj (show some (sides (.ne e)) = some cs from hc)]
    exact sides_cover h
  | _ => simp [litCases] at hc

/-! ## The decision refutes no set made true -/

/-- What makes a source leave a case that holds. -/
def SrcTrue (I : Interp) : Source → Prop
  | .prem _ => True
  | .fact i => Imp I i
  | .concl l => l.holds I
  | .cases cs => Has I cs
  | .trial cs => Has I cs

/-- An instance that takes part holds where its premises do. -/
theorem live_imp (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) {ls : List Lit}
    (hls : ∀ l ∈ ls, l.holds I) {i : Impl} (hi : i ∈ c.live ls) (h : ∀ q ∈ i.prem, q.holds I) :
    i.concl.holds I := by
  unfold Ctx.live at hi
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  exact hc.insts i h1
    (all_append (fun q hq => entails_holds hT hc hls (List.all_eq_true.1 h2 q hq)) h)

theorem items_cover (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) {ls : List Lit}
    (hls : ∀ l ∈ ls, l.holds I) : ∀ cs ∈ c.items ls, Has I cs := by
  intro cs h
  unfold Ctx.items at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        exact implCases_cover (live_imp hT hc hls hi)
      · exact hc.defs cs h
    · obtain ⟨pr, _, rfl⟩ := List.mem_map.1 h
      exact pairCases_cover I pr
  · obtain ⟨l, hl, hcs⟩ := List.mem_filterMap.1 h
    exact litCases_cover (hls l hl) hcs

theorem sources_true (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) {ls : List Lit}
    (hls : ∀ l ∈ ls, l.holds I) (t : Bool) : ∀ src ∈ c.sources t ls, SrcTrue I src := by
  intro src h
  unfold Ctx.sources at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · obtain ⟨i, _, h1⟩ := List.mem_flatMap.1 h
            obtain ⟨q, _, rfl⟩ := List.mem_map.1 h1
            trivial
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
            obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
            exact live_imp hT hc hls h1
              (fun q hq => hls q (List.contains_iff_mem.1 (List.all_eq_true.1 h2 q hq)))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
          exact hc.facts i hi
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
        exact hc.defs d hd
    · obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 h
      exact hc.choices ch (List.mem_filter.1 hch).1
  · cases t with
    | false => exact absurd h List.not_mem_nil
    | true =>
      obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 h
      exact items_cover hT hc hls cs hcs

/-- A source leaves a case that holds. -/
theorem left_sound (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I)
    {lower : List Lit → Bool} (hlow : ∀ m, (∀ l ∈ m, Lit.holds I l) → lower m = false)
    {ls : List Lit} (hls : ∀ l ∈ ls, l.holds I) : ∀ src, SrcTrue I src → Has I (c.left lower ls src) := by
  have hone : ∀ {l : Lit}, l.holds I → ∀ m ∈ [l], m.holds I := fun h m hm => by
    rw [List.mem_singleton.1 hm]
    exact h
  intro src hs
  cases src with
  | prem q =>
    show Has I ((if c.contra ls [q] = true then [] else [[q]]) ++
      (if c.entails ls q = true then [] else [[q.neg]]))
    by_cases hq : q.holds I
    · have h1 := contra_false hT hc hls (hone hq)
      rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true)]
      exact ⟨[q], List.mem_append_left _ (List.mem_singleton.2 rfl), hone hq⟩
    · rw [ite_eq_right (e := [[q.neg]]) (fun h => hq (entails_holds hT hc hls h))]
      exact ⟨[q.neg], List.mem_append_right _ (List.mem_singleton.2 rfl),
        hone ((Lit.holds_neg I q).2 hq)⟩
  | fact i =>
    show Has I ([i.concl] :: (if (i.cond ++ i.prem).all (c.entails ls) = true then [] else [[]]))
    by_cases hp : (i.cond ++ i.prem).all (c.entails ls) = true
    · exact ⟨_, List.mem_cons_self,
        hone (hs (fun q hq => entails_holds hT hc hls (List.all_eq_true.1 hp q hq)))⟩
    · rw [ite_eq_right hp]
      exact ⟨[], List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), fun _ h => absurd h List.not_mem_nil⟩
  | concl l => exact ⟨[l], List.mem_singleton.2 rfl, hone hs⟩
  | cases cs =>
    obtain ⟨w, hw, hh⟩ := hs
    refine ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, hh⟩
    show (!c.contra ls w) = true
    rw [contra_false hT hc hls hh]
    rfl
  | trial cs =>
    obtain ⟨w, hw, hh⟩ := hs
    refine ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, hh⟩
    show (!lower (ls ++ w)) = true
    rw [hlow _ (all_append hls hh)]
    rfl

theorem close_sound (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) (t : Bool)
    {lower : List Lit → Bool} (hlow : ∀ m, (∀ l ∈ m, Lit.holds I l) → lower m = false) :
    ∀ (n : Nat) (ls : List Lit), c.room ls < n → (∀ l ∈ ls, l.holds I) → c.close t lower ls ≠ none
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, ls, hn, hls => by
    have hstep : ∀ left, c.next t lower ls = some left → Has I left := by
      intro left h
      obtain ⟨src, hs, h1, _⟩ := next_some h
      rw [← h1]
      exact left_sound hT hc hlow hls src (sources_true hT hc hls t src hs)
    rcases close_step c t lower ls with ⟨h1, _⟩ | ⟨_, ⟨_, e⟩ | ⟨hx, _⟩ | ⟨w, rest, hx, hr, e⟩ | ⟨w, rest, _, _, e⟩⟩
    · rw [clash_false hT hc hls] at h1
      cases h1
    · rw [e]
      exact fun h => by cases h
    · obtain ⟨w, hw, _⟩ := hstep _ hx
      exact absurd hw List.not_mem_nil
    · rw [e]
      obtain ⟨v, hv, hvh⟩ := hstep _ hx
      obtain ⟨_, _, _, hch⟩ := next_some hx
      rcases changes_true hch with h1 | ⟨x, h1, _, _⟩
      · cases h1
      · cases h1
        rw [List.mem_singleton] at hv
        subst hv
        exact close_sound hT hc t hlow n _ (by omega) (all_append hls hvh)
    · rw [e]
      exact fun h => by cases h

/-- No level refutes a set of literals made true. -/
theorem refutes_sound (hT : DerTheorySound) {c : Ctx} {I : Interp} (hc : CtxSat c I) :
    ∀ (n : Nat) (ls : List Lit), (∀ l ∈ ls, l.holds I) → c.refutes n ls = false := by
  have hnone : ∀ {o : Option (List Lit)}, o ≠ none → o.isNone = false := by
    intro o h
    cases o with
    | none => exact absurd rfl h
    | some _ => rfl
  intro n
  induction n with
  | zero =>
    exact fun ls h => hnone (close_sound hT hc false (fun _ _ => rfl) (c.room ls + 1) ls (by omega) h)
  | succ n ih =>
    exact fun ls h => hnone (close_sound hT hc true ih (c.room ls + 1) ls (by omega) h)

/-! ## Steps 1 and 2 keep the basis's literals and reads -/

/-- `st` keeps `base`'s literals and bounds and extends its reads. -/
structure Grows (base st : St) : Prop where
  reads : ∃ rs, st.reads = base.reads ++ rs
  lits : st.lits = base.lits
  bounds : st.bounds = base.bounds

theorem grows_refl (st : St) : Grows st st := ⟨⟨[], (List.append_nil _).symm⟩, rfl, rfl⟩

theorem grows_of_eq {base st st' : St} (h : Grows base st) (h1 : st'.reads = st.reads)
    (h2 : st'.lits = st.lits) (h3 : st'.bounds = st.bounds) : Grows base st' := by
  obtain ⟨⟨rs, hrs⟩, hl, hb⟩ := h
  exact ⟨⟨rs, h1.trans hrs⟩, h2.trans hl, h3.trans hb⟩

/-- A state built with the reads, literals and bounds of `s` grows from what
`s` grows from. -/
theorem grows_mk {base s : St} (h : Grows base s) (next : Atom) (facts insts : List Impl)
    (defs : List Def) (choices : List Choice) (seen : List Atom)
    (formed : List (Nat × List Affine)) (below : List (Nat × Impl × List Step)) :
    Grows base ⟨s.reads, next, s.lits, s.bounds, facts, insts, defs, choices, seen, formed, below⟩ :=
  grows_of_eq h rfl rfl rfl

theorem register_grows {base st : St} (h : Grows base st) (ver : Nat) (path : List Step) :
    Grows base (st.register ver path).2 := by
  unfold St.register
  split
  · exact h
  · obtain ⟨⟨rs, hrs⟩, hl, hb⟩ := h
    refine ⟨⟨rs ++ [⟨st.next, ver, path⟩], ?_⟩, hl, hb⟩
    show st.reads ++ [⟨st.next, ver, path⟩] = base.reads ++ (rs ++ [⟨st.next, ver, path⟩])
    rw [hrs, List.append_assoc]

theorem atValue_grows {base st : St} (h : Grows base st) (r : Read) (place : List Step)
    (w : WVal) : Grows base (atValue st r place w).2 := by
  unfold atValue
  split
  · exact h
  · cases w with
    | atom x =>
      try dsimp only
      split
      · exact h
      · exact h
    | read v' p' =>
      exact grows_of_eq (register_grows h v' (p' ++ r.path.drop place.length)) rfl rfl rfl
    | own => exact h

theorem openMates_grows (old : Nat) (w : PutValue) {base : St} : ∀ (ms : List Read) (st : St), Grows base st →
    Grows base (openMates old w ms st).2
  | [], _, h => h
  | m :: ms, _, h => openMates_grows old w ms _ (register_grows (register_grows h old m.path) w.ver _)

theorem openRead_grows (p : Problem) (r : Read) {base st : St} (h : Grows base st) :
    Grows base (openRead p st r) := by
  unfold openRead
  cases hf : p.vers.find? (fun d => d.1 == r.ver) with
  | none => exact h
  | some d =>
    obtain ⟨n, vd⟩ := d
    cases vd with
    | write old place w =>
      try dsimp only
      split
      · exact grows_of_eq (register_grows h old r.path) rfl rfl rfl
      · rcases hav : atValue st r place w with ⟨valLits, st1⟩
        have h1 : Grows base st1 := by
          have h2 := atValue_grows h r place w
          rw [hav] at h2
          exact h2
        try dsimp only
        split
        · exact grows_of_eq h1 rfl rfl rfl
        · exact grows_of_eq (register_grows h1 old r.path) rfl rfl rfl
    | joined j vers =>
      try dsimp only
      cases hj : p.joins.find? (fun jn => jn.id == j) with
      | none => exact h
      | some jn =>
        try dsimp only
        refine grows_mk ?_ _ _ _ _ _ _ _ _
        refine foldl_inv (fun acc : List (List Lit) × St => Grows base acc.2) _ ?_ _ _ h
        intro acc i ha
        try dsimp only at ha ⊢
        cases hv : vers.getD i none with
        | none =>
          try dsimp only
          exact ha
        | some v' =>
          try dsimp only
          exact grows_of_eq (register_grows ha v' r.path) rfl rfl rfl
    | kept old changed put =>
      try dsimp only
      split
      · exact h
      · cases put with
        | none => exact grows_of_eq (register_grows h old r.path) rfl rfl rfl
        | some w => exact grows_of_eq (openMates_grows old w (st.mates r w.depth) st h) rfl rfl rfl

theorem openPass_grows (p : Problem) {base st : St} (h : Grows base st) :
    Grows base (openPass p st) := by
  unfold openPass
  try dsimp only
  refine foldl_inv (Grows base) _ ?_ _ _ ?_
  · intro st' jn h'
    refine foldl_inv (Grows base) _ ?_ _ _ h'
    intro st'' v h''
    try dsimp only
    split
    · exact h''
    · exact grows_of_eq h'' rfl rfl rfl
  · refine foldl_inv (Grows base) _ ?_ _ _ ?_
    · intro st' t h'
      try dsimp only
      split
      · exact h'
      · exact grows_of_eq h' rfl rfl rfl
    refine foldl_inv (Grows base) _ ?_ _ _ h
    intro st' r h'
    try dsimp only
    split
    · exact h'
    · exact openRead_grows p r (grows_of_eq h' rfl rfl rfl)

theorem openAll_grows (p : Problem) {base : St} :
    ∀ (n : Nat) (st : St), st.room < n → Grows base st → Grows base (openAll p st)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, st, hn, h => by
    have h' := openPass_grows p h
    unfold openAll
    try dsimp only
    split
    · rcases hb : below St.room (openPass p st) st with _ | ⟨st'', hlt⟩
      · exact h'
      · have he : st'' = openPass p st := below_val hb
        subst he
        exact openAll_grows p n _ (by omega) h'
    · exact h'

theorem openAll_grows' (p : Problem) {base st : St} (h : Grows base st) :
    Grows base (openAll p st) :=
  openAll_grows p (st.room + 1) st (by omega) h

theorem bindSchema_grows {base st : St} (h : Grows base st) (s : Schema) (ts : List Affine) :
    Grows base (bindSchema st s ts).2 := by
  unfold bindSchema
  try dsimp only
  refine foldl_inv (fun acc : List (Atom × Affine) × St => Grows base acc.2) _ ?_ _ _ h
  intro acc r ha
  try dsimp only at ha ⊢
  exact grows_of_eq (register_grows ha r.ver (r.path.map (Step.subst acc.1))) rfl rfl rfl

theorem instantiate_grows {base st : St} (h : Grows base st) (s : Schema) (ts : List Affine) :
    Grows base (instantiate st s ts).2 := by
  unfold instantiate
  exact grows_of_eq (bindSchema_grows h s ts) rfl rfl rfl

theorem instRound_grows (schemas : List Schema) (reads : List Read) (ls : List Lit)
    {base st : St} (h : Grows base st) : Grows base (instRound schemas st reads ls).1 := by
  unfold instRound
  refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ h
  intro acc ix ha
  try dsimp only at ha ⊢
  refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ ha
  intro acc' ts ha'
  try dsimp only at ha' ⊢
  split
  · exact ha'
  · exact grows_of_eq (instantiate_grows ha' ix.2 ts) rfl rfl rfl

theorem instRound_grows_eq {schemas : List Schema} {st : St} {reads : List Read}
    {ls : List Lit} {st' : St} {new : List (Nat × Impl)}
    (heq : instRound schemas st reads ls = (st', new)) {base : St} (h : Grows base st) :
    Grows base st' := by
  have h' := instRound_grows schemas reads ls h
  rw [heq] at h'
  exact h'

theorem belowStep_grows (reads : List Read) {base : St} (acc : St × List (Nat × Impl))
    (f : Nat × Impl) (h : Grows base acc.1) : Grows base (belowStep reads acc f).1 := by
  unfold belowStep
  split
  · refine foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _ ?_ _ _ h
    intro acc' q ha
    try dsimp only at ha ⊢
    split
    · exact ha
    · exact grows_of_eq (register_grows (register_grows ha _ _) _ _) rfl rfl rfl
  · exact h

theorem belowRound_grows_eq {froms : List (Nat × Impl)} {st : St} {reads : List Read}
    {st' : St} {new : List (Nat × Impl)}
    (heq : belowRound froms st reads = (st', new)) {base : St} (h : Grows base st) :
    Grows base st' := by
  have h' : Grows base (belowRound froms st reads).1 :=
    foldl_inv (fun acc : St × List (Nat × Impl) => Grows base acc.1) _
      (fun acc f ha => belowStep_grows reads acc f ha) froms _ h
  rw [heq] at h'
  exact h'

/-- Steps 1 and 2 keep the problem's literals and bounds as `St.init` gives
them and only add reads after its own. -/
theorem complete_grows (p : Problem) (u : Use) : Grows (St.init p u).1 (complete p u).1 := by
  unfold complete
  rcases hinit : St.init p u with ⟨st0, schemas⟩
  try dsimp only
  have g1 : Grows st0 (openAll p st0) := openAll_grows' p (grows_refl st0)
  rcases h2 : instRound schemas (openAll p st0) (p.storage (openAll p st0).reads) (openAll p st0).allLits
    with ⟨st2, inst1⟩
  have g2 : Grows st0 st2 := instRound_grows_eq h2 g1
  try dsimp only
  rcases h2b : belowRound (statedImpls p schemas.length ++ inst1) st2 (openAll p st0).reads
    with ⟨st2b, below1⟩
  have g2b : Grows st0 st2b := belowRound_grows_eq h2b g2
  try dsimp only
  have g3 : Grows st0 (openAll p st2b) := openAll_grows' p g2b
  rcases h4 : instRound schemas (openAll p st2b)
    (secondReads p (openAll p st2b) (implAtoms ((inst1 ++ below1).map (·.2))))
    (openAll p st2b).allLits
    with ⟨st4, inst2⟩
  have g4 : Grows st0 st4 := instRound_grows_eq h4 g3
  try dsimp only
  rcases h4b : belowRound (statedImpls p schemas.length ++ inst1 ++ inst2) st4
    (secondReads p (openAll p st2b) (implAtoms ((inst1 ++ below1).map (·.2))))
    with ⟨st4b, x⟩
  have g4b : Grows st0 st4b := belowRound_grows_eq h4b g4
  simp only [h4, h4b]
  exact openAll_grows' p g4b

/-! ## The basis within the derivation -/

/-- Equalities no valuation makes true together are contradictory. -/
theorem theory_of_eqs (hS : DerSolveExact) {ch : TheoryChoice} {reads : List Read} {ls : List Lit}
    {e d : Affine} (he : Lit.eq e ∈ ls) (hd : Lit.eq d ∈ ls)
    (h : ∀ v : Atom → Int, e.eval v = 0 → d.eval v = 0 → False) : theory ch reads ls = true := by
  cases hs : solve ch reads ls with
  | none => simp [theory, hs]
  | some sol =>
    have h1 := (hS.2.1 ch reads ls sol hs).1 (fun _ => 0)
    exact (h _ (h1 e he) (h1 d hd)).elim

/-- What the theory step finds of some literals it finds of more. -/
theorem clash_mono (hSet : DerTheorySetMonotone) {c : Ctx} {ls ls' : List Lit}
    (h : ∀ l ∈ ls, l ∈ ls') (hc : c.clash ls = true) : c.clash ls' = true := by
  unfold Ctx.clash at hc ⊢
  refine hSet _ _ _ _ _ ?_ hc
  intro l hl
  rcases List.mem_append.1 hl with h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (h l h1)

/-- A settled set holds no literal each side of which is contradictory with
it. -/
theorem settled_no_dead (hSet : DerTheorySetMonotone) {c : Ctx} {lower : List Lit → Bool}
    {N : List Lit} (hN : Settled c true lower N)
    (hlow : ∀ ls, c.clash ls = true → lower ls = true) {l : Lit} (hl : l ∈ N)
    (h : ∀ w ∈ sides l, c.clash (N ++ w) = true) : False := by
  cases l with
  | ne e =>
    have hsrc : Source.trial (sides (.ne e)) ∈ c.sources true N := by
      unfold Ctx.sources
      refine List.mem_append_right _ ?_
      show _ ∈ (c.items N).map Source.trial
      refine List.mem_map.2 ⟨_, ?_, rfl⟩
      unfold Ctx.items
      exact List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hl, rfl⟩)
    refine (hN.keeps hsrc).1 (List.filter_eq_nil_iff.2 (fun w hw => ?_))
    rw [hlow _ (h w hw)]
    exact Bool.false_ne_true
  | _ =>
    have h1 := h _ (List.mem_singleton.2 rfl)
    have h2 : c.clash N = true := by
      refine clash_mono hSet (sub_append (fun _ h => h) (fun m hm => ?_)) h1
      rw [List.mem_singleton.1 hm]
      exact hl
    rw [hN.clash] at h2
    cases h2

/-- A case one of whose literals has only contradictory sides is refuted by a
trial. -/
theorem refutes_of_dead (hSet : DerTheorySetMonotone) {c : Ctx} {N w : List Lit} {l : Lit}
    (hl : l ∈ w) (h : ∀ v ∈ sides l, c.clash (N ++ v) = true) (n : Nat) :
    c.refutes (n + 1) (N ++ w) = true := by
  show (c.close true (c.refutes n) (N ++ w)).isNone = true
  cases hcl : c.close true (c.refutes n) (N ++ w) with
  | none => rfl
  | some M =>
    exfalso
    obtain ⟨hsub, hM⟩ := close_settled _ _ (Nat.lt_succ_self _) M hcl
    refine settled_no_dead hSet hM (fun ls h1 => refutes_of_clash h1 n)
      (hsub l (List.mem_append_right _ hl)) (fun v hv => ?_)
    refine clash_mono hSet ?_ (h v hv)
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · exact List.mem_append_left _ (hsub x (List.mem_append_left _ h1))
    · exact List.mem_append_right _ h1

/-- That a truth value holds one variant is contradictory with that it holds
the other. -/
theorem truth_clash (hS : DerSolveExact) {c : Ctx} {N : List Lit} {t : Atom} (b : Bool)
    (h : truthLit t (!b) ∈ N) : ∀ w ∈ sides (truthLit t b), c.clash (N ++ w) = true := by
  intro w hw
  have hw' : w = [truthLit t b] := by
    cases b <;> exact List.mem_singleton.1 hw
  subst hw'
  unfold Ctx.clash
  cases b
  · refine theory_of_eqs hS (e := Affine.var t - Affine.ofConst 0)
      (d := Affine.var t - Affine.ofConst 1)
      (List.mem_append_right _ (List.mem_append_left _ h))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))) ?_
    intro v h1 h2
    rw [Elaborate.eval_var_sub_const] at h1 h2
    omega
  · refine theory_of_eqs hS (e := Affine.var t - Affine.ofConst 1)
      (d := Affine.var t - Affine.ofConst 0)
      (List.mem_append_right _ (List.mem_append_left _ h))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))) ?_
    intro v h1 h2
    rw [Elaborate.eval_var_sub_const] at h1 h2
    omega

/-- Where one element of a list is `e`'s and no other is `p`'s, `p` keeps none
or that one. -/
theorem filter_one {α : Type} {p e : α → Bool} {q : α} : ∀ {l : List α}, l.filter e = [q] →
    (∀ x ∈ l, e x = false → p x = false) → l.filter p = [] ∨ l.filter p = [q]
  | [], h, _ => by simp at h
  | x :: l, h, hp => by
    cases he : e x with
    | false =>
      have h1 : (x :: l).filter e = l.filter e :=
        List.filter_cons_of_neg (by rw [he]; exact Bool.false_ne_true)
      have h2 : (x :: l).filter p = l.filter p :=
        List.filter_cons_of_neg (by rw [hp x List.mem_cons_self he]; exact Bool.false_ne_true)
      rw [h1] at h
      rw [h2]
      exact filter_one h (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    | true =>
      have h0 : (x :: l).filter e = x :: l.filter e := List.filter_cons_of_pos he
      rw [h0] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have h3 : l.filter p = [] := by
        refine List.filter_eq_nil_iff.2 (fun y hy => ?_)
        have h4 : e y = false := Bool.eq_false_iff.2 (List.filter_eq_nil_iff.1 h2 y hy)
        rw [hp y (List.mem_cons_of_mem _ hy) h4]
        exact Bool.false_ne_true
      cases hx : p x with
      | false =>
        have h5 : (x :: l).filter p = l.filter p :=
          List.filter_cons_of_neg (by rw [hx]; exact Bool.false_ne_true)
        exact Or.inl (h5.trans h3)
      | true =>
        have h5 : (x :: l).filter p = x :: l.filter p := List.filter_cons_of_pos hx
        exact Or.inr (by rw [h5, h3, h1])

/-- A definition's cases are tried at every set of literals. -/
theorem trial_of_def {c : Ctx} {N : List Lit} {cs : List (List Lit)} (h : cs ∈ c.defs) :
    Source.trial cs ∈ c.sources true N := by
  unfold Ctx.sources
  refine List.mem_append_right _ ?_
  show _ ∈ (c.items N).map Source.trial
  refine List.mem_map.2 ⟨_, ?_, rfl⟩
  unfold Ctx.items
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

/-- Each side of a literal the basis finds contradictory by its members is
contradictory with a set settled where trials are made. -/
theorem dead_sides (hS : DerSolveExact) (hSet : DerTheorySetMonotone) {c : Ctx} {N : List Lit}
    (hN : Settled c true (c.refutes 1) N) {defs : List Def} (hdefs : ∀ d ∈ defs, d.cases ∈ c.defs)
    (hgains : ∀ d ∈ defs, ∀ w ∈ d.cases, ∀ l ∈ w, l ∈ c.gains) {ask : List Lit → Bool}
    (hask : ∀ w, ask w = true → c.clash (N ++ w) = true) :
    ∀ (k : Nat) (m : Lit), dead ask defs k m = true → ∀ w ∈ sides m, c.clash (N ++ w) = true
  | 0, m, h, w, hw => by
    unfold dead at h
    exact hask w (List.all_eq_true.1 h w hw)
  | k + 1, m, h, w, hw => by
    unfold dead at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact hask w (List.all_eq_true.1 h w hw)
    obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
    obtain ⟨b, _, h⟩ := List.any_eq_true.1 h
    obtain ⟨h, hall⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hm, hq⟩ := Bool.and_eq_true_iff.1 h
    have hm' : m = truthLit d.atom b := beq_iff_eq.1 hm
    have hq' := beq_iff_eq.1 hq
    subst hm'
    have hin : truthLit d.atom (!b) ∈ N := by
      have hother : ∀ v ∈ d.cases, (v == [truthLit d.atom (!b)]) = false →
          (!c.refutes 1 (N ++ v)) = false := by
        intro v hv hne
        have h1 : c.refutes 1 (N ++ v) = true := by
          rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hall v hv) with h2 | h2
          · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
            · rw [hne] at h3
              cases h3
            · exact refutes_of_clash (hask v h3) 1
          · obtain ⟨l, hl, h3⟩ := List.any_eq_true.1 h2
            exact refutes_of_dead hSet hl
              (dead_sides hS hSet hN hdefs hgains hask k l h3) 0
        rw [h1]
        rfl
      have hkeep := hN.keeps (trial_of_def (hdefs d hd))
      have hmem : [truthLit d.atom (!b)] ∈ d.cases := by
        have h1 : [truthLit d.atom (!b)] ∈
            d.cases.filter (fun w => w == [truthLit d.atom (!b)]) := by
          rw [hq']
          exact List.mem_singleton.2 rfl
        exact (List.mem_filter.1 h1).1
      rcases filter_one hq' hother with h1 | h1
      · exact absurd h1 hkeep.1
      · exact hkeep.2 _ h1 (hgains d hd _ hmem) _ (List.mem_singleton.2 rfl)
    exact truth_clash hS b hin w hw

/-- Where contradiction is monotone, a problem the basis decides is refuted by
the derivation's decision. -/
theorem refuted_of_basis (hS : DerSolveExact) (hM : DerContradictionMonotone)
    (hSet : DerTheorySetMonotone) (s : Strategy) (p : Problem) (hb : basis s.theory p = true) :
    (elaborate p .negated).refuted s = true := by
  obtain ⟨⟨rs, hrs⟩, hlits, hbounds⟩ := complete_grows p .negated
  obtain ⟨T, hTe⟩ : ∃ T, truthTags p.ranges = T := ⟨_, rfl⟩
  have hst : (elaborate p .negated).st = { (complete p .negated).1.name T with
      bounds := (complete p .negated).1.bounds ++
        p.domainValues (complete p .negated).1.reads (complete p .negated).1.allLits
      reads := p.storage (complete p .negated).1.reads } := by
    rw [← hTe]
    rfl
  generalize hce : (elaborate p .negated).ctx s = c
  have hcr : c.reads = p.storage (St.init p .negated).1.reads ++ p.storage rs := by
    rw [← hce]
    show (elaborate p .negated).st.reads = _
    rw [hst]
    show p.storage (complete p .negated).1.reads = _
    rw [hrs]
    exact List.filter_append _ _
  have hcb : ∀ l ∈ p.basisBounds, l ∈ c.bounds := by
    intro l hl
    rw [← hce]
    show l ∈ (complete p .negated).1.bounds ++
      p.domainValues (complete p .negated).1.reads (complete p .negated).1.allLits
    rcases List.mem_append.1 hl with h1 | h1
    · exact List.mem_append_left _ (by rw [hbounds]; exact h1)
    · refine List.mem_append_right _ (domainValues_sub p _ ?_ l h1)
      intro m hm
      rw [← hlits] at hm
      obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
      unfold St.allLits
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, ?_, hm⟩))
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have hcs : c.strat = s := by
    rw [← hce]
    rfl
  have hcd : c.defs = (elaborate p .negated).st.defs.map (·.cases) := by
    rw [← hce]
    rfl
  show ((elaborate p .negated).ctx s).refutes trialLevels (elaborate p .negated).st.lits = true
  rw [hce]
  cases hcl : c.close true (c.refutes 1) (elaborate p .negated).st.lits with
  | none =>
    show (c.close true (c.refutes 1) (elaborate p .negated).st.lits).isNone = true
    rw [hcl]
    rfl
  | some N =>
    exfalso
    obtain ⟨hsub, hN⟩ := close_settled _ _ (Nat.lt_succ_self _) N hcl
    -- the named problem's literals and definitions
    have h0 : AnyDef ⟨(complete p .negated).1.next, [], [], []⟩ :=
      fun _ _ h => absurd h List.not_mem_nil
    have hmem : ∀ m ∈ (Names.conj T (St.init p .negated).1.lits
        ⟨(complete p .negated).1.next, [], [], []⟩).1, m ∈ N := by
      intro m hm
      rw [← hlits] at hm
      refine hsub m ?_
      rw [hst]
      exact List.mem_append_left _ hm
    have hdef : ∀ d ∈ (Names.conj T (St.init p .negated).1.lits
        ⟨(complete p .negated).1.next, [], [], []⟩).2.defs, d.cases ∈ c.defs := by
      intro d hd
      rw [← hlits] at hd
      rw [hcd, hst]
      refine List.mem_map.2 ⟨d, List.mem_append_right _ ?_, rfl⟩
      exact (choices_keeps T _ _).2 d ((defns_keeps T _ _).2 d
        ((impls_keeps T _ _).2 d ((impls_keeps T _ _).2 d hd)))
    have hgain : ∀ d ∈ (Names.conj T (St.init p .negated).1.lits
        ⟨(complete p .negated).1.next, [], [], []⟩).2.defs, ∀ w ∈ d.cases, ∀ l ∈ w, l ∈ c.gains := by
      intro d hd w hw l hl
      rw [← hlits] at hd
      have hd' : d ∈ (elaborate p .negated).st.defs := by
        rw [hst]
        exact List.mem_append_right _ ((choices_keeps T _ _).2 d ((defns_keeps T _ _).2 d
          ((impls_keeps T _ _).2 d ((impls_keeps T _ _).2 d hd))))
      rw [← hce]
      show l ∈ (elaborate p .negated).gains _
      unfold Elab.gains Elab.source
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd', List.mem_flatten.2 ⟨w, hw, hl⟩⟩))))
    -- what the theory step finds of settled literals and a way, it finds of
    -- all settled literals with that way
    have hcon : ∀ ls w, (∀ l ∈ ls, l ∈ N) →
        theory s.theory (p.storage (St.init p .negated).1.reads)
          (p.basisBounds ++ (ls ++ w)) = true →
        c.clash (N ++ w) = true := by
      intro ls w hls hb'
      have h2 := hM s.theory _ (p.storage rs) _ [] hb'
      unfold Ctx.clash
      rw [hcs, hcr]
      refine hSet _ _ _ _ _ ?_ h2
      intro l hl
      rw [List.append_nil] at hl
      rcases List.mem_append.1 hl with h3 | h3
      · exact List.mem_append_left _ (hcb l h3)
      · refine List.mem_append_right _ ?_
        rcases List.mem_append.1 h3 with h4 | h4
        · exact List.mem_append_left _ (hls l h4)
        · exact List.mem_append_right _ h4
    have hin : ∀ w, c.clash (N ++ w) = true → (∀ l ∈ w, l ∈ N) → False := by
      intro w h1 h2
      unfold Ctx.clash at h1
      have h3 : c.clash N = true := by
        unfold Ctx.clash
        refine hSet _ _ _ _ _ ?_ h1
        intro l hl
        rcases List.mem_append.1 hl with h4 | h4
        · exact List.mem_append_left _ h4
        · exact List.mem_append_right _ (sub_append (fun _ h => h) h2 l h4)
      rw [hN.clash] at h3
      cases h3
    have hno : ∀ l ∈ N, (∀ w ∈ sides l, c.clash (N ++ w) = true) → False :=
      fun l hl h => settled_no_dead hSet hN (fun ls h1 => refutes_of_clash h1 1) hl h
    cases hg : p.goal with
    | clause sc =>
      unfold basis at hb
      rw [hg, hTe] at hb
      exact hin [] (hcon _ [] hmem (by rw [List.append_nil]; exact hb))
        (fun _ h => absurd h List.not_mem_nil)
    | rel g =>
      unfold basis at hb
      rw [hg, hTe] at hb
      dsimp only at hb
      have hinit : (St.init p .negated).1.lits = (St.init p .absent).1.lits ++ [g.neg] := by
        unfold St.init
        rw [hg]
        simp [goalLits]
      rw [hinit, conj_snoc] at hmem hdef hgain
      have hd1 := (conj_keeps T (St.init p .absent).1.lits _).1 h0
      generalize Names.conj T (St.init p .absent).1.lits
        ⟨(complete p .negated).1.next, [], [], []⟩ = a at hb hmem hdef hgain hd1
      have hknown : ∀ m ∈ a.1, m ∈ N := fun m hm => hmem m (List.mem_append_left _ hm)
      have hm1 : ∀ m ∈ (Names.absorb T false (Names.row T g.neg true a.2)).1, m ∈ N :=
        fun m hm => hmem m (List.mem_append_right _ hm)
      have hd2 : AnyDef (Names.row T g.neg true a.2).2 := (row_keeps T g.neg true a.2).1 hd1
      have hask : ∀ w, theory s.theory (p.storage (St.init p .negated).1.reads)
          (p.basisBounds ++ (a.1 ++ w)) = true → c.clash (N ++ w) = true :=
        fun w hw => hcon a.1 w hknown hw
      dsimp only at hdef hgain
      clear hmem
      generalize Names.row T g.neg true a.2 = r at hb hm1 hdef hgain hd2
      have hkeep := (absorb_keeps T false r).2
      have hdead : ∀ k m, dead (fun w => theory s.theory (p.storage (St.init p .negated).1.reads)
          (p.basisBounds ++ (a.1 ++ w))) r.2.defs k m = true →
          ∀ w ∈ sides m, c.clash (N ++ w) = true :=
        dead_sides hS hSet hN (fun d hd => hdef d (hkeep d hd)) (fun d hd => hgain d (hkeep d hd)) hask
      obtain ⟨⟨k, ms⟩, n2⟩ := r
      cases k with
      | false =>
        have hms : ∀ m ∈ ms, m ∈ N := by
          intro m hm
          refine hm1 m ?_
          unfold Names.absorb
          simp only [ite_true]
          exact hm
        rcases Bool.or_eq_true_iff.1 hb with hb | hb
        · -- each way the basis tries is contradictory with the settled literals
          have hways : ∀ w ∈ rowWays (false, ms), c.clash (N ++ w) = true :=
            fun w hw => hask w (List.all_eq_true.1 hb w hw)
          cases hone : oneOf ms with
          | some x =>
            have hr : rowWays (false, ms) = sides x := by simp only [rowWays, hone]
            rw [hr] at hways
            exact hno x (hms x (oneOf_some hone).1) hways
          | none =>
            have hr : rowWays (false, ms) = [ms] := by simp only [rowWays, hone]
            rw [hr] at hways
            exact hin ms (hways ms (List.mem_singleton.2 rfl)) hms
        · unfold byMembers at hb
          simp only [Bool.false_eq_true, ite_false] at hb
          rcases Bool.or_eq_true_iff.1 hb with hb | hb
          · obtain ⟨m, hm, hb⟩ := List.any_eq_true.1 hb
            exact hno m (hms m hm) (hdead _ m hb)
          · -- a fact holds the disjunction the row denies, so its definition
            -- leaves no case
            unfold statedIn at hb
            obtain ⟨d, hd, hb⟩ := List.any_eq_true.1 hb
            obtain ⟨hb, hall⟩ := Bool.and_eq_true_iff.1 hb
            have ht := hknown _ (List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hb).1)
            refine (hN.keeps (trial_of_def (hdef d (hkeep d hd)))).1
              (List.filter_eq_nil_iff.2 (fun w hw => ?_))
            have hcw : c.clash (N ++ w) = true := by
              rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hall w hw) with h1 | h1
              · rw [beq_iff_eq.1 h1]
                exact truth_clash hS false ht _ (List.mem_singleton.2 rfl)
              · refine clash_mono hSet ?_ (hask _ (Bool.and_eq_true_iff.1 h1).2)
                exact sub_append (fun _ h => List.mem_append_left _ h)
                  (sub_append (fun m hm => List.mem_append_left _ (hms m hm))
                    (fun _ h => List.mem_append_right _ h))
            rw [refutes_of_clash hcw 1]
            exact Bool.false_ne_true
      | true =>
        have hside : ∀ m ∈ ms, ∀ w ∈ sides m, c.clash (N ++ w) = true := by
          rcases Bool.or_eq_true_iff.1 hb with hb | hb
          · have hways : ∀ w ∈ ms.flatMap sides, c.clash (N ++ w) = true :=
              fun w hw => hask w (List.all_eq_true.1 hb w hw)
            exact fun m hm w hw => hways w (List.mem_flatMap.2 ⟨m, hm, hw⟩)
          · unfold byMembers at hb
            simp only [ite_true] at hb
            exact fun m hm => hdead _ m (List.all_eq_true.1 hb m hm)
        unfold Names.absorb at hm1 hdef
        simp only [Bool.true_eq_false, ite_false] at hm1 hdef
        unfold Names.single at hm1 hdef
        cases hone : oneOf ms with
        | some x =>
          rw [hone] at hm1
          exact hno x (hm1 x (List.mem_singleton.2 rfl)) (hside x (oneOf_some hone).1)
        | none =>
          rw [hone] at hm1 hdef
          simp only [ite_true] at hm1 hdef
          obtain ⟨ns, hns, hd⟩ := any_opened T hd2 ms
          have hsrc := hdef _ hd
          have ht := hm1 _ (List.mem_singleton.2 rfl)
          generalize (n2.any T ms).1 = t at hsrc ht
          have hs : Source.cases ([truthLit t false] :: ns.flatMap sides) ∈ c.sources true N := by
            unfold Ctx.sources
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.2 ⟨_, hsrc, rfl⟩)))
          refine (hN.keeps hs).1 (List.filter_eq_nil_iff.2 (fun w hw => ?_))
          have hcw : c.clash (N ++ w) = true := by
            rcases List.mem_cons.1 hw with rfl | hw
            · unfold Ctx.clash
              refine theory_of_eqs hS (e := Affine.var t - Affine.ofConst 0)
                (d := Affine.var t - Affine.ofConst 1)
                (List.mem_append_right _ (List.mem_append_left _ ht))
                (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))) ?_
              intro v h1 h2
              rw [Elaborate.eval_var_sub_const] at h1 h2
              omega
            · obtain ⟨m, hm, hw⟩ := List.mem_flatMap.1 hw
              exact hside m (hns m hm) w hw
          unfold Ctx.contra
          rw [hcw]
          exact Bool.false_ne_true

/-! ## One choice for each join -/

theorem oneInput_of_holds {I : Interp} {w w' : List Lit} (h : ∀ l ∈ w, l.holds I)
    (h' : ∀ l ∈ w', l.holds I) : oneInput w w' = true := by
  unfold oneInput
  split
  · rename_i e e' he he'
    have h1 : e.eval I.val = 0 := h _ (List.mem_of_mem_head? he)
    have h2 : e'.eval I.val = 0 := h' _ (List.mem_of_mem_head? he')
    have h3 : (e - e').eval I.val = e.eval I.val - e'.eval I.val := by rw [Affine.sub_def, Affine.eval_sub]
    cases hc : (e - e').coeffs with
    | cons t ts => simp
    | nil =>
      have h4 : (e - e').eval I.val = (e - e').const := by
        simp [Affine.eval, hc]
      have h5 : (e - e').const = 0 := by omega
      simp [h5]
  · rfl

theorem with_holds {I : Interp} {c d : Choice} (hc : ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I)
    (hd : ∃ w ∈ d.cases, ∀ l ∈ w, l.holds I) : ∃ w ∈ (c.with d).cases, ∀ l ∈ w, l.holds I := by
  obtain ⟨w, hw, h⟩ := hc
  obtain ⟨w', hw', h'⟩ := hd
  refine ⟨w ++ w', List.mem_flatMap.2 ⟨w, hw, List.mem_map.2
    ⟨w', List.mem_filter.2 ⟨hw', oneInput_of_holds h h'⟩, rfl⟩⟩, all_append h h'⟩

theorem addToJoin_holds {I : Interp} {c : Choice} (hc : ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I) :
    ∀ ds : List Choice, (∀ d ∈ ds, ∃ w ∈ d.cases, ∀ l ∈ w, l.holds I) →
      ∀ d ∈ addToJoin c ds, ∃ w ∈ d.cases, ∀ l ∈ w, l.holds I
  | [], _, d, hd => by
    rcases List.mem_singleton.1 hd with rfl
    exact hc
  | e :: ds, h, d, hd => by
    unfold addToJoin at hd
    split at hd
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact with_holds (h e List.mem_cons_self) hc
      · exact h d (List.mem_cons_of_mem _ hd)
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact h d List.mem_cons_self
      · exact addToJoin_holds hc ds (fun x hx => h x (List.mem_cons_of_mem _ hx)) d hd

theorem byJoin_holds {I : Interp} {cs : List Choice}
    (h : ∀ c ∈ cs, ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I) :
    ∀ c ∈ byJoin cs, ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I := by
  have key : ∀ (cs acc : List Choice), (∀ c ∈ cs, ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I) →
      (∀ c ∈ acc, ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I) →
      ∀ c ∈ cs.foldl (fun acc c => addToJoin c acc) acc, ∃ w ∈ c.cases, ∀ l ∈ w, l.holds I := by
    intro cs
    induction cs with
    | nil => exact fun _ _ ha => ha
    | cons c cs ih =>
      intro acc hcs ha
      exact ih _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        (addToJoin_holds (hcs c List.mem_cons_self) acc ha)
  exact key cs [] h (fun _ hc => nomatch hc)

end Kernel.Der.Decide

namespace Kernel

open Der

/-- DER-1 step 4: where the theory step is sound, the decision refutes no
completed problem a valuation makes true. -/
theorem derDecisionSound : DerDecisionSound := by
  intro hT s e I hst href
  obtain ⟨hreads, hlits, himpl, hdefs, hchoices⟩ := hst
  have hc : Der.Decide.CtxSat (e.ctx s) I :=
    ⟨hreads, fun l hl => hlits l (List.mem_append.2 (Or.inr hl)),
      fun i hi => himpl i (List.mem_append.2 (Or.inl hi)),
      fun i hi => himpl i (List.mem_append.2 (Or.inr hi)),
      fun d hd => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
        exact hdefs x hx, Der.Decide.byJoin_holds hchoices⟩
  have hf := Der.Decide.refutes_sound hT hc trialLevels e.st.lits
    (fun l hl => hlits l (List.mem_append.2 (Or.inl hl)))
  have ht : (e.ctx s).refutes trialLevels e.st.lits = true := href
  rw [hf] at ht
  cases ht

/-- DER-3, where contradiction is monotone: what the basis decides, the
derivation proves, unless the problem is over a ceiling. -/
theorem derBasisWithinDerivation_of (hS : DerSolveExact) (hM : DerContradictionMonotone)
    (hSet : DerTheorySetMonotone) : DerBasisWithinDerivation := by
  intro s p _ hb hceil
  have hall := Der.Decide.refuted_of_basis hS hM hSet s p hb
  simp only [derive, hceil, hall, ite_true]

end Kernel
