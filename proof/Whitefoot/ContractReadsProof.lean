module

public import Whitefoot.RelFrames
public import Whitefoot.StateCallsAgree
public import Whitefoot.StateProof.ReadMap.Counts

/-!
# Chapter 9 compares what a state reads of a clause (EFF-5)

Both chapters take a clause's reads from `Term.usesIn`. They differ in which positions
a path keeps, in the value a test of a variant reads, and, for an invariant a type
carries, in the lengths and tags on the path to the part. `contract_compared` shows that
in each case a write that spares what chapter 9 compares spares what the state reads.
-/

@[expose] public section


namespace Kernel.ContractReadsProof

/-! ## Two readings of one path -/

/-- The same steps with the same values at each position, the second keeping each
position that the first does. -/
inductive Wider : List FootStep → List FootStep → Prop
  | nil : Wider [] []
  | plain (s : RStep) {xs ys : List FootStep} : Wider xs ys → Wider (.plain s :: xs) (.plain s :: ys)
  | position (s : RStep) {f g : PosFacts} {xs ys : List FootStep} : f.values = g.values →
      (f.kept = true → g.kept = true) → Wider xs ys → Wider (.position s f :: xs) (.position s g :: ys)

theorem Wider.append {xs ys zs ws : List FootStep} (h : Wider xs ys) (k : Wider zs ws) : Wider (xs ++ zs) (ys ++ ws) := by
  induction h with
  | nil => exact k
  | plain s _ ih => exact .plain s ih
  | position s v kept _ ih => exact .position s v kept ih

theorem steps_wider {p q : Term → PosFacts}
    (h : ∀ i, (p i).values = (q i).values ∧ ((p i).kept = true → (q i).kept = true)) :
    ∀ t : Term, Wider (t.footSteps p) (t.footSteps q)
  | .entry t | .deref t => by simpa only [Term.footSteps] using steps_wider h t
  | .field t f => by
    simp only [Term.footSteps]
    exact (steps_wider h t).append (.plain _ .nil)
  | .payload t v f => by
    simp only [Term.footSteps]
    exact (steps_wider h t).append (.plain _ .nil)
  | .measure t m => by
    simp only [Term.footSteps]
    exact (steps_wider h t).append (.plain _ .nil)
  | .index t i => by
    simp only [Term.footSteps]
    exact (steps_wider h t).append (.position _ (h i).1 (h i).2 .nil)
  | .lit .. | .flt .. | .name _ | .row .. | .add .. | .sub .. | .mul .. => by
    simp only [Term.footSteps]
    exact .nil

theorem tokens_cons (s : RStep) (l : List RStep) :
    stepTokens (s :: l) = s.spell.flatMap EffStep.rowTokens ++ stepTokens l := by
  simp only [stepTokens, List.flatMap_cons, List.flatMap_append]

theorem spelled_same {f g : PosFacts} (h : f.values = g.values) (k : Nat) : f.spelled k = g.spelled k := by
  unfold PosFacts.spelled
  rw [h]

/-- The path that keeps less ends at or above the other, and above all that is put
below the other. -/
theorem kept_prefix {xs ys : List FootStep} (h : Wider xs ys) (zs : List FootStep) :
    stepTokens (keepOrWiden xs) <+: stepTokens (keepOrWiden (ys ++ zs)) := by
  induction h with
  | nil => exact List.nil_prefix
  | plain s _ ih =>
    simp only [List.cons_append, keepOrWiden, tokens_cons]
    exact (List.prefix_append_right_inj _).mpr ih
  | @position s f g _ _ v kept _ ih =>
    cases hk : f.kept with
    | false =>
      simp only [keepOrWiden, hk, Bool.false_eq_true, ↓reduceIte]
      exact List.nil_prefix
    | true =>
      simp only [List.cons_append, keepOrWiden, hk, kept hk, ↓reduceIte, spelled_same v, tokens_cons]
      exact (List.prefix_append_right_inj _).mpr ih

theorem kept_length (xs : List FootStep) : (keepOrWiden xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x with
    | plain s => exact Nat.succ_le_succ ih
    | position s f =>
      cases hk : f.kept with
      | false =>
        simp only [keepOrWiden, hk, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
      | true =>
        simp only [keepOrWiden, hk, ↓reduceIte]
        exact Nat.succ_le_succ ih

/-- A path that keeps every position is kept whole by the other. -/
theorem kept_whole {xs ys : List FootStep} (h : Wider xs ys) (all : (keepOrWiden xs).length = xs.length) :
    keepOrWiden xs = keepOrWiden ys := by
  induction h with
  | nil => rfl
  | plain s _ ih =>
    simp only [keepOrWiden, List.length_cons, Nat.add_right_cancel_iff] at all ⊢
    rw [ih all]
  | @position s f g _ _ v kept _ ih =>
    cases hk : f.kept with
    | false =>
      simp only [keepOrWiden, hk, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at all
      omega
    | true =>
      simp only [keepOrWiden, hk, kept hk, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff,
        spelled_same v] at all ⊢
      rw [ih all]

/-! ## A use of a state's and the use chapter 9 compares -/

/-- `n` goes on below `m`. -/
def Above (m n : Term) : Prop := ∀ pos, ∃ zs, n.footSteps pos = m.footSteps pos ++ zs

theorem Above.refl (m : Term) : Above m m := fun _ => ⟨[], (List.append_nil _).symm⟩

theorem Above.step {m n k : Term} (h : Above m n) (s : (Term → PosFacts) → List FootStep)
    (e : ∀ pos, k.footSteps pos = n.footSteps pos ++ s pos) : Above m k := by
  intro pos
  obtain ⟨zs, hz⟩ := h pos
  exact ⟨zs ++ s pos, by rw [e, hz, List.append_assoc]⟩

theorem tested_above : ∀ n : Term, Above n.tested n
  | .measure t m => by
    simp only [Term.tested]
    exact (tested_above t).step (fun _ => [.plain (.measure (if m == "pages.len" then "len" else m))])
      fun _ => by simp only [Term.footSteps]
  | .lit .. | .flt .. | .name _ | .entry _ | .field .. | .payload .. | .deref _ | .index .. | .row .. | .add ..
  | .sub .. | .mul .. => by
    simp only [Term.tested]
    exact .refl _

theorem tested_direct : ∀ n : Term, n.tested.directLength? = none
  | .measure t _ => by
    simp only [Term.tested]
    exact tested_direct t
  | .lit .. | .flt .. | .name _ | .entry _ | .field .. | .payload .. | .deref _ | .index .. | .row .. | .add ..
  | .sub .. | .mul .. => by simp only [Term.tested, Term.directLength?]

theorem tested_uses (bs : List Binder) (w : Term) : ∀ n : Term, Term.usesIn bs w n = Term.usesIn bs w n.tested
  | .measure t _ => by
    simp only [Term.tested, Term.usesIn]
    exact tested_uses bs w t
  | .lit .. | .flt .. | .name _ | .entry _ | .field .. | .payload .. | .deref _ | .index .. | .row .. | .add ..
  | .sub .. | .mul .. => by simp only [Term.tested]

/-- What chapter 9 compares at `w` covers what a state reads at `u`. -/
structure Covers (w u : ReadUse) : Prop where
  root : w.root = u.root
  scope : w.scope = u.scope
  selection : w.selection = u.selection
  term : w.term = u.term ∨ (w.term.directLength? = none ∧ Above w.term u.term)

theorem Covers.refl (u : ReadUse) : Covers u u := ⟨rfl, rfl, rfl, .inl rfl⟩

/-- Only the use of the spine itself names the whole read. -/
theorem uses_whole {bs : List Binder} (w w' : Term) : ∀ n : Term, ∀ u ∈ Term.usesIn bs w n,
    u ∈ Term.usesIn bs w' n ∨ (u.term = w ∧ { u with term := w' } ∈ Term.usesIn bs w' n)
  | .lit .., u, hu => by simp [Term.usesIn] at hu
  | .flt .., u, hu => by simp [Term.usesIn] at hu
  | .name x, u, hu => by
    cases hx : bs.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have e : u = ⟨bs, x, w, none⟩ := by simpa [Term.usesIn, hx] using hu
      subst e
      exact .inr ⟨rfl, by simp [Term.usesIn, hx]⟩
  | .entry t, u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact uses_whole w w' t u hu
  | .field t _, u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact uses_whole w w' t u hu
  | .payload t _ _, u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact uses_whole w w' t u hu
  | .measure t _, u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact uses_whole w w' t u hu
  | .deref t, u, hu => by
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have e : u = ⟨bs, x, w, some false⟩ := by simpa [Term.usesIn] using hu
      subst e
      exact .inr ⟨rfl, by simp [Term.usesIn]⟩
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have e : u = ⟨bs, x, w, some true⟩ := by simpa [Term.usesIn] using hu
      subst e
      exact .inr ⟨rfl, by simp [Term.usesIn]⟩
    have plain : ∀ k, Term.usesIn bs k (.deref t) = Term.usesIn bs k t := fun k =>
      ReadMapProof.uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)
    rw [plain] at hu ⊢
    exact uses_whole w w' t u hu
  | .index t i, u, hu => by
    simp only [Term.usesIn, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · exact (uses_whole w w' t u hu).imp .inl fun h => ⟨h.1, .inl h.2⟩
    · exact .inl (.inr hu)
  | .row .., u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact .inl hu
  | .add .., u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact .inl hu
  | .sub .., u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact .inl hu
  | .mul .., u, hu => by
    simp only [Term.usesIn] at hu ⊢
    exact .inl hu

theorem spine_covered {bs : List Binder} {m n : Term} (direct : m.directLength? = none) (above : Above m n)
    {u : ReadUse} (hu : u ∈ Term.usesIn bs n m) : ∃ w ∈ Term.usesIn bs m m, Covers w u := by
  rcases uses_whole n m m u hu with h | ⟨e, h⟩
  · exact ⟨u, h, .refl u⟩
  · exact ⟨_, h, rfl, rfl, rfl, .inr ⟨direct, e ▸ above⟩⟩

theorem rel_covered {bs : List Binder} : ∀ r : Rel, ∀ u ∈ r.readUses bs, ∃ w ∈ r.comparedUses bs, Covers w u
  | .truth1 _ a, u, hu => rel_covered a u hu
  | .truth2 _ a b, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨w, hw, c⟩ := rel_covered a u hu
      exact ⟨w, List.mem_append_left _ hw, c⟩
    · obtain ⟨w, hw, c⟩ := rel_covered b u hu
      exact ⟨w, List.mem_append_right _ hw, c⟩
  | .cmp _ _ _, u, hu | .defined _ _ _, u, hu | .paired _ _, u, hu | .bare _, u, hu | .unchanged _, u, hu =>
    ⟨u, hu, .refl u⟩
  | .isV t _ v, u, hu => by
    have whole : (Term.payload t v "").norm = .payload t.norm v "" := by simp only [Term.norm, Term.normAt]
    have hu : u ∈ Term.usesIn bs (.payload t.norm v "") t.norm := by
      have h : u ∈ Term.usesIn bs (Term.payload t v "").norm (Term.payload t v "").norm := hu
      rw [whole] at h
      simpa only [Term.usesIn] using h
    rw [tested_uses] at hu
    exact spine_covered (tested_direct _)
      ((tested_above t.norm).step (fun _ => [.plain (.payload v "")]) fun _ => by simp only [Term.footSteps]) hu

theorem rel_tested {bs : List Binder} : ∀ r : Rel, ∀ u ∈ r.testedUses bs, ∃ w ∈ r.comparedUses bs, Covers w u
  | .truth1 _ a, u, hu => rel_tested a u hu
  | .truth2 _ a b, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨w, hw, c⟩ := rel_tested a u hu
      exact ⟨w, List.mem_append_left _ hw, c⟩
    · obtain ⟨w, hw, c⟩ := rel_tested b u hu
      exact ⟨w, List.mem_append_right _ hw, c⟩
  | .cmp _ _ _, _, hu | .defined _ _ _, _, hu | .paired _ _, _, hu | .bare _, _, hu | .unchanged _, _, hu => by
    simp [Rel.testedUses] at hu
  | .isV t _ _, u, hu => by
    have hu : u ∈ Term.usesIn bs t.norm t.norm := hu
    rw [tested_uses] at hu
    exact spine_covered (tested_direct _) (tested_above _) hu

theorem binders_append (bs xs ys : List Binder) :
    binderUses bs (xs ++ ys) = binderUses bs xs ++ binderUses (bs ++ xs) ys := by
  induction xs generalizing bs with
  | nil => simp [binderUses]
  | cons x xs ih =>
    simp only [List.cons_append, binderUses, ih, List.append_assoc, List.nil_append]

/-- Each read of a clause is compared, or is one of its first ranges and guards. -/
theorem stated_covered (n g : Nat) : ∀ s : Stated, ∀ u ∈ s.readUses,
    (∃ w ∈ s.comparedAfter n g, Covers w u) ∨ u ∈ s.usesBefore n g
  | .rel r, u, hu => .inl (rel_covered r u hu)
  | .range c, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · rw [← List.take_append_drop n c.binders, binders_append, List.nil_append] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact .inr (List.mem_append_left _ hu)
      · exact .inl ⟨u, List.mem_append_left _ hu, .refl u⟩
    · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
      have later : r ∈ c.guards.drop g ++ c.concl →
          (∃ w ∈ (Stated.range c).comparedAfter n g, Covers w u) ∨ u ∈ (Stated.range c).usesBefore n g := fun hr => by
        obtain ⟨w, hw, cover⟩ := rel_covered r u hu
        exact .inl ⟨w, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hw⟩), cover⟩
      rcases List.mem_append.mp hr with hr | hr
      · rw [← List.take_append_drop g c.guards] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hu⟩))
        · exact later (List.mem_append_left _ hr)
      · exact later (List.mem_append_right _ hr)

theorem before_none (s : Stated) : s.usesBefore 0 0 = [] := by
  cases s with
  | rel => rfl
  | range c => simp [Stated.usesBefore, binderUses]

theorem stated_tested : ∀ s : Stated, ∀ u ∈ s.testedUses, ∃ w ∈ s.comparedAfter 0 0, Covers w u
  | .rel r, u, hu => rel_tested r u hu
  | .range c, u, hu => by
    obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨w, hw, cover⟩ := rel_tested r u hu
    exact ⟨w, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hw⟩), cover⟩

/-! ## The comparison of one use -/

/-- The path chapter 9 compares for a read, `held` saying that the length of the
parameter is captured. -/
def pathOf (held : Bool) (r : FootRead) : Bool × List String :=
  (r.steps == [.plain (.measure "len")] && held, stepTokens (keepOrWiden r.steps))

section Use

variable {σ : StateSetting} {d : FormalReads} {req : Bool} {results closed runs : List String} {w u : ReadUse}

/-- A kept position is a position a state keeps. -/
def Keeps (σ : StateSetting) (d : FormalReads) (req : Bool) (results closed : List String) (u : ReadUse) : Prop :=
  ∀ i : Term, (!(i.names.any fun x => results.contains x || u.scope.any (·.var == x)) &&
    (req || i.closedArith closed)) = true → u.keepPosition σ d req i = true

private theorem steps_of (keeps : Keeps σ d req results closed u) (scope : w.scope = u.scope) (t : Term) :
    Wider (t.footSteps fun i =>
        { values := [i], boundOrResult := i.names.any fun x => results.contains x || w.scope.any (·.var == x),
          inRequirement := req, closedArithmetic := i.closedArith closed })
      (t.footSteps (u.position σ d req)) := by
  rw [scope]
  exact steps_wider (q := u.position σ d req) (fun i => ⟨rfl, fun h => keeps i h⟩) t

theorem use_compared (keeps : Keeps σ d req results closed u) (cover : Covers w u) {held captured : Bool}
    (holds : held = true → captured = true) (among : held = true → runs.contains w.root = true) :
    comparedAlong (pathOf held (w.foot req results closed runs))
      (u.term.directLength?.isSome && captured, u.tokens σ d req) = true := by
  unfold comparedAlong pathOf ReadUse.foot
  dsimp only
  split
  · simp [keepOrWiden, stepTokens, sparedAlong]
  · rename_i other
    have path : ∃ zs, u.term.footSteps (u.position σ d req) = w.term.footSteps (u.position σ d req) ++ zs := by
      rcases cover.term with e | ⟨_, above⟩
      · exact ⟨[], by rw [e, List.append_nil]⟩
      · exact above _
    obtain ⟨zs, path⟩ := path
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · by_cases hh : held = true
      · rw [holds hh, Bool.and_true, hh, Bool.and_true]
        rw [among hh, Bool.true_and] at other
        cases direct : w.term.directLength? with
        | none =>
          refine Bool.or_eq_true_iff.mpr (.inl ?_)
          rw [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr fun e => other (by rw [e, direct]; rfl)
        | some v =>
          refine Bool.or_eq_true_iff.mpr (.inr ?_)
          rcases cover.term with e | ⟨none_, _⟩
          · rw [← e, direct]
            rfl
          · rw [direct] at none_
            cases none_
      · rw [Bool.eq_false_iff.mpr hh, Bool.and_false]
        rfl
    · refine Bool.or_eq_true_iff.mpr (.inl ?_)
      unfold ReadUse.tokens
      rw [path]
      exact List.isPrefixOf_iff_prefix.mpr (kept_prefix (steps_of keeps cover.scope w.term) zs)

/-- What spares a read of chapter 9's spares the same read of a state's. -/
theorem spares_compared (keeps : Keeps σ d req results closed u) {p : FootRead}
    (spares : p.spares (u.foot req results closed runs) = true) (held captured : Bool) :
    comparedAlong (pathOf held p) (captured, u.tokens σ d req) = true := by
  unfold FootRead.spares at spares
  dsimp only at spares
  obtain ⟨long, along⟩ := Bool.and_eq_true_iff.mp spares
  have long : (p.steps == [.plain (.measure "len")]) = false := by simpa using long
  unfold comparedAlong pathOf
  dsimp only
  rw [long]
  simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]
  have wide := steps_of (w := u) keeps rfl u.term
  have less := kept_prefix wide []
  rw [List.append_nil] at less
  unfold ReadUse.foot at along
  dsimp only at along
  split at along
  · rw [show stepTokens (keepOrWiden ([] : List FootStep)) = [] from rfl] at along
    have none_ : stepTokens (keepOrWiden p.steps) = [] := by
      rcases Bool.or_eq_true_iff.mp along with h | h
      · exact List.prefix_nil.mp (List.isPrefixOf_iff_prefix.mp h)
      · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with h | h
        · exact List.prefix_nil.mp (List.isPrefixOf_iff_prefix.mp h)
        · exact absurd (Bool.and_eq_true_iff.mp h).1 (by decide)
    rw [none_]
    simp [sparedAlong]
  · rcases Bool.or_eq_true_iff.mp along with along | along
    · exact Bool.or_eq_true_iff.mpr (.inl (List.isPrefixOf_iff_prefix.mpr
        ((List.isPrefixOf_iff_prefix.mp along).trans less)))
    · obtain ⟨all, along⟩ := Bool.and_eq_true_iff.mp along
      rw [kept_whole wide (eq_of_beq all)] at along
      exact along

end Use

/-! ## Which positions are kept -/

theorem closed_reads {cs : List String} : ∀ t : Term, t.closedArith cs = true →
    ∀ r ∈ (t.normAt false).formedReads, ∀ x, r.root? = some x → x ∈ cs
  | .lit .., _, _, hr, _, _ => by
    rw [Term.normAt, Term.formedReads] at hr
    cases hr
  | .name y, h, r, hr, x, hx => by
    have hr : r ∈ [Term.name y] := by simpa [Term.normAt, Term.formedReads] using hr
    cases List.mem_singleton.mp hr
    have e : y = x := by simpa [Term.root?] using hx
    subst e
    simp only [Term.closedArith] at h
    exact List.contains_iff_mem.mp h
  | .add a b, h, r, hr, x, hx | .sub a b, h, r, hr, x, hx | .mul a b, h, r, hr, x, hx => by
    simp only [Term.closedArith, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    rw [Term.normAt, Term.formedReads] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact closed_reads a ha r hr x hx
    · exact closed_reads b hb r hr x hx
  | .flt .., h, _, _, _, _ | .entry _, h, _, _, _, _ | .field .., h, _, _, _, _ | .payload .., h, _, _, _, _
  | .deref _, h, _, _, _, _ | .index .., h, _, _, _, _ | .measure .., h, _, _, _, _ | .row .., h, _, _, _, _ => by
    simp [Term.closedArith] at h

/-- Every name of a term over some fixed values is one of theirs. -/
theorem closed_names {cs : List String} (t : Term) (h : t.closedArith cs = true) (x : String) (hx : x ∈ t.names) :
    x ∈ cs := by
  obtain ⟨r, hr, root⟩ := Frames.mem_names_iff.mp hx
  exact closed_reads t h r hr x root

theorem closed_arithmetic (σ : StateSetting) {cs xs : List String}
    (known : ∀ x ∈ cs, x ∈ xs ∨ (σ.constant x).isSome = true) :
    ∀ t : Term, t.closedArith cs = true → t.positionArithmetic σ xs = true
  | .lit .., _ => by simp only [Term.positionArithmetic]
  | .name y, h => by
    simp only [Term.closedArith] at h
    simp only [Term.positionArithmetic, Bool.or_eq_true]
    exact (known y (List.contains_iff_mem.mp h)).imp_left List.contains_iff_mem.mpr
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Term.closedArith, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    simp only [Term.positionArithmetic, Bool.and_eq_true]
    exact ⟨closed_arithmetic σ known a ha, closed_arithmetic σ known b hb⟩
  | .flt .., h | .entry _, h | .field .., h | .payload .., h | .deref _, h
  | .index .., h | .measure .., h | .row .., h => by simp [Term.closedArith] at h

/-- A requirement's positions, which can name no result. -/
theorem keeps_requirement (σ : StateSetting) (d : FormalReads) (closed : List String) (u : ReadUse) :
    Keeps σ d true [] closed u := by
  intro i h
  simpa [ReadUse.keepPosition] using h

/-- A postcondition's, where the names that stand for a fixed value are parameters
and constants. -/
theorem keeps_postcondition {σ : StateSetting} {d : FormalReads} {results closed : List String} (u : ReadUse)
    (known : ∀ x ∈ closed, x ∈ d.byValue ∨ (σ.constant x).isSome = true)
    (apart : d.result ∈ results ∨ d.result ∉ closed) : Keeps σ d false results closed u := by
  intro i h
  obtain ⟨free, arith⟩ := Bool.and_eq_true_iff.mp h
  have arith : i.closedArith closed = true := by simpa using arith
  refine Bool.and_eq_true_iff.mpr ⟨?_, by simpa using closed_arithmetic σ known i arith⟩
  rw [Bool.not_eq_true', List.any_eq_false] at free ⊢
  intro x hx
  have clear := free x hx
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at clear ⊢
  refine ⟨?_, clear.2⟩
  simp only [Bool.not_false, Bool.true_and]
  refine Bool.eq_false_iff.mpr fun e => ?_
  have e : x = d.result := eq_of_beq e
  subst e
  rcases apart with bound | apart
  · rw [List.contains_iff_mem.mpr bound] at clear
    cases clear.1
  · exact apart (closed_names i arith _ hx)

/-! ## A clause, and an invariant a type carries -/

section Clauses

variable {σ : StateSetting} {d : FormalReads}

/-- What a state reads of a clause of the contract. -/
theorem clause_compared (c : RelClause)
    (keeps : ∀ u, Keeps σ d c.requirement c.results c.closed u) {u : ReadUse}
    (hu : u ∈ c.stated.readUses ∨ u ∈ c.stated.testedUses) {held captured : Bool}
    (holds : held = true → captured = true) (among : held = true → c.runs.contains u.root = true) :
    ∃ r ∈ c.reads, r.param = u.root ∧
      comparedAlong (pathOf held r) (u.term.directLength?.isSome && captured, u.tokens σ d c.requirement) = true := by
  have cover : ∃ w ∈ c.stated.comparedAfter 0 0, Covers w u := by
    rcases hu with hu | hu
    · refine (stated_covered 0 0 c.stated u hu).resolve_right ?_
      rw [before_none]
      exact List.not_mem_nil
    · exact stated_tested c.stated u hu
  obtain ⟨w, hw, cover⟩ := cover
  exact ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, cover.root,
    use_compared (keeps u) cover holds fun h => by rw [cover.root]; exact among h⟩

/-- What a state reads of a carried invariant through the parameter `x`. -/
theorem lifted_compared {Ty : Type} (c : Lifted Ty) {consts : List String} {run req : Bool} {x : String}
    (keeps : ∀ u, Keeps σ d req [] consts u) {u : ReadUse}
    (hu : u ∈ (c.clause.2.substMany [(c.clause.1, .deref (.name x))]).readUses) (root : u.root = x)
    (selected : u.selection.isSome = true) {held captured : Bool}
    (holds : held = true → captured = true) (among : held = true → run = true) :
    ∃ r ∈ c.reads consts run x req, r.param = x ∧
      comparedAlong (pathOf held r) (u.term.directLength?.isSome && captured, u.tokens σ d req) = true := by
  have runs : held = true → (if run then [x] else []).contains u.root = true := fun h => by
    simp [among h, root]
  have through : ∀ {w : ReadUse} {us : List ReadUse}, w ∈ us → w.root = u.root → w.selection = u.selection →
      w ∈ us.filter fun u => u.root == x && u.selection.isSome := fun hw r s =>
    List.mem_filter.mpr ⟨hw, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (r.trans root), by rw [s]; exact selected⟩⟩
  rcases stated_covered c.added.1 c.added.2 _ u hu with ⟨w, hw, cover⟩ | before
  · refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨w, through hw cover.root cover.selection, rfl⟩),
      cover.root.trans root, use_compared (keeps u) cover holds fun h => ?_⟩
    rw [cover.root]
    exact runs h
  · have listed := List.mem_map.mpr ⟨u, through before rfl rfl, (rfl :
      ReadUse.foot req [] consts (if run then [x] else []) u = _)⟩
    cases spared : ((((c.clause.2.substMany [(c.clause.1, .deref (.name x))]).comparedAfter c.added.1 c.added.2).filter
        fun u => u.root == x && u.selection.isSome).map (ReadUse.foot req [] consts (if run then [x] else []))).any
        (·.spares (ReadUse.foot req [] consts (if run then [x] else []) u)) with
    | false =>
      exact ⟨_, List.mem_append_right _ (List.mem_filter.mpr ⟨listed, congrArg (fun b => !b) spared⟩), root,
        use_compared (keeps u) (.refl u) holds runs⟩
    | true =>
      obtain ⟨p, hp, spares⟩ := List.any_eq_true.mp spared
      refine ⟨p, List.mem_append_left _ hp, ?_, spares_compared (keeps u) spares _ _⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact eq_of_beq (Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2).1

end Clauses

/-! ## A whole contract -/

/-- Below `x`, chapter 9's boundary compares what the states read of the contract and
of the invariants at `x` (`BoundaryRead.contract`). -/
theorem contract_compared {σ : StateSetting} {T : Type} [TypeSys T] {b : Boundary T RelClause} {sig : EntrySig σ}
    {x : String} {run : Bool} {consts : List String}
    (captured : (b.params.any fun p => p.name == x && p.capturesLength) = true → sig.captures x = true ∧ run = true)
    (requires : ∀ s ∈ sig.contract.requires, ∃ c ∈ b.requires, c.stated = s ∧ c.requirement = true ∧
      c.results = [] ∧ ((b.params.any fun p => p.name == x && p.capturesLength) = true → c.runs.contains x = true))
    (ensures : ∀ e ∈ sig.contract.ensures, ∃ c ∈ b.ensures, c.stated = (e.atResult sig.contract.result).1 ∧
      c.requirement = false ∧ c.results = [sig.contract.result] ∧ ((b.params.any fun p => p.name == x && p.capturesLength) = true → c.runs.contains x = true) ∧
      ∀ y ∈ c.closed, y ∈ (sig.params.filter fun p => !p.2.2).map (·.1) ∨ (σ.constant y).isSome = true)
    (constants : ∀ y ∈ consts, (σ.constant y).isSome = true) (fresh : sig.contract.result ∉ consts)
    (carried : ∀ c k, (x, c, k) ∈ invariantPositions σ.toRelSetting sig.ctx →
      ∃ (Ty : Type) (l : Lifted Ty), σ.carriedClause c = l.clause ∧
        ∀ r ∈ l.reads consts run x (k == .requirement), r ∈ b.invariantReads (k == .requirement)) :
    contractsCompared (sig.contractPaths x) (b.contractPaths x) = true := by
  -- a read of the boundary below `x` is one of its paths
  have path : ∀ rd ∈ b.contractReads, rd.read.param = x →
      pathOf (b.params.any fun p => p.name == x && p.capturesLength) rd.read ∈ b.contractPaths x := by
    intro rd hrd name
    refine List.mem_filterMap.mpr ⟨rd, hrd, ?_⟩
    show (if rd.read.param == x then some (rd.read.isCapturedLength b.params, stepTokens (keepOrWiden rd.read.steps))
      else none) = _
    rw [ite_eq_left (beq_iff_eq.mpr name)]
    unfold pathOf FootRead.isCapturedLength
    rw [name]
  have answer : ∀ {q : Bool × List String} {r : FootRead} {t : Bool}, ⟨r, t⟩ ∈ b.contractReads → r.param = x →
      comparedAlong (pathOf (b.params.any fun p => p.name == x && p.capturesLength) r) q = true →
      (b.contractPaths x).any (comparedAlong · q) = true := fun hr name along =>
    List.any_eq_true.mpr ⟨_, path _ hr name, along⟩
  have holds := fun h => (captured h).1
  have runs := fun h => (captured h).2
  refine List.all_eq_true.mpr fun q hq => ?_
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    have hu : u ∈ clauseReads σ sig.ctx x .requirement sig.contract.requires := hu
    obtain ⟨hu, at_⟩ := List.mem_filter.mp hu
    obtain ⟨root, selected⟩ := Bool.and_eq_true_iff.mp at_
    have root : u.root = x := eq_of_beq root
    have written : ∀ s ∈ sig.contract.requires, u ∈ s.readUses ∨ u ∈ s.testedUses →
        (b.contractPaths x).any (comparedAlong · (u.term.directLength?.isSome && sig.captures x,
          u.tokens σ (formalReads σ sig x) true)) = true := by
      intro s hs hu
      obtain ⟨c, hc, stated, isReq, results, among⟩ := requires s hs
      obtain ⟨r, hr, name, along⟩ := clause_compared (σ := σ) (d := formalReads σ sig x) c
        (fun u => by rw [isReq, results]; exact keeps_requirement σ _ _ u) (stated ▸ hu) holds
        (fun h => by rw [root]; exact among h)
      rw [isReq] at along
      exact answer (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨c, hc, hr⟩, rfl⟩))) (name.trans root) along
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
      rcases List.mem_append.mp hs with hs | hs
      · exact written s hs (.inl hu)
      · obtain ⟨⟨y, c, k⟩, hp, made⟩ := List.mem_filterMap.mp hs
        unfold carriedAt at made
        split at made
        · rename_i here
          obtain ⟨hy, hk⟩ := Bool.and_eq_true_iff.mp here
          have ey : y = x := eq_of_beq hy
          have ek : k = .requirement := eq_of_beq hk
          subst ey ek
          cases made
          obtain ⟨Ty, l, clause, among⟩ := carried c _ hp
          dsimp only at hu
          rw [clause] at hu
          obtain ⟨r, hr, name, along⟩ := lifted_compared (σ := σ) (d := formalReads σ sig y) l (consts := consts)
            (run := run) (req := true) (keeps_requirement σ _ _) hu root selected holds runs
          exact answer (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨r, among r hr, rfl⟩))) name along
        · cases made
    · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
      exact written s hs (.inr hu)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    have hu : u ∈ clauseReads σ sig.ctx x .postcondition
      (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1) := hu
    obtain ⟨hu, at_⟩ := List.mem_filter.mp hu
    obtain ⟨root, selected⟩ := Bool.and_eq_true_iff.mp at_
    have root : u.root = x := eq_of_beq root
    have written : ∀ s ∈ sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1,
        u ∈ s.readUses ∨ u ∈ s.testedUses →
        (b.contractPaths x).any (comparedAlong · (u.term.directLength?.isSome && sig.captures x,
          u.tokens σ (formalReads σ sig x) false)) = true := by
      intro s hs hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      obtain ⟨c, hc, stated, isReq, results, among, known⟩ := ensures e he
      obtain ⟨r, hr, name, along⟩ := clause_compared (σ := σ) (d := formalReads σ sig x) c
        (fun u => by
          rw [isReq, results]
          exact keeps_postcondition u known (.inl (List.mem_singleton.mpr rfl))) (stated ▸ hu) holds
        (fun h => by rw [root]; exact among h)
      rw [isReq] at along
      exact answer (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨c, hc, hr⟩, rfl⟩))) (name.trans root) along
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
      rcases List.mem_append.mp hs with hs | hs
      · exact written s hs (.inl hu)
      · obtain ⟨⟨y, c, k⟩, hp, made⟩ := List.mem_filterMap.mp hs
        unfold carriedAt at made
        split at made
        · rename_i here
          obtain ⟨hy, hk⟩ := Bool.and_eq_true_iff.mp here
          have ey : y = x := eq_of_beq hy
          have ek : k = .postcondition := eq_of_beq hk
          subst ey ek
          cases made
          obtain ⟨Ty, l, clause, among⟩ := carried c _ hp
          dsimp only at hu
          rw [clause] at hu
          obtain ⟨r, hr, name, along⟩ := lifted_compared (σ := σ) (d := formalReads σ sig y) l (consts := consts)
            (run := run) (req := false)
            (fun u => keeps_postcondition u (fun z hz => .inr (constants z hz)) (.inr fresh))
            hu root selected holds runs
          exact answer (List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨r, among r hr, rfl⟩))) name along
        · cases made
    · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hu
      exact written s hs (.inr hu)

end Kernel.ContractReadsProof
