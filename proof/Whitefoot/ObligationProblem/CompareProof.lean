module

public import Whitefoot.ObligationProblem.SameValues

/-!
# The comparison of all parts of two values is their equality

The shape the translation computes for a type lists every node of it that
fields and payload fields reach (`shapeOf_compares`). So where the comparisons
of a shape's parts hold, the two values agree at each integer and variant they
hold, and the law `equal_values` makes them equal; and equal values agree at
each of them (`compareTr_den`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal EqShape)
open StateProof

variable {σ : StateSetting} {L : Labels}

/-! ## Values and their parts -/

/-- The step of an observation a step of a symbolic path is; a subscript is
none that a comparison of parts takes. -/
def compareStep : SStep → ObservationStep
  | .field f => .field f
  | .payload vn f => .payload vn f
  | .index _ => .index 0

theorem domain_of_steps (laws : StateLaws σ) {ty : σ.Ty} (node : σ.equalityNode ty = true)
    (parts : ∀ e ∈ σ.partSteps ty, EqualityDomain σ e.2) : EqualityDomain σ ty := by
  intro q u no path
  cases q with
  | nil =>
    cases (show some ty = some u from path)
    exact node
  | cons s q =>
    cases s with
    | field f =>
      obtain ⟨⟨i, t⟩, hf, path⟩ := Option.bind_eq_some_iff.1
        (show ((σ.field ty f).bind fun e => pathTy σ e.2 q) = some u from path)
      exact parts _ (laws.steps_fields ty f i t hf) q u no path
    | payload vn f =>
      obtain ⟨⟨i, t⟩, hf, path⟩ := Option.bind_eq_some_iff.1
        (show ((σ.payloadField ty vn f).bind fun e => pathTy σ e.2 q) = some u from path)
      exact parts _ (laws.steps_payloads ty vn f i t hf) q u no path
    | index x => cases (show x :: SPath.subscripts q = [] from no)

/-- Two values agree at all their nodes where they do at the root and below
each step. -/
theorem reads_of_parts (laws : StateLaws σ) {ty : σ.Ty} {w w' : Owned}
    (root : ((σ.variants ty).isSome = true → w.tag? = w'.tag?) ∧
      ((σ.range ty).isSome = true → (Val.ofOwned w).asInt = (Val.ofOwned w').asInt))
    (parts : ∀ e ∈ σ.partSteps ty, ∀ pt x y, (compareStep e.1).part σ w ty = some (pt, e.2) → w.at? pt = some x →
      w'.at? pt = some y → EqualityReads σ e.2 x y) : EqualityReads σ ty w w' := by
  intro q p u x y no walk hx hy
  -- below the part `[i]` of type `t`, whose walk goes on
  have below : ∀ (s : SStep) (i : Nat) (t : σ.Ty) (q : SPath), (s, t) ∈ σ.partSteps ty →
      (compareStep s).part σ w ty = some ([i], t) → SPath.subscripts q = [] →
      (match w.at? [i] with
        | some w1 => (walkPath σ (fun _ => none) w1 t q).map fun (p, t) => (i :: p, t)
        | none => if q.isEmpty && decide (i < w.partCount) then some ([i], t) else none) = some (p, u) →
      ((σ.variants u).isSome = true → x.tag? = y.tag?) ∧
        ((σ.range u).isSome = true → (Val.ofOwned x).asInt = (Val.ofOwned y).asInt) := by
    intro s i t q mem part no walk
    cases h1 : w.at? [i] with
    | none =>
      rw [h1] at walk
      dsimp only at walk
      split at walk
      · cases walk
        rw [h1] at hx
        cases hx
      · cases walk
    | some w1 =>
      rw [h1] at walk
      dsimp only at walk
      obtain ⟨⟨p1, t1⟩, h2, h3⟩ := Option.map_eq_some_iff.1 walk
      cases h3
      have hx' : w.at? ([i] ++ p1) = some x := hx
      have hy' : w'.at? ([i] ++ p1) = some y := hy
      rw [rel_at?_append, h1, Option.bind_some] at hx'
      rw [rel_at?_append] at hy'
      obtain ⟨y1, h4, hy'⟩ := Option.bind_eq_some_iff.1 hy'
      exact parts (s, t) mem [i] w1 y1 part h1 h4 q p1 _ x y no h2 hx' hy'
  cases q with
  | nil =>
    cases (show some (([] : Path), ty) = some (p, u) from walk)
    rw [Writes.at_nil] at hx hy
    cases hx
    cases hy
    exact root
  | cons s q =>
    cases s with
    | field f =>
      simp only [walkPath] at walk
      cases hf : σ.field ty f with
      | none =>
        rw [hf] at walk
        cases walk
      | some e =>
        obtain ⟨i, t⟩ := e
        rw [hf] at walk
        exact below (.field f) i t q (laws.steps_fields ty f i t hf)
          (by simp only [compareStep, ObservationStep.part, hf, Option.map_some]) no walk
    | payload vn f =>
      simp only [walkPath] at walk
      cases hv : σ.variants ty with
      | none =>
        rw [hv] at walk
        cases walk
      | some vs =>
        cases hf : σ.payloadField ty vn f with
        | none =>
          rw [hv, hf] at walk
          cases walk
        | some e =>
          obtain ⟨i, t⟩ := e
          rw [hv, hf] at walk
          dsimp only at walk
          split at walk
          · next held =>
            exact below (.payload vn f) i t q (laws.steps_payloads ty vn f i t hf)
              (by simp only [compareStep, ObservationStep.part, hv, hf, held, ↓reduceIte]) no walk
          · cases walk
    | index x => cases (show x :: SPath.subscripts q = [] from no)

theorem int_at {b : Nat} {s : Bool} {z : Int} {pt : Path} (h : pt ≠ []) : (Owned.int b s z).at? pt = none := by
  cases pt with
  | nil => exact absurd rfl h
  | cons i r => simp [Owned.at?]

/-- A type whose values a comparison of parts decides has integers alone, or
none. -/
theorem int_kind (laws : StateLaws σ) {ty : σ.Ty} (domain : EqualityDomain σ ty) {b : Nat} {s : Bool} {z : Int}
    {w : Owned} (h : σ.typed (.int b s z) ty = true) (hw : σ.typed w ty = true) : ∃ b' s' z', w = .int b' s' z' := by
  cases hr : σ.range ty with
  | some e =>
    obtain ⟨lo, hi⟩ := e
    obtain ⟨b', s', z', rfl, _⟩ := laws.ranges w ty lo hi hw hr
    exact ⟨b', s', z', rfl⟩
  | none =>
    have reads : EqualityReads σ ty (.int b s z) w := by
      refine reads_of_parts laws ⟨fun hv => ?_, fun h => ?_⟩ fun e _ pt x y hp hx _ => ?_
      · obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.1 hv
        obtain ⟨_, _, _, he, _⟩ := laws.variants _ ty vs h hv
        cases he
      · rw [hr] at h
        cases h
      · rw [int_at (Writes.part_ne_nil hp)] at hx
        cases hx
    exact ⟨b, s, z, (eqValue_same _ _ (laws.equal_values ty _ _ h hw domain reads)).symm⟩

/-! ## A shape and the type it lists -/

/-- Two values of a type, the atoms of their reads along the paths of a shape
below `p`, and that the comparisons of the shape's parts hold. `G` and `G'` give
what each version holds along a path. -/
structure Pair (σ : StateSetting) (L : Labels) (I : Interp) (l r : List Der.Step → Der.Atom)
    (G G' : List PathVal → Int) (s : EqShape) (ty : σ.Ty) (p : List Der.Step) (w w' : Owned) : Prop where
  typed : σ.typed w ty = true
  typed' : σ.typed w' ty = true
  holds : ∀ q, G (p.map (Der.Step.val I.val) ++ q) = leaf σ L q w ty
  holds' : ∀ q, G' (p.map (Der.Step.val I.val) ++ q) = leaf σ L q w' ty
  reads : ∀ q ∈ s.paths p, I.val (l q) = G (q.map (Der.Step.val I.val))
  reads' : ∀ q ∈ s.paths p, I.val (r q) = G' (q.map (Der.Step.val I.val))
  lits : ∀ m ∈ s.parts 0 l r p, m.holds I

variable {I : Interp} {l r : List Der.Step → Der.Atom} {G G' : List PathVal → Int}

theorem Pair.on {s s' : EqShape} {ty : σ.Ty} {p : List Der.Step} {w w' : Owned} (P : Pair σ L I l r G G' s ty p w w')
    (paths : ∀ q ∈ s'.paths p, q ∈ s.paths p) (lits : ∀ m ∈ s'.parts 0 l r p, m.holds I) :
    Pair σ L I l r G G' s' ty p w w' :=
  { P with
    reads := fun q hq => P.reads q (paths q hq)
    reads' := fun q hq => P.reads' q (paths q hq)
    lits }

/-- The pair of the parts one step below. -/
theorem Pair.child (laws : StateLaws σ) {s a : EqShape} {ty u : σ.Ty} {p : List Der.Step} {w w' x y : Owned} {n : Nat}
    {o : ObservationStep} {pt : Path} (P : Pair σ L I l r G G' s ty p w w') (hs : partStep L (.sel n) = some o)
    (hp : o.part σ w ty = some (pt, u)) (hp' : o.part σ w' ty = some (pt, u)) (hx : w.at? pt = some x)
    (hy : w'.at? pt = some y) (paths : ∀ q ∈ a.paths (p ++ [Der.Step.sel n]), q ∈ s.paths p)
    (lits : ∀ m ∈ a.parts 0 l r (p ++ [Der.Step.sel n]), m.holds I) :
    Pair σ L I l r G G' a u (p ++ [Der.Step.sel n]) x y where
  typed := part_typed laws P.typed hp hx
  typed' := part_typed laws P.typed' hp' hy
  holds q := by
    rw [List.map_append, List.append_assoc]
    exact (P.holds (.sel n :: q)).trans (leaf_step hs hp hx)
  holds' q := by
    rw [List.map_append, List.append_assoc]
    exact (P.holds' (.sel n :: q)).trans (leaf_step hs hp' hy)
  reads q hq := P.reads q (paths q hq)
  reads' q hq := P.reads' q (paths q hq)
  lits := lits

/-- A shape without an array. -/
def flatShape : EqShape → Bool
  | .empty | .int => true
  | .field _ part rest | .payload _ _ part rest => flatShape part && flatShape rest
  | .array _ _ => false

/-- A shape lists all that a comparison of two values of a type reads. -/
structure Compares (σ : StateSetting) (L : Labels) (s : EqShape) (ty : σ.Ty) : Prop where
  domain : EqualityDomain σ ty
  flat : flatShape s = true
  plain : ∀ p : List Der.Step, p.all (plainStep L) = true → ∀ q ∈ s.paths p, q.all (plainStep L) = true
  reads : ∀ {I : Interp} {l r : List Der.Step → Der.Atom} {G G' : List PathVal → Int} {p : List Der.Step}
    {w w' : Owned}, Pair σ L I l r G G' s ty p w w' → EqualityReads σ ty w w'

/-- A shape lists all that such a comparison reads below some steps of a type,
where the tags are compared beside it. -/
structure StepsCompare (σ : StateSetting) (L : Labels) (ty : σ.Ty) (ss : List (SStep × σ.Ty)) (s : EqShape) :
    Prop where
  domain : ∀ e ∈ ss, EqualityDomain σ e.2
  flat : flatShape s = true
  plain : ∀ p : List Der.Step, p.all (plainStep L) = true → ∀ q ∈ s.paths p, q.all (plainStep L) = true
  parts : ∀ {I : Interp} {l r : List Der.Step → Der.Atom} {G G' : List PathVal → Int} {p : List Der.Step}
    {w w' : Owned}, Pair σ L I l r G G' s ty p w w' →
    ((σ.variants ty).isSome = true → w.tag? = w'.tag? ∧
      ∀ t, labelAt L .tag = some t → I.val (l (p ++ [Der.Step.sel t])) = ((w.tag?.getD 0 : Nat) : Int)) →
    ∀ e ∈ ss, ∀ pt x y, (compareStep e.1).part σ w ty = some (pt, e.2) → w.at? pt = some x → w'.at? pt = some y →
      EqualityReads σ e.2 x y

theorem plain_append {p : List Der.Step} {n : Nat} (hp : p.all (plainStep L) = true)
    (hn : plainStep L (.sel n) = true) : (p ++ [Der.Step.sel n]).all (plainStep L) = true := by
  rw [List.all_append, hp]
  simp [hn]

theorem payload_variant {ty u : σ.Ty} {w : Owned} {vn f : String} {pt : Path}
    (h : (ObservationStep.payload vn f).part σ w ty = some (pt, u)) :
    ∃ vs, σ.variants ty = some vs ∧ w.tag?.isSome = true ∧ indexIn vn vs = w.tag? := by
  simp only [ObservationStep.part] at h
  split at h
  · next vs _ _ hv _ =>
    split at h
    · next held =>
      rw [Bool.and_eq_true, beq_iff_eq] at held
      exact ⟨vs, hv, held.1, held.2⟩
    · cases h
  · cases h

theorem shapeSteps_compares (laws : StateLaws σ) {E : Env σ} {part : Nat → σ.Ty → Tr σ (EqShape × Nat)} {ty : σ.Ty}
    (each : ∀ left u x, part left u = .ok x → Compares σ E.labels x.1 u) :
    ∀ (ss : List (SStep × σ.Ty)) (left : Nat) (x : EqShape × Nat),
      E.shapeSteps part (σ.variants ty) ss left = .ok x → StepsCompare σ E.labels ty ss x.1
  | [], left, x, h => by
    unfold Env.shapeSteps at h
    cases h
    exact ⟨fun _ he => (by cases he), rfl, fun _ _ _ hq => (by cases hq), fun _ _ _ he => (by cases he)⟩
  | (s, u) :: ss, left, x, h => by
    unfold Env.shapeSteps at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨c, hc, h⟩ := bind_ok h
    have A := each _ _ _ ha
    have B := shapeSteps_compares laws each ss _ _ hc
    have domain : ∀ e ∈ (s, u) :: ss, EqualityDomain σ e.2 := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact A.domain
      · exact B.domain e he
    cases s with
    | field f =>
      dsimp only at h
      obtain ⟨n, hn, h⟩ := bind_ok h
      cases pure_ok h
      have hl := labelAt_spec (label_ok hn)
      have hs : partStep E.labels (.sel n) = some (.field f) := by simp only [partStep, hl]
      have hq : plainStep E.labels (.sel n) = true := by simp only [plainStep, hl]
      refine ⟨domain, ?_, fun p hp q h => ?_, fun {I l r G G' p w w'} P tags e he pt x y hpt hx hy => ?_⟩
      · simp only [flatShape, A.flat, B.flat, Bool.and_self]
      · simp only [EqShape.paths] at h
        rcases List.mem_append.1 h with h | h
        · exact A.plain _ (plain_append hp hq) q h
        · exact B.plain p hp q h
      · have hpaths : (EqShape.field n a.1 c.1).paths p = a.1.paths (p ++ [Der.Step.sel n]) ++ c.1.paths p := rfl
        have hparts : (EqShape.field n a.1 c.1).parts 0 l r p =
            a.1.parts 0 l r (p ++ [Der.Step.sel n]) ++ c.1.parts 0 l r p := rfl
        rcases List.mem_cons.1 he with rfl | he
        · exact A.reads (P.child laws hs hpt hpt hx hy
            (fun q h => by rw [hpaths]; exact List.mem_append_left _ h)
            (fun m h => P.lits m (by rw [hparts]; exact List.mem_append_left _ h)))
        · exact B.parts (P.on (fun q h => by rw [hpaths]; exact List.mem_append_right _ h)
            (fun m h => P.lits m (by rw [hparts]; exact List.mem_append_right _ h))) tags e he pt x y hpt hx hy
    | payload vn f =>
      dsimp only at h
      split at h
      · next k hk =>
        obtain ⟨t, ht, h⟩ := bind_ok h
        obtain ⟨n, hn, h⟩ := bind_ok h
        cases pure_ok h
        have hl := labelAt_spec (label_ok hn)
        have hs : partStep E.labels (.sel n) = some (.payload vn f) := by simp only [partStep, hl]
        have hq : plainStep E.labels (.sel n) = true := by simp only [plainStep, hl]
        refine ⟨domain, ?_, fun p hp q h => ?_, fun {I l r G G' p w w'} P tags e he pt x y hpt hx hy => ?_⟩
        · simp only [flatShape, A.flat, B.flat, Bool.and_self]
        · simp only [EqShape.paths, List.append_nil] at h
          rcases List.mem_append.1 h with h | h
          · exact A.plain _ (plain_append hp hq) q h
          · exact B.plain p hp q h
        · have hpaths : (EqShape.payload t k (.field n a.1 .empty) c.1).paths p =
              (a.1.paths (p ++ [Der.Step.sel n]) ++ []) ++ c.1.paths p := rfl
          have hparts : (EqShape.payload t k (.field n a.1 .empty) c.1).parts 0 l r p =
              ((a.1.parts 0 l r (p ++ [Der.Step.sel n]) ++ []).map
                fun q => .bor (Der.variantLit (l (p ++ [Der.Step.sel t])) k false) q) ++ c.1.parts 0 l r p := rfl
          rcases List.mem_cons.1 he with rfl | he
          · obtain ⟨vs, hv, _, held⟩ := payload_variant hpt
            obtain ⟨same, tag⟩ := tags (by rw [hv]; rfl)
            have hpt' : (ObservationStep.payload vn f).part σ w' ty = some (pt, u) := by
              rw [← hpt]
              simp only [compareStep, ObservationStep.part, same]
            refine A.reads (P.child laws hs hpt hpt' hx hy
              (fun q h => by rw [hpaths, List.append_nil]; exact List.mem_append_left _ h) fun m h => ?_)
            have both := P.lits (.bor (Der.variantLit (l (p ++ [Der.Step.sel t])) k false) m) (by
              rw [hparts, List.append_nil]
              exact List.mem_append_left _ (List.mem_map_of_mem h))
            rcases (show (Der.variantLit (l (p ++ [Der.Step.sel t])) k false).holds I ∨ m.holds I from both) with no | yes
            · -- the left value holds the variant numbered `k`
              have number : w.tag? = some k := by
                rw [← held]
                rw [hv] at hk
                exact hk
              have value := tag t (label_ok ht)
              rw [number] at value
              have value : I.val (l (p ++ [Der.Step.sel t])) = (k : Int) := value
              simp only [Der.variantLit, Bool.false_eq_true, ↓reduceIte, Lit.holds, Der.Affine.sub_def,
                Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst, value] at no
              omega
            · exact yes
          · exact B.parts (P.on (fun q h => by rw [hpaths]; exact List.mem_append_right _ h)
              (fun m h => P.lits m (by rw [hparts]; exact List.mem_append_right _ h))) tags e he pt x y hpt hx hy
      · cases h
    | index _ => cases h

theorem eq_vars {a b : Der.Atom} : (Lit.eq (Affine.var a - Affine.var b)).holds I ↔ I.val a = I.val b := by
  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var]
  omega

/-- The shape computed for a type lists all of it. -/
theorem shapeOf_compares (laws : StateLaws σ) {E : Env σ} : ∀ (depth left : Nat) (ty : σ.Ty) (x : EqShape × Nat),
    E.shapeOf depth left ty = .ok x → Compares σ E.labels x.1 ty
  | 0, _, _, _, h => by
    unfold Env.shapeOf at h
    cases h
  | depth + 1, left, ty, x, h => by
    unfold Env.shapeOf at h
    split at h
    · cases h
    · next hc =>
      have node : σ.equalityNode ty = true := by
        cases hn : σ.equalityNode ty with
        | true => rfl
        | false => simp [hn] at hc
      split at h
      · next e hr =>
        split at h
        · next he =>
          cases h
          have none_ : σ.partSteps ty = [] := List.isEmpty_iff.1 he
          refine ⟨domain_of_steps laws node fun e he => (by rw [none_] at he; cases he), rfl,
            fun p hp q hq => ?_, fun {I l r G G' p w w'} P => ?_⟩
          · rw [List.mem_singleton.1 hq]
            exact hp
          · obtain ⟨lo, hi⟩ := e
            obtain ⟨b, s, z, rfl, _⟩ := laws.ranges w ty lo hi P.typed hr
            obtain ⟨b', s', z', rfl, _⟩ := laws.ranges w' ty lo hi P.typed' hr
            have same := eq_vars.1 (P.lits _ (List.mem_singleton.2 rfl))
            have here := P.holds []
            have here' := P.holds' []
            rw [List.append_nil] at here here'
            rw [P.reads p (List.mem_singleton.2 rfl), P.reads' p (List.mem_singleton.2 rfl), here, here'] at same
            have same : z = z' := same
            subst same
            exact reads_of_parts laws ⟨fun _ => rfl, fun _ => rfl⟩ fun e he => (by rw [none_] at he; cases he)
        · cases h
      · next hr =>
        obtain ⟨y, hy, h⟩ := bind_ok h
        have S := shapeSteps_compares laws (fun left u x hx => shapeOf_compares laws depth left u x hx) _ _ _ hy
        split at h
        · next hv =>
          obtain ⟨t, ht, h⟩ := bind_ok h
          cases pure_ok h
          have hlt := label_ok ht
          have hl := labelAt_spec hlt
          have hs : partStep E.labels (.sel t) = none := by simp only [partStep, hl]
          have hq : plainStep E.labels (.sel t) = true := by simp only [plainStep, hl]
          refine ⟨domain_of_steps laws node S.domain, by simp only [flatShape, S.flat, Bool.and_self],
            fun p hp q h => ?_, fun {I l r G G' p w w'} P => ?_⟩
          · rcases List.mem_append.1 (show q ∈ [p ++ [.sel t]] ++ y.1.paths p from h) with h | h
            · rw [List.mem_singleton.1 h]
              exact plain_append hp hq
            · exact S.plain p hp q h
          · have first : p ++ [.sel t] ∈ (EqShape.field t .int y.1).paths p :=
              List.mem_append_left _ (List.mem_singleton.2 rfl)
            obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.1 hv
            obtain ⟨hp1, t1, ps, rfl, _⟩ := laws.variants w ty vs P.typed hv
            obtain ⟨hp2, t2, qs, rfl, _⟩ := laws.variants w' ty vs P.typed' hv
            have value : I.val (l (p ++ [Der.Step.sel t])) = (t1 : Int) := by
              rw [P.reads _ first, List.map_append]
              refine (P.holds [.sel t]).trans ?_
              rw [leaf_end t hs]
              simp only [endLeaf, hl]
              rfl
            have value' : I.val (r (p ++ [Der.Step.sel t])) = (t2 : Int) := by
              rw [P.reads' _ first, List.map_append]
              refine (P.holds' [.sel t]).trans ?_
              rw [leaf_end t hs]
              simp only [endLeaf, hl]
              rfl
            have same := eq_vars.1 (P.lits (.eq (Affine.var (l (p ++ [Der.Step.sel t])) - Affine.var (r (p ++ [Der.Step.sel t]))))
              (List.mem_append_left _ (List.mem_singleton.2 rfl)))
            have same : t1 = t2 := by omega
            subst same
            refine reads_of_parts laws ⟨fun _ => rfl, fun h => by rw [hr] at h; cases h⟩ ?_
            refine S.parts (P.on (fun q h => List.mem_append_right _ h) fun m h =>
              P.lits m (List.mem_append_right _ h)) fun _ => ⟨rfl, fun t' ht' => ?_⟩
            rw [hlt] at ht'
            cases ht'
            exact value
        · next hv =>
          cases pure_ok h
          refine ⟨domain_of_steps laws node S.domain, S.flat, S.plain, fun {I l r G G' p w w'} P => ?_⟩
          refine reads_of_parts laws ⟨fun h => absurd h hv, fun h => by rw [hr] at h; cases h⟩ ?_
          exact S.parts P fun h => absurd h hv

/-- The comparisons of a shape's parts hold where the reads agree. -/
theorem parts_of_reads {l r : List Der.Step → Der.Atom} : ∀ (s : EqShape) (p : List Der.Step), flatShape s = true →
    (∀ q ∈ s.paths p, I.val (l q) = I.val (r q)) → ∀ m ∈ s.parts 0 l r p, m.holds I
  | .empty, _, _, _, m, hm => by cases hm
  | .int, p, _, h, m, hm => by
    rw [List.mem_singleton.1 hm]
    exact eq_vars.2 (h p (List.mem_singleton.2 rfl))
  | .field n part rest, p, hf, h, m, hm => by
    rw [flatShape, Bool.and_eq_true] at hf
    rcases List.mem_append.1 (show m ∈ part.parts 0 l r (p ++ [Der.Step.sel n]) ++ rest.parts 0 l r p from hm) with hm | hm
    · exact parts_of_reads part _ hf.1 (fun q hq => h q (List.mem_append_left _ hq)) m hm
    · exact parts_of_reads rest _ hf.2 (fun q hq => h q (List.mem_append_right _ hq)) m hm
  | .payload t k part rest, p, hf, h, m, hm => by
    rw [flatShape, Bool.and_eq_true] at hf
    rcases List.mem_append.1 (show m ∈ (part.parts 0 l r p).map (fun q => .bor (Der.variantLit (l (p ++ [Der.Step.sel t])) k false) q) ++
      rest.parts 0 l r p from hm) with hm | hm
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
      exact Or.inr (parts_of_reads part _ hf.1 (fun q hq => h q (List.mem_append_left _ hq)) m' hm')
    · exact parts_of_reads rest _ hf.2 (fun q hq => h q (List.mem_append_right _ hq)) m hm
  | .array _ _, _, hf, _, _, _ => by cases hf

/-! ## The comparison of two terms -/

variable {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting}

theorem allRead_ok {v : Nat} {p : List Der.Step} : ∀ {qs : List (List Der.Step)} {u : Unit}, allRead E C v p qs = .ok u →
    ∀ q ∈ qs, E.readAt C v (p ++ q) = .ok (atomOf E C v (p ++ q))
  | [], _, _, _, hq => by cases hq
  | q :: qs, _, h, q', hq => by
    unfold allRead at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    rcases List.mem_cons.1 hq with rfl | hq
    · unfold atomOf
      rw [ha]
    · exact allRead_ok h q' hq

theorem rangeUnder_hold (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} {p : List Der.Step} {ds : List Lit}
    {ty : σ.Ty} {ls : List Lit} (h : (rangeFacts E C v p ty).map (·.map (under ds)) = .ok ls)
    (give : (∀ d ∈ ds, d.holds I) →
      ∃ w, σ.typed w ty = true ∧ Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : ∀ m ∈ ls, m.holds I := by
  obtain ⟨rs, hrs, rfl⟩ := map_ok h
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  rw [holds_under]
  intro hh
  obtain ⟨w, ht, hs⟩ := give hh
  exact rangeFacts_hold laws R hrs ht hs m' hm'

theorem belowFacts_hold (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} :
    ∀ (q p : List Der.Step) (ds : List Lit) (ty : σ.Ty) (ls : List Lit), belowFacts E C v q p ds ty = .ok ls →
      ((∀ d ∈ ds, d.holds I) →
        ∃ w, σ.typed w ty = true ∧ Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) → ∀ m ∈ ls, m.holds I
  | [], p, ds, ty, ls, h, give => by
    unfold belowFacts at h
    exact rangeUnder_hold laws R h give
  | .sub _ :: _, _, _, _, ls, h, _ => by
    unfold belowFacts at h
    cases h
    intro m hm
    cases hm
  | .sel n :: q, p, ds, ty, ls, h, give => by
    -- the part the step selects of a value of the type
    have next : ∀ {o : ObservationStep} {i : Nat} {u : σ.Ty} {w : Owned}, partStep E.labels (.sel n) = some o →
        σ.typed w ty = true → Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty →
        o.part σ w ty = some ([i], u) →
        ∃ w, σ.typed w u = true ∧ Sub σ E.labels I v ((p ++ [Der.Step.sel n]).map (Der.Step.val I.val)) w u := by
      intro o i u w hs ht hw hp
      obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty u w o [i] ht hp)
      refine ⟨w', part_typed laws ht hp ha, fun q => ?_⟩
      rw [List.map_append, List.append_assoc]
      exact (hw (.sel n :: q)).trans (leaf_step hs hp ha)
    unfold belowFacts at h
    split at h
    · next fl hl =>
      split at h
      · next i u hf =>
        refine belowFacts_hold laws R q _ ds u ls h fun hh => ?_
        obtain ⟨w, ht, hw⟩ := give hh
        exact next (o := .field fl) (i := i) (by simp only [partStep, hl]) ht hw
          (by simp only [ObservationStep.part, hf, Option.map_some])
      · cases h
        intro m hm
        cases hm
    · next vn fl hl =>
      split at h
      · next k i u hk hf =>
        obtain ⟨a, ha, h⟩ := bind_ok h
        refine belowFacts_hold laws R q _ _ u ls h fun hh => ?_
        obtain ⟨w, ht, hw⟩ := give fun d hd => hh d (List.mem_append_left _ hd)
        obtain ⟨vs, hv, hk⟩ := Option.bind_eq_some_iff.1 hk
        obtain ⟨hp, t, ps, rfl, _⟩ := laws.variants w ty vs ht hv
        have tag : I.val a = (t : Int) := R.tag ha hw
        have held := hh _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
        simp only [Der.variantLit, ↓reduceIte, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub,
          Der.Affine.eval_var, Der.Affine.eval_ofConst, tag] at held
        have same : t = k := by omega
        subst same
        exact next (o := .payload vn fl) (i := i) (by simp only [partStep, hl]) ht hw
          (by simp [ObservationStep.part, hv, hf, hk, Owned.tag?])
      · cases h
        intro m hm
        cases hm
    · exact rangeUnder_hold laws R h give
    · cases h
      intro m hm
      cases hm

theorem operandFacts_hold (laws : StateLaws σ) (R : Reading E C f I) {need : Option (List Lit)} {v : Nat}
    {p : List Der.Step} {ty : σ.Ty}
    (give : C.needs = true → ∀ ds, need = some ds → (∀ d ∈ ds, d.holds I) →
      ∃ w, σ.typed w ty = true ∧ Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    ∀ (qs : List (List Der.Step)) (ls : List Lit), operandFacts E C need v p ty qs = .ok ls → ∀ m ∈ ls, m.holds I
  | [], ls, h => by
    unfold operandFacts at h
    cases h
    intro m hm
    cases hm
  | q :: qs, ls, h => by
    unfold operandFacts at h
    cases hn : C.needs with
    | false =>
      rw [hn] at h
      cases (show (.ok [] : Tr σ (List Lit)) = .ok ls from h)
      intro m hm
      cases hm
    | true =>
      cases hd : need with
      | none =>
        rw [hn, hd] at h
        cases (show (.ok [] : Tr σ (List Lit)) = .ok ls from h)
        intro m hm
        cases hm
      | some ds =>
        rw [hn, hd] at h
        dsimp only at h
        obtain ⟨as, has, h⟩ := bind_ok h
        obtain ⟨bs, hbs, h⟩ := bind_ok h
        cases pure_ok h
        intro m hm
        rcases List.mem_append.1 hm with hm | hm
        · exact belowFacts_hold laws R q p ds ty as has (give hn ds hd) m hm
        · exact operandFacts_hold laws R give qs bs (by rw [hd]; exact hbs) m hm

/-- The comparisons of the parts of two terms' values are the values' equality,
and what the types state of the parts holds. -/
theorem compareTr_den (laws : StateLaws σ) (R : Reading E C f I) {a b : Term} {x y : Res σ} {c : List Lit × List Lit}
    (X : Den E C f I x a) (Y : Den E C f I y b) (h : compareTr E C x y = .ok c) :
    (∀ u u', evalVal σ.toRelSetting f a = some u → evalVal σ.toRelSetting f b = some u' →
      ∃ t, evalRel σ.toRelSetting f (.cmp .eq a b) = some t ∧ evalRel σ.toRelSetting f (.cmp .ne a b) = some (!t) ∧
        ((Der.valueEq c.1).holds I ↔ t = true)) ∧ ∀ m ∈ c.2, m.holds I := by
  unfold compareTr at h
  split at h
  · next v p ty v' p' ty' hsx hsy =>
    split at h
    · next hc =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨htx, hty⟩, hst⟩ := hc
      have hst := laws.same_ty _ _ hst
      subst hst
      obtain ⟨s, hs, h⟩ := bind_ok h
      split at h
      · cases h
      · obtain ⟨_, hr, h⟩ := bind_ok h
        obtain ⟨_, hr', h⟩ := bind_ok h
        obtain ⟨fs, hfs, h⟩ := bind_ok h
        obtain ⟨gs, hgs, h⟩ := bind_ok h
        cases pure_ok h
        have S := shapeOf_compares laws _ _ _ _ hs
        have AX := X.part hsx
        have AY := Y.part hsy
        refine ⟨fun u u' hu hu' => ?_, fun m hm => ?_⟩
        · have ru := hu
          have ru' := hu'
          rw [AX.val] at ru
          rw [AY.val] at ru'
          obtain ⟨c0, t0, e0, w, h1, h2, rfl⟩ := valueOf_some ru
          obtain ⟨c1, t1, e1, w', h1', h2', rfl⟩ := valueOf_some ru'
          obtain ⟨sub, _, ht⟩ := (AX.read _ _ _ h1).2.2 w h2
          obtain ⟨sub', _, ht'⟩ := (AY.read _ _ _ h1').2.2 w' h2'
          have ht := ht htx
          have ht' := ht' hty
          have reads : ∀ q ∈ s.1.paths [], I.val (atomOf E C v (p ++ q)) =
              I.mem v (p.map (Der.Step.val I.val) ++ q.map (Der.Step.val I.val)) := fun q hq => by
            rw [R.read (allRead_ok hr q hq), List.map_append]
          have reads' : ∀ q ∈ s.1.paths [], I.val (atomOf E C v' (p' ++ q)) =
              I.mem v' (p'.map (Der.Step.val I.val) ++ q.map (Der.Step.val I.val)) := fun q hq => by
            rw [R.read (allRead_ok hr' q hq), List.map_append]
          have forth : (Der.valueEq (s.1.parts 0 (fun q => atomOf E C v (p ++ q))
              (fun q => atomOf E C v' (p' ++ q)) [])).holds I → eqValue w w' = true := by
            intro hold
            have P : Pair σ E.labels I (fun q => atomOf E C v (p ++ q)) (fun q => atomOf E C v' (p' ++ q))
                (fun q => I.mem v (p.map (Der.Step.val I.val) ++ q))
                (fun q => I.mem v' (p'.map (Der.Step.val I.val) ++ q)) s.1 ty [] w w' :=
              ⟨ht, ht', fun q => sub q, fun q => sub' q, reads, reads', holds_and.1 hold⟩
            exact laws.equal_values ty w w' ht ht' S.domain (S.reads P)
          have back : w.same w' = true → (Der.valueEq (s.1.parts 0 (fun q => atomOf E C v (p ++ q))
              (fun q => atomOf E C v' (p' ++ q)) [])).holds I := by
            intro same
            refine holds_and.2 (parts_of_reads s.1 [] S.flat fun q hq => ?_)
            rw [reads q hq, reads' q hq, sub, sub']
            exact leaf_same I.val q w w' ty same (S.plain [] rfl q hq)
          cases hw : Val.ofOwned w with
          | int m =>
            obtain ⟨b1, s1, rfl⟩ := rel_ofOwned_int hw
            obtain ⟨b2, s2, n, rfl⟩ := int_kind laws S.domain ht ht'
            have hw' : Val.ofOwned (.int b2 s2 n) = .int n := rfl
            rw [hw] at hu
            rw [hw'] at hu'
            refine ⟨decide (m = n), ?_, ?_, fun hold => ?_, fun eq => ?_⟩
            · simp only [evalRel, hu, hu', Cmp.eval]
            · simp only [evalRel, hu, hu', Cmp.eval, ne_eq, decide_not]
            · cases eqValue_same _ _ (forth hold)
              exact decide_eq_true rfl
            · exact back (equal_of_ints hw hw' (of_decide_eq_true eq))
          | other o =>
            cases hw' : Val.ofOwned w' with
            | int n =>
              obtain ⟨b2, s2, rfl⟩ := rel_ofOwned_int hw'
              obtain ⟨_, _, _, rfl⟩ := int_kind laws S.domain ht' ht
              cases hw
            | other o' =>
              rw [hw] at hu
              rw [hw'] at hu'
              cases ofOwned_other hw
              cases ofOwned_other hw'
              refine ⟨w.valueEq w', ?_, ?_, forth, fun eq => ?_⟩
              · simp only [evalRel, hu, hu']
              · simp only [evalRel, hu, hu']
              · cases eqValue_same _ _ eq
                exact back (same_refl w)
        · -- where an operand's needs hold, its version holds a value of its type
          have give : ∀ {r : Res σ} {t : Term} {v : Nat} {p : List Der.Step}, r.typed = true → AtDen E C f I r v p ty t →
              C.needs = true → ∀ ds, r.need = some ds → (∀ d ∈ ds, d.holds I) →
              ∃ w, σ.typed w ty = true ∧ Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty := by
            intro r t v p typed A hn ds hd hh
            obtain ⟨c, e, w, h1, h2, _⟩ := A.need hn ds hd hh
            obtain ⟨sub, _, ht⟩ := (A.read _ _ _ h1).2.2 w h2
            exact ⟨w, ht typed, sub⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact operandFacts_hold laws R (give htx AX) _ fs hfs m hm
          · exact operandFacts_hold laws R (give hty AY) _ gs hgs m hm
    · cases h
  · cases h

/-- What the types state of the parts a relation compares holds. -/
theorem comparedLits_hold (laws : StateLaws σ) (R : Reading E C f I) : ∀ r : Rel, ∀ m ∈ comparedLits E C r, m.holds I := by
  intro r
  induction r with
  | truth1 k a ih =>
    intro m hm
    unfold comparedLits at hm
    exact ih m hm
  | truth2 k a b iha ihb =>
    intro m hm
    unfold comparedLits at hm
    exact (List.mem_append.1 hm).elim (iha m) (ihb m)
  | cmp op a b =>
    intro m hm
    unfold comparedLits at hm
    split at hm
    · cases hm
    · split at hm
      · next x y hx hy =>
        split at hm
        · cases hm
        · split at hm
          · next c hc => exact (compareTr_den laws R (termTr_den laws R a x hx) (termTr_den laws R b y hy) hc).2 m hm
          · cases hm
      · cases hm
  | _ =>
    intro m hm
    unfold comparedLits at hm
    cases hm

end Kernel.ObligationProblem
