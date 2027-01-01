module

public import Whitefoot.StateProof.ReadMap.Clause

/-!
# A clause with its captured counts read from the arguments

REF-4 keeps a range argument's count with the reference, so a contract reads
it at the return whatever became of the storage. `Stated.withCounts` puts each
such count in the clause as a number. This file relates that clause, read in
the frame of the return, to the clause as written, read in the same frame
under a history that has the counted arguments valid (`CountHistory`). The
stores and what each root holds are the same in both, so nothing is said of a
store the program did not have.

The two readings differ at no read but the counts: a selection of any other
kind follows a reference on whose validity the two histories agree
(`CountedUse`). The general theorem of the rewrite over values
(`ReadMap.lean`) then applies to the clause as written.
-/

@[expose] public section


namespace Kernel
namespace ReadMapProof

open RelSubst

variable {σ : StateSetting}

/-! ## Counts and uses -/

/-- Each count is the length of the range its root holds, and the frame has
that reference valid. -/
def CountsRead (cs : ArgumentCounts) (g : RelFrame σ.toRelSetting) : Prop :=
  ∀ x n, cs x = some n → List.lookup x g.bound = none ∧
    ∃ e ty b es ks, g.lookup x = some e ∧ σ.refValid g.history e.root = true ∧ σ.referent e.ty = some ty ∧
      (σ.element ty).isSome = true ∧ e.held = .range b es ks ∧ n = Int.ofNat es.length

/-- A use the two readings treat alike: one with no selection, one of a count,
or one through a reference on which the two histories agree. -/
def CountedUse (cs : ArgumentCounts) (f : RelFrame σ.toRelSetting) (h : σ.History) (u : ReadUse) : Prop :=
  u.selection = none ∨ (∃ a n, u.term.directLength? = some (u.root, a) ∧ cs u.root = some n) ∨
    ∀ e, f.lookup u.root = some e → σ.refValid f.history e.root = σ.refValid h e.root

theorem CountedUse.frame {cs : ArgumentCounts} {f g : RelFrame σ.toRelSetting} {h : σ.History} {u : ReadUse}
    (use : CountedUse cs f h u) (roots : g.roots = f.roots) (history : g.history = f.history) :
    CountedUse cs g h u := by
  refine use.imp_right (Or.imp_right fun same e he => ?_)
  rw [history]
  refine same e ?_
  unfold RelFrame.lookup at he ⊢
  rwa [roots] at he

/-- What a term with a count in place of it is. -/
theorem count_shape {cs : ArgumentCounts} {t : Term} {n : Int}
    (h : (t.directLength?.bind fun p => cs p.1) = some n) :
    ∃ x, cs x = some n ∧ (t = .measure (.deref (.name x)) "len" ∨ t = .measure (.deref (.entry (.name x))) "len") := by
  obtain ⟨⟨x, a⟩, h1, h2⟩ := rel_bind_some h
  unfold Term.directLength? at h1
  split at h1
  · unfold Term.throughParameter? at h1
    split at h1
    · cases h1
      exact ⟨_, h2, Or.inl rfl⟩
    · cases h1
      exact ⟨_, h2, Or.inr rfl⟩
    · cases h1
  · cases h1

/-- A selection of what is no name's makes the uses of its operand. -/
theorem uses_deref {pre : List Binder} {whole t : Term} (hx : ∀ x, t ≠ .name x) (he : ∀ x, t ≠ .entry (.name x)) :
    Term.usesIn pre whole (.deref t) = Term.usesIn pre whole t := by
  cases t with
  | name x => exact absurd rfl (hx x)
  | entry u =>
    cases u with
    | name x => exact absurd rfl (he x)
    | _ => simp only [Term.usesIn]
  | _ => simp only [Term.usesIn]

mutual
/-- Every use a term makes has the term's binders for its scope. -/
theorem uses_scope {pre : List Binder} : ∀ (n whole : Term), ∀ u ∈ Term.usesIn pre whole n, u.scope = pre
  | .lit .., _, u, hu => by simp [Term.usesIn] at hu
  | .flt .., _, u, hu => by simp [Term.usesIn] at hu
  | .name x, whole, u, hu => by
    cases hx : pre.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨pre, x, whole, none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
  | .entry t, whole, u, hu => uses_scope t whole u (by simpa only [Term.usesIn] using hu)
  | .field t _, whole, u, hu => uses_scope t whole u (by simpa only [Term.usesIn] using hu)
  | .payload t _ _, whole, u, hu => uses_scope t whole u (by simpa only [Term.usesIn] using hu)
  | .measure t _, whole, u, hu => uses_scope t whole u (by simpa only [Term.usesIn] using hu)
  | .deref t, whole, u, hu => by
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have hu' : u = ⟨pre, x, whole, some false⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have hu' : u = ⟨pre, x, whole, some true⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
    rw [uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at hu
    exact uses_scope t whole u hu
  | .index t i, whole, u, hu => by
    have hu' : u ∈ Term.usesIn pre whole t ++ Term.usesIn pre i i := by simpa only [Term.usesIn] using hu
    exact (List.mem_append.1 hu').elim (uses_scope t whole u) (uses_scope i i u)
  | .row _ _ args, _, u, hu => uses_scopes args u (by simpa only [Term.usesIn] using hu)
  | .add a b, _, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := by simpa only [Term.usesIn] using hu
    exact (List.mem_append.1 hu').elim (uses_scope a a u) (uses_scope b b u)
  | .sub a b, _, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := by simpa only [Term.usesIn] using hu
    exact (List.mem_append.1 hu').elim (uses_scope a a u) (uses_scope b b u)
  | .mul a b, _, u, hu => by
    have hu' : u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b := by simpa only [Term.usesIn] using hu
    exact (List.mem_append.1 hu').elim (uses_scope a a u) (uses_scope b b u)

theorem uses_scopes {pre : List Binder} : ∀ ts : Terms, ∀ u ∈ Terms.usesIn pre ts, u.scope = pre
  | .nil, u, hu => by simp [Terms.usesIn] at hu
  | .cons t r, u, hu => by
    have hu' : u ∈ Term.usesIn pre t t ++ Terms.usesIn pre r := by simpa only [Terms.usesIn] using hu
    exact (List.mem_append.1 hu').elim (uses_scope t t u) (uses_scopes r u)
end

theorem rel_scope {pre : List Binder} : ∀ R : Rel, ∀ u ∈ R.readUses pre, u.scope = pre
  | .truth1 _ a, u, hu => rel_scope a u hu
  | .truth2 _ a b, u, hu => (List.mem_append.1 hu).elim (rel_scope a u) (rel_scope b u)
  | .cmp _ _ _, u, hu | .defined _ _ _, u, hu | .paired _ _, u, hu | .unchanged _, u, hu =>
    (List.mem_append.1 hu).elim (uses_scope _ _ u) (uses_scope _ _ u)
  | .isV _ _ _, u, hu | .bare _, u, hu => uses_scope _ _ u hu

/-! ## The counted term keeps the form -/

theorem measure_count {cs : ArgumentCounts} {t : Term} {k : String} {n : Int}
    (h : ((Term.measure t k).directLength?.bind fun p => cs p.1) = some n) :
    (Term.measure t k).withCounts cs = .lit 64 false n := by
  simp only [Term.withCounts, h]

theorem measure_other {cs : ArgumentCounts} {t : Term} {k : String}
    (h : ((Term.measure t k).directLength?.bind fun p => cs p.1) = none) :
    (Term.measure t k).withCounts cs = .measure (t.withCounts cs) k := by
  simp only [Term.withCounts, h]

mutual
theorem normal_counts {cs : ArgumentCounts} : ∀ n : Term, EntryNormal n → EntryNormal (n.withCounts cs)
  | .lit .., _ => by simp only [Term.withCounts]; trivial
  | .flt .., _ => by simp only [Term.withCounts]; trivial
  | .name _, _ => by simp only [Term.withCounts]; trivial
  | .entry t, h => by
    obtain ⟨x, rfl⟩ := h
    simp only [Term.withCounts]
    exact ⟨x, rfl⟩
  | .field t _, h => by simp only [Term.withCounts]; exact normal_counts t h
  | .payload t _ _, h => by simp only [Term.withCounts]; exact normal_counts t h
  | .deref t, h => by simp only [Term.withCounts]; exact normal_counts t h
  | .index t i, h => by simp only [Term.withCounts]; exact ⟨normal_counts t h.1, normal_counts i h.2⟩
  | .measure t k, h => by
    cases hc : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n => rw [measure_count hc]; trivial
    | none => rw [measure_other hc]; exact normal_counts t h
  | .row _ _ args, h => by simp only [Term.withCounts]; exact normals_counts args h
  | .add a b, h => by simp only [Term.withCounts]; exact ⟨normal_counts a h.1, normal_counts b h.2⟩
  | .sub a b, h => by simp only [Term.withCounts]; exact ⟨normal_counts a h.1, normal_counts b h.2⟩
  | .mul a b, h => by simp only [Term.withCounts]; exact ⟨normal_counts a h.1, normal_counts b h.2⟩

theorem normals_counts {cs : ArgumentCounts} : ∀ ts : Terms, EntryNormalTs ts → EntryNormalTs (ts.withCounts cs)
  | .nil, _ => by simp only [Terms.withCounts]; trivial
  | .cons t r, h => by simp only [Terms.withCounts]; exact ⟨normal_counts t h.1, normals_counts r h.2⟩
end

theorem isRow_counts {cs : ArgumentCounts} (n : Term) : (n.withCounts cs).isRow = n.isRow := by
  cases n with
  | measure t k =>
    cases hc : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n => rw [measure_count hc]; rfl
    | none => rw [measure_other hc]; rfl
  | _ => simp only [Term.withCounts, Term.isRow]

/-! ## Reads whose cursor is no root -/

section Unheld

variable {τ : RelSetting}

theorem part_unheld {c : Cursor} {i : Nat} {pre : Path} {r : Root} {hd : Held} :
    c.part i pre ≠ some (.held r hd) := by
  intro h
  cases c with
  | held s b =>
    cases b with
    | owned v =>
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 (show (v.at? (pre ++ [i])).map Cursor.value = _ from h)
      cases h
    | ref _ _ => cases (show (none : Option Cursor) = _ from h)
    | range _ _ _ => cases (show (none : Option Cursor) = _ from h)
  | value v =>
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 (show (v.at? (pre ++ [i])).map Cursor.value = _ from h)
    cases h
  | place s p =>
    have h' : (if (s.get? ⟨p.root, p.path ++ (pre ++ [i])⟩).isSome then
        some (Cursor.place s ⟨p.root, p.path ++ (pre ++ [i])⟩) else none) = some (.held r hd) := h
    split at h'
    · cases h'
    · cases h'
  | through _ _ => cases (show (none : Option Cursor) = _ from h)

theorem part_step_unheld {c : Cursor} {i : Nat} {pre : Path} {r : Root} {hd : Held} {t' ty : τ.Ty} {e e' : Bool}
    (h : (c.part i pre).map (fun c' => ((c', t', e') : ReadSoFar τ)) = some (.held r hd, ty, e)) : False := by
  obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact part_unheld h1

/-- Only a name reaches what a root holds: each step after it reaches a part of
a value or a place. -/
theorem step_unheld {f : RelFrame τ} {a : Bool} : ∀ t : Term, (∀ x, t ≠ .name x) → (∀ u, t ≠ .entry u) →
    ∀ r hd ty e, readAt τ f a t ≠ some (.held r hd, ty, e)
  | .name x, h, _, _, _, _, _, _ => h x rfl
  | .entry u, _, h, _, _, _, _, _ => h u rfl
  | .lit .., _, _, _, _, _, _, h => by rw [rel_readAt_lit] at h; cases h
  | .flt .., _, _, _, _, _, _, h => by rw [rel_readAt_flt] at h; cases h
  | .measure .., _, _, _, _, _, _, h => by rw [rel_readAt_measure] at h; cases h
  | .row .., _, _, _, _, _, _, h => by rw [rel_readAt_row] at h; cases h
  | .add .., _, _, _, _, _, _, h => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, _, _, _, _, _, h => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, _, _, _, _, _, h => by rw [rel_readAt_mul] at h; cases h
  | .field t fl, _, _, r, hd, ty, e, h => by
    rw [rel_readAt_field] at h
    obtain ⟨⟨c, u, b⟩, _, h⟩ := rel_bind_some h
    unfold stepField at h
    dsimp only at h
    split at h
    · exact part_step_unheld h
    · cases h
  | .payload t v fl, _, _, r, hd, ty, e, h => by
    rw [rel_readAt_payload] at h
    obtain ⟨⟨c, u, b⟩, _, h⟩ := rel_bind_some h
    unfold stepPayload at h
    dsimp only at h
    split at h
    · split at h
      · split at h
        · exact part_step_unheld h
        · cases h
      · cases h
    · cases h
  | .deref t, _, _, r, hd, ty, e, h => by
    rw [rel_readAt_deref] at h
    obtain ⟨⟨c, u, b⟩, _, h⟩ := rel_bind_some h
    cases c with
    | held s hh =>
      rw [deref_held] at h
      rcases derefHeld_map_placeLike h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | value v => rw [deref_nonHeld f a _ u b (by intro x hd h; cases h)] at h; cases h
    | place s p => rw [deref_nonHeld f a _ u b (by intro x hd h; cases h)] at h; cases h
    | through s hh => rw [deref_nonHeld f a _ u b (by intro x hd h; cases h)] at h; cases h
  | .index t i, _, _, r, hd, ty, e, h => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none _ _ hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some _ _ hz] at h
      obtain ⟨⟨c, u, b⟩, _, h⟩ := rel_bind_some h
      unfold stepIndex at h
      dsimp only at h
      split at h
      · split at h
        · split at h
          · cases h
          · cases h
        · cases h
      · split at h
        · split at h
          · exact part_step_unheld h
          · cases h
        · cases h

theorem name_held {f : RelFrame τ} {a : Bool} {x : String} {r : Root} {hd : Held} {ty : τ.Ty} {e : Bool}
    (h : readAt τ f a (.name x) = some (.held r hd, ty, e)) : ∃ e', f.lookup x = some e' ∧ e'.root = r := by
  simp only [readAt] at h
  split at h
  · cases h
  · split at h
    · next e' he =>
      cases h
      exact ⟨e', he, rfl⟩
    · have := (rel_constRead_shape h).1
      cases this

theorem name_history {f : RelFrame τ} {h : τ.History} (a : Bool) (x : String) :
    readAt τ f a (.name x) = readAt τ { f with history := h } a (.name x) := by
  simp only [readAt]
  rfl

/-- A selection of the referent is alike in two frames with the same stores,
wherever they agree on the validity of the reference it follows. -/
theorem deref_same {f : RelFrame τ} {h : τ.History} {a : Bool} (o : Option (ReadSoFar τ))
    (hv : ∀ r hd ty e, o = some (.held r hd, ty, e) → τ.refValid f.history r = τ.refValid h r) :
    o.bind (stepDeref τ f a) = o.bind (stepDeref τ { f with history := h } a) := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · show stepDeref τ f a (c, ty, e) = stepDeref τ { f with history := h } a (c, ty, e)
    cases c with
    | held r hd =>
      rw [deref_held f, deref_held { f with history := h }, hv r hd ty e rfl]
    | value v =>
      rw [deref_nonHeld f a _ ty e (by intro x hd h; cases h),
        deref_nonHeld { f with history := h } a _ ty e (by intro x hd h; cases h)]
    | place s p =>
      rw [deref_nonHeld f a _ ty e (by intro x hd h; cases h),
        deref_nonHeld { f with history := h } a _ ty e (by intro x hd h; cases h)]
    | through s hd =>
      rw [deref_nonHeld f a _ ty e (by intro x hd h; cases h),
        deref_nonHeld { f with history := h } a _ ty e (by intro x hd h; cases h)]

end Unheld

/-! ## A term and its counted form -/

section Counted

variable {f : RelFrame σ.toRelSetting} {h : σ.History} {cs : ArgumentCounts} {pre : List Binder}

/-- What a count's term reads where its argument is valid. -/
theorem count_read (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) {t : Term} {n : Int}
    (ht : (t.directLength?.bind fun p => cs p.1) = some n) :
    evalVal σ.toRelSetting { f with history := h } t = some (.int n) ∧
      typeOf σ.toRelSetting f.tyOf t = some (σ.int 64 false) := by
  obtain ⟨x, hx, shape⟩ := count_shape ht
  obtain ⟨free, e, ty, b, es, ks, root, live, ref, element, held, rfl⟩ := hc x n hx
  obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 element
  have len := hL.element_len ty el element
  have root' : f.lookup x = some e := root
  have free' : List.lookup x f.bound = none := free
  have live' : σ.refValid h e.root = true := live
  have hty : f.tyOf x = some e.ty := by
    unfold RelFrame.tyOf
    rw [free', root']
  have read : ∀ a, readAt σ.toRelSetting { f with history := h } a (.name x) =
      some (.held e.root (.range b es ks), e.ty, false) := by
    intro a
    rw [readAt_root (F := ({ f with history := h } : RelFrame σ.toRelSetting)) free root a, held]
  have sel : ∀ a r, stepDeref σ.toRelSetting { f with history := h } a
      (.held e.root (.range b es ks), e.ty, r) =
        some (.through (if a || r then f.entry else f.now) (.range b es ks), ty, r) := by
    intro a r
    rw [deref_held]
    show (derefHeld (σ := σ.toRelSetting) (σ.refValid h e.root) _ (.range b es ks) e.ty).map (relFlag r) = _
    rw [live']
    simp [derefHeld, ref, derefStep, relFlag]
  rcases shape with rfl | rfl
  · constructor
    · rw [rel_evalVal_measure, rel_readAt_deref, read, Option.bind_some, sel]
      rfl
    · simp [typeOf, hty, ref, len]
  · constructor
    · rw [rel_evalVal_measure, rel_readAt_deref, rel_readAt_entry, read, Option.map_some]
      show relMeasureOf σ.toRelSetting "len" (stepDeref σ.toRelSetting { f with history := h } false
        (.held e.root (.range b es ks), e.ty, true)) = _
      rw [sel]
      rfl
    · simp [typeOf, hty, ref, len]

mutual
theorem type_counts (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ n : Term, typeOf σ.toRelSetting f.tyOf (n.withCounts cs) = typeOf σ.toRelSetting f.tyOf n
  | .lit .. => by simp only [Term.withCounts]
  | .flt .. => by simp only [Term.withCounts]
  | .name _ => by simp only [Term.withCounts]
  | .entry t => by simp only [Term.withCounts, typeOf, type_counts hL hc t]
  | .field t _ => by simp only [Term.withCounts, typeOf, type_counts hL hc t]
  | .payload t _ _ => by simp only [Term.withCounts, typeOf, type_counts hL hc t]
  | .deref t => by simp only [Term.withCounts, typeOf, type_counts hL hc t]
  | .index t i => by simp only [Term.withCounts, typeOf, type_counts hL hc t]
  | .measure t k => by
    cases hn : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n =>
      rw [measure_count hn, (count_read hL hc hn).2]
      simp only [typeOf]
    | none =>
      rw [measure_other hn]
      simp only [typeOf, type_counts hL hc t]
  | .row _ _ args => by simp only [Term.withCounts, typeOf, types_counts hL hc args]
  | .add a b => by simp only [Term.withCounts, typeOf, type_counts hL hc a]
  | .sub a b => by simp only [Term.withCounts, typeOf, type_counts hL hc a]
  | .mul a b => by simp only [Term.withCounts, typeOf, type_counts hL hc a]

theorem types_counts (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ ts : Terms, typesOf σ.toRelSetting f.tyOf (ts.withCounts cs) = typesOf σ.toRelSetting f.tyOf ts
  | .nil => by simp only [Terms.withCounts]
  | .cons t r => by simp only [Terms.withCounts, typesOf, type_counts hL hc t, types_counts hL hc r]
end

/-- The step of a referent selection, given what its operand reads. -/
theorem counted_deref {t whole : Term} {a : Bool} (hn : EntryNormal t)
    (hw : (whole.directLength?.bind fun p => cs p.1) = none)
    (hu : ∀ u ∈ Term.usesIn pre whole (.deref t), CountedUse cs f h u)
    (ih : (∀ u ∈ Term.usesIn pre whole t, CountedUse cs f h u) →
      readAt σ.toRelSetting f a (t.withCounts cs) = readAt σ.toRelSetting { f with history := h } a t) :
    readAt σ.toRelSetting f a ((Term.deref t).withCounts cs) =
      readAt σ.toRelSetting { f with history := h } a (.deref t) := by
  have keep : ∀ x b, (⟨pre, x, whole, some b⟩ : ReadUse) ∈ Term.usesIn pre whole (.deref t) →
      ∀ e, f.lookup x = some e → σ.refValid f.history e.root = σ.refValid h e.root := by
    intro x b hm
    rcases hu _ hm with h1 | ⟨a, n, h1, h2⟩ | h1
    · cases h1
    · have h1' : whole.directLength? = some (x, a) := h1
      have h2' : cs x = some n := h2
      rw [h1', Option.bind_some, h2'] at hw
      cases hw
    · exact h1
  simp only [Term.withCounts]
  rw [rel_readAt_deref, rel_readAt_deref]
  by_cases hx : ∃ x, t = .name x
  · obtain ⟨x, rfl⟩ := hx
    simp only [Term.withCounts]
    rw [← name_history (f := f) (h := h) a x]
    refine deref_same _ fun r hd ty e ho => ?_
    obtain ⟨e', he, rfl⟩ := name_held ho
    exact keep x false (by simp [Term.usesIn]) e' he
  by_cases he : ∃ u, t = .entry u
  · obtain ⟨u, rfl⟩ := he
    obtain ⟨x, rfl⟩ := hn
    simp only [Term.withCounts]
    rw [rel_readAt_entry, rel_readAt_entry, ← name_history (f := f) (h := h) true x]
    refine deref_same _ fun r hd ty e ho => ?_
    obtain ⟨⟨c, u, b⟩, h1, h2⟩ := rel_map_some ho
    cases h2
    obtain ⟨e', he, rfl⟩ := name_held h1
    exact keep x true (by simp [Term.usesIn]) e' he
  · have eq := uses_deref (pre := pre) (whole := whole) (t := t) (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨_, h⟩)
    rw [ih (fun u hm => hu u (by rw [eq]; exact hm))]
    exact deref_same _ fun r hd ty e ho =>
      absurd ho (step_unheld t (fun x h => hx ⟨x, h⟩) (fun u h => he ⟨u, h⟩) r hd ty e)

theorem counted_index {t i : Term} {a : Bool}
    (ht : readAt σ.toRelSetting f a (t.withCounts cs) = readAt σ.toRelSetting { f with history := h } a t)
    (hi : evalVal σ.toRelSetting f (i.withCounts cs) = evalVal σ.toRelSetting { f with history := h } i) :
    readAt σ.toRelSetting f a ((Term.index t i).withCounts cs) =
      readAt σ.toRelSetting { f with history := h } a (.index t i) := by
  simp only [Term.withCounts]
  cases hz : (evalVal σ.toRelSetting { f with history := h } i).bind Val.asInt with
  | none => rw [rel_readAt_index_none _ _ hz, rel_readAt_index_none _ _ (by rw [hi]; exact hz)]
  | some z => rw [rel_readAt_index_some _ _ hz, rel_readAt_index_some _ _ (by rw [hi]; exact hz), ht]

mutual
/-- A read outside a count's term is the same read. -/
theorem counted_read (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ (n whole : Term) (a : Bool), EntryNormal n → (whole.directLength?.bind fun p => cs p.1) = none →
      (∀ u ∈ Term.usesIn pre whole n, CountedUse cs f h u) →
      readAt σ.toRelSetting f a (n.withCounts cs) = readAt σ.toRelSetting { f with history := h } a n
  | .lit .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_lit, rel_readAt_lit]
  | .flt .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_flt, rel_readAt_flt]
  | .name x, _, a, _, _, _ => by simp only [Term.withCounts]; exact name_history a x
  | .entry t, _, a, hn, _, _ => by
    obtain ⟨x, rfl⟩ := hn
    simp only [Term.withCounts]
    rw [rel_readAt_entry, rel_readAt_entry, ← name_history (f := f) (h := h) true x]
  | .field t fl, whole, a, hn, hw, hu => by
    simp only [Term.withCounts]
    rw [rel_readAt_field, rel_readAt_field, counted_read hL hc t whole a hn hw (by simpa only [Term.usesIn] using hu)]
  | .payload t v fl, whole, a, hn, hw, hu => by
    simp only [Term.withCounts]
    rw [rel_readAt_payload, rel_readAt_payload,
      counted_read hL hc t whole a hn hw (by simpa only [Term.usesIn] using hu)]
  | .deref t, whole, a, hn, hw, hu => counted_deref hn hw hu (counted_read hL hc t whole a hn hw)
  | .index t i, whole, a, hn, hw, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre whole t ++ Term.usesIn pre i i, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    exact counted_index (counted_read hL hc t whole a hn.1 hw fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      (counted_value hL hc i hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h)))
  | .measure t k, _, _, _, _, _ => by
    rw [rel_readAt_measure]
    cases hm : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n => rw [measure_count hm, rel_readAt_lit]
    | none => rw [measure_other hm, rel_readAt_measure]
  | .row .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_row, rel_readAt_row]
  | .add .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_add, rel_readAt_add]
  | .sub .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_sub, rel_readAt_sub]
  | .mul .., _, _, _, _, _ => by simp only [Term.withCounts]; rw [rel_readAt_mul, rel_readAt_mul]

theorem counted_value (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ n : Term, EntryNormal n → (∀ u ∈ Term.usesIn pre n n, CountedUse cs f h u) →
      evalVal σ.toRelSetting f (n.withCounts cs) = evalVal σ.toRelSetting { f with history := h } n
  | .lit .., _, _ => by simp only [Term.withCounts, evalVal]
  | .flt .., _, _ => by simp only [Term.withCounts, evalVal]
  | .name x, _, _ => by
    simp only [Term.withCounts, evalVal]
    rfl
  | .entry t, hn, _ => by
    obtain ⟨x, rfl⟩ := hn
    simp only [Term.withCounts, evalVal]
    rw [name_history (f := f) (h := h) true x]
  | .field t fl, hn, hu => by
    simp only [Term.withCounts]
    rw [rel_evalVal_field, rel_evalVal_field, rel_readAt_field, rel_readAt_field,
      counted_read hL hc t (.field t fl) false hn rfl (by simpa only [Term.usesIn] using hu)]
  | .payload t v fl, hn, hu => by
    simp only [Term.withCounts]
    rw [rel_evalVal_payload, rel_evalVal_payload, rel_readAt_payload, rel_readAt_payload,
      counted_read hL hc t (.payload t v fl) false hn rfl (by simpa only [Term.usesIn] using hu)]
  | .deref t, hn, hu => by
    have read := counted_deref (t := t) (whole := .deref t) (a := false) hn rfl hu
      (counted_read hL hc t (.deref t) false hn rfl)
    simp only [Term.withCounts] at read ⊢
    rw [rel_evalVal_deref, rel_evalVal_deref, read]
  | .index t i, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre (.index t i) t ++ Term.usesIn pre i i, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    have read := counted_index
      (counted_read hL hc t (.index t i) false hn.1 rfl fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      (counted_value hL hc i hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h)))
    simp only [Term.withCounts] at read ⊢
    rw [rel_evalVal_index, rel_evalVal_index, read]
  | .measure t k, hn, hu => by
    cases hm : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n =>
      rw [measure_count hm, (count_read hL hc hm).1]
      simp only [evalVal]
    | none =>
      rw [measure_other hm, rel_evalVal_measure, rel_evalVal_measure,
        counted_read hL hc t (.measure t k) false hn hm (by simpa only [Term.usesIn] using hu)]
  | .row r tys args, hn, hu => by
    have h1 := counted_values hL hc args hn (by simpa only [Term.usesIn] using hu)
    simp only [Term.withCounts, evalVal, types_counts hL hc args, h1]
    rfl
  | .add a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    simp only [Term.withCounts, evalVal,
      counted_value hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h)),
      counted_value hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))]
  | .sub a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    simp only [Term.withCounts, evalVal,
      counted_value hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h)),
      counted_value hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))]
  | .mul a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    simp only [Term.withCounts, evalVal,
      counted_value hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h)),
      counted_value hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))]

theorem counted_values (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ ts : Terms, EntryNormalTs ts → (∀ u ∈ Terms.usesIn pre ts, CountedUse cs f h u) →
      evalVals σ.toRelSetting f (ts.withCounts cs) = evalVals σ.toRelSetting { f with history := h } ts
  | .nil, _, _ => by simp only [Terms.withCounts, evalVals]
  | .cons t r, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre t t ++ Terms.usesIn pre r, CountedUse cs f h u := by
      simpa only [Terms.usesIn] using hu
    simp only [Terms.withCounts, evalVals,
      counted_value hL hc t hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h)),
      counted_values hL hc r hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))]
end

/-! ## The reads each form makes are defined together -/

/-- Reads are all defined in the frame of the return, or under the other history. -/
def DefinedAlike (f : RelFrame σ.toRelSetting) (h : σ.History) (a b : List Term) : Prop :=
  (∀ r ∈ a, r.definedIn σ.toRelSetting f = true) ↔
    ∀ r ∈ b, r.definedIn σ.toRelSetting { f with history := h } = true

theorem defined_one {n n' : Term} (hn : EntryNormal n) (hn' : EntryNormal n') (hr : Stepped n) (hr' : Stepped n')
    (same : n'.definedIn σ.toRelSetting f = n.definedIn σ.toRelSetting { f with history := h }) :
    DefinedAlike f h n'.formedReads n.formedReads := by
  unfold DefinedAlike
  rw [defined_read f hn' hr', defined_read { f with history := h } hn hr, same]

theorem defined_step {n n' : Term} (hn : EntryNormal n) (hn' : EntryNormal n')
    (h1 : n.hasStep = true) (h2 : n.endsInMeasure = false) (h3 : n'.hasStep = true) (h4 : n'.endsInMeasure = false)
    (same : readAt σ.toRelSetting f false n' = readAt σ.toRelSetting { f with history := h } false n) :
    DefinedAlike f h n'.formedReads n.formedReads :=
  defined_one hn hn' (Or.inr h1) (Or.inr h3) (by rw [definedIn_step _ _ h1 h2, definedIn_step _ _ h3 h4, same])

mutual
theorem counted_defined (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ n : Term, EntryNormal n → (∀ u ∈ Term.usesIn pre n n, CountedUse cs f h u) →
      DefinedAlike f h (n.withCounts cs).formedReads n.formedReads
  | .lit .., _, _ => by simp [Term.withCounts, DefinedAlike, Term.formedReads]
  | .flt .., _, _ => by simp [Term.withCounts, DefinedAlike, Term.formedReads]
  | .name x, _, _ => by
    simp only [Term.withCounts]
    exact defined_one (n := .name x) trivial trivial (Or.inl rfl) (Or.inl rfl)
      (by rw [definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl])
  | .entry t, hn, _ => by
    obtain ⟨x, rfl⟩ := hn
    simp only [Term.withCounts]
    exact defined_one (n := .entry (.name x)) ⟨x, rfl⟩ ⟨x, rfl⟩ (Or.inl rfl) (Or.inl rfl)
      (by rw [definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl])
  | .field t fl, hn, hu => by
    have read := counted_read hL hc (.field t fl) (.field t fl) false hn rfl hu
    have normal := normal_counts (cs := cs) (.field t fl) hn
    simp only [Term.withCounts] at read normal ⊢
    exact defined_step hn normal rfl rfl rfl rfl read
  | .payload t v fl, hn, hu => by
    have read := counted_read hL hc (.payload t v fl) (.payload t v fl) false hn rfl hu
    have normal := normal_counts (cs := cs) (.payload t v fl) hn
    simp only [Term.withCounts] at read normal ⊢
    exact defined_step hn normal rfl rfl rfl rfl read
  | .deref t, hn, hu => by
    have read := counted_read hL hc (.deref t) (.deref t) false hn rfl hu
    have normal := normal_counts (cs := cs) (.deref t) hn
    simp only [Term.withCounts] at read normal ⊢
    exact defined_step hn normal rfl rfl rfl rfl read
  | .index t i, hn, hu => by
    have read := counted_read hL hc (.index t i) (.index t i) false hn rfl hu
    have normal := normal_counts (cs := cs) (.index t i) hn
    simp only [Term.withCounts] at read normal ⊢
    exact defined_step hn normal rfl rfl rfl rfl read
  | .measure t k, hn, hu => by
    cases hm : ((Term.measure t k).directLength?.bind fun p => cs p.1) with
    | some n =>
      rw [measure_count hm]
      have all := (defined_read ({ f with history := h } : RelFrame σ.toRelSetting) (n := .measure t k) hn (Or.inr rfl)).2
        (by rw [definedIn_meas _ _ rfl rfl, (count_read hL hc hm).1]; rfl)
      exact ⟨fun _ => all, fun _ r hr => by simp [Term.formedReads] at hr⟩
    | none =>
      have value := counted_value hL hc (.measure t k) hn hu
      have normal := normal_counts (cs := cs) (.measure t k) hn
      rw [measure_other hm] at value normal ⊢
      exact defined_one hn normal (Or.inr rfl) (Or.inr rfl)
        (by rw [definedIn_meas _ _ rfl rfl, definedIn_meas _ _ rfl rfl, value])
  | .row _ _ args, hn, hu => by
    have all := counteds_defined hL hc args hn (by simpa only [Term.usesIn] using hu)
    simp only [Term.withCounts, Term.formedReads]
    exact all
  | .add a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    have ha := counted_defined hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h))
    have hb := counted_defined hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))
    simp only [Term.withCounts, Term.formedReads]
    exact defined_two ha hb
  | .sub a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    have ha := counted_defined hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h))
    have hb := counted_defined hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))
    simp only [Term.withCounts, Term.formedReads]
    exact defined_two ha hb
  | .mul a b, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre a a ++ Term.usesIn pre b b, CountedUse cs f h u := by
      simpa only [Term.usesIn] using hu
    have ha := counted_defined hL hc a hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h))
    have hb := counted_defined hL hc b hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))
    simp only [Term.withCounts, Term.formedReads]
    exact defined_two ha hb

theorem counteds_defined (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) :
    ∀ ts : Terms, EntryNormalTs ts → (∀ u ∈ Terms.usesIn pre ts, CountedUse cs f h u) →
      DefinedAlike f h (ts.withCounts cs).formedReads ts.formedReads
  | .nil, _, _ => by simp [Terms.withCounts, DefinedAlike, Terms.formedReads]
  | .cons t r, hn, hu => by
    have hu' : ∀ u ∈ Term.usesIn pre t t ++ Terms.usesIn pre r, CountedUse cs f h u := by
      simpa only [Terms.usesIn] using hu
    have ha := counted_defined hL hc t hn.1 fun u h => hu' u (List.mem_append.2 (Or.inl h))
    have hb := counteds_defined hL hc r hn.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))
    simp only [Terms.withCounts, Terms.formedReads]
    exact defined_two ha hb
end

/-- A term in formation's form and its counted form: one value, and reads
defined together. -/
theorem counted_term (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) (t : Term) (a : Bool)
    (hu : ∀ u ∈ Term.usesIn pre (t.normAt a) (t.normAt a), CountedUse cs f h u) :
    evalVal σ.toRelSetting f ((t.normAt a).withCounts cs) =
        evalVal σ.toRelSetting { f with history := h } (t.normAt a) ∧
      DefinedAlike f h ((t.normAt a).withCounts cs).reads (t.normAt a).formedReads := by
  have hn := normal_normAt a t
  refine ⟨counted_value hL hc _ hn hu, ?_⟩
  have same : ((t.normAt a).withCounts cs).reads = ((t.normAt a).withCounts cs).formedReads :=
    congrArg Term.formedReads (norm_of_normal _ (normal_counts _ hn))
  rw [same]
  exact counted_defined hL hc _ hn hu

/-- What the uses of a term have to agree on does not depend on the term they are part
of, where that is no count. -/
theorem counted_whole {w : Term} (hw : w.directLength? = none) : ∀ n w' : Term,
    (∀ u ∈ Term.usesIn pre w n, CountedUse cs f h u) → ∀ u ∈ Term.usesIn pre w' n, CountedUse cs f h u
  | .lit .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .flt .., _, _, u, hu => by simp [Term.usesIn] at hu
  | .name x, w', _, u, hu => by
    cases hx : pre.any (·.var == x) with
    | true => simp [Term.usesIn, hx] at hu
    | false =>
      have hu' : u = ⟨pre, x, w', none⟩ := by simpa [Term.usesIn, hx] using hu
      rw [hu']
      exact Or.inl rfl
  | .entry t, w', all, u, hu =>
    counted_whole hw t w' (by simpa only [Term.usesIn] using all) u (by simpa only [Term.usesIn] using hu)
  | .field t _, w', all, u, hu =>
    counted_whole hw t w' (by simpa only [Term.usesIn] using all) u (by simpa only [Term.usesIn] using hu)
  | .payload t _ _, w', all, u, hu =>
    counted_whole hw t w' (by simpa only [Term.usesIn] using all) u (by simpa only [Term.usesIn] using hu)
  | .measure t _, w', all, u, hu =>
    counted_whole hw t w' (by simpa only [Term.usesIn] using all) u (by simpa only [Term.usesIn] using hu)
  | .deref t, w', all, u, hu => by
    have moved : ∀ (x : String) (a : Bool), CountedUse cs f h ⟨pre, x, w, some a⟩ →
        CountedUse cs f h ⟨pre, x, w', some a⟩ := by
      intro x a use
      rcases use with none_ | ⟨b, n, len, _⟩ | same
      · cases none_
      · have len' : w.directLength? = some (x, b) := len
        rw [hw] at len'
        cases len'
      · exact Or.inr (Or.inr same)
    by_cases hx : ∃ x, t = .name x
    · obtain ⟨x, rfl⟩ := hx
      have hu' : u = ⟨pre, x, w', some false⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact moved x false (all ⟨pre, x, w, some false⟩ (by simp [Term.usesIn]))
    by_cases he : ∃ x, t = .entry (.name x)
    · obtain ⟨x, rfl⟩ := he
      have hu' : u = ⟨pre, x, w', some true⟩ := by simpa [Term.usesIn] using hu
      rw [hu']
      exact moved x true (all ⟨pre, x, w, some true⟩ (by simp [Term.usesIn]))
    rw [uses_deref (fun x h => hx ⟨x, h⟩) (fun x h => he ⟨x, h⟩)] at all hu
    exact counted_whole hw t w' all u hu
  | .index t i, w', all, u, hu => by
    have all' : ∀ u ∈ Term.usesIn pre w t ++ Term.usesIn pre i i, CountedUse cs f h u := by
      simpa only [Term.usesIn] using all
    have hu' : u ∈ Term.usesIn pre w' t ++ Term.usesIn pre i i := by simpa only [Term.usesIn] using hu
    exact (List.mem_append.1 hu').elim
      (counted_whole hw t w' (fun u h => all' u (List.mem_append.2 (Or.inl h))) u)
      fun h => all' u (List.mem_append.2 (Or.inr h))
  | .row .., _, all, u, hu => all u (by simpa only [Term.usesIn] using hu)
  | .add .., _, all, u, hu => all u (by simpa only [Term.usesIn] using hu)
  | .sub .., _, all, u, hu => all u (by simpa only [Term.usesIn] using hu)
  | .mul .., _, all, u, hu => all u (by simpa only [Term.usesIn] using hu)

/-- A relation and its counted form at one tuple. -/
theorem counted_rel (hL : StateLaws σ) (hc : CountsRead cs { f with history := h }) {V : List String} :
    ∀ R : Rel, RelShaped V R → (∀ u ∈ R.readUses pre, CountedUse cs f h u) →
      RelMeans f { f with history := h } (R.withCounts cs) R
  | .truth1 k a, hs, hu => by
    obtain ⟨h1, h2⟩ := counted_rel hL hc a hs hu
    refine ⟨?_, h2⟩
    show evalRel _ _ (.truth1 k (a.withCounts cs)) = evalRel _ _ (.truth1 k a)
    cases k <;> first | rfl | simp only [evalRel, h1]
  | .truth2 k a b, hs, hu => by
    have hu' : ∀ u ∈ a.readUses pre ++ b.readUses pre, CountedUse cs f h u := hu
    obtain ⟨h1, h2⟩ := counted_rel hL hc a hs.1 fun u h => hu' u (List.mem_append.2 (Or.inl h))
    obtain ⟨h3, h4⟩ := counted_rel hL hc b hs.2 fun u h => hu' u (List.mem_append.2 (Or.inr h))
    refine ⟨?_, defined_two h2 h4⟩
    show evalRel _ _ (.truth2 k (a.withCounts cs) (b.withCounts cs)) = evalRel _ _ (.truth2 k a b)
    cases k <;> first | rfl | simp only [evalRel, h1, h3]
  | .cmp op a b, hs, hu => by
    obtain ⟨ha, da⟩ := counted_term hL hc a false fun u h => hu u (List.mem_append.2 (Or.inl h))
    obtain ⟨hb, db⟩ := counted_term hL hc b false fun u h => hu u (List.mem_append.2 (Or.inr h))
    refine ⟨?_, defined_two da db⟩
    rw [← evalRel_nf { f with history := h } (.cmp op a b) hs]
    show evalRel _ _ (.cmp op ((a.normAt false).withCounts cs) ((b.normAt false).withCounts cs)) =
      evalRel _ _ (.cmp op (a.normAt false) (b.normAt false))
    simp only [evalRel, ha, hb]
  | .defined q a b, hs, hu => by
    obtain ⟨ha, da⟩ := counted_term hL hc a false fun u h => hu u (List.mem_append.2 (Or.inl h))
    obtain ⟨hb, db⟩ := counted_term hL hc b false fun u h => hu u (List.mem_append.2 (Or.inr h))
    refine ⟨?_, defined_two da db⟩
    rw [← evalRel_nf { f with history := h } (.defined q a b) hs]
    show evalRel _ _ (.defined q ((a.normAt false).withCounts cs) ((b.normAt false).withCounts cs)) =
      evalRel _ _ (.defined q (a.normAt false) (b.normAt false))
    simp only [evalRel, evalQuery, evalVals, typesOf, ha, hb, type_counts hL hc (a.normAt false),
      type_counts hL hc (b.normAt false)]
    rfl
  | .paired a b, hs, hu => by
    obtain ⟨ha, da⟩ := counted_term hL hc a false fun u h => hu u (List.mem_append.2 (Or.inl h))
    obtain ⟨hb, db⟩ := counted_term hL hc b false fun u h => hu u (List.mem_append.2 (Or.inr h))
    refine ⟨?_, defined_two da db⟩
    rw [← evalRel_nf { f with history := h } (.paired a b) hs]
    show evalRel _ _ (.paired ((a.normAt false).withCounts cs) ((b.normAt false).withCounts cs)) =
      evalRel _ _ (.paired (a.normAt false) (b.normAt false))
    rw [evalRel_paired, evalRel_paired, ha, hb]
  | .unchanged t, hs, hu => by
    obtain ⟨h0, d0⟩ := counted_term hL hc t false fun u h => hu u (List.mem_append.2 (Or.inl h))
    obtain ⟨h1, d1⟩ := counted_term hL hc t true fun u h => hu u (List.mem_append.2 (Or.inr h))
    refine ⟨?_, defined_two d0 d1⟩
    rw [← evalRel_nf { f with history := h } (.unchanged t) hs]
    show evalRel _ _ (.paired ((t.normAt false).withCounts cs) ((t.normAt true).withCounts cs)) =
      evalRel _ _ (.paired (t.normAt false) (t.normAt true))
    rw [evalRel_paired, evalRel_paired, h0, h1]
  | .isV t neg v, hs, hu => by
    have tested : ∀ u ∈ Term.usesIn pre (.payload (t.normAt false) v "") (t.normAt false), CountedUse cs f h u := hu
    have self := counted_whole (w := .payload (t.normAt false) v "") rfl (t.normAt false) (t.normAt false) tested
    obtain ⟨ht, dt⟩ := counted_term hL hc t false self
    refine ⟨?_, dt⟩
    rw [← evalRel_nf { f with history := h } (.isV t neg v) hs]
    show evalRel _ _ (.isV ((t.normAt false).withCounts cs) neg v) = evalRel _ _ (.isV (t.normAt false) neg v)
    refine evalRel_isV_sim neg v (isRow_counts _) (type_counts hL hc _) ht ?_
    cases hm : ((t.normAt false).directLength?.bind fun p => cs p.1) with
    | none => rw [counted_read hL hc _ _ false (normal_normAt false t) hm self]
    | some n =>
      obtain ⟨x, _, shape⟩ := count_shape hm
      rcases shape with shape | shape <;> rw [shape] at hm ⊢ <;>
        rw [measure_count hm, rel_readAt_lit, rel_readAt_measure]
  | .bare t, hs, hu => by
    obtain ⟨_, dt⟩ := counted_term hL hc t false hu
    refine ⟨?_, dt⟩
    rw [← evalRel_nf { f with history := h } (.bare t) hs]
    show evalRel _ _ (.bare ((t.normAt false).withCounts cs)) = evalRel _ _ (.bare (t.normAt false))
    have hn := normal_normAt false t
    have hu' : ∀ u ∈ Term.usesIn pre (t.normAt false) (t.normAt false), CountedUse cs f h u := hu
    generalize t.normAt false = n at hn hu' ⊢
    by_cases hr : ∃ q tys args, n = .row q tys args
    · obtain ⟨q, tys, args, rfl⟩ := hr
      have values := counted_values hL hc args hn (by simpa only [Term.usesIn] using hu')
      simp only [Term.withCounts, evalRel, evalQuery, values, types_counts hL hc args]
      rfl
    · have hr1 : ∀ q tys args, n ≠ .row q tys args := fun q tys args h => hr ⟨q, tys, args, h⟩
      have hr2 : ∀ q tys args, n.withCounts cs ≠ .row q tys args := by
        intro q tys args eq
        have row := isRow_counts (cs := cs) n
        rw [eq, Term.isRow_of_ne hr1] at row
        cases row
      rw [bare_none _ _ hr1, bare_none _ _ hr2]

end Counted

/-! ## A clause and its counted form -/

theorem under_append (cs : ArgumentCounts) (pre : List Binder) (b : Binder) :
    ArgumentCounts.under (ArgumentCounts.under cs pre) [b] = ArgumentCounts.under cs (pre ++ [b]) := by
  funext x
  unfold ArgumentCounts.under
  rw [List.any_append]
  cases h1 : [b].any (·.var == x) <;> cases h2 : pre.any (·.var == x) <;> rfl

theorem under_nil (cs : ArgumentCounts) : ArgumentCounts.under cs [] = cs := rfl

theorem CountsRead.bind {cs : ArgumentCounts} {g : RelFrame σ.toRelSetting} (hc : CountsRead cs g) (b : Binder)
    (z : Int) : CountsRead (ArgumentCounts.under cs [b]) (g.bind b.var z) := by
  intro x n hx
  cases hb : (b.var == x) with
  | true => simp [ArgumentCounts.under, hb] at hx
  | false =>
    have hx' : cs x = some n := by simpa [ArgumentCounts.under, hb] using hx
    obtain ⟨free, rest⟩ := hc x n hx'
    refine ⟨?_, rest⟩
    show List.lookup x ((b.var, z) :: g.bound) = none
    have ne : x ≠ b.var := fun eq => by rw [eq, beq_self_eq_true] at hb; cases hb
    rw [lookup_cons_ne ne]
    exact free

/-- What holds at each tuple of the binders and of their counted forms is alike
where it is at the last binder. -/
theorem counted_tuples (hL : StateLaws σ) {cs : ArgumentCounts} {f0 : RelFrame σ.toRelSetting} {h : σ.History}
    {all : List Binder} {P Q : RelFrame σ.toRelSetting → Prop}
    (leaf : ∀ f : RelFrame σ.toRelSetting, f.roots = f0.roots → f.history = f0.history →
      CountsRead (ArgumentCounts.under cs all) { f with history := h } → (P f ↔ Q { f with history := h })) :
    ∀ (bs pre : List Binder) (V : List String) (f : RelFrame σ.toRelSetting), all = pre ++ bs →
      f.roots = f0.roots → f.history = f0.history → BindersShaped V bs →
      CountsRead (ArgumentCounts.under cs pre) { f with history := h } →
      (∀ u ∈ binderUses pre bs, CountedUse (ArgumentCounts.under cs u.scope) f0 h u) →
      (eachTuple σ.toRelSetting P f (bindersWithCounts (ArgumentCounts.under cs pre) bs) ↔
        eachTuple σ.toRelSetting Q { f with history := h } bs)
  | [], pre, V, f, eq, roots, history, _, hc, _ => by
    rw [List.append_nil] at eq
    subst eq
    exact leaf f roots history hc
  | b :: bs, pre, V, f, eq, roots, history, hs, hc, hu => by
    have hu' : ∀ u ∈ (b.lo.readUses pre ++ b.hi.readUses pre) ++ binderUses (pre ++ [b]) bs,
        CountedUse (ArgumentCounts.under cs u.scope) f0 h u := hu
    have ends : ∀ t : Term, Shaped V t → (∀ u ∈ t.readUses pre, CountedUse (ArgumentCounts.under cs u.scope) f0 h u) →
        evalInt σ.toRelSetting f (t.norm.withCounts (ArgumentCounts.under cs pre)) =
          evalInt σ.toRelSetting { f with history := h } t := by
      intro t shaped uses
      refine evalInt_of_val (Eq.trans ?_ (evalVal_norm { f with history := h } t shaped).1)
      refine (counted_term (pre := pre) hL hc t false fun u hu => ?_).1
      have use := uses u hu
      rw [uses_scope _ _ u hu] at use
      exact use.frame roots history
    have hlo := ends b.lo hs.1.1 fun u h => hu' u (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl h))))
    have hhi := ends b.hi hs.1.2 fun u h => hu' u (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr h))))
    have next : ∀ z, eachTuple σ.toRelSetting P (f.bind b.var z)
          (bindersWithCounts (ArgumentCounts.under cs (pre ++ [b])) bs) ↔
        eachTuple σ.toRelSetting Q { f.bind b.var z with history := h } bs := fun z =>
      counted_tuples hL leaf bs (pre ++ [b]) (b.var :: V) (f.bind b.var z) (by rw [eq]; simp) roots history hs.2
        (by rw [← under_append]; exact hc.bind b z)
        fun u h => hu' u (List.mem_append.2 (Or.inr h))
    simp only [bindersWithCounts, under_append]
    show (∃ lo hi, evalInt σ.toRelSetting f (b.lo.norm.withCounts (ArgumentCounts.under cs pre)) = some lo ∧
        evalInt σ.toRelSetting f (b.hi.norm.withCounts (ArgumentCounts.under cs pre)) = some hi ∧
        ∀ z, lo ≤ z → z < hi → eachTuple σ.toRelSetting P (f.bind b.var z)
          (bindersWithCounts (ArgumentCounts.under cs (pre ++ [b])) bs)) ↔
      ∃ lo hi, evalInt σ.toRelSetting { f with history := h } b.lo = some lo ∧
        evalInt σ.toRelSetting { f with history := h } b.hi = some hi ∧
        ∀ z, lo ≤ z → z < hi → eachTuple σ.toRelSetting Q { f.bind b.var z with history := h } bs
    rw [hlo, hhi]
    constructor
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z h4 h5 => (next z).1 (h3 z h4 h5)⟩
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z h4 h5 => (next z).2 (h3 z h4 h5)⟩

/-- A relation's two forms, turned round for `concludes_congr`. -/
theorem RelMeans.symm {f g : RelFrame σ.toRelSetting} {a b : Rel} (m : RelMeans f g a b) : RelMeans g f b a :=
  ⟨m.1.symm, m.2.symm⟩

/-- A clause with its counts in place holds in the frame of the return exactly
where the clause as written holds under a history that has the counted
arguments valid. -/
theorem counted_holds (hL : StateLaws σ) {cs : ArgumentCounts} {f : RelFrame σ.toRelSetting} {h : σ.History}
    {s : Stated} (hs : StatedShaped s) (hc : CountsRead cs { f with history := h })
    (hu : ∀ u ∈ s.readUses, CountedUse (ArgumentCounts.under cs u.scope) f h u) :
    Holds σ.toRelSetting f (s.withCounts cs) ↔ Holds σ.toRelSetting { f with history := h } s := by
  cases s with
  | rel r =>
    have means := counted_rel (pre := []) hL hc r hs fun u hm => by
      have use := hu u hm
      rwa [rel_scope r u hm, under_nil] at use
    show evalRel _ _ _ = some true ↔ evalRel _ _ _ = some true
    rw [means.1]
  | range c =>
    obtain ⟨binders, rels⟩ := hs
    have hu' : ∀ u ∈ binderUses [] c.binders ++ (c.guards ++ c.concl).flatMap (Rel.readUses c.binders),
        CountedUse (ArgumentCounts.under cs u.scope) f h u := hu
    refine (holdsFrom_each _ f).trans (Iff.trans ?_ (holdsFrom_each c.binders { f with history := h }).symm)
    refine counted_tuples hL (cs := cs) (f0 := f) (h := h) (all := c.binders) (fun g roots history counts => ?_)
      c.binders [] [] f rfl rfl rfl binders hc fun u hm => hu' u (List.mem_append.2 (Or.inl hm))
    have means : ∀ r ∈ c.guards ++ c.concl,
        RelMeans { g with history := h } g r (r.withCounts (ArgumentCounts.under cs c.binders)) := fun r hr =>
      (counted_rel (pre := c.binders) hL counts r (rels r hr) fun u hm => by
        have use := hu' u (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨r, hr, hm⟩)))
        rw [rel_scope r u hm] at use
        exact use.frame roots history).symm
    have each : ∀ r ∈ c.concl, (concludes σ.toRelSetting { g with history := h } c.guards r ↔
        concludes σ.toRelSetting g (c.guards.map (·.withCounts (ArgumentCounts.under cs c.binders)))
          (r.withCounts (ArgumentCounts.under cs c.binders))) := fun r hr =>
      concludes_congr (T := fun r => r.withCounts (ArgumentCounts.under cs c.binders))
        (fun x hx => means x (List.mem_append.2 (Or.inl hx))) (means r (List.mem_append.2 (Or.inr hr)))
    constructor
    · intro all r hr
      exact (each r hr).2 (all _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    · intro all r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact (each r hr).1 (all r hr)

/-! ## The counts of a contract -/

theorem countsRead_contract {c : Contract} {f : RelFrame σ.toRelSetting} {h : σ.History}
    (revalidated : CountHistory σ c f h) : CountsRead (contractCount σ c f) { f with history := h } := by
  intro x n hx
  obtain ⟨free, e, ty, b, es, ks, root, ref, captured, held, _, count⟩ := contractCount_spec hx
  unfold StateSetting.capturesLength at captured
  rw [Bool.and_eq_true] at captured
  exact ⟨free, e, ty, b, es, ks, root, revalidated.2 x e n root hx, ref, captured.2, held, count⟩

/-- Each read of a contract's clause with a source is a use the two readings
treat alike. -/
theorem countedUse_of_source {c : Contract} {f : RelFrame σ.toRelSetting} {h : σ.History} {u : ReadUse}
    {physical selected : Prop} (revalidated : CountHistory σ c f h)
    (source : u.ContractSource σ c f physical selected) :
    CountedUse (ArgumentCounts.under (contractCount σ c f) u.scope) f h u := by
  rcases source with ⟨available, _⟩ | ⟨param, free, fresh, count, _⟩
  · cases sel : u.selection with
    | none => exact Or.inl sel
    | some early =>
      refine Or.inr (Or.inr fun e he => ?_)
      unfold ReadUse.available at available
      rw [sel] at available
      obtain ⟨e', _, _, he', live, _⟩ := available
      cases Option.some.inj (he'.symm.trans he)
      rw [live, revalidated.1 _ live]
  · obtain ⟨n, value⟩ := count.contract param free
    obtain ⟨early, _, _, _, _, _, _, direct, _⟩ := count
    refine Or.inr (Or.inl ⟨early, n, direct, ?_⟩)
    have outside : u.scope.any (·.var == u.root) = false := by
      simpa [List.any_eq_false] using fresh
    unfold ArgumentCounts.under
    rw [outside]
    exact value

/-- **A contract's clause at the return**: with its counts in place in the
frame of the return, and as written under a history that has the counted
arguments valid. -/
theorem contract_holds (hL : StateLaws σ) {c : Contract} {f : RelFrame σ.toRelSetting} {h : σ.History} {s : Stated}
    (hs : StatedShaped s) (revalidated : CountHistory σ c f h)
    (sources : ∀ u ∈ s.readUses, ∃ physical selected, u.ContractSource σ c f physical selected) :
    Holds σ.toRelSetting f (s.withCounts (contractCount σ c f)) ↔
      Holds σ.toRelSetting { f with history := h } s :=
  counted_holds hL hs (countsRead_contract revalidated) fun u hu => by
    obtain ⟨_, _, source⟩ := sources u hu
    exact countedUse_of_source revalidated source

end ReadMapProof
end Kernel
