module

public import Whitefoot.DescribeProof.ClauseReads.OwedReads
public import Whitefoot.StateProof.Header.Invariants

/-!
# The reads of a clause whose reads begin among some names (part L8, #2189)

Where each read of a clause begins at one of the names `A`, and each through a
reference at one of `D` (`StatedRooted`), so does each root read in formation's
form (`stated_named`), and the clause reads through names of `D` only
(`statedRooted_through`). A use that selects a referent is a read through its
name (`uses_through`). The same holds of each read whose definedness the clause
owes, as the clause `readClause` that has the read alone.
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst ReadMapProof StateProof

variable {A D : String → Prop} {x : String}

/-! ## The names a clause reads through -/

mutual
theorem rooted_through {V : List String} : ∀ t : Term, Rooted A D V t → Through x t → x ∉ V ∧ D x
  | .lit .., _, h | .flt .., _, h | .name _, _, h => by simp [Through] at h
  | .entry t, r, h | .field t _, r, h | .payload t _ _, r, h | .measure t _, r, h => by
    simp only [Through] at h
    exact rooted_through t r h
  | .deref t, r, h => by
    simp only [Through] at h
    exact h.elim (r.1 x) (rooted_through t r.2)
  | .index a b, r, h | .add a b, r, h | .sub a b, r, h | .mul a b, r, h => by
    simp only [Through] at h
    exact h.elim (rooted_through a r.1) (rooted_through b r.2)
  | .row _ _ args, r, h => by
    simp only [Through] at h
    exact rooteds_through args r h

theorem rooteds_through {V : List String} : ∀ ts : Terms, RootedTs A D V ts → ThroughTs x ts → x ∉ V ∧ D x
  | .nil, _, h => by simp [ThroughTs] at h
  | .cons t r, hr, h => by
    simp only [ThroughTs] at h
    exact h.elim (rooted_through t hr.1) (rooteds_through r hr.2)
end

theorem relRooted_through {V : List String} : ∀ r : Rel, RelRooted A D V r → RelThrough x r → x ∉ V ∧ D x
  | .truth1 _ a, r, h => relRooted_through a r h
  | .truth2 _ a b, r, h => h.elim (relRooted_through a r.1) (relRooted_through b r.2)
  | .cmp _ a b, r, h | .defined _ a b, r, h | .paired a b, r, h =>
    h.elim (rooted_through a r.1) (rooted_through b r.2)
  | .isV t _ _, r, h | .unchanged t, r, h | .bare t, r, h => rooted_through t r h

theorem bindersRooted_through {leaf : Prop} : ∀ (bs : List Binder) (V : List String), BindersRooted A D V bs →
    BindersThrough x leaf bs → (x ∉ V ∧ D x) ∨ (x ∉ bs.map (·.var) ∧ leaf)
  | [], _, _, h => .inr ⟨by simp, h⟩
  | b :: bs, V, r, h => by
    rcases h with (h | h) | ⟨other, h⟩
    · exact .inl (rooted_through b.lo r.1.1 h)
    · exact .inl (rooted_through b.hi r.1.2 h)
    · rcases bindersRooted_through bs (b.var :: V) r.2 h with ⟨free, d⟩ | ⟨free, here⟩
      · exact .inl ⟨fun mem => free (List.mem_cons_of_mem _ mem), d⟩
      · refine .inr ⟨?_, here⟩
        rw [List.map_cons, List.mem_cons]
        exact fun mem => mem.elim (fun eq => other eq.symm) free

/-- A clause reads through no name but those its reads may begin at through a
reference. -/
theorem statedRooted_through : ∀ s : Stated, StatedRooted A D s → StatedThrough x s → D x
  | .rel r, h, t => (relRooted_through r h t).2
  | .range c, h, t => by
    rcases bindersRooted_through c.binders [] h.1 t with ⟨_, d⟩ | ⟨_, g, hg, t⟩
    · exact d
    · exact (relRooted_through g (h.2 g hg) t).2

/-! ## The uses that select a referent -/

mutual
private theorem term_uses_through {bs : List Binder} {u : ReadUse} (selects : u.selection.isSome = true) :
    ∀ (e : Bool) (t whole : Term), u ∈ Term.usesIn bs whole (t.normAt e) → Through u.root t
  | _, .lit .., _, hu => by simp [Term.normAt, Term.usesIn] at hu
  | _, .flt .., _, hu => by simp [Term.normAt, Term.usesIn] at hu
  | e, .name y, whole, hu => by
    have hu : u ∈ Term.usesIn bs whole (.name y) := by
      cases e <;> simpa only [Term.normAt, Term.usesIn, ite_true, Bool.false_eq_true, ite_false] using hu
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · cases List.mem_singleton.mp hu
      cases selects
  | _, .entry t, whole, hu => by
    simp only [Through]
    exact term_uses_through selects true t whole hu
  | e, .field t _, whole, hu => by
    simp only [Through]
    exact term_uses_through selects e t whole (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .payload t _ _, whole, hu => by
    simp only [Through]
    exact term_uses_through selects e t whole (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .measure t _, whole, hu => by
    simp only [Through]
    exact term_uses_through selects e t whole (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .deref t, whole, hu => by
    simp only [Through]
    rcases deref_uses (by simpa only [Term.normAt] using hu) with hb | hu
    · rw [bareName_norm] at hb
      exact .inl hb
    · exact .inr (term_uses_through selects e t whole hu)
  | e, .index t i, whole, hu => by
    simp only [Through]
    simp only [Term.normAt, Term.usesIn] at hu
    exact (List.mem_append.mp hu).imp (term_uses_through selects e t whole) (term_uses_through selects false i _)
  | _, .row _ _ args, _, hu => by
    simp only [Through]
    exact terms_uses_through selects args (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .add a b, _, hu => by
    simp only [Through]
    simp only [Term.normAt, Term.usesIn] at hu
    exact (List.mem_append.mp hu).imp (term_uses_through selects e a _) (term_uses_through selects e b _)
  | e, .sub a b, _, hu => by
    simp only [Through]
    simp only [Term.normAt, Term.usesIn] at hu
    exact (List.mem_append.mp hu).imp (term_uses_through selects e a _) (term_uses_through selects e b _)
  | e, .mul a b, _, hu => by
    simp only [Through]
    simp only [Term.normAt, Term.usesIn] at hu
    exact (List.mem_append.mp hu).imp (term_uses_through selects e a _) (term_uses_through selects e b _)

private theorem terms_uses_through {bs : List Binder} {u : ReadUse} (selects : u.selection.isSome = true) :
    ∀ ts : Terms, u ∈ Terms.usesIn bs (Terms.normAt ts) → ThroughTs u.root ts
  | .nil, hu => by simp [Terms.normAt, Terms.usesIn] at hu
  | .cons t r, hu => by
    simp only [ThroughTs]
    simp only [Terms.normAt, Terms.usesIn] at hu
    exact (List.mem_append.mp hu).imp (term_uses_through selects false t _) (terms_uses_through selects r)
end

private theorem rel_uses_through {bs : List Binder} {u : ReadUse} (selects : u.selection.isSome = true) :
    ∀ r : Rel, u ∈ r.readUses bs → RelThrough u.root r
  | .truth1 _ a, hu => rel_uses_through selects a hu
  | .truth2 _ a b, hu => (List.mem_append.mp hu).imp (rel_uses_through selects a) (rel_uses_through selects b)
  | .cmp _ a b, hu | .defined _ a b, hu | .paired a b, hu =>
    (List.mem_append.mp hu).imp (term_uses_through selects false a _) (term_uses_through selects false b _)
  | .isV t _ v, hu => term_uses_through selects false t (.payload (t.normAt false) v "") hu
  | .bare t, hu => term_uses_through selects false t _ hu
  | .unchanged t, hu =>
    (List.mem_append.mp hu).elim (term_uses_through selects false t _) (term_uses_through selects true t _)

private theorem binder_uses_through {u : ReadUse} (selects : u.selection.isSome = true) (leaf : Prop) :
    ∀ (rest scope : List Binder) (V : List String), BindersRooted A D V rest → u ∈ binderUses scope rest →
      BindersThrough u.root leaf rest ∧ u.root ∉ V
  | [], _, _, _, hu => by simp [binderUses] at hu
  | b :: rest, scope, V, h, hu => by
    simp only [binderUses, List.append_assoc] at hu
    rcases List.mem_append.mp hu with hu | hu
    · have through := term_uses_through selects false b.lo _ hu
      exact ⟨.inl (.inl through), (rooted_through b.lo h.1.1 through).1⟩
    · rcases List.mem_append.mp hu with hu | hu
      · have through := term_uses_through selects false b.hi _ hu
        exact ⟨.inl (.inr through), (rooted_through b.hi h.1.2 through).1⟩
      · obtain ⟨through, free⟩ := binder_uses_through selects leaf rest _ _ h.2 hu
        exact ⟨.inr ⟨fun eq => free (by rw [eq]; exact List.mem_cons_self), through⟩,
          fun mem => free (List.mem_cons_of_mem _ mem)⟩

private theorem through_leaf {leaf : Prop} (here : leaf) : ∀ bs : List Binder, x ∉ bs.map (·.var) →
    BindersThrough x leaf bs
  | [], _ => here
  | b :: bs, free => by
    rw [List.map_cons, List.mem_cons] at free
    exact .inr ⟨fun eq => free (.inl eq.symm), through_leaf here bs fun mem => free (.inr mem)⟩

/-- **A use that selects a referent is a read through its name.** -/
theorem uses_through : ∀ s : Stated, StatedRooted A D s → ∀ u ∈ s.readUses, u.selection.isSome = true →
    StatedThrough u.root s
  | .rel r, _, _, hu, selects => rel_uses_through selects r hu
  | .range c, h, u, hu, selects => by
    rcases List.mem_append.mp hu with hu | hu
    · exact (binder_uses_through selects _ c.binders [] [] h.1 hu).1
    · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.mp hu
      have through := rel_uses_through selects g hu
      exact through_leaf ⟨g, hg, through⟩ c.binders (relRooted_through g (h.2 g hg) through).1

/-! ## The root reads -/

mutual
private theorem formed_rooted {V : List String} {u : Term} :
    ∀ t : Term, u ∈ t.formedReads → Rooted A D V t → Rooted A D V u
  | .lit .., h, _ => by simp [Term.formedReads] at h
  | .flt .., h, _ => by simp [Term.formedReads] at h
  | .name _, h, r | .entry _, h, r => by
    simp only [Term.formedReads, List.mem_singleton] at h
    rw [h]
    exact r
  | .field t _, h, r | .payload t _ _, h, r | .measure t _, h, r => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_rooted t h r
    · rw [h]
      exact r
  | .deref t, h, r => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact formed_rooted t h r.2
    · rw [h]
      exact r
  | .index t i, h, r => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact formed_rooted t h r.1
    · exact formed_rooted i h r.2
    · rw [h]
      exact r
  | .row _ _ args, h, r => formeds_rooted args (by simpa only [Term.formedReads] using h) r
  | .add a b, h, r | .sub a b, h, r | .mul a b, h, r => by
    simp only [Term.formedReads, List.mem_append] at h
    exact h.elim (fun h => formed_rooted a h r.1) (fun h => formed_rooted b h r.2)

private theorem formeds_rooted {V : List String} {u : Term} :
    ∀ ts : Terms, u ∈ Terms.formedReads ts → RootedTs A D V ts → Rooted A D V u
  | .nil, h, _ => by simp [Terms.formedReads] at h
  | .cons t r, h, hr => by
    simp only [Terms.formedReads, List.mem_append] at h
    exact h.elim (fun h => formed_rooted t h hr.1) (fun h => formeds_rooted r h hr.2)
end

mutual
private theorem norm_rooted {V : List String} : ∀ (e : Bool) (t : Term), Rooted A D V t → Rooted A D V (t.normAt e)
  | _, .lit .., _ => by
    simp only [Term.normAt]
    trivial
  | _, .flt .., _ => by
    simp only [Term.normAt]
    trivial
  | e, .name _, h => by cases e <;> exact h
  | _, .entry t, h => by
    simp only [Term.normAt]
    exact norm_rooted true t h
  | e, .field t _, h => by
    simp only [Term.normAt]
    exact norm_rooted e t h
  | e, .payload t _ _, h => by
    simp only [Term.normAt]
    exact norm_rooted e t h
  | e, .measure t _, h => by
    simp only [Term.normAt]
    exact norm_rooted e t h
  | e, .deref t, h => by
    simp only [Term.normAt]
    refine ⟨fun y hy => ?_, norm_rooted e t h.2⟩
    rw [bareName_norm] at hy
    exact h.1 y hy
  | e, .index t i, h => by
    simp only [Term.normAt]
    exact ⟨norm_rooted e t h.1, norm_rooted false i h.2⟩
  | _, .row _ _ args, h => by
    simp only [Term.normAt]
    exact norms_rooted args h
  | e, .add a b, h => by
    simp only [Term.normAt]
    exact ⟨norm_rooted e a h.1, norm_rooted e b h.2⟩
  | e, .sub a b, h => by
    simp only [Term.normAt]
    exact ⟨norm_rooted e a h.1, norm_rooted e b h.2⟩
  | e, .mul a b, h => by
    simp only [Term.normAt]
    exact ⟨norm_rooted e a h.1, norm_rooted e b h.2⟩

private theorem norms_rooted {V : List String} : ∀ ts : Terms, RootedTs A D V ts → RootedTs A D V (Terms.normAt ts)
  | .nil, _ => by
    simp only [Terms.normAt]
    trivial
  | .cons t r, h => by
    simp only [Terms.normAt]
    exact ⟨norm_rooted false t h.1, norms_rooted r h.2⟩
end

private theorem read_rooted {V : List String} {u : Term} (t : Term) (h : u ∈ t.reads) (r : Rooted A D V t) :
    Rooted A D V u :=
  formed_rooted _ h (norm_rooted false t r)

private theorem rel_read_rooted {V : List String} {u : Term} : ∀ r : Rel, u ∈ r.reads → RelRooted A D V r →
    Rooted A D V u
  | .truth1 _ a, h, r => rel_read_rooted a h r
  | .truth2 _ a b, h, r =>
    (List.mem_append.1 h).elim (fun h => rel_read_rooted a h r.1) (fun h => rel_read_rooted b h r.2)
  | .cmp _ a b, h, r | .defined _ a b, h, r | .paired a b, h, r =>
    (List.mem_append.1 h).elim (fun h => read_rooted a h r.1) (fun h => read_rooted b h r.2)
  | .isV t _ _, h, r | .bare t, h, r => read_rooted t h r
  | .unchanged t, h, r =>
    (List.mem_append.1 h).elim (fun h => read_rooted t h r) (fun h => read_rooted (.entry t) h r)

private theorem root_named {V : List String} {t : Term} {ts : List Term} (r : Rooted A D V t)
    (h : t ∈ rootReadsOf V ts) : ∃ y, t.rootName? = some y ∧ A y := by
  cases name : t.rootName? with
  | none =>
    have free := (List.mem_filter.1 h).2
    rw [name] at free
    simp at free
  | some y =>
    have out := (root_free name h).2
    refine ⟨y, rfl, ?_⟩
    rcases HeaderInvariants.rootName_cases name with rfl | rfl | rfl | rfl
    · exact Or.resolve_left r out
    · exact Or.resolve_left r out
    · exact Or.resolve_left r.2 out
    · exact Or.resolve_left r.2 out

private theorem scoped_named {t : Term} {leaf : List Term} : ∀ (bs : List Binder) (V : List String),
    BindersRooted A D V bs →
    (∀ V' : List String, (∀ y, y ∈ V' ↔ y ∈ V ∨ y ∈ bs.map (·.var)) → ∀ u ∈ leaf, Rooted A D V' u) →
    t ∈ scopedRoots V leaf bs → ∃ y, t.rootName? = some y ∧ A y
  | [], V, _, rest, h => root_named (rest V (fun y => by simp) t (List.mem_filter.1 h).1) h
  | b :: bs, V, r, rest, h => by
    rcases List.mem_append.1 h with h | h
    · refine root_named (D := D) ?_ h
      rcases List.mem_append.1 (List.mem_filter.1 h).1 with mem | mem
      · exact read_rooted b.lo mem r.1.1
      · exact read_rooted b.hi mem r.1.2
    · refine scoped_named bs (b.var :: V) r.2 (fun V' same u hu => rest V' (fun y => ?_) u hu) h
      rw [same y, List.map_cons, List.mem_cons, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) (fun h => .inr (.inr h)),
        fun h => h.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inl h)) .inr)⟩

/-- **Each root read of a clause is of a name its reads may begin at.** -/
theorem stated_named {t : Term} : ∀ s : Stated, StatedRooted A D s → t ∈ s.rootReads →
    ∃ y, t.rootName? = some y ∧ A y
  | .rel r, h, ht => root_named (rel_read_rooted r (List.mem_filter.1 ht).1 h) ht
  | .range c, h, ht => by
    refine scoped_named c.binders [] h.1 (fun V' same u hu => ?_) ht
    have within : ∀ y, y ∈ c.binders.map (·.var) ↔ y ∈ V' := fun y => by
      rw [same y]
      simp
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hu
      exact rooted_mono (fun _ h => h) (fun _ h => h) within
        (rel_read_rooted g hu (h.2 g (List.mem_append_left _ hg)))
    · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hu
      exact rooted_mono (fun _ h => h) (fun _ h => h) within
        (rel_read_rooted g hu (h.2 g (List.mem_append_right _ hg)))

/-! ## The reads whose definedness a clause owes -/

/-- The clause that has one read alone, under the binders in scope at it. -/
def readClause (r : ScopedRead) : Stated :=
  .range { name := "", binders := r.binders, guards := [], concl := [.bare r.term] }

theorem readClause_roots (r : ScopedRead) (k : PlaceKind) (i : Nat) :
    (r.obligation k i).rootReads = (readClause r).rootReads := by
  obtain ⟨binders, term⟩ := r
  cases binders <;> simp [readClause, ScopedRead.obligation, Obligation.rootReads, Stated.rootReads, scopedRoots,
    Rel.reads]

theorem readClause_uses (r : ScopedRead) (k : PlaceKind) (i : Nat) :
    (r.obligation k i).readUses = (readClause r).readUses := by
  obtain ⟨binders, term⟩ := r
  cases binders <;> simp [readClause, ScopedRead.obligation, Obligation.readUses, Stated.readUses, binderUses,
    Rel.readUses]

theorem readClause_through {s : Stated} {r : ScopedRead} (hr : r ∈ s.owedSelections)
    (h : StatedThrough x (readClause r)) : StatedThrough x s := by
  have h : BindersThrough x (∃ g ∈ ([] ++ [Rel.bare r.term] : List Rel), RelThrough x g) r.binders := h
  refine selection_stated hr (h.mono ?_)
  rintro ⟨g, hg, through⟩
  have eq : g = .bare r.term := by simpa using hg
  rw [eq] at through
  exact through

private theorem binders_before {b : Binder} {post : List Binder} : ∀ (pre : List Binder) (V : List String),
    BindersRooted A D V (pre ++ b :: post) → BindersRooted A D V pre ∧
      ∀ V' : List String, (∀ y, y ∈ V ∨ y ∈ pre.map (·.var) ↔ y ∈ V') → Rooted A D V' b.lo ∧ Rooted A D V' b.hi
  | [], V, h => ⟨trivial, fun V' same => by
    have same : ∀ y, y ∈ V ↔ y ∈ V' := fun y => by
      rw [← same y]
      simp
    exact ⟨rooted_mono (fun _ h => h) (fun _ h => h) same h.1.1, rooted_mono (fun _ h => h) (fun _ h => h) same h.1.2⟩⟩
  | b' :: pre, V, h => by
    obtain ⟨before, ends⟩ := binders_before pre (b'.var :: V) h.2
    refine ⟨⟨h.1, before⟩, fun V' same => ends V' fun y => ?_⟩
    rw [← same y, List.map_cons, List.mem_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) (fun h => .inr (.inr h)),
      fun h => h.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inl h)) .inr)⟩

/-- A read whose definedness a clause owes begins where the clause's reads do. -/
theorem readClause_rooted : ∀ {s : Stated}, StatedRooted A D s → ∀ {r : ScopedRead}, r ∈ s.owedSelections →
    StatedRooted A D (readClause r)
  | .rel R, h, r, hr => by
    obtain ⟨u, mem, rfl⟩ := List.mem_map.1 hr
    refine ⟨trivial, fun g hg => ?_⟩
    have eq : g = .bare u := by simpa [readClause] using hg
    rw [eq]
    exact rel_read_rooted R (List.mem_filter.1 mem).1 h
  | .range c, h, r, hr => by
    obtain ⟨pre, b, post, eq, binders, mem⟩ := selection_at c.binders [] r hr
    rw [List.nil_append] at binders
    have whole : BindersRooted A D [] (pre ++ b :: post) := eq ▸ h.1
    obtain ⟨before, ends⟩ := binders_before pre [] whole
    obtain ⟨lo, hi⟩ := ends (pre.map (·.var)) fun y => by simp
    show BindersRooted A D [] r.binders ∧ ∀ g ∈ ([] ++ [Rel.bare r.term] : List Rel),
      RelRooted A D (r.binders.map (·.var)) g
    rw [binders]
    refine ⟨before, fun g hg => ?_⟩
    have eq : g = .bare r.term := by simpa using hg
    rw [eq]
    exact (List.mem_append.1 mem).elim (fun mem => read_rooted b.lo mem lo) (fun mem => read_rooted b.hi mem hi)

end ClauseRoots
end Kernel
