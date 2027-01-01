module

public import Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.EntryReturnStatements
public import Whitefoot.StateProof.OwedDefined
public import Whitefoot.StateProof.ReadMap.Counts
public import Whitefoot.StateProof.ReadMap.Through

/-!
# The parameters an exit's obligations read through (part L8)

An obligation of a function's end and the contract reads EFF-5 compared are two
views of one clause: the obligation is of the clause as written, its reads in
formation's form (`Obligation.rootReads`), and the contract read is a use of the
clause read through the result (`Stated.readUses` of `Ensures.atResult`). A read
through a parameter in the first is one in the second (`owed_read_used`),
where no binder of the clause's route has the parameter's name: a clause reads
through a name outside its own binders (`StatedThrough`), and a capture-avoiding
substitution of other names keeps the read (`subst_used`).
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst ReadMapProof

/-! ## A root read is one -/

section Reads

variable {x : String}

/-- A read of a root through the parameter `x` reads through the name. -/
theorem parameter_through {t : Term} {atEntry : Bool} (h : t.throughParameter? = some (x, atEntry)) :
    t.rootName? = some x ∧ Through x t := by
  unfold Term.throughParameter? at h
  split at h
  · cases h
    exact ⟨rfl, .inl rfl⟩
  · cases h
    exact ⟨rfl, .inl rfl⟩
  · cases h

theorem root_free {t : Term} {bound : List String} {ts : List Term} (root : t.rootName? = some x)
    (h : t ∈ rootReadsOf bound ts) : t ∈ ts ∧ x ∉ bound := by
  obtain ⟨mem, free⟩ := List.mem_filter.1 h
  rw [root] at free
  exact ⟨mem, by simpa using free⟩

private theorem scoped_through {t : Term} (root : t.rootName? = some x) (ht : Through x t) {leaf : List Term} :
    ∀ (bs : List Binder) (bound : List String), t ∈ scopedRoots bound leaf bs →
      x ∉ bound ∧ BindersThrough x (t ∈ leaf) bs
  | [], _, h => (root_free root h).symm
  | b :: bs, bound, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨mem, free⟩ := root_free root h
      exact ⟨free, .inl (ends_through ht mem)⟩
    · obtain ⟨free, rest⟩ := scoped_through root ht bs _ h
      exact ⟨fun mem => free (List.mem_cons_of_mem _ mem),
        .inr ⟨fun eq => free (by rw [eq]; exact List.mem_cons_self), rest⟩⟩

theorem stated_through {t : Term} (root : t.rootName? = some x) (ht : Through x t) :
    ∀ s : Stated, t ∈ s.rootReads → StatedThrough x s
  | .rel r, h => rel_through ht r (root_free root h).1
  | .range c, h => (scoped_through root ht c.binders [] h).2.mono fun mem => by
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
      exact ⟨g, List.mem_append_left _ hg, rel_through ht g mem⟩
    · obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
      exact ⟨g, List.mem_append_right _ hg, rel_through ht g mem⟩

/-- A name that a read whose definedness a clause owes reads through, with the
binders in scope at the read, the clause reads through. -/
theorem selection_stated {s : Stated} {r : ScopedRead} (hr : r ∈ s.owedSelections)
    (here : BindersThrough x (Through x r.term) r.binders) : StatedThrough x s := by
  cases s with
  | rel R =>
    obtain ⟨u, mem, rfl⟩ := List.mem_map.1 hr
    exact rel_through here R (List.mem_filter.1 mem).1
  | range c =>
    obtain ⟨pre, b, post, eq, binders, mem⟩ := selection_at c.binders [] r hr
    rw [binders, List.nil_append] at here
    show BindersThrough x _ c.binders
    rw [eq]
    exact (here.mono fun h => ends_through h mem).before

/-- A read whose definedness a clause owes reads through no other name than the
clause does. -/
private theorem selection_through {t : Term} (root : t.rootName? = some x) (ht : Through x t) {k : PlaceKind} {i : Nat}
    {s : Stated} {r : ScopedRead} (hr : r ∈ s.owedSelections) (h : t ∈ (r.obligation k i).rootReads) :
    StatedThrough x s := by
  have h : t ∈ scopedRoots [] r.term.reads r.binders := by
    obtain ⟨binders, term⟩ := r
    cases binders with
    | nil => exact h
    | cons b bs => exact h
  exact selection_stated hr ((scoped_through root ht _ _ h).2.mono (term_through ht))

end Reads

/-! ## The uses of a clause that reads through a name -/

/-- One of the uses selects the referent of `x`. -/
def UsedThrough (x : String) (us : List ReadUse) : Prop := ∃ u ∈ us, u.root = x ∧ u.selection.isSome = true

section Used

variable {x : String}

theorem UsedThrough.left {us vs : List ReadUse} (h : UsedThrough x us) : UsedThrough x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩

theorem UsedThrough.right {us vs : List ReadUse} (h : UsedThrough x vs) : UsedThrough x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

private theorem norm_bare : ∀ (t : Term) (e : Bool), bareName t = some x →
    t.normAt e = .name x ∨ t.normAt e = .entry (.name x)
  | .name y, e, h => by
    have hy : y = x := Option.some.inj h
    subst hy
    cases e
    · exact .inl rfl
    · exact .inr rfl
  | .entry t, _, h => norm_bare t true h
  | .lit .., _, h | .flt .., _, h | .field .., _, h | .payload .., _, h | .deref _, _, h | .index .., _, h
  | .measure .., _, h | .row .., _, h | .add .., _, h | .sub .., _, h | .mul .., _, h => by simp [bareName] at h

private theorem through_plain : ∀ t : Term, Through x t → bareName t = none
  | .name _, h => by simp [Through] at h
  | .entry t, h => through_plain t (by simpa only [Through] using h)
  | .lit .., _ | .flt .., _ | .field .., _ | .payload .., _ | .deref _, _ | .index .., _ | .measure .., _
  | .row .., _ | .add .., _ | .sub .., _ | .mul .., _ => rfl

private theorem deref_keeps {bs : List Binder} {whole s : Term} {u : ReadUse} (plain : bareName s = none)
    (h : u ∈ Term.usesIn bs whole s) : u ∈ Term.usesIn bs whole (.deref s) := by
  cases s with
  | name y => cases plain
  | entry t =>
    cases t with
    | name y => cases plain
    | _ => simpa only [Term.usesIn] using h
  | _ => simpa only [Term.usesIn] using h

mutual
private theorem term_used {bs : List Binder} :
    ∀ (e : Bool) (t whole : Term), Through x t → UsedThrough x (Term.usesIn bs whole (t.normAt e))
  | _, .lit .., _, h | _, .flt .., _, h | _, .name _, _, h => by simp [Through] at h
  | _, .entry t, whole, h => by
    simp only [Term.normAt]
    exact term_used true t whole (by simpa only [Through] using h)
  | e, .field t _, whole, h => by
    simp only [Term.normAt, Term.usesIn]
    exact term_used e t whole (by simpa only [Through] using h)
  | e, .payload t _ _, whole, h => by
    simp only [Term.normAt, Term.usesIn]
    exact term_used e t whole (by simpa only [Through] using h)
  | e, .measure t _, whole, h => by
    simp only [Term.normAt, Term.usesIn]
    exact term_used e t whole (by simpa only [Through] using h)
  | e, .deref t, whole, h => by
    simp only [Term.normAt]
    simp only [Through] at h
    rcases h with h | h
    · rcases norm_bare t e h with eq | eq
      · rw [eq]
        exact ⟨⟨bs, x, whole, some false⟩, by simp [Term.usesIn], rfl, rfl⟩
      · rw [eq]
        exact ⟨⟨bs, x, whole, some true⟩, by simp [Term.usesIn], rfl, rfl⟩
    · obtain ⟨u, mem, hu⟩ := term_used e t whole h
      exact ⟨u, deref_keeps (by rw [bareName_norm]; exact through_plain t h) mem, hu⟩
  | e, .index t i, whole, h => by
    simp only [Term.normAt, Term.usesIn]
    simp only [Through] at h
    rcases h with h | h
    · exact (term_used e t whole h).left
    · exact (term_used false i _ h).right
  | _, .row _ _ args, _, h => by
    simp only [Term.normAt, Term.usesIn]
    exact terms_used args (by simpa only [Through] using h)
  | e, .add a b, _, h => by
    simp only [Term.normAt, Term.usesIn]
    simp only [Through] at h
    rcases h with h | h
    · exact (term_used e a _ h).left
    · exact (term_used e b _ h).right
  | e, .sub a b, _, h => by
    simp only [Term.normAt, Term.usesIn]
    simp only [Through] at h
    rcases h with h | h
    · exact (term_used e a _ h).left
    · exact (term_used e b _ h).right
  | e, .mul a b, _, h => by
    simp only [Term.normAt, Term.usesIn]
    simp only [Through] at h
    rcases h with h | h
    · exact (term_used e a _ h).left
    · exact (term_used e b _ h).right

private theorem terms_used {bs : List Binder} :
    ∀ ts : Terms, ThroughTs x ts → UsedThrough x (Terms.usesIn bs (Terms.normAt ts))
  | .nil, h => by simp [ThroughTs] at h
  | .cons t r, h => by
    simp only [Terms.normAt, Terms.usesIn]
    simp only [ThroughTs] at h
    rcases h with h | h
    · exact (term_used false t _ h).left
    · exact (terms_used r h).right
end

private theorem read_used {bs : List Binder} {t : Term} (h : Through x t) : UsedThrough x (t.readUses bs) :=
  term_used false t _ h

private theorem rel_used {bs : List Binder} : ∀ r : Rel, RelThrough x r → UsedThrough x (r.readUses bs)
  | .truth1 _ a, h => rel_used a h
  | .truth2 _ a b, h => h.elim (fun h => (rel_used a h).left) fun h => (rel_used b h).right
  | .cmp _ _ _, h | .defined _ _ _, h | .paired _ _, h =>
    h.elim (fun h => (read_used h).left) fun h => (read_used h).right
  | .isV t _ v, h => term_used false t (.payload (t.normAt false) v "") h
  | .bare _, h => read_used h
  | .unchanged _, h => (read_used h).left

private theorem binders_used {leaf : Prop} : ∀ (bs scope : List Binder), BindersThrough x leaf bs →
    UsedThrough x (binderUses scope bs) ∨ leaf
  | [], _, h => .inr h
  | b :: bs, scope, h => by
    simp only [binderUses]
    rcases h with (h | h) | ⟨_, h⟩
    · exact .inl (read_used h).left.left
    · exact .inl (read_used h).right.left
    · exact (binders_used bs _ h).imp .right id

/-- **A clause that reads through a name makes a use through it.** -/
theorem stated_used : ∀ s : Stated, StatedThrough x s → UsedThrough x s.readUses
  | .rel r, h => rel_used r h
  | .range c, h => by
    rcases binders_used c.binders [] h with used | ⟨g, hg, h⟩
    · exact used.left
    · obtain ⟨u, mem, hu⟩ := rel_used (bs := c.binders) g h
      exact UsedThrough.right ⟨u, List.mem_flatMap.2 ⟨g, hg, mem⟩, hu⟩

/-! ## Selections still needed after count substitution -/

/-- If the argument has a count, a surviving dereference must come
from a different use. Keep the witness in the original request list. -/
def Remaining (cs : ArgumentCounts) (x : String) (us : List ReadUse) : Prop :=
  ∃ u ∈ us, u.root = x ∧ u.selection.isSome = true ∧
    ∀ n, cs x = some n → ∀ early, u.term.directLength? ≠ some (x, early)

theorem Remaining.left {cs : ArgumentCounts} {us vs : List ReadUse}
    (h : Remaining cs x us) : Remaining cs x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩

theorem Remaining.right {cs : ArgumentCounts} {us vs : List ReadUse}
    (h : Remaining cs x vs) : Remaining cs x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem Remaining.changeCounts {cs ds : ArgumentCounts} {us : List ReadUse}
    (h : Remaining cs x us) (eq : ds x = cs x) : Remaining ds x us := by
  obtain ⟨u, mem, root, sel, other⟩ := h
  exact ⟨u, mem, root, sel, fun n hn => other n (eq ▸ hn)⟩

private theorem bare_counts (cs : ArgumentCounts) : ∀ t : Term,
    bareName (t.withCounts cs) = bareName t
  | .entry t => bare_counts cs t
  | .measure t k => by rw [Term.withCounts]; split <;> rfl
  | .lit .. | .flt .. | .name _ | .field .. | .payload .. | .deref _ | .index ..
  | .row .. | .add .. | .sub .. | .mul .. => rfl

private theorem not_count {cs : ArgumentCounts} {whole : Term}
    (h : Through x (whole.withCounts cs)) (n : Int) (hn : cs x = some n)
    (early : Bool) (eq : whole.directLength? = some (x, early)) : False := by
  rw [Term.withCounts_direct eq hn] at h
  exact h

mutual
private theorem remaining_term {bs : List Binder} {cs : ArgumentCounts} :
    ∀ (e : Bool) (t whole : Term), Through x (whole.withCounts cs) →
      Through x ((t.normAt e).withCounts cs) → Remaining cs x (Term.usesIn bs whole (t.normAt e))
  | _, .lit .., _, _, h | _, .flt .., _, _, h => by cases h
  | e, .name _, _, _, h => by cases e <;> simp [Term.normAt, Term.withCounts, Through] at h
  | _, .entry t, w, hw, h => remaining_term true t w hw h
  | e, .field t _, w, hw, h | e, .payload t _ _, w, hw, h => remaining_term e t w hw h
  | e, .measure t k, w, hw, h => by
    rw [Term.normAt, Term.withCounts] at h
    split at h
    · exact False.elim h
    · exact remaining_term e t w hw h
  | e, .deref t, w, hw, h => by
    simp only [Term.normAt, Term.withCounts, Through, bare_counts, bareName_norm] at h
    rw [Term.normAt]
    rcases h with name | under
    · rcases norm_bare t e name with eq | eq
      · rw [eq]
        exact ⟨⟨bs, x, w, some false⟩, by simp [Term.usesIn], rfl, rfl, not_count hw⟩
      · rw [eq]
        exact ⟨⟨bs, x, w, some true⟩, by simp [Term.usesIn], rfl, rfl, not_count hw⟩
    · obtain ⟨u, mem, rest⟩ := remaining_term (bs := bs) e t w hw under
      have plain := through_plain _ under
      rw [bare_counts] at plain
      exact ⟨u, deref_keeps plain mem, rest⟩
  | e, .index t i, w, hw, h => by
    rw [Term.normAt, Term.usesIn]
    rcases h with base | index
    · exact (remaining_term e t w hw base).left
    · exact (remaining_term false i _ index index).right
  | _, .row _ _ args, _, _, h => remaining_terms args h
  | e, .add a b, _, _, h | e, .sub a b, _, _, h | e, .mul a b, _, _, h => by
    rw [Term.normAt, Term.usesIn]
    rcases h with left | right
    · exact (remaining_term e a _ left left).left
    · exact (remaining_term e b _ right right).right

private theorem remaining_terms {bs : List Binder} {cs : ArgumentCounts} :
    ∀ ts : Terms, ThroughTs x (ts.normAt.withCounts cs) → Remaining cs x (Terms.usesIn bs ts.normAt)
  | .nil, h => False.elim h
  | .cons t ts, h => by
    rw [Terms.normAt, Terms.usesIn]
    rcases h with left | right
    · exact (remaining_term false t _ left left).left
    · exact (remaining_terms ts right).right
end

private theorem remaining_rel {bs : List Binder} {cs : ArgumentCounts} :
    ∀ r : Rel, RelThrough x (r.withCounts cs) → Remaining cs x (r.readUses bs)
  | .truth1 _ a, h => remaining_rel a h
  | .truth2 _ a b, h => by
    rcases h with left | right
    · exact (remaining_rel a left).left
    · exact (remaining_rel b right).right
  | .cmp _ a b, h | .defined _ a b, h | .paired a b, h => by
    rcases h with left | right
    · exact (remaining_term false a _ left left).left
    · exact (remaining_term false b _ right right).right
  | .isV t _ v, h => remaining_term false t (.payload (t.normAt false) v "") h h
  | .bare t, h => remaining_term false t _ h h
  | .unchanged t, h => by
    rcases h with left | right
    · exact (remaining_term false t _ left left).left
    · exact (remaining_term true t _ right right).right

private theorem remaining_binders {leaf : Prop} :
    ∀ (bs scope : List Binder) (cs : ArgumentCounts),
      BindersThrough x leaf (bindersWithCounts cs bs) →
      Remaining cs x (binderUses scope bs) ∨ (leaf ∧ ArgumentCounts.under cs bs x = cs x)
  | [], _, _, h => .inr ⟨h, rfl⟩
  | b :: bs, scope, cs, h => by
    rw [binderUses]
    rw [bindersWithCounts, BindersThrough] at h
    rcases h with (lo | hi) | ⟨ne, tail⟩
    · exact .inl (remaining_term false b.lo _ lo lo).left.left
    · exact .inl (remaining_term false b.hi _ hi hi).right.left
    · change b.var ≠ x at ne
      have one : ArgumentCounts.under cs [b] x = cs x := by simp [ArgumentCounts.under, ne]
      rcases remaining_binders bs (scope ++ [b]) _ tail with used | ⟨end_, eq⟩
      · exact .inl (used.changeCounts one.symm).right
      · right
        refine ⟨end_, ?_⟩
        simpa [ArgumentCounts.under, ne] using eq

theorem remaining_used {cs : ArgumentCounts} : ∀ s : Stated,
    StatedThrough x (s.withCounts cs) → Remaining cs x s.readUses
  | .rel r, h => remaining_rel r h
  | .range c, h => by
    rw [Stated.withCounts, StatedThrough] at h
    rcases remaining_binders c.binders [] cs h with used | ⟨⟨g, mem, through⟩, eq⟩
    · exact used.left
    · rw [← List.map_append] at mem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
      obtain ⟨u, hu, rest⟩ := (remaining_rel (bs := c.binders) r through).changeCounts eq.symm
      exact Remaining.right ⟨u, List.mem_flatMap.mpr ⟨r, hr, hu⟩, rest⟩

/-! ## A substitution of other names -/

private theorem bare_kept {φ : String → Term} (self : φ x = .name x) :
    ∀ t : Term, bareName t = some x → bareName (mapT φ t) = some x
  | .name y, h => by
    have hy : y = x := Option.some.inj h
    subst hy
    simp only [mapT, self, bareName]
  | .entry t, h => by
    simp only [mapT, bareName]
    exact bare_kept self t h
  | .lit .., h | .flt .., h | .field .., h | .payload .., h | .deref _, h | .index .., h | .measure .., h
  | .row .., h | .add .., h | .sub .., h | .mul .., h => by simp [bareName] at h

mutual
private theorem through_map {φ : String → Term} (self : φ x = .name x) :
    ∀ t : Term, Through x t → Through x (mapT φ t)
  | .lit .., h | .flt .., h | .name _, h => by simp [Through] at h
  | .entry t, h | .field t _, h | .payload t _ _, h | .measure t _, h => by
    simp only [mapT, Through] at h ⊢
    exact through_map self t h
  | .deref t, h => by
    simp only [mapT, Through] at h ⊢
    exact h.imp (bare_kept self t) (through_map self t)
  | .index a b, h | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [mapT, Through] at h ⊢
    exact h.imp (through_map self a) (through_map self b)
  | .row _ _ args, h => by
    simp only [mapT, Through] at h ⊢
    exact throughs_map self args h

private theorem throughs_map {φ : String → Term} (self : φ x = .name x) :
    ∀ ts : Terms, ThroughTs x ts → ThroughTs x (mapTs φ ts)
  | .nil, h => by simp [ThroughTs] at h
  | .cons t r, h => by
    simp only [mapTs, ThroughTs] at h ⊢
    exact h.imp (through_map self t) (throughs_map self r)
end

private theorem relThrough_map {φ : String → Term} (self : φ x = .name x) :
    ∀ r : Rel, RelThrough x r → RelThrough x (mapR φ r)
  | .truth1 _ a, h => relThrough_map self a h
  | .truth2 _ a b, h => h.imp (relThrough_map self a) (relThrough_map self b)
  | .cmp _ a b, h | .defined _ a b, h | .paired a b, h => h.imp (through_map self a) (through_map self b)
  | .isV t _ _, h | .unchanged t, h | .bare t, h => through_map self t h

variable {m : List (String × Term)}

private theorem comp_self (other : List.lookup x m = none) {avoid U V V' : List String} {ren : List (String × Term)}
    {used : List String} (h : Renamed avoid U V V' ren used) (free : x ∉ V) : comp m ren x = .name x := by
  simp only [comp, h.keep x free]
  exact img_none other

private theorem binders_subst_used (other : List.lookup x m = none) (c : RangeClause) {leaf : Prop} :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String)
      (scope : List Binder), (∀ b ∈ bs, b ∈ c.binders) → BindersThrough x leaf bs →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used → x ∉ V →
      UsedThrough x (binderUses scope ((renameBinders (avoidOf m) ren used bs).1.map (substB m))) ∨
        ((∀ b ∈ bs, b.var ≠ x) ∧ leaf)
  | [], _, _, _, _, _, _, h, _, _ => .inr ⟨fun _ hb => (by cases hb), h⟩
  | b :: bs, V, V', ren, used, scope, hsub, h, hr, free => by
    obtain ⟨h', -⟩ := hr.step (fun w hw => used_avoid hw) (used_var (hsub b List.mem_cons_self))
    have self := comp_self other hr free
    simp only [renameBinders_cons, List.map_cons, binderUses]
    rcases h with (h | h) | ⟨apart, h⟩
    · refine .inl (UsedThrough.left (UsedThrough.left (read_used ?_)))
      show Through x ((b.lo.substMany ren).substMany m)
      rw [subst_subst]
      exact through_map self b.lo h
    · refine .inl (UsedThrough.left (UsedThrough.right (read_used ?_)))
      show Through x ((b.hi.substMany ren).substMany m)
      rw [subst_subst]
      exact through_map self b.hi h
    · have free' : x ∉ b.var :: V := fun mem => (List.mem_cons.1 mem).elim (fun eq => apart eq.symm) free
      refine (binders_subst_used other c bs _ _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) h h'
        free').elim (fun used => .inl (UsedThrough.right used)) ?_
      rintro ⟨none_, here⟩
      refine .inr ⟨fun b0 hb0 => ?_, here⟩
      rcases List.mem_cons.1 hb0 with rfl | hb0
      · exact apart
      · exact none_ b0 hb0

/-- **A clause that reads through a name makes a use through it after a
capture-avoiding substitution of other names.** -/
theorem subst_used (other : List.lookup x m = none) :
    ∀ s : Stated, StatedThrough x s → UsedThrough x (s.substMany m).readUses
  | .rel r, h => by
    show UsedThrough x ((r.substMany m).readUses [])
    rw [substR_eq_map]
    exact rel_used _ (relThrough_map (img_none other) r h)
  | .range c, h => by
    show UsedThrough x (binderUses [] (callerClause m c).binders ++
      ((callerClause m c).guards ++ (callerClause m c).concl).flatMap (Rel.readUses (callerClause m c).binders))
    rw [callerClause_guards, callerClause_concl, ← List.map_append]
    have binders := binders_subst_used other c c.binders [] [] [] (usedOf (avoidOf m) c) [] (fun _ hb => hb) h
      (Renamed.start _ _) (by simp)
    rw [← callerClause_binders] at binders
    rcases binders with used | ⟨apart, g, hg, h⟩
    · exact used.left
    · obtain ⟨_, renamed⟩ := renamed_binders c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb)
        (Renamed.start (avoidOf m) _)
      have self := comp_self other renamed (by
        rw [List.append_nil]
        intro mem
        obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
        exact apart b hb eq)
      obtain ⟨u, mem, hu⟩ := rel_used (bs := (callerClause m c).binders) _ (relThrough_map self g h)
      exact UsedThrough.right ⟨u, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, mem⟩, hu⟩

/-! ## A use that is no count, across a substitution

A routed postcondition is written over its route's binders, and a call reads it
through the result. A selection of a parameter that is not its direct count
stays one there. -/

/-- One of the uses selects the referent of `x` for more than its direct count. -/
def UsedElsewhere (x : String) (us : List ReadUse) : Prop :=
  ∃ u ∈ us, u.root = x ∧ u.selection.isSome = true ∧ ∀ early, u.term.directLength? ≠ some (x, early)

theorem UsedElsewhere.left {us vs : List ReadUse} (h : UsedElsewhere x us) : UsedElsewhere x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩

theorem UsedElsewhere.right {us vs : List ReadUse} (h : UsedElsewhere x vs) : UsedElsewhere x (us ++ vs) :=
  h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem UsedElsewhere.split {us vs : List ReadUse} (h : UsedElsewhere x (us ++ vs)) :
    UsedElsewhere x us ∨ UsedElsewhere x vs := by
  obtain ⟨u, mem, rest⟩ := h
  exact (List.mem_append.1 mem).imp (fun mem => ⟨u, mem, rest⟩) fun mem => ⟨u, mem, rest⟩

private theorem deref_plain {bs : List Binder} {whole s : Term} (plain : bareName s = none) :
    Term.usesIn bs whole (.deref s) = Term.usesIn bs whole s := by
  cases s with
  | name y => cases plain
  | entry t =>
    cases t with
    | name y => cases plain
    | _ => simp only [Term.usesIn]
  | _ => simp only [Term.usesIn]

private theorem bare_origin {φ : String → Term} {z : String} : ∀ t : Term, bareName (mapT φ t) = some z →
    ∃ y, bareName t = some y
  | .name y, _ => ⟨y, rfl⟩
  | .entry t, h => bare_origin t h
  | .lit .., h | .flt .., h | .field .., h | .payload .., h | .deref _, h | .index .., h | .measure .., h
  | .row .., h | .add .., h | .sub .., h | .mul .., h => by simp [mapT, bareName] at h

/-- What a selection of `x` alone reads. -/
private theorem name_unused {bs : List Binder} {whole : Term} (y : String) (e : Bool) :
    ¬ UsedThrough x (Term.usesIn bs whole (Term.normAt e (.name y))) := by
  rintro ⟨u, mem, -, sel⟩
  cases e <;> simp only [Term.normAt, Term.usesIn, ite_true, Bool.false_eq_true, ite_false] at mem <;>
    split at mem <;> simp_all

private theorem prefix_origin {φ : String → Term} (self : φ x = .name x) {bs : List Binder} {whole : Term}
    {early : Bool} : ∀ (t : Term) (e : Bool), ((mapT φ t).normAt e).throughParameter? = some (x, early) →
      UsedThrough x (Term.usesIn bs whole (t.normAt e)) → ∃ a, (t.normAt e).throughParameter? = some (x, a)
  | .name y, e, _, used => absurd used (name_unused y e)
  | .entry t, _, h, used => prefix_origin self t true h used
  | .deref s, e, h, used => by
    have bare : bareName (mapT φ s) = some x := by
      rw [← bareName_norm _ e]
      simp only [mapT, Term.normAt] at h
      unfold Term.throughParameter? at h
      split at h
      · next eq =>
        rw [Term.deref.inj eq]
        simp_all [bareName]
      · next eq =>
        rw [Term.deref.inj eq]
        simp_all [bareName]
      · cases h
    obtain ⟨y, name⟩ := bare_origin s bare
    obtain ⟨u, mem, root, sel⟩ := used
    rw [Term.normAt] at mem ⊢
    rcases norm_bare s e name with eq | eq <;> rw [eq] at mem ⊢ <;>
      simp only [Term.usesIn, List.mem_singleton] at mem <;> subst mem <;> cases root
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  | .lit .., _, h, _ | .flt .., _, h, _ | .field .., _, h, _ | .payload .., _, h, _ | .index .., _, h, _
  | .measure .., _, h, _ | .row .., _, h, _ | .add .., _, h, _ | .sub .., _, h, _ | .mul .., _, h, _ => by
    simp [mapT, Term.normAt, Term.throughParameter?] at h

/-- The substitution makes no use of `x` its direct count. -/
private theorem count_origin {φ : String → Term} (self : φ x = .name x) {bs : List Binder} {whole : Term}
    {early : Bool} : ∀ (t : Term) (e : Bool), ((mapT φ t).normAt e).directLength? = some (x, early) →
      UsedThrough x (Term.usesIn bs whole (t.normAt e)) → ∃ a, (t.normAt e).directLength? = some (x, a)
  | .name y, e, _, used => absurd used (name_unused y e)
  | .entry t, _, h, used => count_origin self t true h used
  | .measure t k, e, h, used => by
    simp only [mapT, Term.normAt] at h
    obtain ⟨b, eq⟩ := Term.measure_of_directLength h
    obtain ⟨-, rfl⟩ := Term.measure.inj eq
    obtain ⟨a, there⟩ := prefix_origin self t e h (by simpa only [Term.normAt, Term.usesIn] using used)
    exact ⟨a, there⟩
  | .lit .., _, h, _ | .flt .., _, h, _ | .field .., _, h, _ | .payload .., _, h, _ | .index .., _, h, _
  | .deref _, _, h, _ | .row .., _, h, _ | .add .., _, h, _ | .sub .., _, h, _ | .mul .., _, h, _ => by
    simp [mapT, Term.normAt, Term.directLength?] at h

/-- A term that makes a use elsewhere is no direct count, nor is its image. -/
private theorem whole_apart {φ : String → Term} (self : φ x = .name x) {bs : List Binder} {t : Term} {e : Bool}
    (used : UsedElsewhere x (Term.usesIn bs (t.normAt e) (t.normAt e))) :
    ∀ early, ((mapT φ t).normAt e).directLength? ≠ some (x, early) := by
  intro early h
  obtain ⟨u, mem, root, sel, apart⟩ := used
  obtain ⟨a, count⟩ := count_origin self t e h ⟨u, mem, root, sel⟩
  obtain ⟨b, eq⟩ := Term.measure_of_directLength count
  refine apart a ?_
  have whole : u.term = t.normAt e := by
    rw [eq] at count mem ⊢
    simp only [Term.directLength?] at count
    unfold Term.throughParameter? at count
    split at count
    · next h => rw [h] at mem ⊢; simp only [Term.usesIn, List.mem_singleton] at mem; rw [mem]
    · next h => rw [h] at mem ⊢; simp only [Term.usesIn, List.mem_singleton] at mem; rw [mem]
    · cases count
  rw [whole]
  exact count

mutual
private theorem term_elsewhere {φ : String → Term} (self : φ x = .name x) {bs bs' : List Binder} :
    ∀ (e : Bool) (t whole whole' : Term), (∀ early, whole'.directLength? ≠ some (x, early)) →
      UsedElsewhere x (Term.usesIn bs whole (t.normAt e)) →
      UsedElsewhere x (Term.usesIn bs' whole' ((mapT φ t).normAt e))
  | _, .lit .., _, _, _, h | _, .flt .., _, _, _, h => by
    obtain ⟨u, mem, _⟩ := h
    simp [Term.normAt, Term.usesIn] at mem
  | e, .name y, _, _, _, ⟨u, mem, root, sel, _⟩ => absurd ⟨u, mem, root, sel⟩ (name_unused y e)
  | _, .entry t, w, w', apart, h => term_elsewhere self true t w w' apart h
  | e, .field t _, w, w', apart, h | e, .payload t _ _, w, w', apart, h | e, .measure t _, w, w', apart, h => by
    simp only [mapT, Term.normAt, Term.usesIn] at h ⊢
    exact term_elsewhere self e t w w' apart h
  | e, .deref t, w, w', apart, h => by
    simp only [mapT, Term.normAt] at h ⊢
    cases name : bareName t with
    | some y =>
      have same : y = x := by
        obtain ⟨u, mem, root, _⟩ := h
        rcases norm_bare t e name with eq | eq <;> rw [eq] at mem <;>
          simp only [Term.usesIn, List.mem_singleton] at mem <;> subst mem <;> exact root
      subst same
      rcases norm_bare _ e (bare_kept self t name) with eq | eq
      · rw [eq]
        exact ⟨⟨bs', y, w', some false⟩, by simp [Term.usesIn], rfl, rfl, apart⟩
      · rw [eq]
        exact ⟨⟨bs', y, w', some true⟩, by simp [Term.usesIn], rfl, rfl, apart⟩
    | none =>
      rw [deref_plain (by rw [bareName_norm]; exact name)] at h
      rw [deref_plain]
      · exact term_elsewhere self e t w w' apart h
      · rw [bareName_norm]
        cases image : bareName (mapT φ t) with
        | none => rfl
        | some z =>
          obtain ⟨y, found⟩ := bare_origin t image
          rw [name] at found
          cases found
  | e, .index t i, w, w', apart, h => by
    simp only [mapT, Term.normAt, Term.usesIn] at h ⊢
    rcases h.split with h | h
    · exact (term_elsewhere self e t w w' apart h).left
    · exact (term_elsewhere self false i _ _ (whole_apart self h) h).right
  | _, .row _ _ args, _, _, _, h => by
    simp only [mapT, Term.normAt, Term.usesIn] at h ⊢
    exact terms_elsewhere self args h
  | e, .add a b, _, _, _, h | e, .sub a b, _, _, _, h | e, .mul a b, _, _, _, h => by
    simp only [mapT, Term.normAt, Term.usesIn] at h ⊢
    rcases h.split with h | h
    · exact (term_elsewhere self e a _ _ (whole_apart self h) h).left
    · exact (term_elsewhere self e b _ _ (whole_apart self h) h).right

private theorem terms_elsewhere {φ : String → Term} (self : φ x = .name x) {bs bs' : List Binder} :
    ∀ ts : Terms, UsedElsewhere x (Terms.usesIn bs ts.normAt) → UsedElsewhere x (Terms.usesIn bs' (mapTs φ ts).normAt)
  | .nil, h => by
    obtain ⟨u, mem, _⟩ := h
    simp [Terms.normAt, Terms.usesIn] at mem
  | .cons t r, h => by
    simp only [mapTs, Terms.normAt, Terms.usesIn] at h ⊢
    rcases h.split with h | h
    · exact (term_elsewhere self false t _ _ (whole_apart self h) h).left
    · exact (terms_elsewhere self r h).right
end

private theorem read_elsewhere {φ : String → Term} (self : φ x = .name x) {bs bs' : List Binder} (e : Bool) (t : Term)
    (h : UsedElsewhere x (Term.usesIn bs (t.normAt e) (t.normAt e))) :
    UsedElsewhere x (Term.usesIn bs' ((mapT φ t).normAt e) ((mapT φ t).normAt e)) :=
  term_elsewhere self e t _ _ (whole_apart self h) h

private theorem rel_elsewhere {φ : String → Term} (self : φ x = .name x) {bs bs' : List Binder} :
    ∀ r : Rel, UsedElsewhere x (r.readUses bs) → UsedElsewhere x ((mapR φ r).readUses bs')
  | .truth1 _ a, h => rel_elsewhere self a h
  | .truth2 _ a b, h =>
    h.split.elim (fun h => (rel_elsewhere self a h).left) fun h => (rel_elsewhere self b h).right
  | .cmp _ a b, h | .defined _ a b, h | .paired a b, h =>
    h.split.elim (fun h => (read_elsewhere self false a h).left) fun h => (read_elsewhere self false b h).right
  | .isV t _ v, h => read_elsewhere self false (.payload t v "") h
  | .bare t, h => read_elsewhere self false t h
  | .unchanged t, h =>
    h.split.elim (fun h => (read_elsewhere self false t h).left) fun h => (read_elsewhere self true t h).right

mutual
/-- A read of a term's that is the referent of `x` at a version is a use at that
version. -/
private theorem formed_used {r : Term} {early : Bool} (through : r.throughParameter? = some (x, early))
    {bs : List Binder} : ∀ (t whole : Term), r ∈ t.formedReads →
      ∃ u ∈ Term.usesIn bs whole t, u.root = x ∧ u.selection = some early
  | .lit .., _, h | .flt .., _, h => by simp [Term.formedReads] at h
  | .name _, _, h | .entry _, _, h => by
    rw [List.mem_singleton.1 h] at through
    cases through
  | .field t _, w, h | .payload t _ _, w, h | .measure t _, w, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · simpa only [Term.usesIn] using formed_used through t w h
    · cases through
  | .deref t, w, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨u, mem, rest⟩ := formed_used through t w h
      refine ⟨u, ?_, rest⟩
      rw [deref_plain]
      · exact mem
      · cases t with
        | name y => rw [List.mem_singleton.1 h] at through; cases through
        | entry y => rw [List.mem_singleton.1 h] at through; cases through
        | _ => rfl
    · unfold Term.throughParameter? at through
      split at through
      · next eq =>
        cases Term.deref.inj eq
        cases through
        exact ⟨_, List.mem_singleton.2 rfl, rfl, rfl⟩
      · next eq =>
        cases Term.deref.inj eq
        cases through
        exact ⟨_, List.mem_singleton.2 rfl, rfl, rfl⟩
      · cases through
  | .index t i, w, h => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at h
    simp only [Term.usesIn]
    rcases h with (h | h) | rfl
    · obtain ⟨u, mem, rest⟩ := formed_used through t w h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := formed_used through i i h
      exact ⟨u, List.mem_append_right _ mem, rest⟩
    · cases through
  | .row _ _ args, _, h => by
    simpa only [Term.usesIn] using formeds_used through args (by simpa only [Term.formedReads] using h)
  | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [Term.formedReads, List.mem_append] at h
    simp only [Term.usesIn]
    rcases h with h | h
    · obtain ⟨u, mem, rest⟩ := formed_used through a a h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := formed_used through b b h
      exact ⟨u, List.mem_append_right _ mem, rest⟩

private theorem formeds_used {r : Term} {early : Bool} (through : r.throughParameter? = some (x, early))
    {bs : List Binder} : ∀ ts : Terms, r ∈ ts.formedReads →
      ∃ u ∈ Terms.usesIn bs ts, u.root = x ∧ u.selection = some early
  | .nil, h => by simp [Terms.formedReads] at h
  | .cons t ts, h => by
    simp only [Terms.formedReads, List.mem_append] at h
    simp only [Terms.usesIn]
    rcases h with h | h
    · obtain ⟨u, mem, rest⟩ := formed_used through t t h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := formeds_used through ts h
      exact ⟨u, List.mem_append_right _ mem, rest⟩
end

private theorem rel_read_used {r : Term} {early : Bool} (through : r.throughParameter? = some (x, early))
    {bs : List Binder} : ∀ R : Rel, r ∈ R.reads → ∃ u ∈ R.readUses bs, u.root = x ∧ u.selection = some early
  | .truth1 _ a, h => rel_read_used through a h
  | .truth2 _ a b, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, mem, rest⟩ := rel_read_used through a h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := rel_read_used through b h
      exact ⟨u, List.mem_append_right _ mem, rest⟩
  | .cmp _ a b, h | .defined _ a b, h | .paired a b, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, mem, rest⟩ := formed_used through (bs := bs) a.norm a.norm h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := formed_used through (bs := bs) b.norm b.norm h
      exact ⟨u, List.mem_append_right _ mem, rest⟩
  | .unchanged t, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, mem, rest⟩ := formed_used through (bs := bs) t.norm t.norm h
      exact ⟨u, List.mem_append_left _ mem, rest⟩
    · obtain ⟨u, mem, rest⟩ := formed_used through (bs := bs) (Term.entry t).norm (Term.entry t).norm h
      exact ⟨u, List.mem_append_right _ mem, rest⟩
  | .isV t _ v, h => formed_used through t.norm (.payload t.norm v "") h
  | .bare t, h => formed_used through t.norm t.norm h

private theorem scoped_read_used {r : Term} {early : Bool} (through : r.throughParameter? = some (x, early))
    {leaf : List Term} : ∀ (bs scope : List Binder) (bound : List String), r ∈ scopedRoots bound leaf bs →
      (∃ u ∈ binderUses scope bs, u.root = x ∧ u.selection = some early) ∨ r ∈ leaf
  | [], _, _, h => .inr (List.mem_filter.1 h).1
  | b :: bs, scope, bound, h => by
    simp only [binderUses]
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 (List.mem_filter.1 h).1 with h | h
      · obtain ⟨u, mem, rest⟩ := formed_used through (bs := scope) b.lo.norm b.lo.norm h
        exact .inl ⟨u, List.mem_append_left _ (List.mem_append_left _ mem), rest⟩
      · obtain ⟨u, mem, rest⟩ := formed_used through (bs := scope) b.hi.norm b.hi.norm h
        exact .inl ⟨u, List.mem_append_left _ (List.mem_append_right _ mem), rest⟩
    · rcases scoped_read_used through bs (scope ++ [b]) _ h with ⟨u, mem, rest⟩ | leaf
      · exact .inl ⟨u, List.mem_append_right _ mem, rest⟩
      · exact .inr leaf

/-- **A clause's read of a parameter's referent at a version is one of its uses
at that version.** -/
theorem stated_read_used {r : Term} {early : Bool} (through : r.throughParameter? = some (x, early)) :
    ∀ s : Stated, r ∈ s.rootReads → ∃ u ∈ s.readUses, u.root = x ∧ u.selection = some early
  | .rel R, h => rel_read_used through R (List.mem_filter.1 h).1
  | .range c, h => by
    show ∃ u ∈ binderUses [] c.binders ++ (c.guards ++ c.concl).flatMap (Rel.readUses c.binders), _
    rcases scoped_read_used through c.binders [] [] h with ⟨u, mem, rest⟩ | leaf
    · exact ⟨u, List.mem_append_left _ mem, rest⟩
    · rw [← List.flatMap_append] at leaf
      obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 leaf
      obtain ⟨u, mem, rest⟩ := rel_read_used through (bs := c.binders) g mem
      exact ⟨u, List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, mem⟩), rest⟩

private theorem binder_scope : ∀ (bs scope : List Binder), ∀ u ∈ binderUses scope bs, ∀ b ∈ scope, b ∈ u.scope
  | [], _, _, h => by simp [binderUses] at h
  | b :: bs, scope, u, h => by
    intro c hc
    simp only [binderUses] at h
    rcases List.mem_append.1 h with h | h
    · have same : u.scope = scope := (List.mem_append.1 h).elim (uses_scope _ _ u) (uses_scope _ _ u)
      rw [same]
      exact hc
    · exact binder_scope bs _ u h c (List.mem_append_left _ hc)

private theorem binders_elsewhere (other : List.lookup x m = none) (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String)
      (scope scope' : List Binder), (∀ b ∈ bs, b ∈ c.binders) →
      (∀ u ∈ binderUses scope bs, u.root = x → u.selection.isSome = true → ∀ b ∈ u.scope, b.var ≠ x) →
      UsedElsewhere x (binderUses scope bs) →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used → x ∉ V →
      UsedElsewhere x (binderUses scope' ((renameBinders (avoidOf m) ren used bs).1.map (substB m)))
  | [], _, _, _, _, _, _, _, _, h, _, _ => by
    obtain ⟨u, mem, _⟩ := h
    simp [binderUses] at mem
  | b :: bs, V, V', ren, used, scope, scope', hsub, fresh, h, hr, free => by
    obtain ⟨h', -⟩ := hr.step (fun w hw => used_avoid hw) (used_var (hsub b List.mem_cons_self))
    have self := comp_self other hr free
    simp only [binderUses] at h fresh
    simp only [renameBinders_cons, List.map_cons, binderUses]
    rcases h.split with h | h
    · rcases h.split with h | h
      · have moved := read_elsewhere self (bs' := scope') false b.lo h
        rw [← subst_subst] at moved
        exact UsedElsewhere.left (UsedElsewhere.left moved)
      · have moved := read_elsewhere self (bs' := scope') false b.hi h
        rw [← subst_subst] at moved
        exact UsedElsewhere.left (UsedElsewhere.right moved)
    · have apart : x ≠ b.var := by
        obtain ⟨u, mem, root, sel, _⟩ := h
        exact fun eq => fresh u (List.mem_append_right _ mem) root sel b
          (binder_scope bs _ u mem b (List.mem_append_right _ List.mem_cons_self)) eq.symm
      exact UsedElsewhere.right (binders_elsewhere other c bs _ _ _ _ _ _
        (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) (fun u mem => fresh u (List.mem_append_right _ mem)) h h'
        fun mem => (List.mem_cons.1 mem).elim apart free)

/-- **A clause that selects a parameter's referent for more than its count does
after a capture-avoiding substitution of other names**, where no binder in scope
at a selection has the parameter's name. -/
theorem subst_elsewhere (other : List.lookup x m = none) : ∀ s : Stated,
    (∀ u ∈ s.readUses, u.root = x → u.selection.isSome = true → ∀ b ∈ u.scope, b.var ≠ x) →
    UsedElsewhere x s.readUses → UsedElsewhere x (s.substMany m).readUses
  | .rel r, _, h => by
    show UsedElsewhere x ((r.substMany m).readUses [])
    rw [substR_eq_map]
    exact rel_elsewhere (img_none other) r h
  | .range c, fresh, h => by
    show UsedElsewhere x (binderUses [] (callerClause m c).binders ++
      ((callerClause m c).guards ++ (callerClause m c).concl).flatMap (Rel.readUses (callerClause m c).binders))
    rw [callerClause_guards, callerClause_concl, ← List.map_append]
    have h : UsedElsewhere x (binderUses [] c.binders ++ (c.guards ++ c.concl).flatMap (Rel.readUses c.binders)) := h
    rcases h.split with h | h
    · have moved := binders_elsewhere other c c.binders [] [] [] (usedOf (avoidOf m) c) [] [] (fun _ hb => hb)
        (fun u mem => fresh u (List.mem_append_left _ mem)) h (Renamed.start _ _) (by simp)
      rw [← callerClause_binders] at moved
      exact moved.left
    · obtain ⟨u, mem, root, sel, apart⟩ := h
      obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
      have outside := fresh u (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, mem⟩)) root sel
      rw [rel_scope g u mem] at outside
      obtain ⟨_, renamed⟩ := renamed_binders c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb)
        (Renamed.start (avoidOf m) _)
      have self := comp_self other renamed (by
        rw [List.append_nil]
        intro mem
        obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
        exact outside b hb eq)
      obtain ⟨v, mem, rest⟩ :=
        rel_elsewhere (bs' := (callerClause m c).binders) self g ⟨u, mem, root, sel, apart⟩
      exact UsedElsewhere.right ⟨v, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, mem⟩, rest⟩

end Used

/-! ## An exit's obligations -/

section Owed

variable {σ : StateSetting}

/-- What an exit owes of a routed postcondition is on the postcondition's route. -/
theorem owed_route {c : Contract} {i : Nat} {e : Ensures} {o : Obligation} (at_ : c.ensures[i]? = some e)
    (form : (∃ r ∈ e.body.owedSelections, o = r.obligation .postcondition i) ∨
      (o = .holds .postcondition i e.body none ∧ e.route = none) ∨ ∃ n, o = .routed i n e.body) :
    ∀ rt, e.route = some rt → exitRoute c o = some (i, rt) := by
  intro rt route
  rcases form with ⟨⟨binders, term⟩, hr, rfl⟩ | ⟨_, none_⟩ | ⟨n, rfl⟩
  · cases binders <;> simp [ScopedRead.obligation, exitRoute, at_, route]
  · rw [route] at none_
    cases none_
  · simp [exitRoute, at_, route]

/-- A postcondition that reads through a name no binder of its route has makes a
use through it as a clause over the result. -/
theorem result_used {e : Ensures} {result x : String} (clause : StatedThrough x e.body)
    (apart : ∀ rt, e.route = some rt → ∀ b ∈ rt.binds, b.bound ≠ x) :
    UsedThrough x (e.atResult result).1.readUses := by
  unfold Ensures.atResult
  cases route : e.route with
  | none => exact stated_used _ clause
  | some rt =>
    refine subst_used (RelSubst.lookup_none_of fun mem => ?_) _ clause
    rw [List.map_map] at mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
    exact apart rt route b hb eq

/-- A postcondition that selects a parameter's referent for more than its count
does so as a clause over the result. -/
theorem result_elsewhere {e : Ensures} {result x : String}
    (fresh : ∀ u ∈ e.body.readUses, u.root = x → u.selection.isSome = true → ∀ b ∈ u.scope, b.var ≠ x)
    (apart : ∀ rt, e.route = some rt → ∀ b ∈ rt.binds, b.bound ≠ x) (used : UsedElsewhere x e.body.readUses) :
    UsedElsewhere x (e.atResult result).1.readUses := by
  unfold Ensures.atResult
  cases route : e.route with
  | none => exact used
  | some rt =>
    refine subst_elsewhere (RelSubst.lookup_none_of fun mem => ?_) _ fresh used
    rw [List.map_map] at mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
    exact apart rt route b hb eq

/-- **A read an exit's obligation of a written postcondition makes through a
name is a contract read of the postcondition through it**, where no binder of
the clause's route has that name. -/
theorem owed_read_used {sig : EntrySig σ} {ex : ExitInfo} {variantOf : Route → Option Nat} {o : Obligation}
    (owed : o ∈ owedAtExit sig.contract ex false variantOf) {t : Term} (ht : t ∈ o.rootReads) {x : String}
    {atEntry : Bool} (through : t.throughParameter? = some (x, atEntry))
    (apart : ∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x) :
    ∃ u ∈ clauseReads σ sig.ctx x .postcondition
      (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1), u.root = x := by
  obtain ⟨root, reads⟩ := parameter_through through
  simp only [owedAtExit, Bool.false_eq_true, ite_false] at owed
  obtain ⟨i, e, at_, form⟩ := owed_from _ _ owed
  rw [Nat.zero_add] at form
  have clause : StatedThrough x e.body := by
    rcases form with ⟨r, hr, rfl⟩ | ⟨rfl, _⟩ | ⟨n, rfl⟩
    · exact selection_through root reads hr ht
    · exact stated_through root reads _ ht
    · exact stated_through root reads _ ht
  have routed := owed_route at_ form
  obtain ⟨u, mem, named, selects⟩ :=
    result_used (result := sig.contract.result) clause fun rt route b hb => apart i rt (routed rt route) b hb
  have listed : (e.atResult sig.contract.result).1 ∈
      sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1 :=
    List.mem_map.2 ⟨e, List.mem_of_getElem? at_, rfl⟩
  exact ⟨u, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_append_left _ listed, mem⟩),
    by simp [named, selects]⟩, named⟩

/-- A read an exit's obligation of a type invariant makes through a name is a
use of a clause that a call's return adds. -/
theorem owed_invariant_used {info : CallInfo σ} {o : Obligation} (owed : o ∈ invariantsOwedAtExit info) {t : Term}
    (ht : t ∈ o.rootReads) {x : String} {atEntry : Bool} (through : t.throughParameter? = some (x, atEntry)) :
    ∃ s, (s, none) ∈ info.returnClauses ∧ UsedThrough x s.readUses := by
  obtain ⟨root, reads⟩ := parameter_through through
  obtain ⟨⟨s, i⟩, mem, rfl⟩ := List.mem_map.1 owed
  have listed := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 mem)
  exact ⟨s, List.mem_append_right _ (List.mem_map.2 ⟨s, listed, rfl⟩),
    stated_used s (stated_through root reads s ht)⟩

end Owed

end ClauseRoots
end Kernel
