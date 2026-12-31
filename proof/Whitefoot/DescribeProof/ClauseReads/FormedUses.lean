module

public import Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.StateProof.Header.Invariants

/-!
# The uses and the reads of a formed invariant (part L8)

An invariant is no postcondition, so it has no entry former [MSR-3], and its
bound variables shadow no name [TYPE-6]. So each use it makes
(`Stated.readUses`) is at the point and of a name the clause reads free, and
each read of a root it makes (`Stated.rootReads`) is of the name of one of its
uses, or of the referent that name selects where the use selects it
(`formed_uses`).
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst ReadMapProof
open StateProof.HeaderInvariants (term_read_name rel_read_name mem_rootReadsOf)

variable {A D : String → Prop}

/-- A use of a name that is bound by none of its scope's variables, at the
point. -/
def Plain (u : ReadUse) : Prop :=
  (∀ b ∈ u.scope, b.var ≠ u.root) ∧ u.selection ≠ some true

/-- A read of a root is of the name a use has, or of what that name refers to
where the use selects it. -/
def ReadsAt (r : Term) (u : ReadUse) : Prop :=
  r = .name u.root ∨ r = .deref (.name u.root) ∧ u.selection = some false

/-- The uses and the reads of one part of a clause, with the variables `V`
bound around it. -/
structure Paired (V : List String) (us : List ReadUse) (rs : List Term) : Prop where
  plain : ∀ u ∈ us, Plain u
  read : ∀ u ∈ us, ∃ r ∈ rs, r.rootName? = some u.root
  used : ∀ r ∈ rs, ∀ y, r.rootName? = some y → y ∉ V → ∃ u ∈ us, ReadsAt r u

theorem Paired.nil {V : List String} : Paired V [] [] := by
  exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Paired.append {V : List String} {us us' : List ReadUse} {rs rs' : List Term}
    (h : Paired V us rs) (h' : Paired V us' rs') : Paired V (us ++ us') (rs ++ rs') := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun r hr y hy hv => ?_⟩
  · exact (List.mem_append.1 hu).elim (h.plain u) (h'.plain u)
  · rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨r, hr, e⟩ := h.read u hu
      exact ⟨r, List.mem_append_left _ hr, e⟩
    · obtain ⟨r, hr, e⟩ := h'.read u hu
      exact ⟨r, List.mem_append_right _ hr, e⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨u, hu, e⟩ := h.used r hr y hy hv
      exact ⟨u, List.mem_append_left _ hu, e⟩
    · obtain ⟨u, hu, e⟩ := h'.used r hr y hy hv
      exact ⟨u, List.mem_append_right _ hu, e⟩

/-- A read of a part is no read of a root. -/
theorem Paired.step {V : List String} {us : List ReadUse} {rs : List Term} {r : Term}
    (h : Paired V us rs) (hr : r.rootName? = none) : Paired V us (rs ++ [r]) := by
  refine ⟨h.plain, fun u hu => ?_, fun r' hr' y hy hv => ?_⟩
  · obtain ⟨r', hr', e⟩ := h.read u hu
    exact ⟨r', List.mem_append_left _ hr', e⟩
  · rcases List.mem_append.1 hr' with hr' | hr'
    · exact h.used r' hr' y hy hv
    · cases List.mem_singleton.1 hr'
      rw [hr] at hy
      cases hy

private theorem uses_deref {bs : List Binder} {whole : Term} :
    ∀ {t : Term}, bareName t = none → Term.usesIn bs whole (.deref t) = Term.usesIn bs whole t := by
  intro t h
  cases t with
  | name x => simp [bareName] at h
  | entry t =>
    cases t with
    | name x => simp [bareName] at h
    | _ => simp only [Term.usesIn]
  | _ => simp only [Term.usesIn]

private theorem free_of {V : List String} {bs : List Binder} (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true)
    {x : String} (out : x ∉ V) : ∀ b ∈ bs, b.var ≠ x := fun b hb he =>
  out ((scope x).2 (List.any_eq_true.2 ⟨b, hb, beq_iff_eq.2 he⟩))

private theorem paired_deref {V : List String} {bs : List Binder} {whole t : Term}
    (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) (ne : NoEntry t) (out : ∀ x, bareName t = some x → x ∉ V)
    (ih : Paired V (Term.usesIn bs whole t) t.formedReads) :
    Paired V (Term.usesIn bs whole (.deref t)) (Term.formedReads (.deref t)) := by
  cases hb : bareName t with
  | none =>
    rw [uses_deref hb]
    simp only [Term.formedReads]
    refine ih.step ?_
    cases t with
    | name x => simp [bareName] at hb
    | entry t => exact (show False from ne).elim
    | _ => rfl
  | some x =>
    have hx := out x hb
    cases t with
    | name y =>
      have e : y = x := Option.some.inj hb
      rw [← e] at hx
      simp only [Term.usesIn, Term.formedReads]
      refine ⟨fun u hu => ?_, fun u hu => ?_, fun r hr _ _ _ => ?_⟩
      · cases List.mem_singleton.1 hu
        exact ⟨free_of scope hx, fun h => by cases h⟩
      · cases List.mem_singleton.1 hu
        exact ⟨.name y, List.mem_append_left _ (List.mem_singleton.2 rfl), rfl⟩
      · refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
        rcases List.mem_append.1 hr with hr | hr
        · exact Or.inl (List.mem_singleton.1 hr)
        · exact Or.inr ⟨List.mem_singleton.1 hr, rfl⟩
    | entry t => exact (show False from ne).elim
    | _ => simp [bareName] at hb

mutual
private theorem paired_term {V : List String} {bs : List Binder}
    (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ (t whole : Term), NoEntry t → Rooted A D V t → Paired V (Term.usesIn bs whole t) t.formedReads
  | .lit .., _, _, _ => by
    simp only [Term.usesIn, Term.formedReads]
    exact .nil
  | .flt .., _, _, _ => by
    simp only [Term.usesIn, Term.formedReads]
    exact .nil
  | .name x, _, _, _ => by
    simp only [Term.usesIn, Term.formedReads]
    by_cases hx : x ∈ V
    · rw [ite_eq_left ((scope x).1 hx)]
      refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun r hr y hy hv => ?_⟩
      cases List.mem_singleton.1 hr
      have e : x = y := Option.some.inj hy
      exact absurd (e ▸ hx) hv
    · rw [ite_eq_right fun h => hx ((scope x).2 h)]
      refine ⟨fun u hu => ?_, fun u hu => ?_, fun r hr _ _ _ => ?_⟩
      · cases List.mem_singleton.1 hu
        exact ⟨free_of scope hx, fun h => by cases h⟩
      · cases List.mem_singleton.1 hu
        exact ⟨.name x, List.mem_singleton.2 rfl, rfl⟩
      · exact ⟨_, List.mem_singleton.2 rfl, Or.inl (List.mem_singleton.1 hr)⟩
  | .entry t, _, ne, _ => (show False from ne).elim
  | .field t _, whole, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope t whole ne h).step rfl
  | .payload t _ _, whole, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope t whole ne h).step rfl
  | .measure t _, whole, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope t whole ne h).step rfl
  | .deref t, whole, ne, h =>
    paired_deref scope ne (fun x hx => (h.1 x hx).1) (paired_term scope t whole ne h.2)
  | .index t i, whole, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact ((paired_term scope t whole ne.1 h.1).append (paired_term scope i i ne.2 h.2)).step rfl
  | .row _ _ args, _, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact paired_terms scope args ne h
  | .add a b, _, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope a a ne.1 h.1).append (paired_term scope b b ne.2 h.2)
  | .sub a b, _, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope a a ne.1 h.1).append (paired_term scope b b ne.2 h.2)
  | .mul a b, _, ne, h => by
    simp only [Term.usesIn, Term.formedReads]
    exact (paired_term scope a a ne.1 h.1).append (paired_term scope b b ne.2 h.2)

private theorem paired_terms {V : List String} {bs : List Binder}
    (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ ts : Terms, NoEntryTs ts → RootedTs A D V ts → Paired V (Terms.usesIn bs ts) (Terms.formedReads ts)
  | .nil, _, _ => by
    simp only [Terms.usesIn, Terms.formedReads]
    exact .nil
  | .cons t r, ne, h => by
    simp only [Terms.usesIn, Terms.formedReads]
    exact (paired_term scope t t ne.1 h.1).append (paired_terms scope r ne.2 h.2)
end

private theorem paired_read {V : List String} {bs : List Binder}
    (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) {t : Term} (ne : NoEntry t) (h : Rooted A D V t) :
    Paired V (t.readUses bs) t.reads := by
  have e : t.norm = t := normAt_noEntry t ne
  unfold Term.readUses Term.reads
  rw [e]
  exact paired_term scope t t ne h

private theorem paired_rel {V : List String} {bs : List Binder}
    (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ r : Rel, RelNoEntry r → RelRooted A D V r → Paired V (r.readUses bs) r.reads
  | .truth1 _ a, ne, h => paired_rel scope a ne h
  | .truth2 _ a b, ne, h => (paired_rel scope a ne.1 h.1).append (paired_rel scope b ne.2 h.2)
  | .cmp _ _ _, ne, h => (paired_read scope ne.1 h.1).append (paired_read scope ne.2 h.2)
  | .defined _ _ _, ne, h => (paired_read scope ne.1 h.1).append (paired_read scope ne.2 h.2)
  | .paired _ _, ne, h => (paired_read scope ne.1 h.1).append (paired_read scope ne.2 h.2)
  | .isV t _ v, ne, h => by
    show Paired V (Term.usesIn bs (.payload (t.normAt false) v "") (t.normAt false)) (t.normAt false).formedReads
    rw [normAt_noEntry t ne]
    exact paired_term scope t _ ne h
  | .unchanged _, ne, _ => (show False from ne).elim
  | .bare _, ne, h => paired_read scope ne h

private theorem paired_binders {Ok : String → Prop} :
    ∀ (rest : List Binder) {V S : List String} {bs : List Binder}, (∀ x, x ∈ V ↔ bs.any (·.var == x) = true) →
      BoundsIn Ok NoEntry S rest → BindersRooted A D V rest →
      (∀ u ∈ binderUses bs rest, Plain u ∧ ∃ b ∈ rest, u.root ∈ b.lo.names ++ b.hi.names) ∧
        ∀ (leaf : List Term), ∀ r ∈ scopedRoots V leaf rest, (∃ u ∈ binderUses bs rest, ReadsAt r u) ∨
          (r ∈ leaf ∧ ∃ y, r.rootName? = some y ∧ y ∉ rest.map (·.var))
  | [], _, _, _, _, _, _ => by
    refine ⟨fun _ hu => ?_, fun leaf r hr => ?_⟩
    · simp [binderUses] at hu
    · obtain ⟨h1, y, h2, _⟩ := mem_rootReadsOf.1 (show r ∈ rootReadsOf _ leaf from hr)
      exact Or.inr ⟨h1, y, h2, List.not_mem_nil⟩
  | b :: rest, V, _, bs, scope, over, h => by
    have P := (paired_read scope over.1.1.1 h.1.1).append (paired_read scope over.1.2.1 h.1.2)
    have scope' : ∀ x, x ∈ b.var :: V ↔ (bs ++ [b]).any (·.var == x) = true := by
      intro x
      rw [List.mem_cons, scope x, List.any_append, Bool.or_eq_true]
      simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
      exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
    obtain ⟨h1, h2⟩ := paired_binders rest scope' over.2 h.2
    refine ⟨fun u hu => ?_, fun leaf r hr => ?_⟩
    · rcases List.mem_append.1 (show u ∈ (b.lo.readUses bs ++ b.hi.readUses bs) ++ binderUses (bs ++ [b]) rest from hu)
        with hu | hu
      · obtain ⟨r, hr, e⟩ := P.read u hu
        refine ⟨P.plain u hu, b, List.mem_cons_self, ?_⟩
        rcases List.mem_append.1 hr with hr | hr
        · exact List.mem_append_left _ (term_read_name hr e)
        · exact List.mem_append_right _ (term_read_name hr e)
      · obtain ⟨p, c, hc, e⟩ := h1 u hu
        exact ⟨p, c, List.mem_cons_of_mem _ hc, e⟩
    · rcases List.mem_append.1 (show r ∈ rootReadsOf V (b.lo.reads ++ b.hi.reads) ++ scopedRoots (b.var :: V) leaf rest
          from hr) with hr | hr
      · obtain ⟨h3, y, h4, h5⟩ := mem_rootReadsOf.1 hr
        obtain ⟨u, hu, e⟩ := P.used r h3 y h4 h5
        exact Or.inl ⟨u, List.mem_append_left _ hu, e⟩
      · rcases h2 leaf r hr with ⟨u, hu, e⟩ | ⟨h3, y, h4, h5⟩
        · exact Or.inl ⟨u, List.mem_append_right _ hu, e⟩
        · have h6 := leaf_free rest hr h4
          refine Or.inr ⟨h3, y, h4, fun hy => ?_⟩
          rcases List.mem_cons.1 hy with hy | hy
          · exact h6 (hy ▸ List.mem_cons_self)
          · exact h5 hy
where
  /-- A read of a clause's roots is of a name bound before none of them. -/
  leaf_free {leaf : List Term} {r : Term} {y : String} : ∀ (rest : List Binder) {V : List String},
      r ∈ scopedRoots V leaf rest → r.rootName? = some y → y ∉ V
    | [], V, h, e => by
      obtain ⟨_, z, h2, h3⟩ := mem_rootReadsOf.1 (show r ∈ rootReadsOf V leaf from h)
      cases h2.symm.trans e
      exact h3
    | b :: rest, V, h, e => by
      rcases List.mem_append.1 (show r ∈ rootReadsOf V (b.lo.reads ++ b.hi.reads) ++ scopedRoots (b.var :: V) leaf rest
          from h) with h | h
      · obtain ⟨_, z, h2, h3⟩ := mem_rootReadsOf.1 h
        cases h2.symm.trans e
        exact h3
      · exact fun hy => leaf_free rest h e (List.mem_cons_of_mem _ hy)

/-- Each read of a root that a clause with no entry former makes is one of its
uses'. -/
theorem formed_reads {Ok : String → Prop} {s : Stated} (over : StatedOver Ok s) (rooted : StatedRooted A D s) :
    ∀ r ∈ s.rootReads, ∃ u ∈ s.readUses, ReadsAt r u := by
  cases s with
  | rel r =>
    have P := paired_rel (bs := []) (V := []) (fun x => by simp) r over.1 rooted
    intro t ht
    obtain ⟨h1, y, h2, h3⟩ := mem_rootReadsOf.1 ht
    exact P.used t h1 y h2 h3
  | range c =>
    have scope : ∀ x, x ∈ c.binders.map (·.var) ↔ c.binders.any (·.var == x) = true := fun x => by
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]
    obtain ⟨-, B2⟩ := paired_binders (V := []) (bs := []) c.binders (fun x => by simp) over.1 rooted.1
    have G : ∀ g ∈ c.guards ++ c.concl, Paired (c.binders.map (·.var)) (g.readUses c.binders) g.reads := fun g hg =>
      paired_rel scope g (over.2 g hg).1 (rooted.2 g hg)
    intro t ht
    rcases B2 _ t ht with ⟨u, hu, e⟩ | ⟨hl, y, h1, h2⟩
    · exact ⟨u, List.mem_append_left _ hu, e⟩
    · have : ∃ g ∈ c.guards ++ c.concl, t ∈ g.reads := by
        rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 hl
          exact ⟨g, List.mem_append_left _ hg, h⟩
        · obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 hl
          exact ⟨g, List.mem_append_right _ hg, h⟩
      obtain ⟨g, hg, h⟩ := this
      obtain ⟨u, hu, e⟩ := (G g hg).used t h y h1 h2
      exact ⟨u, List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩), e⟩

/-- Each use of a clause with no entry former is at the point, of a name the
clause reads free and at a root it may read; and each read of a root the
clause makes is one of its uses'. -/
theorem formed_uses {Ok : String → Prop} {s : Stated} (over : StatedOver Ok s) (rooted : StatedRooted A D s)
    (apart : ∀ c, s = .range c → ∀ b ∈ c.binders, ¬ A b.var) :
    (∀ u ∈ s.readUses, Plain u ∧ RootUse A D u ∧ u.root ∈ s.names) ∧
      ∀ r ∈ s.rootReads, ∃ u ∈ s.readUses, ReadsAt r u := by
  have uses := stated_uses rooted
  refine ⟨?_, formed_reads over rooted⟩
  cases s with
  | rel r =>
    have P := paired_rel (bs := []) (V := []) (fun x => by simp) r over.1 rooted
    refine fun u hu => ⟨P.plain u hu, uses u hu, ?_⟩
    obtain ⟨t, ht, e⟩ := P.read u hu
    exact rel_read_name ht e
  | range c =>
    have scope : ∀ x, x ∈ c.binders.map (·.var) ↔ c.binders.any (·.var == x) = true := fun x => by
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]
    obtain ⟨B1, -⟩ := paired_binders (V := []) (bs := []) c.binders (fun x => by simp) over.1 rooted.1
    have G : ∀ g ∈ c.guards ++ c.concl, Paired (c.binders.map (·.var)) (g.readUses c.binders) g.reads := fun g hg =>
      paired_rel scope g (over.2 g hg).1 (rooted.2 g hg)
    intro u hu
    have hA := uses u hu
    have named : Plain u ∧ u.root ∈ (c.binders.flatMap fun b => b.lo.names ++ b.hi.names) ++
        c.guards.flatMap Rel.names ++ c.concl.flatMap Rel.names := by
      rcases List.mem_append.1 (show u ∈ binderUses [] c.binders ++
          (c.guards ++ c.concl).flatMap (Rel.readUses c.binders) from hu) with hu | hu
      · obtain ⟨p, b, hb, e⟩ := B1 u hu
        exact ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, e⟩))⟩
      · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hu
        obtain ⟨t, ht, e⟩ := (G g hg).read u hu
        have hn := rel_read_name ht e
        refine ⟨(G g hg).plain u hu, ?_⟩
        rcases List.mem_append.1 hg with hg | hg
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hn⟩))
        · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hn⟩)
    refine ⟨named.1, hA, List.mem_filter.2 ⟨List.mem_eraseDups.2 named.2, ?_⟩⟩
    have hv : u.root ∉ c.binders.map (·.var) := by
      intro hm
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
      exact apart c rfl b hb (by
        have e' : b.var = u.root := e
        rw [e']
        exact hA.1)
    have hc : (c.binders.map (·.var)).contains u.root = false := by
      cases h : (c.binders.map (·.var)).contains u.root with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 h) hv
    simp only [hc, Bool.not_false]

end ClauseRoots
end Kernel
