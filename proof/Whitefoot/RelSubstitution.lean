import Whitefoot.RelStatements

/-!
# The substitution theorems of part L7

Proofs of `InstanceIsSubstitution` and `OwedInstancesHold`
(`RelStatements.lean`). The core is a simulation between two frames: when
each name a term contains reads in the first frame as its image reads in the
second, the term and its image have one type and one value, and their reads
are read alike by every later step and every relation (`sim`, `simRel`). An
instance binds a root to the value a read gives. A call binds each parameter
to its argument, and a range clause's bound variables, renamed apart from the
arguments, take the same integers in both frames (`walk`). A conclusion's
reads are defined in the caller where they are defined in the callee
(`conclTransfer`): a read of the requirement is read alike, and a read inside
an argument is a read of a term that has a value (`readsDefined`), which
formation's form keeps (`normVal`). The lemmas live in `Kernel.RelSubst`,
apart from the names of the other relation proofs.
-/

namespace Kernel
namespace RelSubst

variable {σ : RelSetting}

/-! ## Names, substitution as a map of names, and entry formers -/

mutual
/-- Every name a term contains: its root, its subscripts' names and its
operands' names. -/
def rawNames : Term → List String
  | .lit .. => []
  | .name x => [x]
  | .entry t => rawNames t
  | .field t _ => rawNames t
  | .payload t _ _ => rawNames t
  | .deref t => rawNames t
  | .index t i => rawNames t ++ rawNames i
  | .measure t _ => rawNames t
  | .row _ _ args => rawNamesTs args
  | .add a b => rawNames a ++ rawNames b
  | .sub a b => rawNames a ++ rawNames b
  | .mul a b => rawNames a ++ rawNames b

/-- Every name operands contain. -/
def rawNamesTs : Terms → List String
  | .nil => []
  | .cons t r => rawNames t ++ rawNamesTs r
end

/-- Every name a relation contains. -/
def relNames : Rel → List String
  | .truth1 _ a => relNames a
  | .truth2 _ a b => relNames a ++ relNames b
  | .cmp _ a b => rawNames a ++ rawNames b
  | .defined _ a b => rawNames a ++ rawNames b
  | .isV t _ _ => rawNames t
  | .unchanged t => rawNames t
  | .bare t => rawNames t

mutual
/-- The term with each name replaced by its image. -/
def mapT (φ : String → Term) : Term → Term
  | .lit b s z => .lit b s z
  | .name y => φ y
  | .entry t => .entry (mapT φ t)
  | .field t f => .field (mapT φ t) f
  | .payload t v f => .payload (mapT φ t) v f
  | .deref t => .deref (mapT φ t)
  | .index t i => .index (mapT φ t) (mapT φ i)
  | .measure t k => .measure (mapT φ t) k
  | .row r tys args => .row r tys (mapTs φ args)
  | .add a b => .add (mapT φ a) (mapT φ b)
  | .sub a b => .sub (mapT φ a) (mapT φ b)
  | .mul a b => .mul (mapT φ a) (mapT φ b)

/-- The operands with each name replaced by its image. -/
def mapTs (φ : String → Term) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (mapT φ t) (mapTs φ r)
end

/-- The relation with each name replaced by its image. -/
def mapR (φ : String → Term) : Rel → Rel
  | .truth1 k a => .truth1 k (mapR φ a)
  | .truth2 k a b => .truth2 k (mapR φ a) (mapR φ b)
  | .cmp op a b => .cmp op (mapT φ a) (mapT φ b)
  | .defined q a b => .defined q (mapT φ a) (mapT φ b)
  | .isV t neg v => .isV (mapT φ t) neg v
  | .unchanged t => .unchanged (mapT φ t)
  | .bare t => .bare (mapT φ t)

/-- The term a substitution puts in place of a name. -/
def img (m : List (String × Term)) (y : String) : Term := (Term.name y).substMany m

/-- The image of a name under a renaming followed by a substitution. -/
def comp (m ren : List (String × Term)) (y : String) : Term := mapT (img m) (img ren y)

mutual
theorem subst_eq_map (m : List (String × Term)) : ∀ t : Term, t.substMany m = mapT (img m) t
  | .lit .. => rfl
  | .name _ => rfl
  | .entry t => by simp only [Term.substMany, mapT, subst_eq_map m t]
  | .field t _ => by simp only [Term.substMany, mapT, subst_eq_map m t]
  | .payload t _ _ => by simp only [Term.substMany, mapT, subst_eq_map m t]
  | .deref t => by simp only [Term.substMany, mapT, subst_eq_map m t]
  | .index t i => by simp only [Term.substMany, mapT, subst_eq_map m t, subst_eq_map m i]
  | .measure t _ => by simp only [Term.substMany, mapT, subst_eq_map m t]
  | .row _ _ args => by simp only [Term.substMany, mapT, substTs_eq_map m args]
  | .add a b => by simp only [Term.substMany, mapT, subst_eq_map m a, subst_eq_map m b]
  | .sub a b => by simp only [Term.substMany, mapT, subst_eq_map m a, subst_eq_map m b]
  | .mul a b => by simp only [Term.substMany, mapT, subst_eq_map m a, subst_eq_map m b]

theorem substTs_eq_map (m : List (String × Term)) : ∀ ts : Terms, Terms.substMany m ts = mapTs (img m) ts
  | .nil => rfl
  | .cons t r => by simp only [Terms.substMany, mapTs, subst_eq_map m t, substTs_eq_map m r]
end

theorem substR_eq_map (m : List (String × Term)) : ∀ R : Rel, R.substMany m = mapR (img m) R
  | .truth1 _ a => by simp only [Rel.substMany, mapR, substR_eq_map m a]
  | .truth2 _ a b => by simp only [Rel.substMany, mapR, substR_eq_map m a, substR_eq_map m b]
  | .cmp _ a b => by simp only [Rel.substMany, mapR, subst_eq_map m a, subst_eq_map m b]
  | .defined _ a b => by simp only [Rel.substMany, mapR, subst_eq_map m a, subst_eq_map m b]
  | .isV t _ _ => by simp only [Rel.substMany, mapR, subst_eq_map m t]
  | .unchanged t => by simp only [Rel.substMany, mapR, subst_eq_map m t]
  | .bare t => by simp only [Rel.substMany, mapR, subst_eq_map m t]

mutual
theorem map_map (φ χ : String → Term) : ∀ t : Term, mapT χ (mapT φ t) = mapT (fun y => mapT χ (φ y)) t
  | .lit .. => rfl
  | .name _ => rfl
  | .entry t => by simp only [mapT, map_map φ χ t]
  | .field t _ => by simp only [mapT, map_map φ χ t]
  | .payload t _ _ => by simp only [mapT, map_map φ χ t]
  | .deref t => by simp only [mapT, map_map φ χ t]
  | .index t i => by simp only [mapT, map_map φ χ t, map_map φ χ i]
  | .measure t _ => by simp only [mapT, map_map φ χ t]
  | .row _ _ args => by simp only [mapT, mapTs_map φ χ args]
  | .add a b => by simp only [mapT, map_map φ χ a, map_map φ χ b]
  | .sub a b => by simp only [mapT, map_map φ χ a, map_map φ χ b]
  | .mul a b => by simp only [mapT, map_map φ χ a, map_map φ χ b]

theorem mapTs_map (φ χ : String → Term) :
    ∀ ts : Terms, mapTs χ (mapTs φ ts) = mapTs (fun y => mapT χ (φ y)) ts
  | .nil => rfl
  | .cons t r => by simp only [mapTs, map_map φ χ t, mapTs_map φ χ r]
end

theorem mapR_map (φ χ : String → Term) : ∀ R : Rel, mapR χ (mapR φ R) = mapR (fun y => mapT χ (φ y)) R
  | .truth1 _ a => by simp only [mapR, mapR_map φ χ a]
  | .truth2 _ a b => by simp only [mapR, mapR_map φ χ a, mapR_map φ χ b]
  | .cmp _ a b => by simp only [mapR, map_map φ χ a, map_map φ χ b]
  | .defined _ a b => by simp only [mapR, map_map φ χ a, map_map φ χ b]
  | .isV t _ _ => by simp only [mapR, map_map φ χ t]
  | .unchanged t => by simp only [mapR, map_map φ χ t]
  | .bare t => by simp only [mapR, map_map φ χ t]

/-- A renaming followed by a substitution is one map of names. -/
theorem subst_subst (m ren : List (String × Term)) (t : Term) :
    (t.substMany ren).substMany m = mapT (comp m ren) t := by
  rw [subst_eq_map ren, subst_eq_map m, map_map]
  rfl

theorem substR_substR (m ren : List (String × Term)) (R : Rel) :
    (R.substMany ren).substMany m = mapR (comp m ren) R := by
  rw [substR_eq_map ren, substR_eq_map m, mapR_map]
  rfl

theorem rootNone_map (φ : String → Term) : ∀ t : Term, t.root? = none → (mapT φ t).root? = none
  | .lit .., _ => by simp [mapT, Term.root?]
  | .name _, h => by simp [Term.root?] at h
  | .entry t, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .field t _, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .payload t _ _, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .deref t, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .index t _, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .measure t _, h => by
    simp only [mapT, Term.root?] at h ⊢; exact rootNone_map φ t h
  | .row .., _ => by simp [mapT, Term.root?]
  | .add .., _ => by simp [mapT, Term.root?]
  | .sub .., _ => by simp [mapT, Term.root?]
  | .mul .., _ => by simp [mapT, Term.root?]

mutual
/-- Each entry former of the term encloses a term whose spine begins at no
name, so that it reads nothing in any frame. -/
def EntryOk : Term → Prop
  | .lit .. => True
  | .name _ => True
  | .entry t => t.root? = none
  | .field t _ => EntryOk t
  | .payload t _ _ => EntryOk t
  | .deref t => EntryOk t
  | .index t i => EntryOk t ∧ EntryOk i
  | .measure t _ => EntryOk t
  | .row _ _ args => EntryOkTs args
  | .add a b => EntryOk a ∧ EntryOk b
  | .sub a b => EntryOk a ∧ EntryOk b
  | .mul a b => EntryOk a ∧ EntryOk b

/-- The same of operands. -/
def EntryOkTs : Terms → Prop
  | .nil => True
  | .cons t r => EntryOk t ∧ EntryOkTs r
end

/-- The same of a relation; `P unchanged` reads at both versions, so its read
too begins at no name. -/
def RelOk : Rel → Prop
  | .truth1 _ a => RelOk a
  | .truth2 _ a b => RelOk a ∧ RelOk b
  | .cmp _ a b => EntryOk a ∧ EntryOk b
  | .defined _ a b => EntryOk a ∧ EntryOk b
  | .isV t _ _ => EntryOk t
  | .unchanged t => t.root? = none
  | .bare t => EntryOk t

mutual
/-- The term has no entry former, as formation at a requirement gives. -/
def NoEntry : Term → Prop
  | .lit .. => True
  | .name _ => True
  | .entry _ => False
  | .field t _ => NoEntry t
  | .payload t _ _ => NoEntry t
  | .deref t => NoEntry t
  | .index t i => NoEntry t ∧ NoEntry i
  | .measure t _ => NoEntry t
  | .row _ _ args => NoEntryTs args
  | .add a b => NoEntry a ∧ NoEntry b
  | .sub a b => NoEntry a ∧ NoEntry b
  | .mul a b => NoEntry a ∧ NoEntry b

/-- The same of operands. -/
def NoEntryTs : Terms → Prop
  | .nil => True
  | .cons t r => NoEntry t ∧ NoEntryTs r
end

/-- A relation with no entry former and no `unchanged`. -/
def RelNoEntry : Rel → Prop
  | .truth1 _ a => RelNoEntry a
  | .truth2 _ a b => RelNoEntry a ∧ RelNoEntry b
  | .cmp _ a b => NoEntry a ∧ NoEntry b
  | .defined _ a b => NoEntry a ∧ NoEntry b
  | .isV t _ _ => NoEntry t
  | .unchanged _ => False
  | .bare t => NoEntry t

mutual
/-- Each entry former of the term encloses a name, as in formation's form. -/
def EntryNormal : Term → Prop
  | .lit .. => True
  | .name _ => True
  | .entry t => ∃ x, t = .name x
  | .field t _ => EntryNormal t
  | .payload t _ _ => EntryNormal t
  | .deref t => EntryNormal t
  | .index t i => EntryNormal t ∧ EntryNormal i
  | .measure t _ => EntryNormal t
  | .row _ _ args => EntryNormalTs args
  | .add a b => EntryNormal a ∧ EntryNormal b
  | .sub a b => EntryNormal a ∧ EntryNormal b
  | .mul a b => EntryNormal a ∧ EntryNormal b

/-- The same of operands. -/
def EntryNormalTs : Terms → Prop
  | .nil => True
  | .cons t r => EntryNormal t ∧ EntryNormalTs r
end

/-- A read with a step that formation's form keeps as a read of its own. -/
def isStep : Term → Bool
  | .field .. | .payload .. | .deref _ | .index .. | .measure .. => true
  | _ => false

/-- Whether a term is a name. -/
def isNameB : Term → Bool
  | .name _ => true
  | _ => false

mutual
theorem entryOk_of_noEntry : ∀ t : Term, NoEntry t → EntryOk t
  | .lit .., _ => trivial
  | .name _, _ => trivial
  | .entry _, h => False.elim h
  | .field t _, h => entryOk_of_noEntry t h
  | .payload t _ _, h => entryOk_of_noEntry t h
  | .deref t, h => entryOk_of_noEntry t h
  | .index t i, h => And.intro (entryOk_of_noEntry t (And.left h)) (entryOk_of_noEntry i (And.right h))
  | .measure t _, h => entryOk_of_noEntry t h
  | .row _ _ args, h => entryOkTs_of_noEntry args h
  | .add a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .sub a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .mul a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))

theorem entryOkTs_of_noEntry : ∀ ts : Terms, NoEntryTs ts → EntryOkTs ts
  | .nil, _ => trivial
  | .cons t r, h => And.intro (entryOk_of_noEntry t (And.left h)) (entryOkTs_of_noEntry r (And.right h))
end

theorem relOk_of_relNoEntry : ∀ R : Rel, RelNoEntry R → RelOk R
  | .truth1 _ a, h => relOk_of_relNoEntry a h
  | .truth2 _ a b, h =>
    And.intro (relOk_of_relNoEntry a (And.left h)) (relOk_of_relNoEntry b (And.right h))
  | .cmp _ a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .defined _ a b, h =>
    And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .isV t _ _, h => entryOk_of_noEntry t h
  | .unchanged _, h => False.elim h
  | .bare t, h => entryOk_of_noEntry t h

mutual
theorem normAt_noEntry : ∀ t : Term, NoEntry t → t.normAt false = t
  | .lit .., _ => rfl
  | .name _, _ => rfl
  | .entry _, h => False.elim h
  | .field t _, h => by simp only [Term.normAt, normAt_noEntry t h]
  | .payload t _ _, h => by simp only [Term.normAt, normAt_noEntry t h]
  | .deref t, h => by simp only [Term.normAt, normAt_noEntry t h]
  | .index t i, h => by
    simp only [Term.normAt, normAt_noEntry t (And.left h), normAt_noEntry i (And.right h)]
  | .measure t _, h => by simp only [Term.normAt, normAt_noEntry t h]
  | .row _ _ args, h => by simp only [Term.normAt, normAtTs_noEntry args h]
  | .add a b, h => by
    simp only [Term.normAt, normAt_noEntry a (And.left h), normAt_noEntry b (And.right h)]
  | .sub a b, h => by
    simp only [Term.normAt, normAt_noEntry a (And.left h), normAt_noEntry b (And.right h)]
  | .mul a b, h => by
    simp only [Term.normAt, normAt_noEntry a (And.left h), normAt_noEntry b (And.right h)]

theorem normAtTs_noEntry : ∀ ts : Terms, NoEntryTs ts → Terms.normAt ts = ts
  | .nil, _ => rfl
  | .cons t r, h => by
    simp only [Terms.normAt, normAt_noEntry t (And.left h), normAtTs_noEntry r (And.right h)]
end

mutual
/-- Formation's form of a term with no entry former, after a map of names, is
the term with each image in formation's form. -/
theorem norm_map (φ : String → Term) :
    ∀ t : Term, NoEntry t → (mapT φ t).normAt false = mapT (fun y => (φ y).normAt false) t
  | .lit .., _ => rfl
  | .name _, _ => rfl
  | .entry _, h => False.elim h
  | .field t _, h => by simp only [mapT, Term.normAt, norm_map φ t h]
  | .payload t _ _, h => by simp only [mapT, Term.normAt, norm_map φ t h]
  | .deref t, h => by simp only [mapT, Term.normAt, norm_map φ t h]
  | .index t i, h => by
    simp only [mapT, Term.normAt, norm_map φ t (And.left h), norm_map φ i (And.right h)]
  | .measure t _, h => by simp only [mapT, Term.normAt, norm_map φ t h]
  | .row _ _ args, h => by simp only [mapT, Term.normAt, normTs_map φ args h]
  | .add a b, h => by
    simp only [mapT, Term.normAt, norm_map φ a (And.left h), norm_map φ b (And.right h)]
  | .sub a b, h => by
    simp only [mapT, Term.normAt, norm_map φ a (And.left h), norm_map φ b (And.right h)]
  | .mul a b, h => by
    simp only [mapT, Term.normAt, norm_map φ a (And.left h), norm_map φ b (And.right h)]

theorem normTs_map (φ : String → Term) :
    ∀ ts : Terms, NoEntryTs ts → Terms.normAt (mapTs φ ts) = mapTs (fun y => (φ y).normAt false) ts
  | .nil, _ => rfl
  | .cons t r, h => by
    simp only [mapTs, Terms.normAt, norm_map φ t (And.left h), normTs_map φ r (And.right h)]
end

mutual
theorem normal_normAt : ∀ (a : Bool) (t : Term), EntryNormal (t.normAt a)
  | _, .lit .. => trivial
  | false, .name _ => trivial
  | true, .name x => Exists.intro x rfl
  | _, .entry t => normal_normAt true t
  | a, .field t _ => normal_normAt a t
  | a, .payload t _ _ => normal_normAt a t
  | a, .deref t => normal_normAt a t
  | a, .index t i => And.intro (normal_normAt a t) (normal_normAt false i)
  | a, .measure t _ => normal_normAt a t
  | _, .row _ _ args => normalTs_normAt args
  | a, .add x y => And.intro (normal_normAt a x) (normal_normAt a y)
  | a, .sub x y => And.intro (normal_normAt a x) (normal_normAt a y)
  | a, .mul x y => And.intro (normal_normAt a x) (normal_normAt a y)

theorem normalTs_normAt : ∀ ts : Terms, EntryNormalTs (Terms.normAt ts)
  | .nil => trivial
  | .cons t r => And.intro (normal_normAt false t) (normalTs_normAt r)
end

/-! ## Where the names of a term are read -/

mutual
theorem rawNames_root : ∀ (t : Term) (a : Bool), ∀ y ∈ rawNames t,
    ∃ r ∈ (t.normAt a).formedReads, r.root? = some y
  | .lit .., _, y, hy => by simp [rawNames] at hy
  | .name x, a, y, hy => by
    have hx : y = x := by simpa [rawNames] using hy
    subst hx
    cases a
    · exact ⟨.name y, by simp [Term.normAt, Term.formedReads], rfl⟩
    · exact ⟨.entry (.name y), by simp [Term.normAt, Term.formedReads], rfl⟩
  | .entry t, _, y, hy => by
    simp only [Term.normAt]; exact rawNames_root t true y hy
  | .field t _, a, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t a y hy
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .payload t _ _, a, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t a y hy
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .deref t, a, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t a y hy
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .index t i, a, y, hy => by
    simp only [rawNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root t a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root i false y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .measure t _, a, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t a y hy
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .row _ _ args, _, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNamesTs_root args y hy
    exact ⟨r, by simpa [Term.normAt, Term.formedReads] using hr, h⟩
  | .add x z, a, y, hy => by
    simp only [rawNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root x a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root z a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .sub x z, a, y, hy => by
    simp only [rawNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root x a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root z a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
  | .mul x z, a, y, hy => by
    simp only [rawNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root x a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root z a y hy
      exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], h⟩

theorem rawNamesTs_root : ∀ ts : Terms, ∀ y ∈ rawNamesTs ts,
    ∃ r ∈ (Terms.normAt ts).formedReads, r.root? = some y
  | .nil, y, hy => by simp [rawNamesTs] at hy
  | .cons t rest, y, hy => by
    simp only [rawNamesTs, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root t false y hy
      exact ⟨r, by simp [Terms.normAt, Terms.formedReads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNamesTs_root rest y hy
      exact ⟨r, by simp [Terms.normAt, Terms.formedReads, hr], h⟩
end

theorem rawNames_names (t : Term) (y : String) (hy : y ∈ rawNames t) : y ∈ t.names := by
  obtain ⟨r, hr, h⟩ := rawNames_root t false y hy
  simp only [Term.names, Term.reads, Term.norm, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨r, hr, h⟩

theorem relNames_root : ∀ R : Rel, ∀ y ∈ relNames R, ∃ r ∈ R.reads, r.root? = some y
  | .truth1 _ a, y, hy => by
    obtain ⟨r, hr, h⟩ := relNames_root a y hy
    exact ⟨r, by simpa [Rel.reads] using hr, h⟩
  | .truth2 _ a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := relNames_root a y hy
      exact ⟨r, by simp [Rel.reads, hr], h⟩
    · obtain ⟨r, hr, h⟩ := relNames_root b y hy
      exact ⟨r, by simp [Rel.reads, hr], h⟩
  | .cmp _ a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root a false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root b false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .defined _ a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := rawNames_root a false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
    · obtain ⟨r, hr, h⟩ := rawNames_root b false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .isV t _ _, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .unchanged t, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .bare t, y, hy => by
    obtain ⟨r, hr, h⟩ := rawNames_root t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩

theorem relNames_names (R : Rel) (y : String) (hy : y ∈ relNames R) : y ∈ R.names := by
  obtain ⟨r, hr, h⟩ := relNames_root R y hy
  simp only [Rel.names, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨r, hr, h⟩

/-! ## The reads formation forms, after a map of names -/

mutual
theorem formed_sub : ∀ t : Term, NoEntry t → ∀ s ∈ t.formedReads,
    NoEntry s ∧ (isNameB s = true ∨ isStep s = true) ∧ ∀ x ∈ rawNames s, x ∈ rawNames t
  | .lit .., _, s, hs => by simp [Term.formedReads] at hs
  | .name y, _, s, hs => by
    have : s = .name y := by simpa [Term.formedReads] using hs
    subst this
    exact ⟨trivial, Or.inl rfl, fun x hx => hx⟩
  | .entry _, h, _, _ => False.elim h
  | .field t fl, h, s, hs => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · obtain ⟨a, b, c⟩ := formed_sub t h s hs
      exact ⟨a, b, fun x hx => c x hx⟩
    · exact ⟨h, Or.inr rfl, fun x hx => hx⟩
  | .payload t v fl, h, s, hs => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · obtain ⟨a, b, c⟩ := formed_sub t h s hs
      exact ⟨a, b, fun x hx => c x hx⟩
    · exact ⟨h, Or.inr rfl, fun x hx => hx⟩
  | .deref t, h, s, hs => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · obtain ⟨a, b, c⟩ := formed_sub t h s hs
      exact ⟨a, b, fun x hx => c x hx⟩
    · exact ⟨h, Or.inr rfl, fun x hx => hx⟩
  | .index t i, h, s, hs => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · obtain ⟨a, b, c⟩ := formed_sub t (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub i (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
    · exact ⟨h, Or.inr rfl, fun x hx => hx⟩
  | .measure t m, h, s, hs => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · obtain ⟨a, b, c⟩ := formed_sub t h s hs
      exact ⟨a, b, fun x hx => c x hx⟩
    · exact ⟨h, Or.inr rfl, fun x hx => hx⟩
  | .row _ _ args, h, s, hs => by
    obtain ⟨a, b, c⟩ := formedTs_sub args h s (by simpa [Term.formedReads] using hs)
    exact ⟨a, b, fun x hx => c x hx⟩
  | .add p q, h, s, hs => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub p (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
  | .sub p q, h, s, hs => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub p (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
  | .mul p q, h, s, hs => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub p (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNames, c x hx]⟩

theorem formedTs_sub : ∀ ts : Terms, NoEntryTs ts → ∀ s ∈ Terms.formedReads ts,
    NoEntry s ∧ (isNameB s = true ∨ isStep s = true) ∧ ∀ x ∈ rawNames s, x ∈ rawNamesTs ts
  | .nil, _, s, hs => by simp [Terms.formedReads] at hs
  | .cons t r, h, s, hs => by
    simp only [Terms.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub t (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNamesTs, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formedTs_sub r (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [rawNamesTs, c x hx]⟩
end

mutual
/-- Each read formed from a term with its names mapped is the image of a
read the term forms, or a read its image of a name forms. -/
theorem reads_map (ψ : String → Term) : ∀ t : Term, NoEntry t → ∀ t' ∈ (mapT ψ t).formedReads,
    (∃ s ∈ t.formedReads, isStep s = true ∧ t' = mapT ψ s) ∨
      ∃ y ∈ rawNames t, t' ∈ (ψ y).formedReads
  | .lit .., _, t', ht => by simp [mapT, Term.formedReads] at ht
  | .name y, _, t', ht => Or.inr ⟨y, by simp [rawNames], ht⟩
  | .entry _, h, _, _ => False.elim h
  | .field t fl, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · rcases reads_map ψ t h t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, hy, hr⟩
    · exact Or.inl ⟨.field t fl, by simp [Term.formedReads], rfl, rfl⟩
  | .payload t v fl, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · rcases reads_map ψ t h t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, hy, hr⟩
    · exact Or.inl ⟨.payload t v fl, by simp [Term.formedReads], rfl, rfl⟩
  | .deref t, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · rcases reads_map ψ t h t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, hy, hr⟩
    · exact Or.inl ⟨.deref t, by simp [Term.formedReads], rfl, rfl⟩
  | .index t i, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · rcases reads_map ψ t (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
    · rcases reads_map ψ i (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
    · exact Or.inl ⟨.index t i, by simp [Term.formedReads], rfl, rfl⟩
  | .measure t m, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · rcases reads_map ψ t h t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, hy, hr⟩
    · exact Or.inl ⟨.measure t m, by simp [Term.formedReads], rfl, rfl⟩
  | .row _ _ args, h, t', ht => by
    rcases readsTs_map ψ args h t' (by simpa [mapT, Term.formedReads] using ht) with
      ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
    · exact Or.inl ⟨s, by simpa [Term.formedReads] using hs, hst, rfl⟩
    · exact Or.inr ⟨y, hy, hr⟩
  | .add p q, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ p (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
  | .sub p q, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ p (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
  | .mul p q, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ p (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNames, hy], hr⟩

theorem readsTs_map (ψ : String → Term) : ∀ ts : Terms, NoEntryTs ts →
    ∀ t' ∈ (mapTs ψ ts).formedReads,
      (∃ s ∈ Terms.formedReads ts, isStep s = true ∧ t' = mapT ψ s) ∨
        ∃ y ∈ rawNamesTs ts, t' ∈ (ψ y).formedReads
  | .nil, _, t', ht => by simp [mapTs, Terms.formedReads] at ht
  | .cons t r, h, t', ht => by
    simp only [mapTs, Terms.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ t (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Terms.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNamesTs, hy], hr⟩
    · rcases readsTs_map ψ r (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Terms.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [rawNamesTs, hy], hr⟩
end

/-! ## Values, parts and places -/

theorem at?_append : ∀ (v : Owned) (p q : Path), v.at? (p ++ q) = (v.at? p).bind fun w => w.at? q
  | v, [], q => by simp [Owned.at?]
  | .agg h t ps, i :: rest, q => by
    simp only [List.cons_append, Owned.at?]
    rcases ps.get? i with _ | (_ | w)
    · rfl
    · rfl
    · exact at?_append w rest q
  | .int .., _ :: _, _ => rfl
  | .unit, _ :: _, _ => rfl
  | .handle _, _ :: _, _ => rfl

theorem get?_snoc (s : Store) (p : Place) (w : Owned) (i : Nat) (h : s.get? p = some (.owned w)) :
    s.get? ⟨p.root, p.path ++ [i]⟩ = (w.at? [i]).map Held.owned := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    simp [Store.get?] at h
    simp [Store.get?, h]
  | cons j rest =>
    rcases hr : s.root? r with _ | (v | q | ⟨b, es⟩)
    · simp [Store.get?, hr] at h
    · simp [Store.get?, hr] at h ⊢
      have := at?_append v (j :: rest) [i]
      simp [h] at this
      simp [this]
    · simp [Store.get?, hr] at h
    · simp [Store.get?, hr] at h

theorem part_value (c : Cursor) (w : Owned) (i : Nat) (h : c.value? = some w) :
    (c.part i).map Cursor.value? = (w.at? [i]).map some := by
  cases c with
  | held x hd =>
    cases hd with
    | owned v =>
      simp only [Cursor.value?, Option.some.injEq] at h
      subst h
      simp only [Cursor.part]
      rcases v.at? [i] with _ | u <;> rfl
    | ref p => simp [Cursor.value?] at h
    | range b es => simp [Cursor.value?] at h
  | value v =>
    simp only [Cursor.value?, Option.some.injEq] at h
    subst h
    simp only [Cursor.part]
    rcases v.at? [i] with _ | u <;> rfl
  | place s p =>
    have hg : s.get? p = some (.owned w) := by
      simp only [Cursor.value?] at h
      split at h <;> simp_all
    have hq := get?_snoc s p w i hg
    rcases hw : w.at? [i] with _ | u
    · simp [Cursor.part, hq, hw]
    · simp [Cursor.part, Cursor.value?, hq, hw]
  | through s hd => simp [Cursor.value?] at h

theorem part_of_valued {c : Cursor} {w : Owned} (h : c.value? = some w) (i : Nat) :
    (c.part i = none ∧ w.at? [i] = none) ∨
      ∃ c' w', c.part i = some c' ∧ c'.value? = some w' ∧ w.at? [i] = some w' := by
  have hp := part_value c w i h
  rcases hc : c.part i with _ | c' <;> rcases hw : w.at? [i] with _ | w'
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp
    simp at hp
    exact Or.inr ⟨c', w', rfl, hp, rfl⟩

theorem part_of_int {c : Cursor} {b : Nat} {s : Bool} {z : Int} (h : c.value? = some (.int b s z))
    (i : Nat) : c.part i = none := by
  rcases part_of_valued h i with ⟨hn, _⟩ | ⟨c', w', _, _, hw⟩
  · exact hn
  · first
      | simp [Owned.at?] at hw
      | cases hw

theorem place_part {s : Store} {p : Place} {k : Nat} {c' : Cursor}
    (h : (Cursor.place s p).part k = some c') : ∃ q, c' = .place s q := by
  simp only [Cursor.part] at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

theorem ofOwned_int {v : Owned} {z : Int} (h : Val.ofOwned v = .int z) : ∃ b s, v = .int b s z := by
  cases v <;> simp_all [Val.ofOwned]

/-- Two values a relation reads alike are one value, or both integers. -/
theorem ofOwned_eq {v v' : Owned} (h : Val.ofOwned v = Val.ofOwned v') :
    v = v' ∨ ((∃ b s z, v = .int b s z) ∧ ∃ b s z, v' = .int b s z) := by
  cases v with
  | int b s z =>
    cases v' with
    | int b' s' z' => exact Or.inr ⟨⟨b, s, z, rfl⟩, ⟨b', s', z', rfl⟩⟩
    | unit => simp [Val.ofOwned] at h
    | handle o => simp [Val.ofOwned] at h
    | agg hh t ps => simp [Val.ofOwned] at h
  | unit =>
    cases v' with
    | int b' s' z' => simp [Val.ofOwned] at h
    | unit => exact Or.inl rfl
    | handle o => simp [Val.ofOwned] at h
    | agg hh t ps => simp [Val.ofOwned] at h
  | handle o =>
    cases v' with
    | int b' s' z' => simp [Val.ofOwned] at h
    | unit => simp [Val.ofOwned] at h
    | handle o' => simp [Val.ofOwned] at h; exact Or.inl (by rw [h])
    | agg hh t ps => simp [Val.ofOwned] at h
  | agg hh t ps =>
    cases v' with
    | int b' s' z' => simp [Val.ofOwned] at h
    | unit => simp [Val.ofOwned] at h
    | handle o => simp [Val.ofOwned] at h
    | agg hh' t' ps' =>
      simp only [Val.ofOwned, Val.other.injEq] at h
      exact Or.inl h

theorem held_value (x x' : Root) (hd : Held) : (Cursor.held x hd).value? = (Cursor.held x' hd).value? := by
  cases hd <;> rfl

theorem held_part (x x' : Root) (hd : Held) (i : Nat) :
    (Cursor.held x hd).part i = (Cursor.held x' hd).part i := by
  cases hd <;> rfl

theorem noThrough_of_value {c : Cursor} {w : Owned} (h : c.value? = some w) :
    ∀ s hd, c ≠ .through s hd := by
  intro s hd hc
  subst hc
  simp [Cursor.value?] at h

/-! ## Reads so far that are read alike -/

/-- Each read so far the option holds reads an integer. -/
abbrev IntCur (o : Option (ReadSoFar σ)) : Prop :=
  ∀ c ty e, o = some (c, ty, e) → ∃ b s z, c.value? = some (.int b s z)

/-- Two cursors that every later step reads alike: they read one value; or
each is a root holding one thing, with the same validity in its frame's
history and no entry former on its spine; or they are one place, or one
range reference's referent. -/
abbrev CR (h1 h2 : σ.History) (c1 : Cursor) (e1 : Bool) (c2 : Cursor) (e2 : Bool) : Prop :=
  (∃ w, c1.value? = some w ∧ c2.value? = some w) ∨
    (∃ x1 x2 hd, c1 = .held x1 hd ∧ c2 = .held x2 hd ∧ e1 = false ∧ e2 = false ∧
      σ.refValid h1 x1 = σ.refValid h2 x2) ∨
    (c1 = c2 ∧ ((∃ s p, c1 = .place s p) ∨ (∃ s hd, c1 = .through s hd)))

/-- Both reads undefined, or both defined, of one type, and read alike. -/
abbrev Strong (h1 h2 : σ.History) : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  | none, none => True
  | some (c1, ty1, e1), some (c2, ty2, e2) => ty1 = ty2 ∧ CR h1 h2 c1 e1 c2 e2
  | _, _ => False

/-- `Strong`, or each read undefined or an integer: a relation reads an
integer only through its value, and no later step is defined on one. -/
abbrev Weak (h1 h2 : σ.History) (o1 o2 : Option (ReadSoFar σ)) : Prop :=
  Strong h1 h2 o1 o2 ∨ (IntCur o1 ∧ IntCur o2)

theorem strong_mk {h1 h2 : σ.History} {c1 c2 : Cursor} {ty : σ.Ty} {e1 e2 : Bool}
    (h : CR h1 h2 c1 e1 c2 e2) : Strong h1 h2 (some (c1, ty, e1)) (some (c2, ty, e2)) :=
  And.intro rfl h

theorem strong_none (h1 h2 : σ.History) : Strong h1 h2 none none := trivial

theorem weak_none (h1 h2 : σ.History) : Weak h1 h2 none none := Or.inl trivial

/-- Reads so far that are places or range referents, read alike with
themselves. -/
theorem strong_placeLike (h1 h2 : σ.History) (o : Option (ReadSoFar σ))
    (hp : ∀ c ty e, o = some (c, ty, e) → (∃ s p, c = .place s p) ∨ (∃ s hd, c = .through s hd)) :
    Strong h1 h2 o o := by
  rcases o with _ | ⟨c, ty, e⟩
  · exact trivial
  · exact strong_mk (Or.inr (Or.inr ⟨rfl, hp c ty e rfl⟩))

/-- A read so far whose roots carry no entry former is read alike with itself
in one history. -/
theorem strong_self (h : σ.History) (o : Option (ReadSoFar σ))
    (he : ∀ c ty e, o = some (c, ty, e) → (∃ x hd, c = .held x hd) → e = false) : Strong h h o o := by
  rcases o with _ | ⟨c, ty, e⟩
  · exact trivial
  · apply strong_mk
    cases c with
    | held x hd =>
      have hf := he _ _ _ rfl ⟨x, hd, rfl⟩
      exact Or.inr (Or.inl ⟨x, x, hd, rfl, rfl, hf, hf, rfl⟩)
    | value v => exact Or.inl ⟨v, rfl, rfl⟩
    | place s p => exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨s, p, rfl⟩⟩)
    | through s hd => exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨s, hd, rfl⟩⟩)

theorem strong_isSome {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)} (h : Strong h1 h2 o1 o2) :
    o1.isSome = o2.isSome := by
  rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · rfl

/-- The value a read so far reads. -/
def curVal (r : ReadSoFar σ) : Option Owned := r.1.value?

theorem strong_curVal {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)} (h : Strong h1 h2 o1 o2) :
    o1.bind curVal = o2.bind curVal := by
  rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · show c1.value? = c2.value?
    obtain ⟨-, ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, -, -, -⟩ | ⟨rfl, -⟩⟩ := h
    · exact hw1.trans hw2.symm
    · exact held_value x1 x2 hd
    · rfl

/-! ## The steps of a read -/

/-- A step that takes a part of what a read reads, chosen from the read's type
and value. -/
def partStep (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (r : ReadSoFar σ) :
    Option (ReadSoFar σ) :=
  (sel r.2.1 r.1.value?).bind fun p => (r.1.part p.1).map fun c => (c, p.2, r.2.2)

/-- The part a payload selection takes. -/
def selPayload (σ : RelSetting) (v fl : String) (ty : σ.Ty) (vo : Option Owned) :
    Option (Nat × σ.Ty) :=
  match σ.variants ty, vo with
  | some vs, some w =>
    match indexIn v vs, w.tag?, σ.payloadField ty v fl with
    | some n, some tag, some p => if tag == n then some p else none
    | _, _, _ => none
  | _, _ => none

/-- The part a subscript takes. -/
def selIndex (σ : RelSetting) (z : Int) (ty : σ.Ty) (vo : Option Owned) : Option (Nat × σ.Ty) :=
  match σ.element ty, vo with
  | some ty', some w => (σ.slot ty w z).map fun k => (k, ty')
  | _, _ => none

/-- A subscript of a cursor other than a range referent. -/
def plainIndex (σ : RelSetting) (z : Int) (r : ReadSoFar σ) : Option (ReadSoFar σ) :=
  let (c, ty, e) := r
  match σ.element ty, c.value? with
  | some ty', some w =>
    match σ.slot ty w z with
    | some k => (c.part k).map fun c' => (c', ty', e)
    | none => none
  | _, _ => none

/-- The flag of a read so far set. -/
def setFlag (e : Bool) (r : ReadSoFar σ) : ReadSoFar σ := (r.1, r.2.1, e)

theorem stepField_eq (fl : String) : stepField σ fl = partStep (fun ty _ => σ.field ty fl) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  simp only [stepField, partStep]
  rcases σ.field ty fl with _ | ⟨i, ty'⟩ <;> rfl

theorem stepPayload_eq (v fl : String) : stepPayload σ v fl = partStep (selPayload σ v fl) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  cases h1 : σ.variants ty with
  | none => simp [stepPayload, partStep, selPayload, h1]
  | some vs =>
    cases h2 : c.value? with
    | none => simp [stepPayload, partStep, selPayload, h1, h2]
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [stepPayload, partStep, selPayload, h1, h2, h3]
      | some n =>
        cases h4 : w.tag? with
        | none => simp [stepPayload, partStep, selPayload, h1, h2, h3, h4]
        | some tag =>
          cases h5 : σ.payloadField ty v fl with
          | none => simp [stepPayload, partStep, selPayload, h1, h2, h3, h4, h5]
          | some p =>
            obtain ⟨i, ty'⟩ := p
            by_cases h6 : tag = n
            · simp [stepPayload, partStep, selPayload, h1, h2, h3, h4, h5, h6]
            · simp [stepPayload, partStep, selPayload, h1, h2, h3, h4, h5, h6]

theorem stepIndex_plain (z : Int) (c : Cursor) (ty : σ.Ty) (e : Bool) (hc : ∀ s hd, c ≠ .through s hd) :
    stepIndex σ z (c, ty, e) = plainIndex σ z (c, ty, e) := by
  cases c with
  | through s hd => exact absurd rfl (hc s hd)
  | held x hd => first | rfl | simp only [stepIndex, plainIndex]
  | value v => first | rfl | simp only [stepIndex, plainIndex]
  | place s p => first | rfl | simp only [stepIndex, plainIndex]

theorem plainIndex_eq (z : Int) : plainIndex σ z = partStep (selIndex σ z) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  cases h1 : σ.element ty with
  | none => simp [plainIndex, partStep, selIndex, h1]
  | some ty' =>
    cases h2 : c.value? with
    | none => simp [plainIndex, partStep, selIndex, h1, h2]
    | some w =>
      cases h3 : σ.slot ty w z with
      | none => simp [plainIndex, partStep, selIndex, h1, h2, h3]
      | some k => simp [plainIndex, partStep, selIndex, h1, h2, h3]

theorem partStep_some {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {c : Cursor} {ty : σ.Ty}
    {e : Bool} {r : ReadSoFar σ} (h : partStep sel (c, ty, e) = some r) :
    ∃ k, sel ty c.value? = some (k, r.2.1) ∧ c.part k = some r.1 ∧ r.2.2 = e := by
  simp only [partStep] at h
  rcases hs : sel ty c.value? with _ | ⟨k, ty'⟩
  · rw [hs] at h; cases h
  · rw [hs] at h
    rcases hp : c.part k with _ | c'
    · simp [hp] at h
    · simp [hp] at h
      subst h
      exact ⟨k, hs, hp, rfl⟩

theorem partStep_setFlag (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (c : Cursor) (ty : σ.Ty)
    (e0 e1 : Bool) : partStep sel (c, ty, e1) = (partStep sel (c, ty, e0)).map (setFlag e1) := by
  simp only [partStep]
  rcases sel ty c.value? with _ | ⟨k, t⟩
  · rfl
  · show (c.part k).map _ = ((c.part k).map _).map _
    rcases c.part k with _ | c0 <;> rfl

theorem partStep_none {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {c : Cursor}
    (hc : ∀ i, c.part i = none) (ty : σ.Ty) (e : Bool) : partStep sel (c, ty, e) = none := by
  simp only [partStep]
  rcases sel ty c.value? with _ | ⟨k, t⟩
  · rfl
  · show (c.part k).map _ = none
    rw [hc k]
    rfl

theorem intCur_partStep {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {o : Option (ReadSoFar σ)} (h : IntCur o) : o.bind (partStep sel) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨b, s, z, hv⟩ := h c ty e rfl
    show partStep sel (c, ty, e) = none
    exact partStep_none (fun i => part_of_int hv i) ty e

theorem partStep_valued {c1 c2 : Cursor} {w : Owned} (hw1 : c1.value? = some w)
    (hw2 : c2.value? = some w) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (ty : σ.Ty)
    (e1 e2 : Bool) (h1 h2 : σ.History) :
    Strong h1 h2 (partStep sel (c1, ty, e1)) (partStep sel (c2, ty, e2)) := by
  simp only [partStep, hw1, hw2]
  rcases sel ty (some w) with _ | ⟨k, ty'⟩
  · exact trivial
  · show Strong h1 h2 ((c1.part k).map _) ((c2.part k).map _)
    rcases part_of_valued hw1 k with ⟨n1, a1⟩ | ⟨c1', w1, p1, v1, a1⟩ <;>
      rcases part_of_valued hw2 k with ⟨n2, a2⟩ | ⟨c2', w2, p2, v2, a2⟩
    · rw [n1, n2]; exact trivial
    · rw [a1] at a2; cases a2
    · rw [a1] at a2; cases a2
    · rw [p1, p2]
      rw [a1] at a2
      cases a2
      exact strong_mk (Or.inl ⟨w1, v1, v2⟩)

theorem partStep_strong (h1 h2 : σ.History) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    Strong h1 h2 (o1.bind (partStep sel)) (o2.bind (partStep sel)) := by
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · exact trivial
    · exact hs.elim
    · exact hs.elim
    · show Strong h1 h2 (partStep sel (c1, ty1, e1)) (partStep sel (c2, ty2, e2))
      obtain ⟨hty, hcr⟩ := hs
      subst hty
      rcases hcr with ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, -, -, -⟩ | ⟨rfl, hpl⟩
      · exact partStep_valued hw1 hw2 sel ty1 e1 e2 h1 h2
      · cases hd with
        | owned v => exact partStep_valued (w := v) rfl rfl sel ty1 e1 e2 h1 h2
        | ref p =>
          rw [partStep_none (fun i => rfl), partStep_none (fun i => rfl)]
          exact trivial
        | range b es =>
          rw [partStep_none (fun i => rfl), partStep_none (fun i => rfl)]
          exact trivial
      · rcases hpl with ⟨s, p, rfl⟩ | ⟨s, hd, rfl⟩
        · simp only [partStep]
          rcases sel ty1 (Cursor.place s p).value? with _ | ⟨k, t⟩
          · exact trivial
          · show Strong h1 h2 (((Cursor.place s p).part k).map _) (((Cursor.place s p).part k).map _)
            rcases hq : (Cursor.place s p).part k with _ | c'
            · exact trivial
            · obtain ⟨q, rfl⟩ := place_part hq
              exact strong_mk (Or.inr (Or.inr ⟨rfl, Or.inl ⟨s, q, rfl⟩⟩))
        · rw [partStep_none (fun i => rfl), partStep_none (fun i => rfl)]
          exact trivial
  · rw [intCur_partStep i1, intCur_partStep i2]
    exact trivial

theorem field_strong (h1 h2 : σ.History) (fl : String) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) : Strong h1 h2 (o1.bind (stepField σ fl)) (o2.bind (stepField σ fl)) := by
  rw [stepField_eq]
  exact partStep_strong h1 h2 _ h

theorem payload_strong (h1 h2 : σ.History) (v fl : String) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) :
    Strong h1 h2 (o1.bind (stepPayload σ v fl)) (o2.bind (stepPayload σ v fl)) := by
  rw [stepPayload_eq]
  exact partStep_strong h1 h2 _ h

theorem bind_index (z : Int) (o : Option (ReadSoFar σ))
    (h : ∀ c ty e, o = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) :
    o.bind (stepIndex σ z) = o.bind (partStep (selIndex σ z)) := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · show stepIndex σ z (c, ty, e) = partStep (selIndex σ z) (c, ty, e)
    rw [stepIndex_plain z c ty e (h c ty e rfl), plainIndex_eq]

theorem index_through (h1 h2 : σ.History) (z : Int) (s : Store) (hd : Held) (ty : σ.Ty) (e1 e2 : Bool) :
    Strong h1 h2 (stepIndex σ z (.through s hd, ty, e1)) (stepIndex σ z (.through s hd, ty, e2)) := by
  cases h3 : σ.element ty with
  | none =>
    have a : ∀ e, stepIndex σ z (.through s hd, ty, e) = none := by
      intro e; simp [stepIndex, h3]
    rw [a, a]; exact trivial
  | some ty' =>
    cases h4 : derefStep hd (.index z.toNat) with
    | none =>
      have a : ∀ e, stepIndex σ z (.through s hd, ty, e) = none := by
        intro e; simp [stepIndex, h3, h4]
      rw [a, a]; exact trivial
    | some q =>
      cases q with
      | inr k =>
        have a : ∀ e, stepIndex σ z (.through s hd, ty, e) = none := by
          intro e; simp [stepIndex, h3, h4]
        rw [a, a]; exact trivial
      | inl p =>
        cases hc : (decide (0 ≤ z) && (s.get? p).isSome) with
        | true =>
          have a : ∀ e, stepIndex σ z (.through s hd, ty, e) = some (.place s p, ty', e) := by
            intro e
            first
              | simp [stepIndex, h3, h4, hc]
              | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [stepIndex, h3, h4, hc])
          rw [a, a]; exact strong_mk (Or.inr (Or.inr ⟨rfl, Or.inl ⟨s, p, rfl⟩⟩))
        | false =>
          have a : ∀ e, stepIndex σ z (.through s hd, ty, e) = none := by
            intro e
            first
              | simp [stepIndex, h3, h4, hc]
              | (simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc; simp_all [stepIndex])
          rw [a, a]; exact trivial

theorem index_strong (h1 h2 : σ.History) (z : Int) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) : Strong h1 h2 (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := by
  by_cases hth : ∃ s hd ty e1 e2, o1 = some (.through s hd, ty, e1) ∧ o2 = some (.through s hd, ty, e2)
  · obtain ⟨s, hd, ty, e1, e2, rfl, rfl⟩ := hth
    exact index_through h1 h2 z s hd ty e1 e2
  · have nt1 : ∀ c ty e, o1 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd := by
      intro c ty e ho s hd hc
      subst ho; subst hc
      rcases h with hs | ⟨i1, -⟩
      · rcases o2 with _ | ⟨c2, ty2, e2⟩
        · exact hs.elim
        · obtain ⟨hty, ⟨w, hw1, -⟩ | ⟨x1, x2, hd', h1', -⟩ | ⟨hc, -⟩⟩ := hs
          · simp [Cursor.value?] at hw1
          · cases h1'
          · exact hth ⟨s, hd, ty, e, e2, rfl, by rw [← hc, ← hty]⟩
      · obtain ⟨b, s', z', hv⟩ := i1 _ ty e rfl
        simp [Cursor.value?] at hv
    have nt2 : ∀ c ty e, o2 = some (c, ty, e) → ∀ s hd, c ≠ .through s hd := by
      intro c ty e ho s hd hc
      subst ho; subst hc
      rcases h with hs | ⟨-, i2⟩
      · rcases o1 with _ | ⟨c1, ty1, e1⟩
        · exact hs.elim
        · obtain ⟨hty, ⟨w, -, hw2⟩ | ⟨x1, x2, hd', -, h2', -⟩ | ⟨hc, -⟩⟩ := hs
          · simp [Cursor.value?] at hw2
          · cases h2'
          · exact hth ⟨s, hd, ty, e1, e, by rw [hc, hty], rfl⟩
      · obtain ⟨b, s', z', hv⟩ := i2 _ ty e rfl
        simp [Cursor.value?] at hv
    rw [bind_index z o1 nt1, bind_index z o2 nt2]
    exact partStep_strong h1 h2 _ h

/-- A referent selection from a root, as a function of the root's validity
and the store it reads. -/
def derefHeld (valid : Bool) (s : Store) (hd : Held) (ty : σ.Ty) : Option (ReadSoFar σ) :=
  match σ.referent ty with
  | some ty' =>
    if valid then
      match derefStep hd .whole, hd with
      | some (.inl p), _ => some (.place s p, ty', false)
      | _, .range _ _ => some (.through s hd, ty', false)
      | _, _ => none
    else none
  | none => none

theorem deref_held (g : RelFrame σ) (a : Bool) (x : Root) (hd : Held) (ty : σ.Ty) (e : Bool) :
    stepDeref σ g a (.held x hd, ty, e) =
      (derefHeld (σ.refValid g.history x) (if a || e then g.entry else g.now) hd ty).map (setFlag e) := by
  cases h1 : σ.referent ty with
  | none => simp [stepDeref, derefHeld, h1]
  | some ty' =>
    cases h2 : σ.refValid g.history x with
    | false => simp [stepDeref, derefHeld, h1, h2]
    | true => cases hd <;> simp [stepDeref, derefHeld, h1, h2, derefStep, setFlag]

theorem derefHeld_placeLike {b : Bool} {s : Store} {hd : Held} {ty : σ.Ty} {c : Cursor} {ty' : σ.Ty}
    {e : Bool} (h : derefHeld (σ := σ) b s hd ty = some (c, ty', e)) :
    (∃ s p, c = .place s p) ∨ (∃ s hd, c = .through s hd) := by
  cases h1 : σ.referent ty with
  | none => simp [derefHeld, h1] at h
  | some t =>
    cases b with
    | false => simp [derefHeld, h1] at h
    | true =>
      cases hd with
      | owned v => simp [derefHeld, h1, derefStep] at h
      | ref p =>
        simp [derefHeld, h1, derefStep] at h
        obtain ⟨rfl, -, -⟩ := h
        exact Or.inl ⟨_, _, rfl⟩
      | range bb es =>
        simp [derefHeld, h1, derefStep] at h
        obtain ⟨rfl, -, -⟩ := h
        exact Or.inr ⟨_, _, rfl⟩

theorem derefHeld_map_placeLike {b : Bool} {s : Store} {hd : Held} {ty : σ.Ty} {f : Bool}
    {c : Cursor} {ty' : σ.Ty} {e : Bool}
    (h : (derefHeld (σ := σ) b s hd ty).map (setFlag f) = some (c, ty', e)) :
    (∃ s p, c = .place s p) ∨ (∃ s hd, c = .through s hd) := by
  rcases hD : derefHeld (σ := σ) b s hd ty with _ | ⟨c0, t0, e0⟩
  · rw [hD] at h; cases h
  · rw [hD] at h
    simp only [Option.map_some, setFlag, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact derefHeld_placeLike hD

theorem deref_nonHeld (g : RelFrame σ) (a : Bool) (c : Cursor) (ty : σ.Ty) (e : Bool)
    (hc : ∀ x hd, c ≠ .held x hd) : stepDeref σ g a (c, ty, e) = none := by
  cases c with
  | held x hd => exact absurd rfl (hc x hd)
  | value v => cases h : σ.referent ty <;> simp [stepDeref, h]
  | place s p => cases h : σ.referent ty <;> simp [stepDeref, h]
  | through s hd => cases h : σ.referent ty <;> simp [stepDeref, h]

theorem deref_valued (g : RelFrame σ) (a : Bool) {c : Cursor} {w : Owned} (h : c.value? = some w)
    (ty : σ.Ty) (e : Bool) : stepDeref σ g a (c, ty, e) = none := by
  cases c with
  | held x hd =>
    cases hd with
    | owned v =>
      rw [deref_held]
      cases h1 : σ.referent ty with
      | none => simp [derefHeld, h1]
      | some t => cases σ.refValid g.history x <;> simp [derefHeld, h1, derefStep]
    | ref p => simp [Cursor.value?] at h
    | range b es => simp [Cursor.value?] at h
  | value v => exact deref_nonHeld g a _ ty e (by intro x hd hh; cases hh)
  | place s p => exact deref_nonHeld g a _ ty e (by intro x hd hh; cases hh)
  | through s hd => simp [Cursor.value?] at h

theorem intCur_deref (g : RelFrame σ) (a : Bool) {o : Option (ReadSoFar σ)} (h : IntCur o) :
    o.bind (stepDeref σ g a) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨b, s, z, hv⟩ := h c ty e rfl
    exact deref_valued g a hv ty e

theorem deref_strong (g1 g2 : RelFrame σ) (hnow : g1.now = g2.now) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak g1.history g2.history o1 o2) :
    Strong g1.history g2.history (o1.bind (stepDeref σ g1 false)) (o2.bind (stepDeref σ g2 false)) := by
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · exact trivial
    · exact hs.elim
    · exact hs.elim
    · show Strong _ _ (stepDeref σ g1 false (c1, ty1, e1)) (stepDeref σ g2 false (c2, ty2, e2))
      obtain ⟨hty, hcr⟩ := hs
      subst hty
      rcases hcr with ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, rfl, rfl, hv⟩ | ⟨rfl, hpl⟩
      · rw [deref_valued g1 false hw1, deref_valued g2 false hw2]
        exact trivial
      · rw [deref_held g1 false x1 hd ty1 false, deref_held g2 false x2 hd ty1 false]
        show Strong _ _ ((derefHeld (σ.refValid g1.history x1) g1.now hd ty1).map (setFlag false))
          ((derefHeld (σ.refValid g2.history x2) g2.now hd ty1).map (setFlag false))
        rw [hv, hnow]
        exact strong_placeLike _ _ _ (fun c ty e hh => derefHeld_map_placeLike hh)
      · have hn : ∀ x hd, c1 ≠ .held x hd := by
          rcases hpl with ⟨s, p, rfl⟩ | ⟨s, hd, rfl⟩ <;> intro x hd' hh <;> cases hh
        rw [deref_nonHeld g1 false c1 ty1 e1 hn, deref_nonHeld g2 false c1 ty1 e2 hn]
        exact trivial
  · rw [intCur_deref g1 false i1, intCur_deref g2 false i2]
    exact trivial

/-- A measure of what a read so far reads. -/
def measureVal (σ : RelSetting) (m : String) (r : ReadSoFar σ) : Option Val :=
  (r.1.measure σ r.2.1 m).map Val.int

theorem measure_plain (c : Cursor) (ty : σ.Ty) (m : String) (hc : ∀ s hd, c ≠ .through s hd) :
    c.measure σ ty m = c.value?.bind (σ.measure ty m) := by
  cases c with
  | through s hd => exact absurd rfl (hc s hd)
  | held x hd => rfl
  | value v => rfl
  | place s p => rfl

theorem weak_measure (hmeas : σ.IntsHaveNoMeasure) (m : String) {h1 h2 : σ.History}
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    o1.bind (measureVal σ m) = o2.bind (measureVal σ m) := by
  have hint : ∀ {o : Option (ReadSoFar σ)}, IntCur o → o.bind (measureVal σ m) = none := by
    intro o ho
    rcases o with _ | ⟨c, ty, e⟩
    · rfl
    · obtain ⟨b, s, z, hv⟩ := ho c ty e rfl
      show (c.measure σ ty m).map Val.int = none
      rw [measure_plain c ty m (noThrough_of_value hv), hv]
      show (σ.measure ty m (.int b s z)).map Val.int = none
      rw [hmeas]
      rfl
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · rfl
    · exact hs.elim
    · exact hs.elim
    · show (c1.measure σ ty1 m).map Val.int = (c2.measure σ ty2 m).map Val.int
      obtain ⟨hty, hcr⟩ := hs
      subst hty
      rcases hcr with ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, -, -, -⟩ | ⟨rfl, -⟩
      · rw [measure_plain c1 ty1 m (noThrough_of_value hw1), measure_plain c2 ty1 m (noThrough_of_value hw2),
          hw1, hw2]
      · rw [measure_plain _ ty1 m (by intro s hd' hh; cases hh),
          measure_plain _ ty1 m (by intro s hd' hh; cases hh), held_value x1 x2 hd]
      · rfl
  · rw [hint i1, hint i2]

/-- A variant atom of what a read so far reads. -/
def isVOf (σ : RelSetting) (neg : Bool) (v : String) (r : ReadSoFar σ) : Option Bool :=
  match σ.variants r.2.1, r.1.value? with
  | some vs, some w =>
    match indexIn v vs, w.tag? with
    | some n, some tag => some (if neg then tag != n else tag == n)
    | _, _ => none
  | _, _ => none

theorem weak_isV (neg : Bool) (v : String) {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) : o1.bind (isVOf σ neg v) = o2.bind (isVOf σ neg v) := by
  have hint : ∀ {o : Option (ReadSoFar σ)}, IntCur o → o.bind (isVOf σ neg v) = none := by
    intro o ho
    rcases o with _ | ⟨c, ty, e⟩
    · rfl
    · obtain ⟨b, s, z, hv⟩ := ho c ty e rfl
      show isVOf σ neg v (c, ty, e) = none
      cases h1 : σ.variants ty with
      | none => simp [isVOf, h1]
      | some vs => cases h2 : indexIn v vs <;> simp [isVOf, h1, hv, h2, Owned.tag?]
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · rfl
    · exact hs.elim
    · exact hs.elim
    · show isVOf σ neg v (c1, ty1, e1) = isVOf σ neg v (c2, ty2, e2)
      obtain ⟨hty, hcr⟩ := hs
      subst hty
      rcases hcr with ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, -, -, -⟩ | ⟨rfl, -⟩
      · simp only [isVOf, hw1, hw2]
      · simp only [isVOf]
        rw [held_value x1 x2 hd]
      · rfl
  · rw [hint i1, hint i2]

-- @@PART3@@

end RelSubst
end Kernel
