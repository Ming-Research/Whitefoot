module

public import Whitefoot.RelProofs
public import Whitefoot.RelFrames
public import Whitefoot.ThroughNames

/-!
# The substitution theorems of part L7

Proofs of `InstanceIsSubstitution`, `OwedInstancesHold` and
`FormalBindingRefines` (`RelStatements.lean`). The core is a simulation between two frames: when
each name a term contains reads in the first frame as its image reads in the
second, the term and its image have one type and one value, and their reads
are read alike by every later step and every relation (`sim_of`,
`simRel_of`). It is proved once, over any relation of reads that each step
keeps (`ReadSim`); `sim_through` and `simRel_through` ask that a reference
leads alike only of the names read through. For an instance and a call it is `sim` and `simRel`: the
frames may differ in their stores at entry, and no entry former reads
anything. An instance binds a root to the value a read gives. A call binds
each parameter to its argument, and a range clause's bound variables, renamed
apart from the arguments, take the same integers in both frames (`walk`). A
conclusion's reads are defined in the caller where they are defined in the
callee (`defined_transferR`): a read of the requirement is read alike, and a
read inside an argument is a read of a term that has a value, each of whose
formed reads is defined (`readsDef_val`). The names a term holds, and frames
that differ only in a bound variable a term does not hold, are
`Kernel.Frames`'s (`RelFrames.lean`).

A routed postcondition is a third use, which part L8's exit reads
(`StateProof/Exit.lean`): each of its route's field binders is replaced by
the payload read of the result (`holds_subst`). Its two frames share both
stores, so the simulation reads entry formers and `P unchanged` too
(`ownedSim`), and it runs from the clause to its image where a call's runs
from the image to the clause; `walk_of` is the one induction over a range
clause's binders for both. The lemmas live in `Kernel.RelSubst`, apart from
the names of the other relation proofs.
-/

@[expose] public section


namespace Kernel
namespace RelSubst

variable {σ : RelSetting}

/-! ## Names, substitution as a map of names, and entry formers -/

/-- Every name a relation contains. -/
def relNames : Rel → List String
  | .truth1 _ a => relNames a
  | .truth2 _ a b => relNames a ++ relNames b
  | .paired a b => Frames.occ a ++ Frames.occ b
  | .cmp _ a b => Frames.occ a ++ Frames.occ b
  | .defined _ a b => Frames.occ a ++ Frames.occ b
  | .isV t _ _ => Frames.occ t
  | .unchanged t => Frames.occ t
  | .bare t => Frames.occ t

mutual
/-- The term with each name replaced by its image. -/
def mapT (φ : String → Term) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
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
  | .paired a b => .paired (mapT φ a) (mapT φ b)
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
  | .flt .. => rfl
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
  | .paired a b => by simp only [Rel.substMany, mapR, subst_eq_map m a, subst_eq_map m b]
  | .cmp _ a b => by simp only [Rel.substMany, mapR, subst_eq_map m a, subst_eq_map m b]
  | .defined _ a b => by simp only [Rel.substMany, mapR, subst_eq_map m a, subst_eq_map m b]
  | .isV t _ _ => by simp only [Rel.substMany, mapR, subst_eq_map m t]
  | .unchanged t => by simp only [Rel.substMany, mapR, subst_eq_map m t]
  | .bare t => by simp only [Rel.substMany, mapR, subst_eq_map m t]

mutual
theorem map_map (φ χ : String → Term) : ∀ t : Term, mapT χ (mapT φ t) = mapT (fun y => mapT χ (φ y)) t
  | .lit .. => rfl
  | .flt .. => rfl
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
  | .paired a b => by simp only [mapR, map_map φ χ a, map_map φ χ b]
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
  | .flt .., _ => by simp [mapT, Term.root?]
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
  | .flt .. => True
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
  | .paired a b => EntryOk a ∧ EntryOk b
  | .cmp _ a b => EntryOk a ∧ EntryOk b
  | .defined _ a b => EntryOk a ∧ EntryOk b
  | .isV t _ _ => EntryOk t
  | .unchanged t => t.root? = none
  | .bare t => EntryOk t

mutual
/-- The term has no entry former, as formation at a requirement gives. -/
def NoEntry : Term → Prop
  | .lit .. => True
  | .flt .. => True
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
  | .paired a b => NoEntry a ∧ NoEntry b
  | .cmp _ a b => NoEntry a ∧ NoEntry b
  | .defined _ a b => NoEntry a ∧ NoEntry b
  | .isV t _ _ => NoEntry t
  | .unchanged _ => False
  | .bare t => NoEntry t

mutual
/-- Each entry former of the term encloses a name, as in formation's form. -/
def EntryNormal : Term → Prop
  | .lit .. => True
  | .flt .. => True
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
  | .flt .., _ => trivial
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
  | .paired a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .cmp _ a b, h => And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .defined _ a b, h =>
    And.intro (entryOk_of_noEntry a (And.left h)) (entryOk_of_noEntry b (And.right h))
  | .isV t _ _, h => entryOk_of_noEntry t h
  | .unchanged _, h => False.elim h
  | .bare t, h => entryOk_of_noEntry t h

mutual
theorem normAt_noEntry : ∀ t : Term, NoEntry t → t.normAt false = t
  | .lit .., _ => rfl
  | .flt .., _ => rfl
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
  | .flt .., _ => rfl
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
  | _, .flt .. => trivial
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
  | .paired a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed a false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed b false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .cmp _ a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed a false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed b false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .defined _ a b, y, hy => by
    simp only [relNames, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed a false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
    · obtain ⟨r, hr, h⟩ := Frames.occ_formed b false y hy
      exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .isV t _ _, y, hy => by
    obtain ⟨r, hr, h⟩ := Frames.occ_formed t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .unchanged t, y, hy => by
    obtain ⟨r, hr, h⟩ := Frames.occ_formed t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩
  | .bare t, y, hy => by
    obtain ⟨r, hr, h⟩ := Frames.occ_formed t false y hy
    exact ⟨r, by simp [Rel.reads, Term.reads, Term.norm, hr], h⟩

theorem relNames_names (R : Rel) (y : String) (hy : y ∈ relNames R) : y ∈ R.names := by
  obtain ⟨r, hr, h⟩ := relNames_root R y hy
  simp only [Rel.names, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨r, hr, h⟩

/-! ## The reads formation forms, after a map of names -/

mutual
theorem formed_sub : ∀ t : Term, NoEntry t → ∀ s ∈ t.formedReads,
    NoEntry s ∧ (isNameB s = true ∨ isStep s = true) ∧ ∀ x ∈ Frames.occ s, x ∈ Frames.occ t
  | .lit .., _, s, hs => by simp [Term.formedReads] at hs
  | .flt .., _, s, hs => by simp [Term.formedReads] at hs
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
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub i (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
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
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
  | .sub p q, h, s, hs => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub p (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
  | .mul p q, h, s, hs => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub p (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formed_sub q (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occ, c x hx]⟩

theorem formedTs_sub : ∀ ts : Terms, NoEntryTs ts → ∀ s ∈ Terms.formedReads ts,
    NoEntry s ∧ (isNameB s = true ∨ isStep s = true) ∧ ∀ x ∈ Frames.occ s, x ∈ Frames.occs ts
  | .nil, _, s, hs => by simp [Terms.formedReads] at hs
  | .cons t r, h, s, hs => by
    simp only [Terms.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨a, b, c⟩ := formed_sub t (And.left h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occs, c x hx]⟩
    · obtain ⟨a, b, c⟩ := formedTs_sub r (And.right h) s hs
      exact ⟨a, b, fun x hx => by simp [Frames.occs, c x hx]⟩
end

mutual
/-- Each read formed from a term with its names mapped is the image of a
read the term forms, or a read its image of a name forms. -/
theorem reads_map (ψ : String → Term) : ∀ t : Term, NoEntry t → ∀ t' ∈ (mapT ψ t).formedReads,
    (∃ s ∈ t.formedReads, isStep s = true ∧ t' = mapT ψ s) ∨
      ∃ y ∈ Frames.occ t, t' ∈ (ψ y).formedReads
  | .lit .., _, t', ht => by simp [mapT, Term.formedReads] at ht
  | .flt .., _, t', ht => by simp [mapT, Term.formedReads] at ht
  | .name y, _, t', ht => Or.inr ⟨y, by simp [Frames.occ], ht⟩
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
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
    · rcases reads_map ψ i (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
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
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
  | .sub p q, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ p (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
  | .mul p q, h, t', ht => by
    simp only [mapT, Term.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ p (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩
    · rcases reads_map ψ q (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Term.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occ, hy], hr⟩

theorem readsTs_map (ψ : String → Term) : ∀ ts : Terms, NoEntryTs ts →
    ∀ t' ∈ (mapTs ψ ts).formedReads,
      (∃ s ∈ Terms.formedReads ts, isStep s = true ∧ t' = mapT ψ s) ∨
        ∃ y ∈ Frames.occs ts, t' ∈ (ψ y).formedReads
  | .nil, _, t', ht => by simp [mapTs, Terms.formedReads] at ht
  | .cons t r, h, t', ht => by
    simp only [mapTs, Terms.formedReads, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases reads_map ψ t (And.left h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Terms.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occs, hy], hr⟩
    · rcases readsTs_map ψ r (And.right h) t' ht with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
      · exact Or.inl ⟨s, by simp [Terms.formedReads, hs], hst, rfl⟩
      · exact Or.inr ⟨y, by simp [Frames.occs, hy], hr⟩
end

/-! ## Values, parts and places -/

theorem part_of_valued {c : Cursor} {w : Owned} (h : c.value? = some w) (i : Nat) (pre : Path) :
    (c.part i pre = none ∧ w.at? (pre ++ [i]) = none) ∨
      ∃ c' w', c.part i pre = some c' ∧ c'.value? = some w' ∧ w.at? (pre ++ [i]) = some w' := by
  have hp := rel_part_value c w i pre h
  rcases hc : c.part i pre with _ | c' <;> rcases hw : w.at? (pre ++ [i]) with _ | w'
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp
    simp at hp
    exact Or.inr ⟨c', w', rfl, hp, rfl⟩

theorem part_of_int {c : Cursor} {b : Nat} {s : Bool} {z : Int} (h : c.value? = some (.int b s z))
    (i : Nat) (pre : Path) : c.part i pre = none := by
  rcases part_of_valued h i pre with ⟨hn, _⟩ | ⟨c', w', _, _, hw⟩
  · exact hn
  · cases pre <;> simp [Owned.at?] at hw

theorem place_part {s : Store} {p : Place} {k : Nat} {pre : Path} {c' : Cursor}
    (h : (Cursor.place s p).part k pre = some c') : ∃ q, c' = .place s q := by
  simp only [Cursor.part] at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

/-- Two values a relation reads alike are one value, or both integers. -/
theorem ofOwned_eq {v v' : Owned} (h : Val.ofOwned v = Val.ofOwned v') :
    v = v' ∨ ((∃ b s z, v = .int b s z) ∧ ∃ b s z, v' = .int b s z) := by
  cases v <;> cases v' <;> first
    | exact Or.inr ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩
    | exact Or.inl rfl
    | (simp [Val.ofOwned] at h; done)
    | (simp only [Val.ofOwned, Val.other.injEq] at h; exact Or.inl h)

theorem held_value (x x' : Root) (hd : Held) : (Cursor.held x hd).value? = (Cursor.held x' hd).value? := by
  cases hd <;> rfl

theorem noThrough_of_value {c : Cursor} {w : Owned} (h : c.value? = some w) :
    ∀ s hd, c ≠ .through s hd := by
  intro s hd hc
  subst hc
  simp [Cursor.value?] at h

/-! ## Reads so far that are read alike -/

/-- Each read so far the option holds reads an integer, of a type that gives it
no measure. -/
abbrev IntCur (o : Option (ReadSoFar σ)) : Prop :=
  ∀ c ty e, o = some (c, ty, e) →
    ∃ b s z, c.value? = some (.int b s z) ∧ ∀ m, σ.measure ty m (.int b s z) = none

/-- No measure is defined of an integer a root of the frame holds, at the
root's type. -/
def IntRootsUnmeasured (f : RelFrame σ) : Prop :=
  ∀ x e b s z, f.lookup x = some e → e.held = .owned (.int b s z) →
    ∀ m b' s', σ.measure e.ty m (.int b' s' z) = none

theorem IntRootsUnmeasured.of_setting (h : σ.IntsHaveNoMeasure) (f : RelFrame σ) : IntRootsUnmeasured f :=
  fun _ _ _ _ _ _ _ _ _ _ => h _ _ _ _ _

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
def partStep (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (r : ReadSoFar σ) :
    Option (ReadSoFar σ) :=
  (sel r.2.1 r.1.value?).bind fun p => (r.1.part p.1 (parents r.2.1)).map fun c => (c, p.2, r.2.2)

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
    | some k => (c.part k (σ.slotsPath ty)).map fun c' => (c', ty', e)
    | none => none
  | _, _ => none

theorem stepField_eq (fl : String) : stepField σ fl = partStep (fun _ => []) (fun ty _ => σ.field ty fl) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  simp only [stepField, partStep]
  rcases σ.field ty fl with _ | ⟨i, ty'⟩ <;> rfl

theorem stepPayload_eq (v fl : String) : stepPayload σ v fl = partStep (fun _ => []) (selPayload σ v fl) := by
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

theorem plainIndex_eq (z : Int) : plainIndex σ z = partStep σ.slotsPath (selIndex σ z) := by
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

theorem partStep_none {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {c : Cursor}
    (hc : ∀ i pre, c.part i pre = none) (ty : σ.Ty) (e : Bool) : partStep parents sel (c, ty, e) = none := by
  simp only [partStep]
  rcases sel ty c.value? with _ | ⟨k, t⟩
  · rfl
  · show (c.part k (parents ty)).map _ = none
    rw [hc k (parents ty)]
    rfl

theorem intCur_partStep {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {o : Option (ReadSoFar σ)} (h : IntCur o) : o.bind (partStep parents sel) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨b, s, z, hv, -⟩ := h c ty e rfl
    show partStep parents sel (c, ty, e) = none
    exact partStep_none (fun i pre => part_of_int hv i pre) ty e

theorem partStep_valued {parents : σ.Ty → Path} {c1 c2 : Cursor} {w : Owned} (hw1 : c1.value? = some w)
    (hw2 : c2.value? = some w) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (ty : σ.Ty)
    (e1 e2 : Bool) (h1 h2 : σ.History) :
    Strong h1 h2 (partStep parents sel (c1, ty, e1)) (partStep parents sel (c2, ty, e2)) := by
  simp only [partStep, hw1, hw2]
  rcases sel ty (some w) with _ | ⟨k, ty'⟩
  · exact trivial
  · show Strong h1 h2 ((c1.part k (parents ty)).map _) ((c2.part k (parents ty)).map _)
    rcases part_of_valued hw1 k (parents ty) with ⟨n1, a1⟩ | ⟨c1', w1, p1, v1, a1⟩ <;>
      rcases part_of_valued hw2 k (parents ty) with ⟨n2, a2⟩ | ⟨c2', w2, p2, v2, a2⟩
    · rw [n1, n2]; exact trivial
    · rw [a1] at a2; cases a2
    · rw [a1] at a2; cases a2
    · rw [p1, p2]
      rw [a1] at a2
      cases a2
      exact strong_mk (Or.inl ⟨w1, v1, v2⟩)

theorem partStep_strong (h1 h2 : σ.History) (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    Strong h1 h2 (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · exact trivial
    · exact hs.elim
    · exact hs.elim
    · show Strong h1 h2 (partStep parents sel (c1, ty1, e1)) (partStep parents sel (c2, ty2, e2))
      obtain ⟨hty, hcr⟩ := hs
      subst hty
      rcases hcr with ⟨w, hw1, hw2⟩ | ⟨x1, x2, hd, rfl, rfl, -, -, -⟩ | ⟨rfl, hpl⟩
      · exact partStep_valued hw1 hw2 sel ty1 e1 e2 h1 h2
      · cases hd with
        | owned v => exact partStep_valued (w := v) rfl rfl sel ty1 e1 e2 h1 h2
        | ref p =>
          rw [partStep_none (fun _ _ => rfl), partStep_none (fun _ _ => rfl)]
          exact trivial
        | range b es =>
          rw [partStep_none (fun _ _ => rfl), partStep_none (fun _ _ => rfl)]
          exact trivial
      · rcases hpl with ⟨s, p, rfl⟩ | ⟨s, hd, rfl⟩
        · simp only [partStep]
          rcases sel ty1 (Cursor.place s p).value? with _ | ⟨k, t⟩
          · exact trivial
          · show Strong h1 h2 (((Cursor.place s p).part k (parents ty1)).map _) (((Cursor.place s p).part k (parents ty1)).map _)
            rcases hq : (Cursor.place s p).part k (parents ty1) with _ | c'
            · exact trivial
            · obtain ⟨q, rfl⟩ := place_part hq
              exact strong_mk (Or.inr (Or.inr ⟨rfl, Or.inl ⟨s, q, rfl⟩⟩))
        · rw [partStep_none (fun _ _ => rfl), partStep_none (fun _ _ => rfl)]
          exact trivial
  · rw [intCur_partStep i1, intCur_partStep i2]
    exact trivial

theorem field_strong (h1 h2 : σ.History) (fl : String) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) : Strong h1 h2 (o1.bind (stepField σ fl)) (o2.bind (stepField σ fl)) := by
  rw [stepField_eq]
  exact partStep_strong h1 h2 _ _ h

theorem payload_strong (h1 h2 : σ.History) (v fl : String) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) :
    Strong h1 h2 (o1.bind (stepPayload σ v fl)) (o2.bind (stepPayload σ v fl)) := by
  rw [stepPayload_eq]
  exact partStep_strong h1 h2 _ _ h

theorem bind_index (z : Int) (o : Option (ReadSoFar σ))
    (h : ∀ c ty e, o = some (c, ty, e) → ∀ s hd, c ≠ .through s hd) :
    o.bind (stepIndex σ z) = o.bind (partStep σ.slotsPath (selIndex σ z)) := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · show stepIndex σ z (c, ty, e) = partStep σ.slotsPath (selIndex σ z) (c, ty, e)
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
    exact partStep_strong h1 h2 _ _ h

/-- A referent selection from a root, as a function of the root's validity
and the store it reads. -/
def derefHeld (valid : Bool) (s : Store) (hd : Held) (ty : σ.Ty) : Option (ReadSoFar σ) :=
  match σ.referent ty with
  | some ty' =>
    if valid then
      match derefStep hd .whole, hd with
      | some (.inl p), _ => some (.place s p, ty', false)
      | _, .range _ _ _ => some (.through s hd, ty', false)
      | _, _ => none
    else none
  | none => none

theorem deref_held (g : RelFrame σ) (a : Bool) (x : Root) (hd : Held) (ty : σ.Ty) (e : Bool) :
    stepDeref σ g a (.held x hd, ty, e) =
      (derefHeld (σ.refValid g.history x) (if a || e then g.entry else g.now) hd ty).map (relFlag e) := by
  cases h1 : σ.referent ty with
  | none => simp [stepDeref, derefHeld, h1]
  | some ty' =>
    cases h2 : σ.refValid g.history x with
    | false => simp [stepDeref, derefHeld, h1, h2]
    | true => cases hd <;> simp [stepDeref, derefHeld, h1, h2, derefStep, relFlag]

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
    (h : (derefHeld (σ := σ) b s hd ty).map (relFlag f) = some (c, ty', e)) :
    (∃ s p, c = .place s p) ∨ (∃ s hd, c = .through s hd) := by
  rcases hD : derefHeld (σ := σ) b s hd ty with _ | ⟨c0, t0, e0⟩
  · rw [hD] at h; cases h
  · rw [hD] at h
    simp only [Option.map_some, relFlag, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact derefHeld_placeLike hD

theorem deref_nonHeld (g : RelFrame σ) (a : Bool) (c : Cursor) (ty : σ.Ty) (e : Bool)
    (hc : ∀ x hd, c ≠ .held x hd) : stepDeref σ g a (c, ty, e) = none := by
  cases c with
  | held x hd => exact absurd rfl (hc x hd)
  | value v => cases σ.referent ty <;> simp [stepDeref]
  | place s p => cases σ.referent ty <;> simp [stepDeref]
  | through s hd => cases σ.referent ty <;> simp [stepDeref]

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
  · obtain ⟨b, s, z, hv, -⟩ := h c ty e rfl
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
        show Strong _ _ ((derefHeld (σ.refValid g1.history x1) g1.now hd ty1).map (relFlag false))
          ((derefHeld (σ.refValid g2.history x2) g2.now hd ty1).map (relFlag false))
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

theorem weak_measure (m : String) {h1 h2 : σ.History}
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    o1.bind (measureVal σ m) = o2.bind (measureVal σ m) := by
  have hint : ∀ {o : Option (ReadSoFar σ)}, IntCur o → o.bind (measureVal σ m) = none := by
    intro o ho
    rcases o with _ | ⟨c, ty, e⟩
    · rfl
    · obtain ⟨b, s, z, hv, none'⟩ := ho c ty e rfl
      show (c.measure σ ty m).map Val.int = none
      rw [measure_plain c ty m (noThrough_of_value hv), hv]
      show (σ.measure ty m (.int b s z)).map Val.int = none
      rw [none']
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
    · obtain ⟨b, s, z, hv, -⟩ := ho c ty e rfl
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

/-! ## Reads that begin at no name -/

theorem readAt_rootNone (g : RelFrame σ) :
    ∀ (t : Term) (a : Bool), t.root? = none → readAt σ g a t = none
  | .lit b s z, a, _ => rel_readAt_lit σ g a b s z
  | .flt b p, a, _ => rel_readAt_flt σ g a b p
  | .name _, _, h => by simp [Term.root?] at h
  | .entry t, _, h => by
    rw [rel_readAt_entry, readAt_rootNone g t true h]
    try rfl
  | .field t _, a, h => by
    rw [rel_readAt_field, readAt_rootNone g t a h]
    try rfl
  | .payload t _ _, a, h => by
    rw [rel_readAt_payload, readAt_rootNone g t a h]
    try rfl
  | .deref t, a, h => by
    rw [rel_readAt_deref, readAt_rootNone g t a h]
    try rfl
  | .index t i, a, h => by
    cases hz : (evalVal σ g i).bind Val.asInt with
    | none => exact rel_readAt_index_none σ g hz
    | some z =>
      rw [rel_readAt_index_some σ g hz, readAt_rootNone g t a h]
      try rfl
  | .measure t m, a, _ => rel_readAt_measure σ g a t m
  | .row r tys args, a, _ => rel_readAt_row σ g a r tys args
  | .add x y, a, _ => rel_readAt_add σ g a x y
  | .sub x y, a, _ => rel_readAt_sub σ g a x y
  | .mul x y, a, _ => rel_readAt_mul σ g a x y

/-- An entry former of a term that begins at no name has no value. -/
theorem evalVal_entry_rootNone (g : RelFrame σ) :
    ∀ t : Term, t.root? = none → evalVal σ g (.entry t) = none
  | .lit b s z, _ => rel_evalVal_entry_lit σ g b s z
  | .flt b p, _ => rel_evalVal_entry_flt σ g b p
  | .name _, h => by simp [Term.root?] at h
  | .entry t, h => by
    rw [rel_evalVal_entry_entry]
    exact evalVal_entry_rootNone g t h
  | .field t fl, h => by
    rw [rel_evalVal_entry_field, readAt_rootNone g (.field t fl) true h]
    try rfl
  | .payload t v fl, h => by
    rw [rel_evalVal_entry_payload, readAt_rootNone g (.payload t v fl) true h]
    try rfl
  | .deref t, h => by
    rw [rel_evalVal_entry_deref, readAt_rootNone g (.deref t) true h]
    try rfl
  | .index t i, h => by
    rw [rel_evalVal_entry_index, readAt_rootNone g (.index t i) true h]
    try rfl
  | .measure t m, h => by
    rw [rel_evalVal_entry_measure, readAt_rootNone g t true h]
    try rfl
  | .row r tys args, _ => rel_evalVal_entry_row σ g r tys args
  | .add x y, _ => rel_evalVal_entry_add σ g x y
  | .sub x y, _ => rel_evalVal_entry_sub σ g x y
  | .mul x y, _ => rel_evalVal_entry_mul σ g x y

/-! ## Values of reads so far -/

theorem relValueOf_some {c : Cursor} {ty : σ.Ty} {e : Bool} {x : Val}
    (h : relValueOf (some (c, ty, e)) = some x) : ∃ w, c.value? = some w ∧ x = Val.ofOwned w := by
  have h' : c.value?.map Val.ofOwned = some x := h
  obtain ⟨w, hw, hx⟩ := rel_map_some h'
  exact ⟨w, hw, hx.symm⟩

theorem relValueOf_isSome {o : Option (ReadSoFar σ)} {x : Val} (h : relValueOf o = some x) :
    ∃ r, o = some r := by
  rcases o with _ | r
  · first | cases h | simp [relValueOf] at h
  · exact ⟨r, rfl⟩

theorem strong_relValueOf {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)}
    (h : Strong h1 h2 o1 o2) : relValueOf o1 = relValueOf o2 := by
  have hv := strong_curVal h
  rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · have hc : c1.value? = c2.value? := hv
    show c1.value?.map Val.ofOwned = c2.value?.map Val.ofOwned
    rw [hc]

theorem relMeasureOf_eq (m : String) (o : Option (ReadSoFar σ)) :
    relMeasureOf σ m o = o.bind (measureVal σ m) := by
  rcases o with _ | ⟨c, ty, e⟩ <;> rfl

theorem map_int_ne_other (o : Option Int) (w : Owned) : o.map Val.int ≠ some (.other w) := by
  cases o <;> simp

theorem relMeasureOf_other (m : String) (o : Option (ReadSoFar σ)) (w : Owned) :
    relMeasureOf σ m o ≠ some (.other w) := by
  rcases o with _ | ⟨c, ty, e⟩
  · simp [relMeasureOf]
  · exact map_int_ne_other _ w

/-! ## Types of terms -/

mutual
theorem typeOf_map {T1 T2 : String → Option σ.Ty} (φ : String → Term) :
    ∀ t : Term, (∀ y ∈ Frames.occ t, T1 y = typeOf σ T2 (φ y)) →
      typeOf σ T1 t = typeOf σ T2 (mapT φ t)
  | .lit .., _ => rfl
  | .flt .., _ => rfl
  | .name y, h => h y (by simp [Frames.occ])
  | .entry t, h => typeOf_map φ t h
  | .field t _, h => by simp only [mapT, typeOf, typeOf_map φ t h]
  | .payload t _ _, h => by simp only [mapT, typeOf, typeOf_map φ t h]
  | .deref t, h => by simp only [mapT, typeOf, typeOf_map φ t h]
  | .index t _, h => by
    simp only [mapT, typeOf, typeOf_map φ t (fun y hy => h y (by simp [Frames.occ, hy]))]
  | .measure t _, h => by simp only [mapT, typeOf, typeOf_map φ t h]
  | .row _ _ args, h => by simp only [mapT, typeOf, typesOf_map φ args h]
  | .add a _, h => typeOf_map φ a (fun y hy => h y (by simp [Frames.occ, hy]))
  | .sub a _, h => typeOf_map φ a (fun y hy => h y (by simp [Frames.occ, hy]))
  | .mul a _, h => typeOf_map φ a (fun y hy => h y (by simp [Frames.occ, hy]))

theorem typesOf_map {T1 T2 : String → Option σ.Ty} (φ : String → Term) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, T1 y = typeOf σ T2 (φ y)) →
      typesOf σ T1 ts = typesOf σ T2 (mapTs φ ts)
  | .nil, _ => rfl
  | .cons t r, h => by
    simp only [mapTs, typesOf, typeOf_map φ t (fun y hy => h y (by simp [Frames.occs, hy])),
      typesOf_map φ r (fun y hy => h y (by simp [Frames.occs, hy]))]
end

mutual
theorem mapT_name : ∀ t : Term, mapT Term.name t = t
  | .lit .. => rfl
  | .flt .. => rfl
  | .name _ => rfl
  | .entry t => by simp only [mapT, mapT_name t]
  | .field t _ => by simp only [mapT, mapT_name t]
  | .payload t _ _ => by simp only [mapT, mapT_name t]
  | .deref t => by simp only [mapT, mapT_name t]
  | .index t i => by simp only [mapT, mapT_name t, mapT_name i]
  | .measure t _ => by simp only [mapT, mapT_name t]
  | .row _ _ args => by simp only [mapT, mapTs_name args]
  | .add a b => by simp only [mapT, mapT_name a, mapT_name b]
  | .sub a b => by simp only [mapT, mapT_name a, mapT_name b]
  | .mul a b => by simp only [mapT, mapT_name a, mapT_name b]

theorem mapTs_name : ∀ ts : Terms, mapTs Term.name ts = ts
  | .nil => rfl
  | .cons t r => by simp only [mapTs, mapT_name t, mapTs_name r]
end

theorem mapR_name : ∀ r : Rel, mapR Term.name r = r
  | .truth1 _ a => by simp only [mapR, mapR_name a]
  | .truth2 _ a b => by simp only [mapR, mapR_name a, mapR_name b]
  | .paired a b => by simp only [mapR, mapT_name]
  | .cmp _ a b => by simp only [mapR, mapT_name]
  | .defined _ a b => by simp only [mapR, mapT_name]
  | .isV t _ _ => by simp only [mapR, mapT_name]
  | .unchanged t => by simp only [mapR, mapT_name]
  | .bare t => by simp only [mapR, mapT_name]

/-- Two type maps that agree on the names a term contains give it one type. -/
theorem typeOf_congr {T1 T2 : String → Option σ.Ty} (t : Term)
    (h : ∀ y ∈ Frames.occ t, T1 y = T2 y) : typeOf σ T1 t = typeOf σ T2 t := by
  have := typeOf_map (T1 := T1) (T2 := T2) Term.name t (fun y hy => h y hy)
  rwa [mapT_name] at this

theorem isRead_normAt : ∀ (a : Bool) (t : Term), t.isRead = true → (t.normAt a).isRead = true
  | false, .name _, _ => rfl
  | true, .name _, _ => rfl
  | _, .entry t, h => isRead_normAt true t h
  | a, .field t _, h => isRead_normAt a t h
  | a, .payload t _ _, h => isRead_normAt a t h
  | a, .deref t, h => isRead_normAt a t h
  | a, .index t _, h => isRead_normAt a t h
  | a, .measure t _, h => isRead_normAt a t h
  | _, .lit .., h => by simp [Term.isRead] at h
  | _, .flt .., h => by simp [Term.isRead] at h
  | _, .row .., h => by simp [Term.isRead] at h
  | _, .add .., h => by simp [Term.isRead] at h
  | _, .sub .., h => by simp [Term.isRead] at h
  | _, .mul .., h => by simp [Term.isRead] at h

/-! ## What a defined read reads -/

/-- The value of an entry former is the value of the read it encloses. -/
theorem entry_val_read (g : RelFrame σ) :
    ∀ (t : Term) (x : Val) (c : Cursor) (ty : σ.Ty) (e : Bool),
      evalVal σ g (.entry t) = some x → readAt σ g true t = some (c, ty, e) →
        ∃ w, c.value? = some w ∧ x = Val.ofOwned w
  | .entry t, x, c, ty, e, hv, hr => by
    rw [rel_evalVal_entry_entry] at hv
    rw [rel_readAt_entry] at hr
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_map_some hr
    cases h1
    exact entry_val_read g t x _ _ _ hv h0
  | .measure t m, _, _, _, _, _, hr => by rw [rel_readAt_measure] at hr; cases hr
  | .name y, _, _, _, _, hv, hr => by
    rw [Frames.evalVal_entry_name, hr] at hv
    exact relValueOf_some hv
  | .field t fl, _, _, _, _, hv, hr => by
    rw [rel_evalVal_entry_field, hr] at hv
    exact relValueOf_some hv
  | .payload t v fl, _, _, _, _, hv, hr => by
    rw [rel_evalVal_entry_payload, hr] at hv
    exact relValueOf_some hv
  | .deref t, _, _, _, _, hv, hr => by
    rw [rel_evalVal_entry_deref, hr] at hv
    exact relValueOf_some hv
  | .index t i, _, _, _, _, hv, hr => by
    rw [rel_evalVal_entry_index, hr] at hv
    exact relValueOf_some hv
  | .lit .., _, _, _, _, _, hr => by rw [rel_readAt_lit] at hr; cases hr
  | .flt .., _, _, _, _, _, hr => by rw [rel_readAt_flt] at hr; cases hr
  | .row .., _, _, _, _, _, hr => by rw [rel_readAt_row] at hr; cases hr
  | .add .., _, _, _, _, _, hr => by rw [rel_readAt_add] at hr; cases hr
  | .sub .., _, _, _, _, _, hr => by rw [rel_readAt_sub] at hr; cases hr
  | .mul .., _, _, _, _, _, hr => by rw [rel_readAt_mul] at hr; cases hr

/-- Where a term has a value and a read so far, the read so far reads that
value. -/
theorem val_read (g : RelFrame σ) :
    ∀ (t : Term) (x : Val) (c : Cursor) (ty : σ.Ty) (e : Bool),
      evalVal σ g t = some x → readAt σ g false t = some (c, ty, e) →
        ∃ w, c.value? = some w ∧ x = Val.ofOwned w
  | .entry t, x, c, ty, e, hv, hr => by
    rw [rel_readAt_entry] at hr
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_map_some hr
    cases h1
    exact entry_val_read g t x _ _ _ hv h0
  | .name y, x, c, ty, e, hv, hr => by
    cases hb : List.lookup y g.bound with
    | some z => simp [readAt, hb] at hr
    | none =>
      cases hl : g.lookup y with
      | some r =>
        simp only [readAt, hb, hl, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -, -⟩ := hr
        cases hh : r.held with
        | owned v =>
          simp only [evalVal, hb, hl, hh, Option.some.injEq] at hv
          exact ⟨v, rfl, hv.symm⟩
        | ref p => simp [evalVal, hb, hl, hh] at hv
        | range b es => simp [evalVal, hb, hl, hh] at hv
      | none =>
        simp only [readAt, hb, hl] at hr
        simp only [evalVal, hb, hl, hr] at hv
        exact relValueOf_some (c := c) (ty := ty) (e := e) hv
  | .field t fl, _, _, _, _, hv, hr => by
    rw [rel_evalVal_field, hr] at hv
    exact relValueOf_some hv
  | .payload t v fl, _, _, _, _, hv, hr => by
    rw [rel_evalVal_payload, hr] at hv
    exact relValueOf_some hv
  | .deref t, _, _, _, _, hv, hr => by
    rw [rel_evalVal_deref, hr] at hv
    exact relValueOf_some hv
  | .index t i, _, _, _, _, hv, hr => by
    rw [rel_evalVal_index, hr] at hv
    exact relValueOf_some hv
  | .measure t m, _, _, _, _, _, hr => by rw [rel_readAt_measure] at hr; cases hr
  | .lit .., _, _, _, _, _, hr => by rw [rel_readAt_lit] at hr; cases hr
  | .flt .., _, _, _, _, _, hr => by rw [rel_readAt_flt] at hr; cases hr
  | .row .., _, _, _, _, _, hr => by rw [rel_readAt_row] at hr; cases hr
  | .add .., _, _, _, _, _, hr => by rw [rel_readAt_add] at hr; cases hr
  | .sub .., _, _, _, _, _, hr => by rw [rel_readAt_sub] at hr; cases hr
  | .mul .., _, _, _, _, _, hr => by rw [rel_readAt_mul] at hr; cases hr

theorem entry_read_of_val (g : RelFrame σ) :
    ∀ (t : Term) (w : Owned), t.isRead = true → evalVal σ g (.entry t) = some (.other w) →
      ∃ r, readAt σ g true t = some r
  | .entry t, w, hi, hv => by
    rw [rel_evalVal_entry_entry] at hv
    obtain ⟨r, hr⟩ := entry_read_of_val g t w hi hv
    exact ⟨relFlag true r, by simp [rel_readAt_entry, hr]⟩
  | .measure t m, w, _, hv => by
    rw [rel_evalVal_entry_measure] at hv
    exact absurd hv (relMeasureOf_other _ _ _)
  | .name y, _, _, hv => by
    rw [Frames.evalVal_entry_name] at hv
    exact relValueOf_isSome hv
  | .field t fl, _, _, hv => by
    rw [rel_evalVal_entry_field] at hv
    exact relValueOf_isSome hv
  | .payload t v fl, _, _, hv => by
    rw [rel_evalVal_entry_payload] at hv
    exact relValueOf_isSome hv
  | .deref t, _, _, hv => by
    rw [rel_evalVal_entry_deref] at hv
    exact relValueOf_isSome hv
  | .index t i, _, _, hv => by
    rw [rel_evalVal_entry_index] at hv
    exact relValueOf_isSome hv
  | .lit .., _, hi, _ => by simp [Term.isRead] at hi
  | .flt .., _, hi, _ => by simp [Term.isRead] at hi
  | .row .., _, hi, _ => by simp [Term.isRead] at hi
  | .add .., _, hi, _ => by simp [Term.isRead] at hi
  | .sub .., _, hi, _ => by simp [Term.isRead] at hi
  | .mul .., _, hi, _ => by simp [Term.isRead] at hi

/-- A read whose value is no integer reads it through a read so far. -/
theorem read_of_val (g : RelFrame σ) :
    ∀ (t : Term) (w : Owned), t.isRead = true → evalVal σ g t = some (.other w) →
      ∃ r, readAt σ g false t = some r
  | .entry t, w, hi, hv => by
    obtain ⟨r, hr⟩ := entry_read_of_val g t w hi hv
    exact ⟨relFlag true r, by simp [rel_readAt_entry, hr]⟩
  | .name y, w, _, hv => by
    cases hb : List.lookup y g.bound with
    | some z => simp [evalVal, hb] at hv
    | none =>
      cases hl : g.lookup y with
      | some r => exact ⟨(.held r.root r.held, r.ty, false), by simp [readAt, hb, hl]⟩
      | none =>
        cases hc : constRead σ g false y with
        | some r => exact ⟨r, by simp [readAt, hb, hl, hc]⟩
        | none =>
          simp only [evalVal, hb, hl, hc] at hv
          exact absurd hv (map_int_ne_other _ w)
  | .field t fl, _, _, hv => by
    rw [rel_evalVal_field] at hv
    exact relValueOf_isSome hv
  | .payload t v fl, _, _, hv => by
    rw [rel_evalVal_payload] at hv
    exact relValueOf_isSome hv
  | .deref t, _, _, hv => by
    rw [rel_evalVal_deref] at hv
    exact relValueOf_isSome hv
  | .index t i, _, _, hv => by
    rw [rel_evalVal_index] at hv
    exact relValueOf_isSome hv
  | .measure t m, w, _, hv => by
    rw [rel_evalVal_measure] at hv
    exact absurd hv (relMeasureOf_other _ _ _)
  | .lit .., _, hi, _ => by simp [Term.isRead] at hi
  | .flt .., _, hi, _ => by simp [Term.isRead] at hi
  | .row .., _, hi, _ => by simp [Term.isRead] at hi
  | .add .., _, hi, _ => by simp [Term.isRead] at hi
  | .sub .., _, hi, _ => by simp [Term.isRead] at hi
  | .mul .., _, hi, _ => by simp [Term.isRead] at hi

theorem partStep_ty {parents : σ.Ty → Path} {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {c0 : Cursor} {ty0 : σ.Ty}
    {e0 : Bool} {c : Cursor} {ty : σ.Ty} {e : Bool} (h : partStep parents sel (c0, ty0, e0) = some (c, ty, e)) :
    ∃ k, sel ty0 c0.value? = some (k, ty) := by
  simp only [partStep] at h
  obtain ⟨⟨k, t'⟩, h1, h2⟩ := rel_bind_some h
  obtain ⟨c', -, h3⟩ := rel_map_some h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨-, h4, -⟩ := h3
  subst h4
  exact ⟨k, h1⟩

theorem selPayload_ty {v fl : String} {ty0 : σ.Ty} {vo : Option Owned} {k : Nat} {ty : σ.Ty}
    (h : selPayload σ v fl ty0 vo = some (k, ty)) : σ.payloadField ty0 v fl = some (k, ty) := by
  cases h1 : σ.variants ty0 with
  | none => simp [selPayload, h1] at h
  | some vs =>
    cases vo with
    | none => simp [selPayload, h1] at h
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [selPayload, h1, h3] at h
      | some n =>
        cases h4 : w.tag? with
        | none => simp [selPayload, h1, h3, h4] at h
        | some tag =>
          cases h5 : σ.payloadField ty0 v fl with
          | none => simp [selPayload, h1, h3, h4, h5] at h
          | some p =>
            by_cases h7 : tag = n
            · simp [selPayload, h1, h3, h4, h5, h7] at h
              simp [h]
            · simp [selPayload, h1, h3, h4, h5, h7] at h

theorem deref_ty {g : RelFrame σ} {a : Bool} {c0 : Cursor} {ty0 : σ.Ty} {e0 : Bool} {c : Cursor}
    {ty : σ.Ty} {e : Bool} (h : stepDeref σ g a (c0, ty0, e0) = some (c, ty, e)) :
    σ.referent ty0 = some ty := by
  cases c0 with
  | held x hd =>
    rw [deref_held] at h
    obtain ⟨⟨c1, t1, e1⟩, h1, h2⟩ := rel_map_some h
    cases h2
    cases hr : σ.referent ty0 with
    | none => simp [derefHeld, hr] at h1
    | some t' =>
      cases hv : σ.refValid g.history x <;> cases hd <;> simp [derefHeld, hr, hv, derefStep] at h1 <;>
        simp [h1]
  | value v =>
    rw [deref_nonHeld g a _ ty0 e0 (by intro _ _ hh; cases hh)] at h
    cases h
  | place s p =>
    rw [deref_nonHeld g a _ ty0 e0 (by intro _ _ hh; cases hh)] at h
    cases h
  | through s hd =>
    rw [deref_nonHeld g a _ ty0 e0 (by intro _ _ hh; cases hh)] at h
    cases h

theorem index_ty {z : Int} {c0 : Cursor} {ty0 : σ.Ty} {e0 : Bool} {c : Cursor} {ty : σ.Ty} {e : Bool}
    (h : stepIndex σ z (c0, ty0, e0) = some (c, ty, e)) : σ.element ty0 = some ty := by
  by_cases hth : ∃ s hd, c0 = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hth
    cases he : σ.element ty0 with
    | none => simp [stepIndex, he] at h
    | some t' =>
      cases hd2 : derefStep hd (.index z.toNat) with
      | none => simp [stepIndex, he, hd2] at h
      | some q =>
        cases q with
        | inr k => simp [stepIndex, he, hd2] at h
        | inl p =>
          simp only [stepIndex, he, hd2] at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [h.2.1]
          · cases h
  · have hc : ∀ s hd, c0 ≠ .through s hd := fun s hd hh => hth ⟨s, hd, hh⟩
    rw [stepIndex_plain z c0 ty0 e0 hc, plainIndex_eq] at h
    obtain ⟨k, hk⟩ := partStep_ty h
    cases he : σ.element ty0 with
    | none => simp [selIndex, he] at hk
    | some t' =>
      cases hv : c0.value? with
      | none => simp [selIndex, he, hv] at hk
      | some w =>
        simp only [selIndex, he, hv] at hk
        obtain ⟨k', -, hk'⟩ := rel_map_some hk
        simp only [Prod.mk.injEq] at hk'
        rw [hk'.2]

/-- A const's read so far has the const's type. -/
theorem constRead_ty {g : RelFrame σ} {a : Bool} {y : String} {r : ReadSoFar σ}
    (h : constRead σ g a y = some r) : ∃ k, σ.constant y = some (r.2.1, k) := by
  cases hc : σ.constant y with
  | none => simp [constRead, hc] at h
  | some p =>
    obtain ⟨ty, k⟩ := p
    cases a with
    | false =>
      cases hs : (g.now.get? ⟨.constant y, []⟩).isSome with
      | false => simp [constRead, hc, hs] at h
      | true =>
        simp [constRead, hc, hs] at h
        subst h
        exact ⟨k, rfl⟩
    | true =>
      cases hs : (g.entry.get? ⟨.constant y, []⟩).isSome with
      | false => simp [constRead, hc, hs] at h
      | true =>
        simp [constRead, hc, hs] at h
        subst h
        exact ⟨k, rfl⟩

/-- A defined read's type is the term's type. -/
theorem read_type (g : RelFrame σ) :
    ∀ (t : Term) (a : Bool) (c : Cursor) (ty : σ.Ty) (e : Bool),
      readAt σ g a t = some (c, ty, e) → typeOf σ g.tyOf t = some ty
  | .name y, a, c, ty, e, h => by
    cases hb : List.lookup y g.bound with
    | some z => simp [readAt, hb] at h
    | none =>
      cases hl : g.lookup y with
      | some r =>
        simp only [readAt, hb, hl, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp [typeOf, RelFrame.tyOf, hb, hl]
      | none =>
        simp only [readAt, hb, hl] at h
        obtain ⟨k, hk⟩ := constRead_ty h
        have hk' : σ.constant y = some (ty, k) := hk
        simp [typeOf, RelFrame.tyOf, hb, hl, hk']
  | .entry t, a, c, ty, e, h => by
    rw [rel_readAt_entry] at h
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_map_some h
    cases h1
    exact read_type g t true _ _ _ h0
  | .field t fl, a, c, ty, e, h => by
    rw [rel_readAt_field, stepField_eq] at h
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
    obtain ⟨k, hk⟩ := partStep_ty h1
    have hk' : σ.field ty0 fl = some (k, ty) := hk
    show (typeOf σ g.tyOf t).bind (fun ty => (σ.field ty fl).map (·.2)) = some ty
    rw [read_type g t a c0 ty0 e0 h0]
    show (σ.field ty0 fl).map (·.2) = some ty
    rw [hk']
    try rfl
  | .payload t v fl, a, c, ty, e, h => by
    rw [rel_readAt_payload, stepPayload_eq] at h
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
    obtain ⟨k, hk⟩ := partStep_ty h1
    have hk' := selPayload_ty hk
    show (typeOf σ g.tyOf t).bind (fun ty => (σ.payloadField ty v fl).map (·.2)) = some ty
    rw [read_type g t a c0 ty0 e0 h0]
    show (σ.payloadField ty0 v fl).map (·.2) = some ty
    rw [hk']
    try rfl
  | .deref t, a, c, ty, e, h => by
    rw [rel_readAt_deref] at h
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
    show (typeOf σ g.tyOf t).bind σ.referent = some ty
    rw [read_type g t a c0 ty0 e0 h0]
    exact deref_ty h1
  | .index t i, a, c, ty, e, h => by
    cases hz : (evalVal σ g i).bind Val.asInt with
    | none => rw [rel_readAt_index_none σ g hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some σ g hz] at h
      obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
      show (typeOf σ g.tyOf t).bind σ.element = some ty
      rw [read_type g t a c0 ty0 e0 h0]
      exact index_ty h1
  | .measure .., _, _, _, _, h => by rw [rel_readAt_measure] at h; cases h
  | .lit .., _, _, _, _, h => by rw [rel_readAt_lit] at h; cases h
  | .flt .., _, _, _, _, h => by rw [rel_readAt_flt] at h; cases h
  | .row .., _, _, _, _, h => by rw [rel_readAt_row] at h; cases h
  | .add .., _, _, _, _, h => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, _, _, _, h => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, _, _, _, h => by rw [rel_readAt_mul] at h; cases h

/-! ## The simulation

One induction over terms and relations serves every use of the substitution.
It is over two relations of reads so far that each step keeps (`ReadSim`):
the reads of a call's arguments (`weakSim`), where the frames may differ in
their stores at entry and each entry former reads nothing, and the reads of a
route's payload (`ownedSim`), where the frames share both stores and entry
formers are read too. -/

/-- A name the first frame reads as the second frame reads its image. -/
structure NameRel (g1 g2 : RelFrame σ) (φ : String → Term) (y : String) : Prop where
  ty : g1.tyOf y = typeOf σ g2.tyOf (φ y)
  val : evalVal σ g1 (.name y) = evalVal σ g2 (φ y)
  read : Weak g1.history g2.history (readAt σ g1 false (.name y)) (readAt σ g2 false (φ y))
  operand : (φ y).isOperand = true

/-- When two reads so far, one in each frame, are read alike: `W` by every
later step and every relation, but for a referent selection, which asks `D`,
and `S` as a step leaves them. `E` says the frames are read alike under the
entry former too. -/
structure ReadSim (g1 g2 : RelFrame σ) (E : Prop) where
  W : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  D : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  S : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  weak : ∀ {o1 o2 : Option (ReadSoFar σ)}, S o1 o2 → W o1 o2
  strong : ∀ {o1 o2 : Option (ReadSoFar σ)}, S o1 o2 → D o1 o2
  empty : S Option.none Option.none
  flag : E → ∀ {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 → W (o1.map (relFlag true)) (o2.map (relFlag true))
  flagged : E → ∀ {o1 o2 : Option (ReadSoFar σ)}, D o1 o2 → D (o1.map (relFlag true)) (o2.map (relFlag true))
  field : ∀ (fl : String) {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 →
    S (o1.bind (stepField σ fl)) (o2.bind (stepField σ fl))
  payload : ∀ (v fl : String) {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 →
    S (o1.bind (stepPayload σ v fl)) (o2.bind (stepPayload σ v fl))
  index : ∀ (z : Int) {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 →
    S (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z))
  deref : ∀ (a : Bool), (a = false ∨ E) → ∀ {o1 o2 : Option (ReadSoFar σ)}, D o1 o2 →
    S (o1.bind (stepDeref σ g1 a)) (o2.bind (stepDeref σ g2 a))
  value : ∀ {o1 o2 : Option (ReadSoFar σ)}, S o1 o2 → relValueOf o1 = relValueOf o2
  measure : ∀ (m : String) {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 → relMeasureOf σ m o1 = relMeasureOf σ m o2
  variant : ∀ (neg : Bool) (v : String) {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 →
    o1.bind (isVOf σ neg v) = o2.bind (isVOf σ neg v)
  whole : E → ∀ {o1 o2 : Option (ReadSoFar σ)}, W o1 o2 → o1.bind curVal = o2.bind curVal

/-- A name the first frame reads as the second reads its image, under the
entry former too where `E` holds. -/
structure NameSim {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) (φ : String → Term) (y : String) :
    Prop where
  ty : g1.tyOf y = typeOf σ g2.tyOf (φ y)
  val : evalVal σ g1 (.name y) = evalVal σ g2 (φ y)
  read : rr.W (readAt σ g1 false (.name y)) (readAt σ g2 false (φ y))
  operand : (φ y).isOperand = true
  ent : E → rr.W (readAt σ g1 true (.name y)) (readAt σ g2 true (φ y)) ∧
    evalVal σ g1 (.entry (.name y)) = evalVal σ g2 (.entry (φ y)) ∧ (φ y).endsInMeasure = false

/-- The reference a name holds leads alike in the two frames, so its referent
can be selected. -/
structure NameThrough {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) (φ : String → Term) (y : String) :
    Prop where
  read : rr.D (readAt σ g1 false (.name y)) (readAt σ g2 false (φ y))
  ent : E → rr.D (readAt σ g1 true (.name y)) (readAt σ g2 true (φ y))

theorem NameSim.through {g1 g2 : RelFrame σ} {E : Prop} {rr : ReadSim g1 g2 E} {φ : String → Term} {y : String}
    (h : NameSim rr φ y) (every : ∀ o1 o2, rr.W o1 o2 → rr.D o1 o2) : NameThrough rr φ y :=
  ⟨every _ _ h.read, fun hE => every _ _ (h.ent hE).1⟩

theorem relThrough_occ {x : String} : ∀ r : Rel, ClauseRoots.RelThrough x r → x ∈ relNames r
  | .truth1 _ a, h => relThrough_occ a h
  | .truth2 _ a b, h => List.mem_append.2 (h.imp (relThrough_occ a) (relThrough_occ b))
  | .cmp _ a b, h | .defined _ a b, h | .paired a b, h =>
    List.mem_append.2 (h.imp (ClauseRoots.through_occ a) (ClauseRoots.through_occ b))
  | .isV t _ _, h | .unchanged t, h | .bare t, h => ClauseRoots.through_occ t h

mutual
/-- A term whose names are each read as their images has the value of its
image, and their reads so far are read alike, by each step after them
included, wherever each entry former in it reads nothing or the frames are
read alike under it. A name whose referent the term selects is to lead alike
too (`NameThrough`). -/
theorem sim_through {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} :
    ∀ t : Term, (EntryOk t ∨ E) → (∀ y ∈ Frames.occ t, NameSim rr φ y) →
      (∀ y, ClauseRoots.Through y t → NameThrough rr φ y) →
      evalVal σ g1 t = evalVal σ g2 (mapT φ t) ∧
        rr.W (readAt σ g1 false t) (readAt σ g2 false (mapT φ t)) ∧
        (isStep t = true → rr.S (readAt σ g1 false t) (readAt σ g2 false (mapT φ t))) ∧
        (E → rr.W (readAt σ g1 true t) (readAt σ g2 true (mapT φ t)) ∧
          evalVal σ g1 (.entry t) = evalVal σ g2 (.entry (mapT φ t))) ∧
        ((∀ y, ReadMapProof.bareName t = some y → NameThrough rr φ y) →
          rr.D (readAt σ g1 false t) (readAt σ g2 false (mapT φ t)) ∧
          (E → rr.D (readAt σ g1 true t) (readAt σ g2 true (mapT φ t))))
  | .lit b s z, _, _, _ => by
    simp only [mapT]
    have hr : ∀ a, rr.S (readAt σ g1 a (.lit b s z)) (readAt σ g2 a (.lit b s z)) := by
      intro a
      rw [rel_readAt_lit, rel_readAt_lit]
      exact rr.empty
    refine ⟨rfl, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    rw [rel_evalVal_entry_lit, rel_evalVal_entry_lit]
  | .flt b p, _, _, _ => by
    simp only [mapT]
    have hr : ∀ a, rr.S (readAt σ g1 a (.flt b p)) (readAt σ g2 a (.flt b p)) := by
      intro a
      rw [rel_readAt_flt, rel_readAt_flt]
      exact rr.empty
    refine ⟨rfl, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    rw [rel_evalVal_entry_flt, rel_evalVal_entry_flt]
  | .name y, _, hN, _ => by
    have h := hN y (by simp [Frames.occ])
    exact ⟨h.val, h.read, fun hs => by simp [isStep] at hs, fun hE => ⟨(h.ent hE).1, (h.ent hE).2.1⟩,
      fun hD => ⟨(hD y rfl).read, (hD y rfl).ent⟩⟩
  | .entry t, h, hN, hT => by
    simp only [mapT]
    rcases h with h | hE
    · have h0 : t.root? = none := h
      have h' : (mapT φ t).root? = none := rootNone_map φ t h0
      have hr : ∀ a, rr.S (readAt σ g1 a (.entry t)) (readAt σ g2 a (.entry (mapT φ t))) := by
        intro a
        rw [rel_readAt_entry, rel_readAt_entry, readAt_rootNone g1 t true h0, readAt_rootNone g2 _ true h']
        exact rr.empty
      have hv : evalVal σ g1 (.entry t) = evalVal σ g2 (.entry (mapT φ t)) := by
        rw [evalVal_entry_rootNone g1 t h0, evalVal_entry_rootNone g2 _ h']
      refine ⟨hv, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
        fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
      rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
      exact hv
    · obtain ⟨-, -, -, he, hd⟩ := sim_through rr t (Or.inr hE) hN
        (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact hy))
      have hr : ∀ a, rr.W (readAt σ g1 a (.entry t)) (readAt σ g2 a (.entry (mapT φ t))) := by
        intro a
        rw [rel_readAt_entry, rel_readAt_entry]
        exact rr.flag hE (he hE).1
      have hf : (∀ y, ReadMapProof.bareName t = some y → NameThrough rr φ y) → ∀ a,
          rr.D (readAt σ g1 a (.entry t)) (readAt σ g2 a (.entry (mapT φ t))) := by
        intro hD a
        rw [rel_readAt_entry, rel_readAt_entry]
        exact rr.flagged hE ((hd hD).2 hE)
      refine ⟨(he hE).2, hr false, fun hs => by simp [isStep] at hs, fun _ => ⟨hr true, ?_⟩,
        fun hD => ⟨hf hD false, fun _ => hf hD true⟩⟩
      rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
      exact (he hE).2
  | .field t fl, h, hN, hT => by
    obtain ⟨-, hw, -, he, -⟩ := sim_through rr t h hN
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact hy))
    simp only [mapT]
    have hr : ∀ a, rr.W (readAt σ g1 a t) (readAt σ g2 a (mapT φ t)) →
        rr.S (readAt σ g1 a (.field t fl)) (readAt σ g2 a (.field (mapT φ t) fl)) := by
      intro a hwa
      rw [rel_readAt_field, rel_readAt_field]
      exact rr.field fl hwa
    refine ⟨?_, rr.weak (hr false hw), fun _ => hr false hw, fun hE => ⟨rr.weak (hr true (he hE).1), ?_⟩,
      fun _ => ⟨rr.strong (hr false hw), fun hE => rr.strong (hr true (he hE).1)⟩⟩
    · rw [rel_evalVal_field, rel_evalVal_field]
      exact rr.value (hr false hw)
    · rw [rel_evalVal_entry_field, rel_evalVal_entry_field]
      exact rr.value (hr true (he hE).1)
  | .payload t v fl, h, hN, hT => by
    obtain ⟨-, hw, -, he, -⟩ := sim_through rr t h hN
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact hy))
    simp only [mapT]
    have hr : ∀ a, rr.W (readAt σ g1 a t) (readAt σ g2 a (mapT φ t)) →
        rr.S (readAt σ g1 a (.payload t v fl)) (readAt σ g2 a (.payload (mapT φ t) v fl)) := by
      intro a hwa
      rw [rel_readAt_payload, rel_readAt_payload]
      exact rr.payload v fl hwa
    refine ⟨?_, rr.weak (hr false hw), fun _ => hr false hw, fun hE => ⟨rr.weak (hr true (he hE).1), ?_⟩,
      fun _ => ⟨rr.strong (hr false hw), fun hE => rr.strong (hr true (he hE).1)⟩⟩
    · rw [rel_evalVal_payload, rel_evalVal_payload]
      exact rr.value (hr false hw)
    · rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload]
      exact rr.value (hr true (he hE).1)
  | .deref t, h, hN, hT => by
    obtain ⟨-, -, -, -, hd⟩ := sim_through rr t h hN
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inr hy))
    obtain ⟨hw, hwe⟩ := hd fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inl hy)
    simp only [mapT]
    have hr : ∀ a, (a = false ∨ E) → rr.D (readAt σ g1 a t) (readAt σ g2 a (mapT φ t)) →
        rr.S (readAt σ g1 a (.deref t)) (readAt σ g2 a (.deref (mapT φ t))) := by
      intro a ha hwa
      rw [rel_readAt_deref, rel_readAt_deref]
      exact rr.deref a ha hwa
    have hf := hr false (Or.inl rfl) hw
    refine ⟨?_, rr.weak hf, fun _ => hf, fun hE => ⟨rr.weak (hr true (Or.inr hE) (hwe hE)), ?_⟩,
      fun _ => ⟨rr.strong hf, fun hE => rr.strong (hr true (Or.inr hE) (hwe hE))⟩⟩
    · rw [rel_evalVal_deref, rel_evalVal_deref]
      exact rr.value hf
    · rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref]
      exact rr.value (hr true (Or.inr hE) (hwe hE))
  | .index t i, h, hN, hT => by
    obtain ⟨-, hw, -, he, -⟩ := sim_through rr t (h.imp (fun h => And.left h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inl hy))
    obtain ⟨hi, -⟩ := sim_through rr i (h.imp (fun h => And.right h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inr hy))
    simp only [mapT]
    have hr : ∀ a, rr.W (readAt σ g1 a t) (readAt σ g2 a (mapT φ t)) →
        rr.S (readAt σ g1 a (.index t i)) (readAt σ g2 a (.index (mapT φ t) (mapT φ i))) := by
      intro a hwa
      cases hz : (evalVal σ g1 i).bind Val.asInt with
      | none =>
        have hz2 : (evalVal σ g2 (mapT φ i)).bind Val.asInt = none := by rw [← hi]; exact hz
        rw [rel_readAt_index_none σ g1 hz, rel_readAt_index_none σ g2 hz2]
        exact rr.empty
      | some z =>
        have hz2 : (evalVal σ g2 (mapT φ i)).bind Val.asInt = some z := by rw [← hi]; exact hz
        rw [rel_readAt_index_some σ g1 hz, rel_readAt_index_some σ g2 hz2]
        exact rr.index z hwa
    refine ⟨?_, rr.weak (hr false hw), fun _ => hr false hw, fun hE => ⟨rr.weak (hr true (he hE).1), ?_⟩,
      fun _ => ⟨rr.strong (hr false hw), fun hE => rr.strong (hr true (he hE).1)⟩⟩
    · rw [rel_evalVal_index, rel_evalVal_index]
      exact rr.value (hr false hw)
    · rw [rel_evalVal_entry_index, rel_evalVal_entry_index]
      exact rr.value (hr true (he hE).1)
  | .measure t m, h, hN, hT => by
    obtain ⟨-, hw, -, he, -⟩ := sim_through rr t h hN
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact hy))
    simp only [mapT]
    have hr : ∀ a, rr.S (readAt σ g1 a (.measure t m)) (readAt σ g2 a (.measure (mapT φ t) m)) := by
      intro a
      rw [rel_readAt_measure, rel_readAt_measure]
      exact rr.empty
    refine ⟨?_, rr.weak (hr false), fun _ => hr false, fun hE => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    · rw [rel_evalVal_measure, rel_evalVal_measure]
      exact rr.measure m hw
    · rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure]
      exact rr.measure m (he hE).1
  | .row r tys args, h, hN, hT => by
    have hargs := sims_through rr args h hN
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact hy))
    have hts : typesOf σ g1.tyOf args = typesOf σ g2.tyOf (mapTs φ args) :=
      typesOf_map φ args (fun y hy => (hN y hy).ty)
    simp only [mapT]
    have hr : ∀ a, rr.S (readAt σ g1 a (.row r tys args)) (readAt σ g2 a (.row r tys (mapTs φ args))) := by
      intro a
      rw [rel_readAt_row, rel_readAt_row]
      exact rr.empty
    refine ⟨?_, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    · simp only [evalVal, hargs, hts]
    · rw [rel_evalVal_entry_row, rel_evalVal_entry_row]
  | .add a b, h, hN, hT => by
    obtain ⟨ha, -⟩ := sim_through rr a (h.imp (fun h => And.left h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inl hy))
    obtain ⟨hb, -⟩ := sim_through rr b (h.imp (fun h => And.right h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inr hy))
    simp only [mapT]
    have hr : ∀ x, rr.S (readAt σ g1 x (.add a b)) (readAt σ g2 x (.add (mapT φ a) (mapT φ b))) := by
      intro x
      rw [rel_readAt_add, rel_readAt_add]
      exact rr.empty
    refine ⟨?_, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_add, rel_evalVal_entry_add]
  | .sub a b, h, hN, hT => by
    obtain ⟨ha, -⟩ := sim_through rr a (h.imp (fun h => And.left h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inl hy))
    obtain ⟨hb, -⟩ := sim_through rr b (h.imp (fun h => And.right h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inr hy))
    simp only [mapT]
    have hr : ∀ x, rr.S (readAt σ g1 x (.sub a b)) (readAt σ g2 x (.sub (mapT φ a) (mapT φ b))) := by
      intro x
      rw [rel_readAt_sub, rel_readAt_sub]
      exact rr.empty
    refine ⟨?_, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_sub, rel_evalVal_entry_sub]
  | .mul a b, h, hN, hT => by
    obtain ⟨ha, -⟩ := sim_through rr a (h.imp (fun h => And.left h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inl hy))
    obtain ⟨hb, -⟩ := sim_through rr b (h.imp (fun h => And.right h) id)
      (fun y hy => hN y (by simp [Frames.occ, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.Through]; exact .inr hy))
    simp only [mapT]
    have hr : ∀ x, rr.S (readAt σ g1 x (.mul a b)) (readAt σ g2 x (.mul (mapT φ a) (mapT φ b))) := by
      intro x
      rw [rel_readAt_mul, rel_readAt_mul]
      exact rr.empty
    refine ⟨?_, rr.weak (hr false), fun _ => hr false, fun _ => ⟨rr.weak (hr true), ?_⟩,
      fun _ => ⟨rr.strong (hr false), fun _ => rr.strong (hr true)⟩⟩
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_mul, rel_evalVal_entry_mul]

/-- The same, for operands' values. -/
theorem sims_through {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} :
    ∀ ts : Terms, (EntryOkTs ts ∨ E) → (∀ y ∈ Frames.occs ts, NameSim rr φ y) →
      (∀ y, ClauseRoots.ThroughTs y ts → NameThrough rr φ y) →
      evalVals σ g1 ts = evalVals σ g2 (mapTs φ ts)
  | .nil, _, _, _ => rfl
  | .cons t r, h, hN, hT => by
    obtain ⟨ht, -⟩ := sim_through rr t (h.imp (fun h => And.left h) id)
      (fun y hy => hN y (by simp [Frames.occs, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.ThroughTs]; exact .inl hy))
    have hr := sims_through rr r (h.imp (fun h => And.right h) id) (fun y hy => hN y (by simp [Frames.occs, hy]))
      (fun y hy => hT y (by simp only [ClauseRoots.ThroughTs]; exact .inr hy))
    simp only [mapTs, evalVals, ht, hr]
end

/-- `sim_through` for reads that a referent selection takes alike wherever
every other step does. -/
theorem sim_of {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} (t : Term)
    (h : EntryOk t ∨ E) (hN : ∀ y ∈ Frames.occ t, NameSim rr φ y)
    (every : ∀ o1 o2, rr.W o1 o2 → rr.D o1 o2 := by exact fun _ _ h => h) :
    evalVal σ g1 t = evalVal σ g2 (mapT φ t) ∧
      rr.W (readAt σ g1 false t) (readAt σ g2 false (mapT φ t)) ∧
      (isStep t = true → rr.S (readAt σ g1 false t) (readAt σ g2 false (mapT φ t))) ∧
      (E → rr.W (readAt σ g1 true t) (readAt σ g2 true (mapT φ t)) ∧
        evalVal σ g1 (.entry t) = evalVal σ g2 (.entry (mapT φ t))) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := sim_through rr t h hN fun y hy => (hN y (ClauseRoots.through_occ t hy)).through every
  exact ⟨h1, h2, h3, h4⟩

/-- The same, for operands' values. -/
theorem sims_of {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} (ts : Terms)
    (h : EntryOkTs ts ∨ E) (hN : ∀ y ∈ Frames.occs ts, NameSim rr φ y)
    (every : ∀ o1 o2, rr.W o1 o2 → rr.D o1 o2 := by exact fun _ _ h => h) :
    evalVals σ g1 ts = evalVals σ g2 (mapTs φ ts) :=
  sims_through rr ts h hN fun y hy => (hN y (ClauseRoots.throughs_occ ts hy)).through every

/-- The reads of a call's arguments: `Strong`, or both integers (`Weak`). -/
def weakSim {g1 g2 : RelFrame σ} (hnow : g1.now = g2.now) :
    ReadSim g1 g2 False where
  W := Weak g1.history g2.history
  D := Weak g1.history g2.history
  S := Strong g1.history g2.history
  weak := by
    intro o1 o2 h
    exact Or.inl h
  strong := by
    intro o1 o2 h
    exact Or.inl h
  empty := strong_none _ _
  flag := fun h => h.elim
  flagged := fun h => h.elim
  field := by
    intro fl o1 o2 h
    exact field_strong _ _ fl h
  payload := by
    intro v fl o1 o2 h
    exact payload_strong _ _ v fl h
  index := by
    intro z o1 o2 h
    exact index_strong _ _ z h
  deref := by
    intro a ha o1 o2 h
    rcases ha with rfl | hf
    · exact deref_strong g1 g2 hnow h
    · exact hf.elim
  value := by
    intro o1 o2 h
    exact strong_relValueOf h
  measure := by
    intro m o1 o2 h
    rw [relMeasureOf_eq, relMeasureOf_eq]
    exact weak_measure m h
  variant := by
    intro neg v o1 o2 h
    exact weak_isV neg v h
  whole := fun h => h.elim

theorem NameRel.toSim {g1 g2 : RelFrame σ} (hnow : g1.now = g2.now)
    {φ : String → Term} {y : String} (h : NameRel g1 g2 φ y) : NameSim (weakSim hnow) φ y :=
  ⟨h.ty, h.val, h.read, h.operand, fun h => h.elim⟩

/-- A term whose entry formers read nothing, in the first frame, has the
value of its image in the second, and their reads so far are read alike, by
each step after them included, wherever each name it contains is read as its
image. -/
theorem sim {g1 g2 : RelFrame σ} {φ : String → Term}
    (hnow : g1.now = g2.now) :
    ∀ t : Term, EntryOk t → (∀ y ∈ Frames.occ t, NameRel g1 g2 φ y) →
      evalVal σ g1 t = evalVal σ g2 (mapT φ t) ∧
        Weak g1.history g2.history (readAt σ g1 false t) (readAt σ g2 false (mapT φ t)) ∧
        (isStep t = true →
          Strong g1.history g2.history (readAt σ g1 false t) (readAt σ g2 false (mapT φ t))) := by
  intro t ht hN
  obtain ⟨h1, h2, h3, -⟩ := sim_of (weakSim hnow) t (Or.inl ht) (fun y hy => (hN y hy).toSim hnow)
  exact ⟨h1, h2, h3⟩

theorem simTs {g1 g2 : RelFrame σ} {φ : String → Term}
    (hnow : g1.now = g2.now) :
    ∀ ts : Terms, EntryOkTs ts → (∀ y ∈ Frames.occs ts, NameRel g1 g2 φ y) →
      evalVals σ g1 ts = evalVals σ g2 (mapTs φ ts) :=
  fun ts ht hN => sims_of (weakSim hnow) ts (Or.inl ht) (fun y hy => (hN y hy).toSim hnow)

theorem evalRel_isV (g : RelFrame σ) (t : Term) (neg : Bool) (v : String) (hk : t.isRow = false) :
    evalRel σ g (.isV t neg v) = (readAt σ g false t).bind (isVOf σ neg v) := by
  simp only [evalRel, variantOperand, hk, Bool.false_eq_true, ↓reduceIte]
  cases readAt σ g false t with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    show ((c.value?).map fun w => (ty, w)).bind (holdsVariant σ neg v) = isVOf σ neg v (c, ty, e)
    cases hv : c.value? <;> cases hs : σ.variants ty <;> simp [isVOf, holdsVariant, hv, hs]
    rename_i w vs
    cases indexIn v vs <;> cases w.tag? <;> rfl

/-- A variant atom of two terms of one kind has one truth value where they
have one type, one value and reads the atom tests alike. -/
theorem evalRel_isV_sim {g1 g2 : RelFrame σ} {t u : Term} (neg : Bool) (v : String) (hk : t.isRow = u.isRow)
    (ht : typeOf σ g1.tyOf t = typeOf σ g2.tyOf u) (hv : evalVal σ g1 t = evalVal σ g2 u)
    (hr : (readAt σ g1 false t).bind (isVOf σ neg v) = (readAt σ g2 false u).bind (isVOf σ neg v)) :
    evalRel σ g1 (.isV t neg v) = evalRel σ g2 (.isV u neg v) := by
  cases h : t.isRow with
  | true =>
    have h' : u.isRow = true := hk.symm.trans h
    simp only [evalRel, variantOperand, h, h', ht, hv, ↓reduceIte]
  | false => rw [evalRel_isV g1 t neg v h, evalRel_isV g2 u neg v (hk.symm.trans h), hr]

/-- A term is a row where its image is, each name's image being what a call
passes. -/
theorem isRow_map {φ : String → Term} (t : Term) (hN : ∀ y ∈ Frames.occ t, (φ y).isOperand = true) :
    t.isRow = (mapT φ t).isRow := by
  cases t with
  | name y =>
    have h := Term.isRow_of_isOperand (hN y (by simp [Frames.occ]))
    simp only [mapT]
    rw [h]
    rfl
  | _ => first | rfl | (simp only [mapT]; rfl)

/-- `P unchanged` of a term that begins at no name has no truth value. -/
theorem evalRel_unchanged_rootNone (g : RelFrame σ) (t : Term) (h : t.root? = none) :
    evalRel σ g (.unchanged t) = none := by
  have h1 : readAt σ g false t = none := readAt_rootNone g t false h
  have h3 : readAt σ g true t = none := readAt_rootNone g t true h
  have h2 : evalInt σ g (.entry t) = none := by
    unfold evalInt
    rw [evalVal_entry_rootNone g t h]
    try rfl
  cases hm : t.endsInMeasure
  · simp [evalRel, hm, h1, h3]
  · cases hx : evalInt σ g t <;> simp [evalRel, hm, h2, hx]

theorem evalRel_bare_read (g : RelFrame σ) :
    ∀ t : Term, t.isOperand = true → evalRel σ g (.bare t) = none
  | .row .., h => by simp [Term.isOperand, Term.isRead] at h
  | .lit .., _ => by first | rfl | simp [evalRel]
  | .flt .., _ => by first | rfl | simp [evalRel]
  | .name _, _ => by first | rfl | simp [evalRel]
  | .entry _, _ => by first | rfl | simp [evalRel]
  | .field .., _ => by first | rfl | simp [evalRel]
  | .payload .., _ => by first | rfl | simp [evalRel]
  | .deref _, _ => by first | rfl | simp [evalRel]
  | .index .., _ => by first | rfl | simp [evalRel]
  | .measure .., _ => by first | rfl | simp [evalRel]
  | .add .., _ => by first | rfl | simp [evalRel]
  | .sub .., _ => by first | rfl | simp [evalRel]
  | .mul .., _ => by first | rfl | simp [evalRel]

/-- The two arms of `P unchanged`, by its last step: one value, or one
integer, at both versions. -/
def sameOf : Option Owned → Option Owned → Option Bool
  | some v, some v' => some (v.same v')
  | _, _ => none

def eqOf : Option Int → Option Int → Option Bool
  | some x, some y => some (x == y)
  | _, _ => none

theorem evalRel_unchanged_plain (F : RelFrame σ) (t : Term) (hm : t.endsInMeasure = false) :
    evalRel σ F (.unchanged t) =
      sameOf ((readAt σ F false t).bind curVal) ((readAt σ F true t).bind curVal) := by
  rcases h1 : readAt σ F false t with _ | ⟨c1, ty1, e1⟩ <;>
    rcases h2 : readAt σ F true t with _ | ⟨c2, ty2, e2⟩
  · simp [evalRel, hm, h1, h2, sameOf]
  · simp [evalRel, hm, h1, h2, sameOf]
  · simp [evalRel, hm, h1, h2, sameOf]
  · rcases h3 : c1.value? with _ | v1 <;> rcases h4 : c2.value? with _ | v2 <;>
      simp [evalRel, hm, h1, h2, h3, h4, sameOf, curVal]

theorem evalRel_unchanged_measure (F : RelFrame σ) (t : Term) (hm : t.endsInMeasure = true) :
    evalRel σ F (.unchanged t) = eqOf (evalInt σ F t) (evalInt σ F (.entry t)) := by
  cases h1 : evalInt σ F t <;> cases h2 : evalInt σ F (.entry t) <;> simp [evalRel, hm, h1, h2, eqOf]

/-- A term ends in a measure where its image does, each name's image being
one that does not. -/
theorem ends_map {φ : String → Term} :
    ∀ t : Term, (∀ y ∈ Frames.occ t, (φ y).endsInMeasure = false) →
      (mapT φ t).endsInMeasure = t.endsInMeasure
  | .name y, hN => hN y (by simp [Frames.occ])
  | .entry u, hN => by
    simp only [mapT, Term.endsInMeasure]
    exact ends_map u hN
  | .lit .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .flt .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .field .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .payload .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .deref _, _ => by first | rfl | (simp only [mapT]; rfl)
  | .index .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .measure .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .row .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .add .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .sub .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .mul .., _ => by first | rfl | (simp only [mapT]; rfl)

/-- A relation whose names are each read as their images has the truth value
of its image, wherever each entry former in it reads nothing or the frames
are read alike under it. A name whose referent the relation selects is to lead
alike too (`NameThrough`). -/
theorem simRel_through {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} :
    ∀ R : Rel, (RelOk R ∨ E) → (∀ y ∈ relNames R, NameSim rr φ y) →
      (∀ y, ClauseRoots.RelThrough y R → NameThrough rr φ y) →
      evalRel σ g1 R = evalRel σ g2 (mapR φ R)
  | .truth1 k a, h, hN, hT => by
    have ha := simRel_through rr a h hN hT
    simp only [mapR]
    cases k <;> first | rfl | simp only [evalRel, ha]
  | .truth2 k a b, h, hN, hT => by
    have ha := simRel_through rr a (h.imp (fun h => And.left h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inl hy))
    have hb := simRel_through rr b (h.imp (fun h => And.right h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inr hy))
    simp only [mapR]
    cases k <;> first | rfl | simp only [evalRel, ha, hb]
  | .paired a b, h, hN, hT => by
    have ha := (sim_through rr a (h.imp (fun h => And.left h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inl hy))).1
    have hb := (sim_through rr b (h.imp (fun h => And.right h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inr hy))).1
    simp only [mapR, evalRel, ha, hb]
  | .cmp op a b, h, hN, hT => by
    have ha := (sim_through rr a (h.imp (fun h => And.left h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inl hy))).1
    have hb := (sim_through rr b (h.imp (fun h => And.right h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inr hy))).1
    simp only [mapR, evalRel, ha, hb]
  | .defined q a b, h, hN, hT => by
    have ha := (sim_through rr a (h.imp (fun h => And.left h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inl hy))).1
    have hb := (sim_through rr b (h.imp (fun h => And.right h) id) (fun y hy => hN y (by simp [relNames, hy]))
      (fun y hy => hT y (.inr hy))).1
    have ht : typeOf σ g1.tyOf a = typeOf σ g2.tyOf (mapT φ a) :=
      typeOf_map φ a (fun y hy => (hN y (by simp [relNames, hy])).ty)
    have htb : typeOf σ g1.tyOf b = typeOf σ g2.tyOf (mapT φ b) :=
      typeOf_map φ b (fun y hy => (hN y (by simp [relNames, hy])).ty)
    simp only [mapR, evalRel, evalQuery, evalVals, typesOf, ha, hb, ht, htb]
  | .isV t neg v, h, hN, hT => by
    obtain ⟨hv, hw, -⟩ := sim_through rr t h hN hT
    simp only [mapR]
    exact evalRel_isV_sim neg v (isRow_map t fun y hy => (hN y hy).operand)
      (typeOf_map φ t fun y hy => (hN y hy).ty) hv (rr.variant neg v hw)
  | .unchanged t, h, hN, hT => by
    simp only [mapR]
    rcases h with h | hE
    · have h0 : t.root? = none := h
      rw [evalRel_unchanged_rootNone g1 t h0, evalRel_unchanged_rootNone g2 _ (rootNone_map φ t h0)]
    · obtain ⟨hv, hw, -, he, -⟩ := sim_through rr t (Or.inr hE) hN hT
      obtain ⟨hwe, hve⟩ := he hE
      have hm := ends_map (φ := φ) t (fun y hy => ((hN y hy).ent hE).2.2)
      cases hmt : t.endsInMeasure with
      | true =>
        have h1 : evalInt σ g1 t = evalInt σ g2 (mapT φ t) := by
          unfold evalInt
          rw [hv]
        have h2 : evalInt σ g1 (.entry t) = evalInt σ g2 (.entry (mapT φ t)) := by
          unfold evalInt
          rw [hve]
        rw [evalRel_unchanged_measure g1 t hmt, evalRel_unchanged_measure g2 _ (hm.trans hmt), h1, h2]
      | false =>
        rw [evalRel_unchanged_plain g1 t hmt, evalRel_unchanged_plain g2 _ (hm.trans hmt),
          rr.whole hE hw, rr.whole hE hwe]
  | .bare t, h, hN, hT => by
    cases t with
    | row q tys args =>
      have hargs := sims_through rr args h hN
        (fun y hy => hT y (by simp only [ClauseRoots.RelThrough, ClauseRoots.Through]; exact hy))
      have hts : typesOf σ g1.tyOf args = typesOf σ g2.tyOf (mapTs φ args) :=
        typesOf_map φ args (fun y hy => (hN y hy).ty)
      simp only [mapR, mapT, evalRel, evalQuery, hargs, hts]
    | name y =>
      simp only [mapR, mapT]
      rw [evalRel_bare_read g1 _ rfl,
        evalRel_bare_read g2 _ (hN y (by simp [relNames, Frames.occ])).operand]
    | lit _ _ _ => rfl
    | flt _ _ => rfl
    | entry _ => rfl
    | field _ _ => rfl
    | payload _ _ _ => rfl
    | deref _ => rfl
    | index _ _ => rfl
    | measure _ _ => rfl
    | add _ _ => rfl
    | sub _ _ => rfl
    | mul _ _ => rfl

/-- `simRel_through` for reads that a referent selection takes alike wherever
every other step does. -/
theorem simRel_of {g1 g2 : RelFrame σ} {E : Prop} (rr : ReadSim g1 g2 E) {φ : String → Term} (R : Rel)
    (h : RelOk R ∨ E) (hN : ∀ y ∈ relNames R, NameSim rr φ y)
    (every : ∀ o1 o2, rr.W o1 o2 → rr.D o1 o2 := by exact fun _ _ h => h) :
    evalRel σ g1 R = evalRel σ g2 (mapR φ R) :=
  simRel_through rr R h hN fun y hy => (hN y (relThrough_occ R hy)).through every

/-- A relation whose entry formers read nothing has, in the first frame, the
truth value its image has in the second, wherever each name it contains is
read as its image. -/
theorem simRel {g1 g2 : RelFrame σ} {φ : String → Term}
    (hnow : g1.now = g2.now) :
    ∀ R : Rel, RelOk R → (∀ y ∈ relNames R, NameRel g1 g2 φ y) →
      evalRel σ g1 R = evalRel σ g2 (mapR φ R) :=
  fun R hR hN => simRel_of (weakSim hnow) R (Or.inl hR) (fun y hy => (hN y hy).toSim hnow)

/-! ## Relations whose reads carry no entry former -/

mutual
theorem ok_of_reads : ∀ (a : Bool) (t : Term), (∀ r ∈ (t.normAt a).formedReads, r.hasEntry = false) →
    EntryOk t ∧ (a = true → t.root? = none)
  | false, .name _, _ => ⟨trivial, fun h => by cases h⟩
  | true, .name x, h => by
    have := h (.entry (.name x)) (by simp [Term.normAt, Term.formedReads])
    simp [Term.hasEntry] at this
  | _, .lit .., _ => ⟨trivial, fun _ => rfl⟩
  | _, .flt .., _ => ⟨trivial, fun _ => rfl⟩
  | _, .entry t, h => by
    obtain ⟨-, hr⟩ := ok_of_reads true t h
    exact ⟨hr rfl, fun _ => hr rfl⟩
  | a, .field t _, h => ok_of_reads a t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | a, .payload t _ _, h =>
    ok_of_reads a t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | a, .deref t, h => ok_of_reads a t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | a, .measure t _, h =>
    ok_of_reads a t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | a, .index t i, h => by
    obtain ⟨h1, h2⟩ := ok_of_reads a t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    obtain ⟨h3, -⟩ :=
      ok_of_reads false i (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    exact ⟨⟨h1, h3⟩, h2⟩
  | _, .row _ _ args, h =>
    ⟨okTs_of_reads args (fun r hr => h r (by simpa [Term.normAt, Term.formedReads] using hr)),
      fun _ => rfl⟩
  | a, .add x y, h => by
    obtain ⟨h1, -⟩ := ok_of_reads a x (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    obtain ⟨h3, -⟩ := ok_of_reads a y (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    exact ⟨⟨h1, h3⟩, fun _ => rfl⟩
  | a, .sub x y, h => by
    obtain ⟨h1, -⟩ := ok_of_reads a x (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    obtain ⟨h3, -⟩ := ok_of_reads a y (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    exact ⟨⟨h1, h3⟩, fun _ => rfl⟩
  | a, .mul x y, h => by
    obtain ⟨h1, -⟩ := ok_of_reads a x (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    obtain ⟨h3, -⟩ := ok_of_reads a y (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
    exact ⟨⟨h1, h3⟩, fun _ => rfl⟩

theorem okTs_of_reads :
    ∀ ts : Terms, (∀ r ∈ (Terms.normAt ts).formedReads, r.hasEntry = false) → EntryOkTs ts
  | .nil, _ => trivial
  | .cons t r, h =>
    ⟨(ok_of_reads false t (fun x hx => h x (by simp [Terms.normAt, Terms.formedReads, hx]))).1,
      okTs_of_reads r (fun x hx => h x (by simp [Terms.normAt, Terms.formedReads, hx]))⟩
end

theorem relOk_of_reads : ∀ R : Rel, (∀ t ∈ R.reads, t.hasEntry = false) → RelOk R
  | .truth1 _ a, h => relOk_of_reads a h
  | .truth2 _ a b, h =>
    ⟨relOk_of_reads a (fun t ht => h t (by simp [Rel.reads, ht])),
      relOk_of_reads b (fun t ht => h t (by simp [Rel.reads, ht]))⟩
  | .paired a b, h =>
    ⟨(ok_of_reads false a (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1,
      (ok_of_reads false b (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1⟩
  | .cmp _ a b, h =>
    ⟨(ok_of_reads false a (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1,
      (ok_of_reads false b (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1⟩
  | .defined _ a b, h =>
    ⟨(ok_of_reads false a (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1,
      (ok_of_reads false b (fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))).1⟩
  | .isV t _ _, h =>
    (ok_of_reads false t (fun r hr => h r (by simpa [Rel.reads, Term.reads, Term.norm] using hr))).1
  | .unchanged t, h =>
    (ok_of_reads true t
      (fun r hr => h r (by simp [Rel.reads, Term.reads, Term.norm, Term.normAt, hr]))).2 rfl
  | .bare t, h =>
    (ok_of_reads false t (fun r hr => h r (by simpa [Rel.reads, Term.reads, Term.norm] using hr))).1

/-! ## Names read alike -/

theorem lookup_cons_ne {α : Type} {y v : String} {z : α} {l : List (String × α)} (h : y ≠ v) :
    List.lookup y ((v, z) :: l) = List.lookup y l := by
  have hne : (y == v) = false := by simp [h]
  simp only [List.lookup, hne]

theorem lookup_cons_eq {α : Type} {v : String} {z : α} {l : List (String × α)} :
    List.lookup v ((v, z) :: l) = some z := by
  simp [List.lookup]

/-- A name the two frames read alike, with itself as its image. -/
theorem nameRel_same {g1 g2 : RelFrame σ} {φ : String → Term} {y : String} (hφ : φ y = .name y)
    (hb : List.lookup y g1.bound = List.lookup y g2.bound) (hl : g1.lookup y = g2.lookup y)
    (he : g1.entry = g2.entry) (hn : g1.now = g2.now) (hh : g1.history = g2.history) :
    NameRel g1 g2 φ y := by
  have hc : ∀ a, constRead σ g1 a y = constRead σ g2 a y := by
    intro a
    simp only [constRead, he, hn]
  have hr : readAt σ g1 false (.name y) = readAt σ g2 false (.name y) := by
    simp only [readAt, hb, hl, hc]
  refine ⟨?_, ?_, ?_, by simp [hφ, Term.isOperand, Term.isRead]⟩
  · rw [hφ]
    simp only [typeOf, RelFrame.tyOf, hb, hl]
  · rw [hφ]
    simp only [evalVal, hb, hl, hc]
  · rw [hφ, hr, ← hh]
    exact Or.inl (strong_self _ _ (fun c ty e h _ => rel_readAt_name_flag h))

/-- A name bound by a range clause in each frame, to one integer. -/
theorem nameRel_bound {g1 g2 : RelFrame σ} {φ : String → Term} {y v : String} {z : Int}
    (hφ : φ y = .name v) (h1 : List.lookup y g1.bound = some z) (h2 : List.lookup v g2.bound = some z) :
    NameRel g1 g2 φ y := by
  refine ⟨?_, ?_, ?_, by simp [hφ, Term.isOperand, Term.isRead]⟩
  · rw [hφ]
    simp only [typeOf, RelFrame.tyOf, h1, h2]
  · rw [hφ]
    simp only [evalVal, h1, h2]
  · rw [hφ]
    simp only [readAt, h1, h2]
    try exact weak_none _ _

/-- A root that holds a value, against a read that gives that value. -/
theorem nameRel_value {g1 g2 : RelFrame σ} {φ : String → Term} {y : String} {r : RootEntry σ}
    {v : Owned} (hb : List.lookup y g1.bound = none) (hl : g1.lookup y = some r)
    (hv : r.held = .owned v) (hu : (φ y).isOperand = true)
    (hval : evalVal σ g2 (φ y) = some (Val.ofOwned v)) (hty : typeOf σ g2.tyOf (φ y) = some r.ty)
    (ints : ∀ b s z, v = .int b s z → ∀ m b' s', σ.measure r.ty m (.int b' s' z) = none) :
    NameRel g1 g2 φ y := by
  have hr1 : readAt σ g1 false (.name y) = some (.held r.root (.owned v), r.ty, false) := by
    simp only [readAt, hb, hl, hv]
  refine ⟨?_, ?_, ?_, hu⟩
  · rw [hty]
    simp only [RelFrame.tyOf, hb, hl]
  · rw [hval]
    simp only [evalVal, hb, hl, hv]
  · rw [hr1]
    by_cases hint : ∃ b s z, v = .int b s z
    · obtain ⟨b, s, z, rfl⟩ := hint
      refine Or.inr ⟨fun c ty e h => ?_, fun c ty e h => ?_⟩
      · cases h
        exact ⟨b, s, z, rfl, fun m => ints b s z rfl m b s⟩
      · obtain ⟨w, hw, hx⟩ := val_read g2 (φ y) _ c ty e hval h
        obtain ⟨b', s', hw'⟩ := rel_ofOwned_int hx.symm
        have hty' := read_type g2 (φ y) false c ty e h
        rw [hty] at hty'
        cases hty'
        exact ⟨b', s', z, by rw [hw, hw'], fun m => ints b s z rfl m b' s'⟩
    · have hother : Val.ofOwned v = .other v := by
        cases v <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hint
      have hother' := hval.trans (congrArg some hother)
      have hu' : (φ y).isRead = true := by
        cases hφ : φ y with
        | lit b s z => simp [hφ, evalVal] at hother'
        | _ => rw [hφ] at hu; exact hu
      obtain ⟨⟨c, ty, e⟩, hc⟩ := read_of_val g2 (φ y) v hu' hother'
      obtain ⟨w, hw, hx⟩ := val_read g2 (φ y) _ c ty e hval hc
      have hwv : w = v := by
        rcases ofOwned_eq hx with h | ⟨h1, -⟩
        · exact h.symm
        · exact absurd h1 hint
      have hty' := read_type g2 (φ y) false c ty e hc
      rw [hty] at hty'
      cases hty'
      rw [hc]
      exact Or.inl (strong_mk (Or.inl ⟨v, rfl, by rw [hw, hwv]⟩))

/-- A root that holds a reference, against a root that holds the same
reference with the same validity. -/
theorem nameRel_ref {g1 g2 : RelFrame σ} {φ : String → Term} {y y' : String} {r1 r2 : RootEntry σ}
    {hd : Held} (hφ : φ y = .name y') (hb1 : List.lookup y g1.bound = none)
    (hb2 : List.lookup y' g2.bound = none) (hl1 : g1.lookup y = some r1) (hl2 : g2.lookup y' = some r2)
    (hh1 : r1.held = hd) (hh2 : r2.held = hd) (hty : r1.ty = r2.ty)
    (hv : σ.refValid g1.history r1.root = σ.refValid g2.history r2.root) : NameRel g1 g2 φ y := by
  refine ⟨?_, ?_, ?_, by simp [hφ, Term.isOperand, Term.isRead]⟩
  · rw [hφ]
    simp only [typeOf, RelFrame.tyOf, hb1, hb2, hl1, hl2, hty]
  · rw [hφ]
    simp only [evalVal, hb1, hb2, hl1, hl2, hh1, hh2]
  · rw [hφ]
    simp only [readAt, hb1, hb2, hl1, hl2, hh1, hh2, hty]
    exact Or.inl (strong_mk (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl, rfl, hv⟩)))

theorem constRead_false_eq {g1 g2 : RelFrame σ} (y : String) (hn : g1.now = g2.now) :
    constRead σ g1 false y = constRead σ g2 false y := by
  cases hc : σ.constant y with
  | none => simp [constRead, hc]
  | some p =>
    obtain ⟨ty, k⟩ := p
    cases hs : (g2.now.get? ⟨.constant y, []⟩).isSome with
    | false =>
      have hs1 : (g1.now.get? ⟨.constant y, []⟩).isSome = false := by rw [hn]; exact hs
      simp [constRead, hc, hs, hs1]
    | true =>
      simp [constRead, hc, hs, hn]

/-- A constant that is no root of either frame, read at the point. -/
theorem nameRel_const {g1 g2 : RelFrame σ} {φ : String → Term} {y : String} (hφ : φ y = .name y)
    (hb1 : List.lookup y g1.bound = none) (hb2 : List.lookup y g2.bound = none)
    (hl1 : g1.lookup y = none) (hl2 : g2.lookup y = none) (hn : g1.now = g2.now) :
    NameRel g1 g2 φ y := by
  have hc := constRead_false_eq (g1 := g1) (g2 := g2) y hn
  have hr1 : readAt σ g1 false (.name y) = constRead σ g1 false y := by simp only [readAt, hb1, hl1]
  have hr2 : readAt σ g2 false (.name y) = constRead σ g2 false y := by simp only [readAt, hb2, hl2]
  refine ⟨?_, ?_, ?_, by simp [hφ, Term.isOperand, Term.isRead]⟩
  · rw [hφ]
    simp only [typeOf, RelFrame.tyOf, hb1, hb2, hl1, hl2]
  · rw [hφ]
    simp only [evalVal, hb1, hb2, hl1, hl2, hc]
  · rw [hφ, hr1, hr2, hc]
    exact Or.inl (strong_placeLike _ _ _ (fun c ty e h => Or.inl ⟨_, _, (rel_constRead_shape h).1⟩))

/-! ## Lists of names -/

theorem contains_true {U : List String} {y : String} (h : U.contains y = true) : y ∈ U := by
  first
    | exact List.contains_iff_mem.1 h
    | exact List.mem_of_elem_eq_true h
    | simpa using h

theorem contains_false {U : List String} {y : String} (h : U.contains y = false) : y ∉ U := by
  intro hy
  have h2 : U.contains y = true := by
    first
      | exact List.contains_iff_mem.2 hy
      | exact List.elem_eq_true_of_mem hy
      | simpa using hy
  rw [h] at h2
  cases h2

theorem lookup_none_of {α : Type} {y : String} :
    ∀ {l : List (String × α)}, y ∉ l.map (·.1) → List.lookup y l = none
  | [], _ => rfl
  | (k, z) :: l, h => by
    have hk : y ≠ k := fun e => h (List.mem_cons.2 (Or.inl e))
    rw [lookup_cons_ne hk]
    exact lookup_none_of (fun h' => h (List.mem_cons_of_mem _ h'))

theorem not_mem_of_lookup_none {α : Type} {y : String} :
    ∀ {l : List (String × α)}, List.lookup y l = none → y ∉ l.map (·.1)
  | [], _, hy => by simp at hy
  | (k, z) :: l, h, hy => by
    by_cases hk : y = k
    · subst hk
      rw [lookup_cons_eq] at h
      cases h
    · rw [lookup_cons_ne hk] at h
      rcases List.mem_cons.1 hy with e | hy'
      · exact hk e
      · exact not_mem_of_lookup_none h hy'

theorem mem_of_lookup {α : Type} {y : String} {u : α} :
    ∀ {l : List (String × α)}, List.lookup y l = some u → (y, u) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, z) :: l, h => by
    by_cases hk : y = k
    · subst hk
      rw [lookup_cons_eq] at h
      cases h
      exact List.mem_cons_self
    · rw [lookup_cons_ne hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem img_none {l : List (String × Term)} {y : String} (h : List.lookup y l = none) :
    img l y = .name y := by
  simp only [img, Term.substMany, h]

theorem img_some {l : List (String × Term)} {y : String} {u : Term} (h : List.lookup y l = some u) :
    img l y = u := by
  simp only [img, Term.substMany, h]

theorem fst_zip {α β : Type} : ∀ (l : List α) (r : List β), l.length = r.length → (l.zip r).map (·.1) = l
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l, _ :: r, h => by
    have h' : l.length = r.length := by simpa using h
    rw [List.zip_cons_cons, List.map_cons, fst_zip l r h']
    try rfl

theorem find?_some' {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) :
    a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem mem_zipIdx {α : Type} : ∀ (l : List α) (n : Nat) (x : α), x ∈ l → ∃ i, (x, i) ∈ l.zipIdx n
  | [], _, _, h => by simp at h
  | y :: ys, n, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · first
        | exact ⟨n, List.mem_cons.2 (Or.inl rfl)⟩
        | exact ⟨n, by simp [List.zipIdx]⟩
    · obtain ⟨i, hi⟩ := mem_zipIdx ys (n + 1) x h
      first
        | exact ⟨i, List.mem_cons.2 (Or.inr hi)⟩
        | exact ⟨i, by simp [List.zipIdx, hi]⟩

/-! ## Formation outside a postcondition

A relation formed at a place that is no postcondition has no entry former and
no `unchanged`, and each name it contains is a bound variable in scope or a
root the place admits: at a requirement a parameter or a constant, and at a
type invariant its binder or a constant. -/

theorem req_ne_post : (PlaceKind.requirement != PlaceKind.postcondition) = true := by decide

theorem inv_ne_post : (PlaceKind.typeInvariant != PlaceKind.postcondition) = true := by decide

mutual
theorem formed_term {ctx : PlaceCtx σ} {k : PlaceKind} (hk : (k != .postcondition) = true) {B : List String} :
    ∀ t : Term, termFailure σ ctx k B t = none →
      NoEntry t ∧ ∀ y ∈ Frames.occ t, (ctx.rootTy k B y).isSome = true
  | .lit .., _ => ⟨trivial, fun y hy => by simp [Frames.occ] at hy⟩
  | .flt .., _ => ⟨trivial, fun y hy => by simp [Frames.occ] at hy⟩
  | .name x, h => by
    refine ⟨trivial, fun y hy => ?_⟩
    have hx : y = x := by simpa [Frames.occ] using hy
    rw [hx]
    cases hr : (ctx.rootTy k B x).isSome with
    | true => rfl
    | false => simp [termFailure, hr] at h
  | .entry _, h => by
    exfalso
    simp [termFailure, hk] at h
  | .field t _, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term hk t h0
  | .payload t _ _, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term hk t h0
  | .deref t, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term hk t h0
  | .measure t _, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term hk t h0
  | .index t i, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      cases h1 : termFailure σ ctx k B i with
      | some e =>
        cases h2 : readRootFailure ctx k B t <;>
          simp [termFailure, h0, h1, h2, Option.orElse] at h
      | none =>
        obtain ⟨a1, b1⟩ := formed_term hk t h0
        obtain ⟨a2, b2⟩ := formed_term hk i h1
        refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
        simp only [Frames.occ, List.mem_append] at hy
        rcases hy with hy | hy
        · exact b1 y hy
        · exact b2 y hy
  | .row _ _ args, h => by
    cases h0 : termsFailure σ ctx k B args with
    | some e => simp [termFailure, h0] at h
    | none => exact formed_terms hk args h0
  | .add a b, h => by
    cases h0 : termFailure σ ctx k B a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ ctx k B b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none =>
        obtain ⟨a1, b1⟩ := formed_term hk a h0
        obtain ⟨a2, b2⟩ := formed_term hk b h1
        refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
        simp only [Frames.occ, List.mem_append] at hy
        rcases hy with hy | hy
        · exact b1 y hy
        · exact b2 y hy
  | .sub a b, h => by
    cases h0 : termFailure σ ctx k B a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ ctx k B b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none =>
        obtain ⟨a1, b1⟩ := formed_term hk a h0
        obtain ⟨a2, b2⟩ := formed_term hk b h1
        refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
        simp only [Frames.occ, List.mem_append] at hy
        rcases hy with hy | hy
        · exact b1 y hy
        · exact b2 y hy
  | .mul a b, h => by
    cases h0 : termFailure σ ctx k B a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ ctx k B b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none =>
        obtain ⟨a1, b1⟩ := formed_term hk a h0
        obtain ⟨a2, b2⟩ := formed_term hk b h1
        refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
        simp only [Frames.occ, List.mem_append] at hy
        rcases hy with hy | hy
        · exact b1 y hy
        · exact b2 y hy

theorem formed_terms {ctx : PlaceCtx σ} {k : PlaceKind} (hk : (k != .postcondition) = true) {B : List String} :
    ∀ ts : Terms, termsFailure σ ctx k B ts = none →
      NoEntryTs ts ∧ ∀ y ∈ Frames.occs ts, (ctx.rootTy k B y).isSome = true
  | .nil, _ => ⟨trivial, fun y hy => by simp [Frames.occs] at hy⟩
  | .cons t r, h => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termsFailure, h0] at h
    | none =>
      have h1 : termsFailure σ ctx k B r = none := by simpa [termsFailure, h0] using h
      obtain ⟨a1, b1⟩ := formed_term hk t h0
      obtain ⟨a2, b2⟩ := formed_terms hk r h1
      refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
      simp only [Frames.occs, List.mem_append] at hy
      rcases hy with hy | hy
      · exact b1 y hy
      · exact b2 y hy
end

theorem formed_rel {ctx : PlaceCtx σ} {k : PlaceKind} (hk : (k != .postcondition) = true) {B : List String} :
    ∀ R : Rel, relFailure σ ctx k B R = none →
      RelNoEntry R ∧ ∀ y ∈ relNames R, (ctx.rootTy k B y).isSome = true
  | .truth1 q a, h => by
    cases q with
    | bnot =>
      have h' : relFailure σ ctx k B a = none := by simpa [relFailure] using h
      exact formed_rel hk a h'
    | band => simp [relFailure] at h
    | bor => simp [relFailure] at h
    | bxor => simp [relFailure] at h
  | .truth2 q a b, h => by
    have hq : (q == .bnot) = false := by
      cases q <;> first | decide | rfl | (simp [relFailure] at h; done)
    cases ha : relFailure σ ctx k B a with
    | some e => simp [relFailure, hq, ha] at h
    | none =>
      have hb : relFailure σ ctx k B b = none := by simpa [relFailure, hq, ha] using h
      obtain ⟨a1, b1⟩ := formed_rel hk a ha
      obtain ⟨a2, b2⟩ := formed_rel hk b hb
      refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
      simp only [relNames, List.mem_append] at hy
      rcases hy with hy | hy
      · exact b1 y hy
      · exact b2 y hy
  | .paired _ _, h => by simp [relFailure] at h
  | .cmp _ a b, h => by
    cases ha : termFailure σ ctx k B a with
    | some e => simp [relFailure, ha] at h
    | none =>
      cases hb : termFailure σ ctx k B b with
      | some e => simp [relFailure, ha, hb] at h
      | none =>
        obtain ⟨a1, b1⟩ := formed_term hk a ha
        obtain ⟨a2, b2⟩ := formed_term hk b hb
        refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
        simp only [relNames, List.mem_append] at hy
        rcases hy with hy | hy
        · exact b1 y hy
        · exact b2 y hy
  | .defined q a b, h => by
    cases hq : σ.rowQuery q with
    | false => simp [relFailure, hq] at h
    | true =>
      cases ha : termFailure σ ctx k B a with
      | some e => simp [relFailure, hq, ha] at h
      | none =>
        cases hb : termFailure σ ctx k B b with
        | some e => simp [relFailure, hq, ha, hb] at h
        | none =>
          obtain ⟨a1, b1⟩ := formed_term hk a ha
          obtain ⟨a2, b2⟩ := formed_term hk b hb
          refine ⟨⟨a1, a2⟩, fun y hy => ?_⟩
          simp only [relNames, List.mem_append] at hy
          rcases hy with hy | hy
          · exact b1 y hy
          · exact b2 y hy
  | .isV t _ _, h => by
    cases ht : termFailure σ ctx k B t with
    | some e => simp [relFailure, ht] at h
    | none => exact formed_term hk t ht
  | .unchanged _, h => by
    exfalso
    simp [relFailure, hk] at h
  | .bare t, h => by
    cases t
    case row q tys args =>
      cases hq : σ.rowQuery q with
      | false => simp [relFailure, hq] at h
      | true =>
        cases h0 : termsFailure σ ctx k B args with
        | some e => simp [relFailure, hq, h0] at h
        | none => exact formed_terms hk args h0
    all_goals (exfalso; simp [relFailure] at h)

theorem stated_rel_formed {ctx : PlaceCtx σ} {k : PlaceKind} {r : Rel}
    (h : statedFailure σ ctx k (.rel r) = none) : relFailure σ ctx k [] r = none := by
  simp only [statedFailure] at h
  split at h
  · cases h
  · exact h

theorem stated_range_formed {ctx : PlaceCtx σ} {k : PlaceKind} {c : RangeClause}
    (h : statedFailure σ ctx k (.range c) = none) : rangeFailure σ ctx k [] c = none := by
  simp only [statedFailure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact h

theorem const_of_ofKind {ctx : PlaceCtx σ} {q : String × σ.Ty} {x : String}
    (hq : q ∈ ctx.ofKind .constant) (hx : q.1 = x) : (σ.constant x).isSome = true := by
  simp only [PlaceCtx.ofKind] at hq
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hq
  cases hc : σ.constant y with
  | none => simp [hc] at hy
  | some p =>
    obtain ⟨ty, k⟩ := p
    simp [hc] at hy
    subst hy
    subst hx
    simp [hc]

/-- A name a requirement's term may contain: a bound variable in scope, a
parameter, or a constant. -/
theorem rootTy_cases {ctx : PlaceCtx σ} {B : List String} {x : String}
    (h : (ctx.rootTy .requirement B x).isSome = true) :
    x ∈ B ∨ x ∈ ctx.params.map (·.1) ∨ (σ.constant x).isSome = true := by
  cases hb : B.contains x with
  | true => exact Or.inl (contains_true hb)
  | false =>
    cases h1 : (PlaceKind.requirement.row.roots.flatMap ctx.ofKind).find? (·.1 == x) with
    | some q =>
      obtain ⟨hq, hqx⟩ := find?_some' h1
      have hx : q.1 = x := by simpa using hqx
      obtain ⟨kd, hk, hqk⟩ := List.mem_flatMap.1 hq
      have hk' : kd = .parameter ∨ kd = .constant ∨ kd = .definition := by
        simpa [PlaceKind.row] using hk
      rcases hk' with rfl | rfl | rfl
      · exact Or.inr (Or.inl (List.mem_map.2 ⟨q, hqk, hx⟩))
      · exact Or.inr (Or.inr (const_of_ofKind hqk hx))
      · simp [PlaceCtx.ofKind] at hqk
    | none =>
      cases h2 : (ctx.ofKind .constant).find? (·.1 == x) with
      | some q =>
        obtain ⟨hq, hqx⟩ := find?_some' h2
        exact Or.inr (Or.inr (const_of_ofKind hq (by simpa using hqx)))
      | none =>
        exfalso
        first
          | (simp only [PlaceCtx.rootTy, hb, h1, h2, Option.map_none] at h; done)
          | (simp [PlaceCtx.rootTy, h1, h2] at h; done)
          | (unfold PlaceCtx.rootTy at h; rw [hb, h1, h2] at h; simp at h)

/-- A name a type invariant's term may contain: a bound variable in scope,
its binder, or a constant. -/
theorem rootTy_binder {ctx : PlaceCtx σ} {q0 : String × σ.Ty} (hb0 : ctx.binder = some q0) {B : List String}
    {x : String} (h : (ctx.rootTy .typeInvariant B x).isSome = true) :
    x ∈ B ∨ x = q0.1 ∨ (σ.constant x).isSome = true := by
  cases hb : B.contains x with
  | true => exact Or.inl (contains_true hb)
  | false =>
    cases h1 : (PlaceKind.typeInvariant.row.roots.flatMap ctx.ofKind).find? (·.1 == x) with
    | some q =>
      obtain ⟨hq, hqx⟩ := find?_some' h1
      have hx : q.1 = x := by simpa using hqx
      have hq' : q = q0 := by simpa [PlaceKind.row, PlaceCtx.ofKind, hb0] using hq
      exact Or.inr (Or.inl (by rw [← hx, hq']))
    | none =>
      cases h2 : (ctx.ofKind .constant).find? (·.1 == x) with
      | some q =>
        obtain ⟨hq, hqx⟩ := find?_some' h2
        exact Or.inr (Or.inr (const_of_ofKind hq (by simpa using hqx)))
      | none =>
        exfalso
        unfold PlaceCtx.rootTy at h
        rw [hb, h1, h2] at h
        simp at h

/-! ## Reads a value depends on

Where a term has a value, or a read a read so far, each read it forms in
formation's form is defined. -/

theorem definedIn_noStep (g : RelFrame σ) (u : Term) (h : u.hasStep = false) : u.definedIn σ g = true := by
  simp [Term.definedIn, h]

theorem definedIn_read (g : RelFrame σ) (u : Term) (hs : u.hasStep = true) (hm : u.endsInMeasure = false)
    (r : ReadSoFar σ) (h : readAt σ g false u = some r) : u.definedIn σ g = true := by
  simp [Term.definedIn, hs, hm, h]

theorem definedIn_measure (g : RelFrame σ) (u : Term) (m : String) (x : Val)
    (h : evalVal σ g (.measure u m) = some x) : (Term.measure u m).definedIn σ g = true := by
  simp [Term.definedIn, Term.hasStep, Term.endsInMeasure, h]

theorem readsDef_step {g : RelFrame σ} {a : Bool} {t u : Term} {r r0 : ReadSoFar σ}
    (hu : readAt σ g a u = some r) (h0 : readAt σ g a t = some r0)
    (hus : (u.normAt a).hasStep = true) (hum : (u.normAt a).endsInMeasure = false)
    (iht : ∀ r1, readAt σ g a t = some r1 → ∀ s ∈ (t.normAt a).formedReads, s.definedIn σ g = true)
    (hform : (u.normAt a).formedReads = (t.normAt a).formedReads ++ [u.normAt a]) :
    ∀ s ∈ (u.normAt a).formedReads, s.definedIn σ g = true := by
  intro s hs
  rw [hform] at hs
  rcases List.mem_append.1 hs with hs | hs
  · exact iht r0 h0 s hs
  · rw [List.mem_singleton.1 hs]
    obtain ⟨c, ty, e⟩ := r
    exact definedIn_read g (u.normAt a) hus hum _ (rel_normRead g u a c ty e hu)

/-- A sum, difference or product with a value has operands with values. -/
theorem affine_operands {g : RelFrame σ} {a b : Term} {x : Val}
    (h : evalVal σ g (.add a b) = some x ∨ evalVal σ g (.sub a b) = some x ∨
      evalVal σ g (.mul a b) = some x) :
    (∃ xa, evalVal σ g a = some xa) ∧ ∃ xb, evalVal σ g b = some xb := by
  cases hA : (evalVal σ g a).bind Val.asInt with
  | none => rcases h with h | h | h <;> simp [evalVal, hA] at h
  | some za =>
    cases hB : (evalVal σ g b).bind Val.asInt with
    | none => rcases h with h | h | h <;> simp [evalVal, hA, hB] at h
    | some zb =>
      obtain ⟨xa, ha, -⟩ := rel_bind_some hA
      obtain ⟨xb, hb, -⟩ := rel_bind_some hB
      exact ⟨⟨xa, ha⟩, ⟨xb, hb⟩⟩

theorem readsDef_index {g : RelFrame σ} {a : Bool} {t i : Term} {r : ReadSoFar σ}
    (h : readAt σ g a (.index t i) = some r)
    (iht : ∀ r1, readAt σ g a t = some r1 → ∀ s ∈ (t.normAt a).formedReads, s.definedIn σ g = true)
    (ihi : ∀ x, evalVal σ g i = some x → ∀ s ∈ (i.normAt false).formedReads, s.definedIn σ g = true) :
    ∀ s ∈ ((Term.index t i).normAt a).formedReads, s.definedIn σ g = true := by
  intro s hs
  cases hz : (evalVal σ g i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none σ g hz] at h
    cases h
  | some z =>
    have h' := h
    rw [rel_readAt_index_some σ g hz] at h'
    obtain ⟨r0, h0, -⟩ := rel_bind_some h'
    obtain ⟨x, hx, -⟩ := rel_bind_some hz
    have hform : ((Term.index t i).normAt a).formedReads =
        ((t.normAt a).formedReads ++ (i.normAt false).formedReads) ++ [(Term.index t i).normAt a] := rfl
    rw [hform] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · exact iht r0 h0 s hs
      · exact ihi x hx s hs
    · rw [List.mem_singleton.1 hs]
      obtain ⟨c, ty, e⟩ := r
      exact definedIn_read g ((Term.index t i).normAt a) rfl rfl _ (rel_normRead g (.index t i) a c ty e h)

mutual
/-- Each read a defined read forms is defined. -/
theorem readsDef_read (g : RelFrame σ) :
    ∀ (t : Term) (a : Bool) (r : ReadSoFar σ), readAt σ g a t = some r →
      ∀ s ∈ (t.normAt a).formedReads, s.definedIn σ g = true
  | .name y, a, _, _, s, hs => by
    cases a
    · have : s = .name y := by simpa [Term.normAt, Term.formedReads] using hs
      rw [this]
      exact definedIn_noStep g _ rfl
    · have : s = .entry (.name y) := by simpa [Term.normAt, Term.formedReads] using hs
      rw [this]
      exact definedIn_noStep g _ rfl
  | .entry t, _, r, h, s, hs => by
    rw [rel_readAt_entry] at h
    obtain ⟨r0, h0, -⟩ := rel_map_some h
    exact readsDef_read g t true r0 h0 s hs
  | .field t fl, a, r, h, s, hs => by
    have h' := h
    rw [rel_readAt_field] at h'
    obtain ⟨r0, h0, -⟩ := rel_bind_some h'
    exact readsDef_step h h0 rfl rfl (fun r1 h1 => readsDef_read g t a r1 h1) rfl s hs
  | .payload t v fl, a, r, h, s, hs => by
    have h' := h
    rw [rel_readAt_payload] at h'
    obtain ⟨r0, h0, -⟩ := rel_bind_some h'
    exact readsDef_step h h0 rfl rfl (fun r1 h1 => readsDef_read g t a r1 h1) rfl s hs
  | .deref t, a, r, h, s, hs => by
    have h' := h
    rw [rel_readAt_deref] at h'
    obtain ⟨r0, h0, -⟩ := rel_bind_some h'
    exact readsDef_step h h0 rfl rfl (fun r1 h1 => readsDef_read g t a r1 h1) rfl s hs
  | .index t i, a, _, h, s, hs =>
    readsDef_index h (fun r1 h1 => readsDef_read g t a r1 h1) (fun x1 h1 => readsDef_val g i x1 h1) s hs
  | .measure .., _, _, h, _, _ => by rw [rel_readAt_measure] at h; cases h
  | .lit .., _, _, h, _, _ => by rw [rel_readAt_lit] at h; cases h
  | .flt .., _, _, h, _, _ => by rw [rel_readAt_flt] at h; cases h
  | .row .., _, _, h, _, _ => by rw [rel_readAt_row] at h; cases h
  | .add .., _, _, h, _, _ => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, _, h, _, _ => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, _, h, _, _ => by rw [rel_readAt_mul] at h; cases h

/-- Each read a term with a value forms is defined. -/
theorem readsDef_val (g : RelFrame σ) :
    ∀ (t : Term) (x : Val), evalVal σ g t = some x →
      ∀ s ∈ (t.normAt false).formedReads, s.definedIn σ g = true
  | .lit .., _, _, s, hs => by simp [Term.normAt, Term.formedReads] at hs
  | .flt .., _, _, s, hs => by simp [Term.normAt, Term.formedReads] at hs
  | .name y, _, _, s, hs => by
    have : s = .name y := by simpa [Term.normAt, Term.formedReads] using hs
    rw [this]
    exact definedIn_noStep g _ rfl
  | .entry t, x, h, s, hs => readsDef_entry g t x h s hs
  | .field t fl, _, h, s, hs => by
    rw [rel_evalVal_field] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_field] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t false r1 h1) rfl s hs
  | .payload t v fl, _, h, s, hs => by
    rw [rel_evalVal_payload] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_payload] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t false r1 h1) rfl s hs
  | .deref t, _, h, s, hs => by
    rw [rel_evalVal_deref] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_deref] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t false r1 h1) rfl s hs
  | .index t i, _, h, s, hs => by
    rw [rel_evalVal_index] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    exact readsDef_index hr (fun r1 h1 => readsDef_read g t false r1 h1)
      (fun x1 h1 => readsDef_val g i x1 h1) s hs
  | .measure t m, x, h, s, hs => by
    have h' := h
    rw [rel_evalVal_measure] at h'
    cases hr : readAt σ g false t with
    | none =>
      rw [hr] at h'
      first | cases h' | simp [relMeasureOf] at h'
    | some r =>
      simp only [Term.normAt, Term.formedReads, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs
      · exact readsDef_read g t false r hr s hs
      · rw [hs]
        exact definedIn_measure g (t.normAt false) m x (rel_evalVal_norm g (.measure t m) x h)
  | .row q tys args, x, h, s, hs => by
    cases hts : tys.mapM σ.named with
    | none => simp [evalVal, hts] at h
    | some ts =>
      cases hats : typesOf σ g.tyOf args with
      | none => simp [evalVal, hts, hats] at h
      | some ats =>
        cases hv : evalVals σ g args with
        | none => simp [evalVal, hts, hats, hv] at h
        | some vs => exact readsDef_vals g args vs hv s hs
  | .add a b, _, h, s, hs => by
    obtain ⟨⟨xa, ha⟩, ⟨xb, hb⟩⟩ := affine_operands (Or.inl h)
    simp only [Term.normAt, Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact readsDef_val g a xa ha s hs
    · exact readsDef_val g b xb hb s hs
  | .sub a b, _, h, s, hs => by
    obtain ⟨⟨xa, ha⟩, ⟨xb, hb⟩⟩ := affine_operands (Or.inr (Or.inl h))
    simp only [Term.normAt, Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact readsDef_val g a xa ha s hs
    · exact readsDef_val g b xb hb s hs
  | .mul a b, _, h, s, hs => by
    obtain ⟨⟨xa, ha⟩, ⟨xb, hb⟩⟩ := affine_operands (Or.inr (Or.inr h))
    simp only [Term.normAt, Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact readsDef_val g a xa ha s hs
    · exact readsDef_val g b xb hb s hs

/-- Each read an entry former with a value forms is defined. -/
theorem readsDef_entry (g : RelFrame σ) :
    ∀ (t : Term) (x : Val), evalVal σ g (.entry t) = some x →
      ∀ s ∈ (t.normAt true).formedReads, s.definedIn σ g = true
  | .entry t, x, h, s, hs => by
    rw [rel_evalVal_entry_entry] at h
    exact readsDef_entry g t x h s hs
  | .measure t m, x, h, s, hs => by
    have h' := h
    rw [rel_evalVal_entry_measure] at h'
    cases hr : readAt σ g true t with
    | none =>
      rw [hr] at h'
      first | cases h' | simp [relMeasureOf] at h'
    | some r =>
      simp only [Term.normAt, Term.formedReads, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs
      · exact readsDef_read g t true r hr s hs
      · rw [hs]
        exact definedIn_measure g (t.normAt true) m x (rel_evalVal_entry_norm g (.measure t m) x h)
  | .name y, _, _, s, hs => by
    have : s = .entry (.name y) := by simpa [Term.normAt, Term.formedReads] using hs
    rw [this]
    exact definedIn_noStep g _ rfl
  | .field t fl, _, h, s, hs => by
    rw [rel_evalVal_entry_field] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_field] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t true r1 h1) rfl s hs
  | .payload t v fl, _, h, s, hs => by
    rw [rel_evalVal_entry_payload] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_payload] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t true r1 h1) rfl s hs
  | .deref t, _, h, s, hs => by
    rw [rel_evalVal_entry_deref] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    have hr' := hr
    rw [rel_readAt_deref] at hr'
    obtain ⟨r0, h0, -⟩ := rel_bind_some hr'
    exact readsDef_step hr h0 rfl rfl (fun r1 h1 => readsDef_read g t true r1 h1) rfl s hs
  | .index t i, _, h, s, hs => by
    rw [rel_evalVal_entry_index] at h
    obtain ⟨r, hr⟩ := relValueOf_isSome h
    exact readsDef_index hr (fun r1 h1 => readsDef_read g t true r1 h1)
      (fun x1 h1 => readsDef_val g i x1 h1) s hs
  | .lit .., _, h, _, _ => by rw [rel_evalVal_entry_lit] at h; cases h
  | .flt .., _, h, _, _ => by rw [rel_evalVal_entry_flt] at h; cases h
  | .row .., _, h, _, _ => by rw [rel_evalVal_entry_row] at h; cases h
  | .add .., _, h, _, _ => by rw [rel_evalVal_entry_add] at h; cases h
  | .sub .., _, h, _, _ => by rw [rel_evalVal_entry_sub] at h; cases h
  | .mul .., _, h, _, _ => by rw [rel_evalVal_entry_mul] at h; cases h

/-- Each read operands with values form is defined. -/
theorem readsDef_vals (g : RelFrame σ) :
    ∀ (ts : Terms) (vs : List Val), evalVals σ g ts = some vs →
      ∀ s ∈ (Terms.normAt ts).formedReads, s.definedIn σ g = true
  | .nil, _, _, s, hs => by simp [Terms.normAt, Terms.formedReads] at hs
  | .cons t r, _, h, s, hs => by
    cases ht : evalVal σ g t with
    | none => simp [evalVals, ht] at h
    | some x =>
      cases hr : evalVals σ g r with
      | none => simp [evalVals, ht, hr] at h
      | some xs =>
        simp only [Terms.normAt, Terms.formedReads, List.mem_append] at hs
        rcases hs with hs | hs
        · exact readsDef_val g t x ht s hs
        · exact readsDef_vals g r xs hr s hs
end

/-! ## Binding a name a term does not read -/

theorem tyOf_bind_ne (F : RelFrame σ) {w v : String} (z : Int) (h : w ≠ v) :
    (F.bind v z).tyOf w = F.tyOf w := by
  unfold RelFrame.tyOf
  rw [show List.lookup w (F.bind v z).bound = List.lookup w F.bound from lookup_cons_ne h]
  try rfl

/-! ## Names read alike, with images that a relation's reads depend on -/

/-- A name the first frame reads as the second frame reads its image, whose
image is a name or has a value: each read the image forms is then defined. -/
structure ArgRel (g1 g2 : RelFrame σ) (φ : String → Term) (y : String) : Prop where
  name : NameRel g1 g2 φ y
  img : (∃ w, φ y = .name w) ∨ (evalVal σ g2 (φ y)).isSome = true

theorem argRel_congr {F1 F2 : RelFrame σ} {φ ψ : String → Term} {y : String} (he : φ y = ψ y)
    (h : ArgRel F1 F2 φ y) : ArgRel F1 F2 ψ y := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← he]; exact h1
  · rw [← he]; exact h2
  · rw [← he]; exact h3
  · rw [← he]; exact h4
  · rw [← he]; exact h5

/-- Binding a bound variable in each frame, under a name neither the name nor
its image contains, keeps them read alike. -/
theorem argRel_bind {F1 F2 : RelFrame σ} {φ : String → Term} {y x v : String} (z : Int)
    (h : ArgRel F1 F2 φ y) (hyx : y ≠ x) (hv : v ∉ Frames.occ (φ y)) :
    ArgRel (F1.bind x z) (F2.bind v z) φ y := by
  obtain ⟨⟨hty, hval, hread, operand⟩, himg⟩ := h
  have hne : ∀ w ∈ Frames.occ (φ y), w ≠ v := fun w hw e => hv (by rw [← e]; exact hw)
  have R1 : ∀ a, readAt σ (F1.bind x z) a (.name y) = readAt σ F1 a (.name y) := fun a =>
    Frames.readAt_bind F1 x z (.name y) a (fun hx => hyx (Eq.symm (by simpa [Frames.occ] using hx)))
  have R2 : ∀ a, readAt σ (F2.bind v z) a (φ y) = readAt σ F2 a (φ y) := fun a =>
    Frames.readAt_bind F2 v z (φ y) a hv
  have E1 : evalVal σ (F1.bind x z) (.name y) = evalVal σ F1 (.name y) :=
    Frames.evalVal_agree (F1.bind x z) F1.bound (.name y) (fun w hw => by
      have hw' : w = y := by simpa [Frames.occ] using hw
      rw [hw']
      exact lookup_cons_ne hyx)
  have E2 : evalVal σ (F2.bind v z) (φ y) = evalVal σ F2 (φ y) :=
    Frames.evalVal_agree (F2.bind v z) F2.bound (φ y) (fun w hw => lookup_cons_ne (hne w hw))
  refine ⟨⟨?_, ?_, ?_, operand⟩, ?_⟩
  · rw [tyOf_bind_ne F1 z hyx, hty]
    exact (typeOf_congr (φ y) (fun w hw => tyOf_bind_ne F2 z (hne w hw))).symm
  · rw [E1, hval, E2]
  · rw [R1 false, R2 false]
    exact hread
  · rcases himg with hn | hs
    · exact Or.inl hn
    · exact Or.inr (by rw [E2]; exact hs)

/-- A parameter, against the argument the call passes for it, and a
constant, against itself. -/
theorem base_argRel {c : Contract} {args : List Term} {caller callee : RelFrame σ}
    (ints : IntRootsUnmeasured callee) (hargs : ArgsBind σ caller callee c.params args) {y : String}
    (hy : y ∈ c.params ∨ (σ.constant y).isSome = true) :
    ArgRel callee caller (img (c.params.zip args)) y := by
  obtain ⟨hlen, hcb, hrb, hnow, -, -, hconst, hpa⟩ := hargs
  have hb1 : List.lookup y callee.bound = none := by simp [hcb]
  cases hl : List.lookup y (c.params.zip args) with
  | some u =>
    have himg : img (c.params.zip args) y = u := img_some hl
    obtain ⟨hu, e, he, hty, hval | ⟨hd, y', r, rfl, hr, hrp, hep, -, hv⟩⟩ := hpa y u (mem_of_lookup hl)
    · obtain ⟨v, hev, hvv⟩ := hval
      refine ⟨nameRel_value hb1 he hev (by rw [himg]; exact hu) (by rw [himg]; exact hvv)
        (by rw [himg]; exact hty) fun b s z hz => ints y e b s z he (by rw [hev, hz]), Or.inr ?_⟩
      simp [himg, hvv]
    · have hb2 : List.lookup y' caller.bound = none := by simp [hrb]
      have hty' : e.ty = r.ty := by
        have h1 : caller.tyOf y' = some r.ty := by simp [RelFrame.tyOf, hb2, hr]
        have h3 : caller.tyOf y' = some e.ty := hty
        rw [h1] at h3
        exact (Option.some.inj h3).symm
      exact ⟨nameRel_ref himg hb1 hb2 he hr hep hrp hty' hv.symm, Or.inl ⟨y', himg⟩⟩
  | none =>
    have hnot : y ∉ c.params := by
      have := not_mem_of_lookup_none hl
      rwa [fst_zip c.params args hlen] at this
    have hc : (σ.constant y).isSome = true := by
      rcases hy with hy | hy
      · exact absurd hy hnot
      · exact hy
    obtain ⟨hl1, hl2⟩ := hconst y hc
    have himg : img (c.params.zip args) y = .name y := img_none hl
    have hb2 : List.lookup y caller.bound = none := by simp [hrb]
    exact ⟨nameRel_const himg hb1 hb2 hl1 hl2 hnow, Or.inl ⟨y, himg⟩⟩

/-! ## A conclusion's reads, defined in the caller where defined in the callee -/

/-- A read with a step, defined in the first frame, whose image in the second
has the same value and is defined where it is: its image, in formation's
form, is defined. -/
theorem step_transfer {F1 F2 : RelFrame σ} (φ : String → Term) :
    ∀ s : Term, isStep s = true → s.definedIn σ F1 = true →
      evalVal σ F1 s = evalVal σ F2 (mapT φ s) →
      (readAt σ F1 false s).isSome = (readAt σ F2 false (mapT φ s)).isSome →
      ((mapT φ s).normAt false).definedIn σ F2 = true
  | .measure s0 m, _, hd, hv, _ => by
    have hd' : (evalVal σ F1 (.measure s0 m)).isSome = true := by
      simpa [Term.definedIn, Term.hasStep, Term.endsInMeasure] using hd
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd'
    rw [hv] at hx
    exact definedIn_measure F2 ((mapT φ s0).normAt false) m x (rel_evalVal_norm F2 (mapT φ (.measure s0 m)) x hx)
  | .field s0 fl, _, hd, _, hr => by
    have hd' : (readAt σ F1 false (.field s0 fl)).isSome = true := by
      simpa [Term.definedIn, Term.hasStep, Term.endsInMeasure] using hd
    rw [hr] at hd'
    obtain ⟨⟨c, ty, e⟩, hx⟩ := Option.isSome_iff_exists.1 hd'
    exact definedIn_read F2 ((mapT φ (.field s0 fl)).normAt false) rfl rfl _
      (rel_normRead F2 (mapT φ (.field s0 fl)) false c ty e hx)
  | .payload s0 v fl, _, hd, _, hr => by
    have hd' : (readAt σ F1 false (.payload s0 v fl)).isSome = true := by
      simpa [Term.definedIn, Term.hasStep, Term.endsInMeasure] using hd
    rw [hr] at hd'
    obtain ⟨⟨c, ty, e⟩, hx⟩ := Option.isSome_iff_exists.1 hd'
    exact definedIn_read F2 ((mapT φ (.payload s0 v fl)).normAt false) rfl rfl _
      (rel_normRead F2 (mapT φ (.payload s0 v fl)) false c ty e hx)
  | .deref s0, _, hd, _, hr => by
    have hd' : (readAt σ F1 false (.deref s0)).isSome = true := by
      simpa [Term.definedIn, Term.hasStep, Term.endsInMeasure] using hd
    rw [hr] at hd'
    obtain ⟨⟨c, ty, e⟩, hx⟩ := Option.isSome_iff_exists.1 hd'
    exact definedIn_read F2 ((mapT φ (.deref s0)).normAt false) rfl rfl _
      (rel_normRead F2 (mapT φ (.deref s0)) false c ty e hx)
  | .index s0 i, _, hd, _, hr => by
    have hd' : (readAt σ F1 false (.index s0 i)).isSome = true := by
      simpa [Term.definedIn, Term.hasStep, Term.endsInMeasure] using hd
    rw [hr] at hd'
    obtain ⟨⟨c, ty, e⟩, hx⟩ := Option.isSome_iff_exists.1 hd'
    exact definedIn_read F2 ((mapT φ (.index s0 i)).normAt false) rfl rfl _
      (rel_normRead F2 (mapT φ (.index s0 i)) false c ty e hx)
  | .lit .., h, _, _, _ => by simp [isStep] at h
  | .flt .., h, _, _, _ => by simp [isStep] at h
  | .name _, h, _, _, _ => by simp [isStep] at h
  | .entry _, h, _, _, _ => by simp [isStep] at h
  | .row .., h, _, _, _ => by simp [isStep] at h
  | .add .., h, _, _, _ => by simp [isStep] at h
  | .sub .., h, _, _, _ => by simp [isStep] at h
  | .mul .., h, _, _, _ => by simp [isStep] at h

/-- Each read the image of a term with no entry former forms is defined in
the second frame where each read the term forms is defined in the first. -/
theorem defined_transfer {F1 F2 : RelFrame σ} {φ : String → Term}
    (hnow : F1.now = F2.now) (t : Term) (hne : NoEntry t) (hN : ∀ y ∈ Frames.occ t, ArgRel F1 F2 φ y)
    (hd : ∀ s ∈ t.reads, s.definedIn σ F1 = true) :
    ∀ t' ∈ (mapT φ t).reads, t'.definedIn σ F2 = true := by
  intro t' ht'
  have h1 : (mapT φ t).reads = (mapT (fun y => (φ y).normAt false) t).formedReads := by
    unfold Term.reads Term.norm
    rw [norm_map φ t hne]
  rw [h1] at ht'
  rcases reads_map (fun y => (φ y).normAt false) t hne t' ht' with ⟨s, hs, hst, rfl⟩ | ⟨y, hy, hr⟩
  · obtain ⟨hsne, -, hsn⟩ := formed_sub t hne s hs
    have hsr : s ∈ t.reads := by
      unfold Term.reads Term.norm
      rw [normAt_noEntry t hne]
      exact hs
    obtain ⟨hv, -, hstrong⟩ :=
      sim hnow s (entryOk_of_noEntry s hsne) (fun y hy => (hN y (hsn y hy)).name)
    rw [← norm_map φ s hsne]
    exact step_transfer φ s hst (hd s hsr) hv (strong_isSome (hstrong hst))
  · have hr' : t' ∈ ((φ y).normAt false).formedReads := hr
    rcases (hN y hy).img with ⟨w, hw⟩ | hval
    · rw [hw] at hr'
      have : t' = .name w := by simpa [Term.normAt, Term.formedReads] using hr'
      rw [this]
      exact definedIn_noStep F2 _ rfl
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hval
      exact readsDef_val F2 (φ y) x hx t' hr'

theorem defined_transferR {F1 F2 : RelFrame σ} {φ : String → Term}
    (hnow : F1.now = F2.now) :
    ∀ R : Rel, RelNoEntry R → (∀ y ∈ relNames R, ArgRel F1 F2 φ y) →
      (∀ s ∈ R.reads, s.definedIn σ F1 = true) → ∀ t' ∈ (mapR φ R).reads, t'.definedIn σ F2 = true
  | .truth1 _ a, hne, hN, hd, t', ht => defined_transferR hnow a hne hN hd t' ht
  | .truth2 _ a b, hne, hN, hd, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_transferR hnow a hne.1 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
    · exact defined_transferR hnow b hne.2 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
  | .paired a b, hne, hN, hd, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_transfer hnow a hne.1 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
    · exact defined_transfer hnow b hne.2 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
  | .cmp _ a b, hne, hN, hd, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_transfer hnow a hne.1 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
    · exact defined_transfer hnow b hne.2 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
  | .defined _ a b, hne, hN, hd, t', ht => by
    simp only [mapR, Rel.reads, List.mem_append] at ht
    rcases ht with ht | ht
    · exact defined_transfer hnow a hne.1 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
    · exact defined_transfer hnow b hne.2 (fun y hy => hN y (by simp [relNames, hy]))
        (fun s hs => hd s (by simp [Rel.reads, hs])) t' ht
  | .isV t _ _, hne, hN, hd, t', ht => defined_transfer hnow t hne hN hd t' ht
  | .unchanged _, hne, _, _, _, _ => hne.elim
  | .bare t, hne, hN, hd, t', ht => defined_transfer hnow t hne hN hd t' ht

/-! ## Fresh names -/

theorem go_succ (U : List String) (n : Nat) (y : String) :
    freshName.go U (n + 1) y = if U.contains y = true then freshName.go U n (y ++ "'") else y := by
  first
    | rfl
    | simp only [freshName.go]
    | (unfold freshName.go; rfl)

theorem go_lengths (U : List String) : ∀ (n : Nat) (y : String), freshName.go U n y ∈ U →
    ∀ k, k ≤ n → y.length + k ∈ U.map String.length
  | 0, y, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    have h' : y ∈ U := h
    exact List.mem_map.2 ⟨y, h', by simp⟩
  | n + 1, y, h, k, hk => by
    rw [go_succ] at h
    cases hc : U.contains y with
    | false =>
      exfalso
      have hne : ¬(false = true) := by decide
      rw [hc, ite_eq_right hne] at h
      exact contains_false hc h
    | true =>
      have ht : (true = true) := rfl
      rw [hc, ite_eq_left ht] at h
      cases k with
      | zero => exact List.mem_map.2 ⟨y, contains_true hc, by simp⟩
      | succ k =>
        have ih := go_lengths U n (y ++ "'") h k (by omega)
        have hq : ("'" : String).length = 1 := by
          first
            | (show ("'" : String).toList.length = 1; simp)
            | (rw [← String.length_toList]; simp)
            | decide
            | rfl
        have hl : (y ++ "'").length = y.length + 1 := by
          rw [String.length_append, hq]
        rw [hl] at ih
        have e : y.length + (k + 1) = y.length + 1 + k := by omega
        rw [e]
        exact ih

theorem count_le : ∀ (n a : Nat) (L : List Nat), (∀ k, k < n → a + k ∈ L) → n ≤ L.length
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, a, L, h => by
    have hm : a + n ∈ L := h n (by omega)
    have h' : ∀ k, k < n → a + k ∈ L.erase (a + n) := by
      intro k hk
      exact (List.mem_erase_of_ne (by omega)).2 (h k (by omega))
    have ih := count_le n a (L.erase (a + n)) h'
    rw [List.length_erase_of_mem hm] at ih
    have hpos := List.length_pos_of_mem hm
    omega

/-- The name `freshName` gives is not in its list: it tries more names than
the list holds, of distinct lengths. -/
theorem freshName_not_mem (U : List String) (x : String) : freshName U x ∉ U := by
  intro h
  have h' : freshName.go U (U.length + 1) x ∈ U := h
  have hl := go_lengths U (U.length + 1) x h'
  have hc := count_le (U.length + 2) x.length (U.map String.length) (fun k hk => hl k (by omega))
  rw [List.length_map] at hc
  omega

/-! ## Renaming a range clause's bound variables -/

/-- The image of a name under a substitution reads only the substitution's
names and the name itself. -/
def avoidOf (m : List (String × Term)) : List String := m.map (·.1) ++ m.flatMap fun (_, u) => u.names

/-- The names a range clause's renaming avoids. -/
def usedOf (avoid : List String) (c : RangeClause) : List String :=
  avoid ++ c.binders.flatMap (fun b => b.var :: (b.lo.names ++ b.hi.names)) ++
    c.guards.flatMap Rel.names ++ c.concl.flatMap Rel.names

/-- A binder with its ranges substituted. -/
def substB (m : List (String × Term)) (b : Binder) : Binder :=
  { b with lo := b.lo.substMany m, hi := b.hi.substMany m }

/-- The name a binder takes. -/
def rv (avoid used : List String) (b : Binder) : String :=
  if avoid.contains b.var then freshName used b.var else b.var

/-- The renaming after a binder `x` takes the name `v`. -/
def rren (ren : List (String × Term)) (x v : String) : List (String × Term) :=
  if v == x then ren.filter (·.1 != x) else (x, Term.name v) :: ren.filter (·.1 != x)

theorem renameBinders_cons (avoid : List String) (ren : List (String × Term)) (used : List String)
    (b : Binder) (bs : List Binder) :
    renameBinders avoid ren used (b :: bs) =
      ({ var := rv avoid used b, lo := b.lo.substMany ren, hi := b.hi.substMany ren } ::
          (renameBinders avoid (rren ren b.var (rv avoid used b)) (rv avoid used b :: used) bs).1,
        (renameBinders avoid (rren ren b.var (rv avoid used b)) (rv avoid used b :: used) bs).2) := by
  first
    | rfl
    | (simp only [renameBinders, rv, rren]; split; rename_i bs' ren'' heq; rw [heq])

theorem renameApart_eq (avoid : List String) (c : RangeClause) :
    c.renameApart avoid =
      { c with binders := (renameBinders avoid [] (usedOf avoid c) c.binders).1,
               guards := c.guards.map (·.substMany (renameBinders avoid [] (usedOf avoid c) c.binders).2),
               concl := c.concl.map (·.substMany (renameBinders avoid [] (usedOf avoid c) c.binders).2) } := by
  first
    | rfl
    | (simp only [RangeClause.renameApart, usedOf]; split; rename_i bs ren heq; rw [heq])

/-- The clause a call's substitution makes of a requirement's range clause. -/
def callerClause (m : List (String × Term)) (c : RangeClause) : RangeClause :=
  { c.renameApart (avoidOf m) with
    binders := (c.renameApart (avoidOf m)).binders.map (substB m),
    guards := (c.renameApart (avoidOf m)).guards.map (·.substMany m),
    concl := (c.renameApart (avoidOf m)).concl.map (·.substMany m) }

theorem callerClause_binders (m : List (String × Term)) (c : RangeClause) :
    (callerClause m c).binders =
      (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).1.map (substB m) := by
  show (c.renameApart (avoidOf m)).binders.map (substB m) = _
  rw [renameApart_eq]
  try rfl

theorem map_substR (m ren : List (String × Term)) (l : List Rel) :
    (l.map (·.substMany ren)).map (·.substMany m) = l.map (mapR (comp m ren)) := by
  rw [List.map_map]
  congr 1
  funext g
  exact substR_substR m ren g

theorem callerClause_guards (m : List (String × Term)) (c : RangeClause) :
    (callerClause m c).guards =
      c.guards.map (mapR (comp m (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).2)) := by
  show (c.renameApart (avoidOf m)).guards.map (·.substMany m) = _
  rw [renameApart_eq]
  exact map_substR m _ c.guards

theorem callerClause_concl (m : List (String × Term)) (c : RangeClause) :
    (callerClause m c).concl =
      c.concl.map (mapR (comp m (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).2)) := by
  show (c.renameApart (avoidOf m)).concl.map (·.substMany m) = _
  rw [renameApart_eq]
  exact map_substR m _ c.concl

theorem used_avoid {avoid : List String} {c : RangeClause} {w : String} (hw : w ∈ avoid) :
    w ∈ usedOf avoid c := by
  unfold usedOf
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hw)))))

theorem used_var {avoid : List String} {c : RangeClause} {b : Binder} (hb : b ∈ c.binders) :
    b.var ∈ usedOf avoid c := by
  unfold usedOf
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨b, hb, List.mem_cons_self⟩))))))

theorem used_lo {avoid : List String} {c : RangeClause} {b : Binder} {y : String} (hb : b ∈ c.binders)
    (hy : y ∈ Frames.occ b.lo) : y ∈ usedOf avoid c := by
  unfold usedOf
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨b, hb, List.mem_cons_of_mem _
      (List.mem_append.2 (Or.inl (Frames.occ_names hy)))⟩))))))

theorem used_hi {avoid : List String} {c : RangeClause} {b : Binder} {y : String} (hb : b ∈ c.binders)
    (hy : y ∈ Frames.occ b.hi) : y ∈ usedOf avoid c := by
  unfold usedOf
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨b, hb, List.mem_cons_of_mem _
      (List.mem_append.2 (Or.inr (Frames.occ_names hy)))⟩))))))

theorem used_guard {avoid : List String} {c : RangeClause} {g : Rel} {y : String}
    (hg : g ∈ c.guards ++ c.concl) (hy : y ∈ relNames g) : y ∈ usedOf avoid c := by
  have hn := relNames_names g y hy
  unfold usedOf
  rcases List.mem_append.1 hg with hg | hg
  · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨g, hg, hn⟩))))
  · exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨g, hg, hn⟩))

theorem lookup_filter_ne {α : Type} {y x : String} (h : y ≠ x) :
    ∀ l : List (String × α), List.lookup y (l.filter (·.1 != x)) = List.lookup y l
  | [] => rfl
  | (k, z) :: l => by
    by_cases hk : k = x
    · have hf : ((k, z) :: l).filter (·.1 != x) = l.filter (·.1 != x) := by
        simp [hk]
      have hyk : y ≠ k := by rw [hk]; exact h
      rw [hf, lookup_filter_ne h l, lookup_cons_ne hyk]
    · have hf : ((k, z) :: l).filter (·.1 != x) = (k, z) :: l.filter (·.1 != x) := by
        simp [hk]
      rw [hf]
      by_cases hyk : y = k
      · rw [hyk, lookup_cons_eq, lookup_cons_eq]
      · rw [lookup_cons_ne hyk, lookup_cons_ne hyk, lookup_filter_ne h l]

theorem lookup_filter_self {α : Type} (x : String) :
    ∀ l : List (String × α), List.lookup x (l.filter (·.1 != x)) = none
  | [] => rfl
  | (k, z) :: l => by
    by_cases hk : k = x
    · have hf : ((k, z) :: l).filter (·.1 != x) = l.filter (·.1 != x) := by
        simp [hk]
      rw [hf]
      exact lookup_filter_self x l
    · have hf : ((k, z) :: l).filter (·.1 != x) = (k, z) :: l.filter (·.1 != x) := by
        simp [hk]
      rw [hf, lookup_cons_ne (Ne.symm hk)]
      exact lookup_filter_self x l

theorem img_rren_ne (ren : List (String × Term)) {x v y : String} (h : y ≠ x) :
    img (rren ren x v) y = img ren y := by
  have hl : List.lookup y (rren ren x v) = List.lookup y ren := by
    unfold rren
    split
    · exact lookup_filter_ne h ren
    · rw [lookup_cons_ne h]
      exact lookup_filter_ne h ren
  simp only [img, Term.substMany, hl]

theorem img_rren_self (ren : List (String × Term)) (x v : String) : img (rren ren x v) x = .name v := by
  by_cases hvx : v = x
  · have hl : List.lookup x (rren ren x v) = none := by
      have hc : (v == x) = true := by simp [hvx]
      unfold rren
      rw [ite_eq_left hc]
      exact lookup_filter_self x ren
    rw [img_none hl, hvx]
  · have hl : List.lookup x (rren ren x v) = some (.name v) := by
      have hc : ¬(v == x) = true := by simpa using hvx
      unfold rren
      rw [ite_eq_right hc]
      exact lookup_cons_eq
    exact img_some hl

theorem comp_rren_ne (m ren : List (String × Term)) {x v y : String} (h : y ≠ x) :
    comp m (rren ren x v) y = comp m ren y := by
  simp only [comp, img_rren_ne ren h]

theorem comp_rren_self (m ren : List (String × Term)) (x v : String) (hv : v ∉ m.map (·.1)) :
    comp m (rren ren x v) x = .name v := by
  simp only [comp, img_rren_self]
  exact img_none (lookup_none_of hv)

theorem img_names (m : List (String × Term)) (y w : String) (h : w ∈ Frames.occ (img m y)) :
    w ∈ avoidOf m ∨ w = y := by
  cases hl : List.lookup y m with
  | some u =>
    rw [img_some hl] at h
    exact Or.inl (List.mem_append.2 (Or.inr
      (List.mem_flatMap.2 ⟨(y, u), mem_of_lookup hl, Frames.occ_names h⟩)))
  | none =>
    rw [img_none hl] at h
    exact Or.inr (by simpa [Frames.occ] using h)

theorem evalInt_of_val {F1 F2 : RelFrame σ} {t t' : Term} (h : evalVal σ F1 t = evalVal σ F2 t') :
    evalInt σ F1 t = evalInt σ F2 t' := by
  unfold evalInt
  rw [h]

/-! ## A range clause, binder by binder

The first frame binds each bound variable under its own name, and the second
under the name the renaming gives it; each name the rest of the clause may
read, in scope, is read alike, its image under the renaming and the
substitution. One induction over the binders carries this (`walk_of`), for
the relation `A` of read names and the direction `D` between the clauses a
use needs: a call reads the caller's clause and concludes the callee's
(`walk`), and an exit reads a route's and concludes the return's
(`holds_subst`). -/

/-- Each name a binder's range reads is a binder's before it or one `Ok`
admits, and each range `TOk` admits. -/
def BoundsIn (Ok : String → Prop) (TOk : Term → Prop) : List String → List Binder → Prop
  | _, [] => True
  | S, b :: bs =>
    ((TOk b.lo ∧ ∀ y ∈ Frames.occ b.lo, y ∈ S ∨ Ok y) ∧ (TOk b.hi ∧ ∀ y ∈ Frames.occ b.hi, y ∈ S ∨ Ok y)) ∧
      BoundsIn Ok TOk (b.var :: S) bs

theorem walk_of {A : RelFrame σ → RelFrame σ → (String → Term) → String → Prop}
    {Fr : RelFrame σ → RelFrame σ → Prop} {Ok : String → Prop} {TOk : Term → Prop} {D : Prop → Prop → Prop}
    (hFr : ∀ (F1 F2 : RelFrame σ) (x v : String) (z : Int), Fr F1 F2 → Fr (F1.bind x z) (F2.bind v z))
    (hbound : ∀ (F1 F2 : RelFrame σ) (φ : String → Term) (x v : String) (z : Int), φ x = .name v →
      A (F1.bind x z) (F2.bind v z) φ x)
    (hbind : ∀ (F1 F2 : RelFrame σ) (φ : String → Term) (y x v : String) (z : Int), A F1 F2 φ y → y ≠ x →
      v ∉ Frames.occ (φ y) → A (F1.bind x z) (F2.bind v z) φ y)
    (hcongr : ∀ (F1 F2 : RelFrame σ) (φ ψ : String → Term) (y : String), φ y = ψ y → A F1 F2 φ y → A F1 F2 ψ y)
    (hval : ∀ (F1 F2 : RelFrame σ) (φ : String → Term) (t : Term), Fr F1 F2 → TOk t →
      (∀ y ∈ Frames.occ t, A F1 F2 φ y) → evalVal σ F1 t = evalVal σ F2 (mapT φ t))
    (hD : ∀ (o1 o2 : Option Int) (P Q : Int → Prop), (∀ z, D (P z) (Q z)) →
      D (∃ lo hi, o1 = some lo ∧ o2 = some hi ∧ ∀ z, lo ≤ z → z < hi → P z)
        (∃ lo hi, o1 = some lo ∧ o2 = some hi ∧ ∀ z, lo ≤ z → z < hi → Q z))
    (m : List (String × Term)) (c c2 : RangeClause) (renF : List (String × Term))
    (hleaf : ∀ F1 F2 : RelFrame σ, Fr F1 F2 →
      (∀ y ∈ usedOf (avoidOf m) c, (y ∈ c.binders.map (·.var) ∨ Ok y) → A F1 F2 (comp m renF) y) →
      D (∀ r ∈ c.concl, concludes σ F1 c.guards r) (∀ r ∈ c2.concl, concludes σ F2 c2.guards r)) :
    ∀ (bs : List Binder) (ren : List (String × Term)) (used inScope : List String) (F1 F2 : RelFrame σ),
      BoundsIn Ok TOk inScope bs →
      (∀ b ∈ bs, b ∈ c.binders) →
      (∀ y ∈ c.binders.map (·.var), y ∈ inScope ∨ y ∈ bs.map (·.var)) →
      (∀ w ∈ usedOf (avoidOf m) c, w ∈ used) →
      (∀ y w, w ∈ Frames.occ (comp m ren y) →
        w ∈ avoidOf m ∨ w = y ∨ (w ∈ used ∧ w ∉ usedOf (avoidOf m) c)) →
      (∀ y ∈ usedOf (avoidOf m) c, (y ∈ inScope ∨ Ok y) → A F1 F2 (comp m ren) y) →
      Fr F1 F2 →
      (renameBinders (avoidOf m) ren used bs).2 = renF →
      D (holdsFrom σ c F1 bs) (holdsFrom σ c2 F2 ((renameBinders (avoidOf m) ren used bs).1.map (substB m))) := by
  intro bs
  induction bs with
  | nil =>
    intro ren used inScope F1 F2 _ _ hscope _ _ hA hF hfin
    have hren : ren = renF := hfin
    rw [hren] at hA
    exact hleaf F1 F2 hF (fun y hy hcl => hA y hy (hcl.imp (fun h => (hscope y h).resolve_right (by simp)) id))
  | cons b bs ih =>
    intro ren used inScope F1 F2 hr hsub hscope hused hJ hA hF hfin
    obtain ⟨⟨⟨hTlo, hNlo⟩, hThi, hNhi⟩, hr'⟩ := hr
    have hbmem : b ∈ c.binders := hsub b List.mem_cons_self
    have hxu0 : b.var ∈ usedOf (avoidOf m) c := used_var hbmem
    have hav : ∀ w ∈ avoidOf m, w ∈ used := fun w hw => hused w (used_avoid hw)
    -- The name the binder takes in the second clause.
    have hvfacts : rv (avoidOf m) used b ∉ avoidOf m ∧
        (rv (avoidOf m) used b = b.var ∨ rv (avoidOf m) used b ∉ used) := by
      by_cases hc : (avoidOf m).contains b.var = true
      · rw [show rv (avoidOf m) used b = freshName used b.var from ite_eq_left hc]
        have hf := freshName_not_mem used b.var
        exact ⟨fun h => hf (hav _ h), Or.inr hf⟩
      · rw [show rv (avoidOf m) used b = b.var from ite_eq_right hc]
        have hc' : (avoidOf m).contains b.var = false := by
          cases h : (avoidOf m).contains b.var with
          | false => rfl
          | true => exact absurd h hc
        exact ⟨contains_false hc', Or.inl rfl⟩
    obtain ⟨hvA, hvB⟩ := hvfacts
    have hvkeys : rv (avoidOf m) used b ∉ m.map (·.1) := fun h => hvA (List.mem_append.2 (Or.inl h))
    have hfresh : ∀ y ∈ usedOf (avoidOf m) c, y ≠ b.var →
        rv (avoidOf m) used b ∉ Frames.occ (comp m ren y) := by
      intro y hy hyx hw
      rcases hJ y _ hw with h | h | ⟨h1, h2⟩
      · exact hvA h
      · rcases hvB with h' | h'
        · exact hyx (h.symm.trans h')
        · exact h' (by rw [h]; exact hused y hy)
      · rcases hvB with h' | h'
        · exact h2 (by rw [h']; exact hxu0)
        · exact h' h1
    have hfin' : (renameBinders (avoidOf m) (rren ren b.var (rv (avoidOf m) used b))
        (rv (avoidOf m) used b :: used) bs).2 = renF := by
      rw [renameBinders_cons] at hfin
      exact hfin
    have hlo : evalInt σ F1 b.lo = evalInt σ F2 ((b.lo.substMany ren).substMany m) := by
      rw [subst_subst]
      exact evalInt_of_val (hval F1 F2 _ b.lo hF hTlo (fun y hy => hA y (used_lo hbmem hy) (hNlo y hy)))
    have hhi : evalInt σ F1 b.hi = evalInt σ F2 ((b.hi.substMany ren).substMany m) := by
      rw [subst_subst]
      exact evalInt_of_val (hval F1 F2 _ b.hi hF hThi (fun y hy => hA y (used_hi hbmem hy) (hNhi y hy)))
    have hscope' : ∀ y ∈ c.binders.map (·.var), y ∈ b.var :: inScope ∨ y ∈ bs.map (·.var) := by
      intro y hy
      rcases hscope y hy with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inl (List.mem_cons.2 (Or.inl h))
        · exact Or.inr h
    have hused' : ∀ w ∈ usedOf (avoidOf m) c, w ∈ rv (avoidOf m) used b :: used :=
      fun w hw => List.mem_cons_of_mem _ (hused w hw)
    have hJ' : ∀ y w, w ∈ Frames.occ (comp m (rren ren b.var (rv (avoidOf m) used b)) y) →
        w ∈ avoidOf m ∨ w = y ∨
          (w ∈ rv (avoidOf m) used b :: used ∧ w ∉ usedOf (avoidOf m) c) := by
      intro y w hw
      by_cases hyx : y = b.var
      · rw [hyx, comp_rren_self m ren b.var _ hvkeys] at hw
        have hw' : w = rv (avoidOf m) used b := by simpa [Frames.occ] using hw
        rcases hvB with h' | h'
        · exact Or.inr (Or.inl (by rw [hw', h', hyx]))
        · exact Or.inr (Or.inr ⟨List.mem_cons.2 (Or.inl hw'),
            fun h0 => h' (by rw [← hw']; exact hused w h0)⟩)
      · rw [comp_rren_ne m ren hyx] at hw
        rcases hJ y w hw with h | h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩)
    have hA' : ∀ z : Int, ∀ y ∈ usedOf (avoidOf m) c, (y ∈ b.var :: inScope ∨ Ok y) →
        A (F1.bind b.var z) (F2.bind (rv (avoidOf m) used b) z)
          (comp m (rren ren b.var (rv (avoidOf m) used b))) y := by
      intro z y hy0 hcl
      by_cases hyx : y = b.var
      · rw [hyx]
        exact hbound F1 F2 _ b.var _ z (comp_rren_self m ren b.var (rv (avoidOf m) used b) hvkeys)
      · have hcl' : y ∈ inScope ∨ Ok y := by
          rcases hcl with h | h
          · rcases List.mem_cons.1 h with h | h
            · exact absurd h hyx
            · exact Or.inl h
          · exact Or.inr h
        exact hcongr _ _ (comp m ren) _ y (comp_rren_ne m ren hyx).symm
          (hbind F1 F2 _ y b.var _ z (hA y hy0 hcl') hyx (hfresh y hy0 hyx))
    rw [renameBinders_cons]
    show D (∃ lo hi, evalInt σ F1 b.lo = some lo ∧ evalInt σ F1 b.hi = some hi ∧
        ∀ z, lo ≤ z → z < hi → holdsFrom σ c (F1.bind b.var z) bs)
      (∃ lo hi, evalInt σ F2 ((b.lo.substMany ren).substMany m) = some lo ∧
        evalInt σ F2 ((b.hi.substMany ren).substMany m) = some hi ∧
        ∀ z, lo ≤ z → z < hi → holdsFrom σ c2 (F2.bind (rv (avoidOf m) used b) z)
          ((renameBinders (avoidOf m) (rren ren b.var (rv (avoidOf m) used b))
            (rv (avoidOf m) used b :: used) bs).1.map (substB m)))
    rw [← hlo, ← hhi]
    exact hD _ _ _ _ (fun z => ih _ _ (b.var :: inScope) (F1.bind b.var z)
      (F2.bind (rv (avoidOf m) used b) z) hr' (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0))
      hscope' hused' hJ' (hA' z) (hFr F1 F2 _ _ z hF) hfin')

/-- A clause with no entry former and no `unchanged` whose names are its own
bound variables and names `Ok` admits. Formation gives this at a place that
is no postcondition, and a substitution of reads keeps it, whatever the size
of the clause it makes. -/
def StatedOver (Ok : String → Prop) : Stated → Prop
  | .rel r => RelNoEntry r ∧ ∀ y ∈ relNames r, Ok y
  | .range c => BoundsIn Ok NoEntry [] c.binders ∧
      ∀ g ∈ c.guards ++ c.concl, RelNoEntry g ∧ ∀ y ∈ relNames g, y ∈ c.binders.map (·.var) ∨ Ok y

/-- The ranges formation admits outside a postcondition carry no entry former
and read binders before them and the place's roots. -/
theorem boundsIn_of_ranges {ctx : PlaceCtx σ} {k : PlaceKind} (hk : (k != .postcondition) = true)
    {Ok : String → Prop} (hOk : ∀ (B : List String) (x : String), (ctx.rootTy k B x).isSome = true → x ∈ B ∨ Ok x) :
    ∀ (bs : List Binder) (inScope : List String), rangesFailure σ ctx k inScope bs = none →
      BoundsIn Ok NoEntry inScope bs
  | [], _, _ => trivial
  | b :: bs, S, h => by
    obtain ⟨hlo, hhi, hr⟩ := rangesFailure_cons h
    obtain ⟨h1, h2⟩ := formed_term hk b.lo hlo
    obtain ⟨h3, h4⟩ := formed_term hk b.hi hhi
    exact ⟨⟨⟨h1, fun y hy => hOk S y (h2 y hy)⟩, h3, fun y hy => hOk S y (h4 y hy)⟩,
      boundsIn_of_ranges hk hOk bs _ hr⟩

theorem statedOver_of_formed {ctx : PlaceCtx σ} {k : PlaceKind} (hk : (k != .postcondition) = true)
    {Ok : String → Prop} (hOk : ∀ (B : List String) (x : String), (ctx.rootTy k B x).isSome = true → x ∈ B ∨ Ok x) :
    ∀ s : Stated, statedFailure σ ctx k s = none → StatedOver Ok s
  | .rel r, h => by
    obtain ⟨hne, hnames⟩ := formed_rel hk r (stated_rel_formed h)
    exact ⟨hne, fun y hy => (hOk [] y (hnames y hy)).resolve_left (by simp)⟩
  | .range c, h => by
    obtain ⟨hranges, hgc⟩ := rangeFailure_none (stated_range_formed h)
    refine ⟨boundsIn_of_ranges hk hOk c.binders [] hranges, fun g hg => ?_⟩
    obtain ⟨hne, hnames⟩ := formed_rel hk g (hgc g hg)
    refine ⟨hne, fun y hy => (hOk _ y (hnames y hy)).imp (fun h => ?_) id⟩
    simpa using h

theorem walk {Ok : String → Prop} (m : List (String × Term))
    (c c2 : RangeClause) (renF : List (String × Term))
    (hgc : ∀ g ∈ c.guards ++ c.concl, RelNoEntry g ∧ ∀ y ∈ relNames g, y ∈ c.binders.map (·.var) ∨ Ok y)
    (hc2g : c2.guards = c.guards.map (mapR (comp m renF)))
    (hc2c : c2.concl = c.concl.map (mapR (comp m renF))) :
    ∀ (bs : List Binder) (ren : List (String × Term)) (used inScope : List String) (F1 F2 : RelFrame σ),
      BoundsIn Ok NoEntry inScope bs →
      (∀ b ∈ bs, b ∈ c.binders) →
      (∀ y ∈ c.binders.map (·.var), y ∈ inScope ∨ y ∈ bs.map (·.var)) →
      (∀ w ∈ usedOf (avoidOf m) c, w ∈ used) →
      (∀ y w, w ∈ Frames.occ (comp m ren y) →
        w ∈ avoidOf m ∨ w = y ∨ (w ∈ used ∧ w ∉ usedOf (avoidOf m) c)) →
      (∀ y ∈ usedOf (avoidOf m) c, (y ∈ inScope ∨ Ok y) →
        ArgRel F1 F2 (comp m ren) y) →
      F1.now = F2.now →
      (renameBinders (avoidOf m) ren used bs).2 = renF →
      holdsFrom σ c2 F2 ((renameBinders (avoidOf m) ren used bs).1.map (substB m)) →
      holdsFrom σ c F1 bs := by
  intro bs ren used inScope F1 F2 hr hsub hscope hused hJ hA hnow hfin
  refine walk_of (A := ArgRel) (Fr := fun F1 F2 => F1.now = F2.now)
    (Ok := Ok) (TOk := NoEntry)
    (D := fun p q => q → p)
    (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ hφ => ⟨nameRel_bound hφ lookup_cons_eq lookup_cons_eq, Or.inl ⟨_, hφ⟩⟩)
    (fun _ _ _ _ _ _ z h hyx hv => argRel_bind z h hyx hv)
    (fun _ _ _ _ _ he h => argRel_congr he h)
    (fun _ _ _ t hF hne hN => (sim hF t (entryOk_of_noEntry t hne) (fun y hy => (hN y hy).name)).1)
    (fun _ _ _ _ h hq => by
      obtain ⟨lo, hi, h1, h2, hz⟩ := hq
      exact ⟨lo, hi, h1, h2, fun z hl hh => h z (hz z hl hh)⟩)
    m c c2 renF ?_ bs ren used inScope F1 F2 hr hsub hscope hused hJ hA hnow hfin
  intro F1 F2 hnow hA Hc
  have hR : ∀ R ∈ c.guards ++ c.concl,
      RelNoEntry R ∧ ∀ y ∈ relNames R, ArgRel F1 F2 (comp m renF) y := by
    intro R hR
    obtain ⟨hne, hnames⟩ := hgc R hR
    exact ⟨hne, fun y hy => hA y (used_guard hR hy) (hnames y hy)⟩
  have hrel : ∀ R ∈ c.guards ++ c.concl, evalRel σ F1 R = evalRel σ F2 (mapR (comp m renF) R) :=
    fun R hR' => simRel hnow R (relOk_of_relNoEntry R (hR R hR').1)
      (fun y hy => ((hR R hR').2 y hy).name)
  rw [hc2g, hc2c] at Hc
  intro r hr hdef hg
  have hrin : r ∈ c.guards ++ c.concl := List.mem_append.2 (Or.inr hr)
  rw [hrel r hrin]
  refine Hc (mapR (comp m renF) r) (List.mem_map.2 ⟨r, hr, rfl⟩) ?_ ?_
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨g2, hg2, htg⟩ := List.mem_flatMap.1 ht
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hg2
      have hgin : g ∈ c.guards ++ c.concl := List.mem_append.2 (Or.inl hgm)
      exact defined_transferR hnow g (hR g hgin).1 (hR g hgin).2
        (fun s hs => hdef s (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨g, hgm, hs⟩)))) t htg
    · exact defined_transferR hnow r (hR r hrin).1 (hR r hrin).2
        (fun s hs => hdef s (List.mem_append.2 (Or.inr hs))) t ht
  · intro g2 hg2
    obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hg2
    rw [← hrel g (List.mem_append.2 (Or.inl hgm))]
    exact hg g hgm

/-- A range clause over the callee's parameters and the constants holds in the
callee's entry frame where its instance at the call holds in the caller's. -/
theorem range_call {c : Contract} {args : List Term}
    {caller callee : RelFrame σ} (ints : IntRootsUnmeasured callee)
    (hargs : ArgsBind σ caller callee c.params args) (cl : RangeClause)
    (hf : StatedOver (fun y => y ∈ c.params ∨ (σ.constant y).isSome = true) (.range cl))
    (H : Holds σ caller ((Stated.range cl).substMany (c.params.zip args))) :
    Holds σ callee (.range cl) := by
  have hnow : callee.now = caller.now := by
    obtain ⟨-, -, -, h, -⟩ := hargs
    exact h
  obtain ⟨hranges, hgc⟩ := hf
  have H2 : holdsFrom σ (callerClause (c.params.zip args) cl) caller
      (callerClause (c.params.zip args) cl).binders := H
  rw [callerClause_binders] at H2
  exact walk (c.params.zip args) cl (callerClause (c.params.zip args) cl)
    (renameBinders (avoidOf (c.params.zip args)) [] (usedOf (avoidOf (c.params.zip args)) cl) cl.binders).2
    hgc (callerClause_guards (c.params.zip args) cl) (callerClause_concl (c.params.zip args) cl)
    cl.binders [] (usedOf (avoidOf (c.params.zip args)) cl) [] callee caller hranges (fun b hb => hb)
    (fun y hy => Or.inr hy) (fun w hw => hw)
    (fun y w hw => by
      rcases img_names (c.params.zip args) y w hw with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    (fun y _ hcl => by
      rcases hcl with h | h
      · simp at h
      · exact argRel_congr (φ := img (c.params.zip args)) rfl
          (base_argRel ints hargs h))
    hnow rfl H2

/-- A clause over the callee's parameters and the constants holds in the
callee's entry frame where its instance at the call holds in the caller's. -/
theorem stated_call {c : Contract} {args : List Term} {caller callee : RelFrame σ}
    (ints : IntRootsUnmeasured callee) (hargs : ArgsBind σ caller callee c.params args) :
    ∀ s : Stated, StatedOver (fun y => y ∈ c.params ∨ (σ.constant y).isSome = true) s →
      Holds σ caller (s.substMany (c.params.zip args)) → Holds σ callee s
  | .rel r, hs, H => by
    have hnow : callee.now = caller.now := by
      obtain ⟨-, -, -, h, -⟩ := hargs
      exact h
    have heq := simRel hnow r (relOk_of_relNoEntry r hs.1)
      (fun y hy => (base_argRel ints hargs (hs.2 y hy)).name)
    show evalRel σ callee r = some true
    rw [heq, ← substR_eq_map]
    exact H
  | .range cl, hs, H => range_call ints hargs cl hs H

/-! ## Reads so far that read one value, or one place

An exit reads a routed postcondition in two frames: the frame of the return
with each of the route's field binders a root of its own holding that field
of the result's payload, where the exit's state derives it, and the frame of
the return alone, where `Ensures.atResult` reads each binder as the payload
read `r.V.f` of the result. The two frames share their stores and history, so
`ownedSim` reads entry formers and `P unchanged` too, and needs neither the
formation of the clause nor a premise on the setting's measures. -/

/-- A cursor that reads the value `w` and no place: a part of a value, or a
root holding the value. -/
abbrev OwnedAt (c : Cursor) (w : Owned) : Prop := c = .value w ∨ ∃ r, c = .held r (.owned w)

theorem ownedAt_value {c : Cursor} {w : Owned} (h : OwnedAt c w) : c.value? = some w := by
  rcases h with rfl | ⟨r, rfl⟩ <;> rfl

theorem ownedAt_part {c : Cursor} {w : Owned} (h : OwnedAt c w) (i : Nat) (pre : Path) :
    c.part i pre = (w.at? (pre ++ [i])).map Cursor.value := by
  rcases h with rfl | ⟨r, rfl⟩ <;> rfl

theorem ownedAt_measure {c : Cursor} {w : Owned} (h : OwnedAt c w) (ty : σ.Ty) (m : String) :
    c.measure σ ty m = σ.measure ty m w := by
  rcases h with rfl | ⟨r, rfl⟩
  · first | rfl | simp [Cursor.measure, Cursor.value?]
  · first | rfl | simp [Cursor.measure, Cursor.value?]

theorem ownedAt_noThrough {c : Cursor} {w : Owned} (h : OwnedAt c w) : ∀ s hd, c ≠ .through s hd :=
  noThrough_of_value (ownedAt_value h)

/-- A referent selection from a value reads nothing. -/
theorem own_deref (F : RelFrame σ) (a : Bool) {c : Cursor} {w : Owned} (h : OwnedAt c w) (ty : σ.Ty)
    (e : Bool) : stepDeref σ F a (c, ty, e) = none := by
  rcases h with rfl | ⟨r, rfl⟩
  · simp [stepDeref]
  · cases hty : σ.referent ty with
    | none => exact rel_stepDeref_noReferent hty
    | some ty' =>
      cases hv : σ.refValid F.history r with
      | false => exact rel_stepDeref_invalid hv
      | true =>
        rw [rel_stepDeref_valid hty hv]
        rfl

/-- Two reads so far read alike: one read, or each reading the same value
and no place, with one type and one entry flag. -/
abbrev RR (o1 o2 : Option (ReadSoFar σ)) : Prop :=
  o1 = o2 ∨ ∃ c1 c2 ty e w, o1 = some (c1, ty, e) ∧ o2 = some (c2, ty, e) ∧ OwnedAt c1 w ∧ OwnedAt c2 w

theorem rr_partStep (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · refine Or.inl ?_
    show partStep parents sel (c1, ty, e) = partStep parents sel (c2, ty, e)
    simp only [partStep, ownedAt_value h1, ownedAt_value h2, ownedAt_part h1, ownedAt_part h2]

theorem rr_field (fl : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepField σ fl)) (o2.bind (stepField σ fl)) := by
  rw [stepField_eq]
  exact rr_partStep _ _ h

theorem rr_payload (v fl : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepPayload σ v fl)) (o2.bind (stepPayload σ v fl)) := by
  rw [stepPayload_eq]
  exact rr_partStep _ _ h

theorem rr_index (z : Int) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · refine Or.inl ?_
    show stepIndex σ z (c1, ty, e) = stepIndex σ z (c2, ty, e)
    rw [stepIndex_plain z c1 ty e (ownedAt_noThrough h1), stepIndex_plain z c2 ty e (ownedAt_noThrough h2),
      plainIndex_eq]
    simp only [partStep, ownedAt_value h1, ownedAt_value h2, ownedAt_part h1, ownedAt_part h2]

/-- Two frames with one store at entry, one at the point and one history. -/
structure Same (F1 F2 : RelFrame σ) : Prop where
  entry : F1.entry = F2.entry
  now : F1.now = F2.now
  history : F1.history = F2.history

theorem Same.bind {F1 F2 : RelFrame σ} (h : Same F1 F2) (x v : String) (z : Int) :
    Same (F1.bind x z) (F2.bind v z) :=
  ⟨h.entry, h.now, h.history⟩

theorem Same.deref {F1 F2 : RelFrame σ} (h : Same F1 F2) (a : Bool) (r : ReadSoFar σ) :
    stepDeref σ F1 a r = stepDeref σ F2 a r := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepDeref, h.entry, h.now, h.history]

theorem rr_deref {F1 F2 : RelFrame σ} (hs : Same F1 F2) (a : Bool) {o1 o2 : Option (ReadSoFar σ)}
    (h : RR o1 o2) : RR (o1.bind (stepDeref σ F1 a)) (o2.bind (stepDeref σ F2 a)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · refine Or.inl ?_
    cases o1 with
    | none => rfl
    | some r => exact hs.deref a r
  · refine Or.inl ?_
    show stepDeref σ F1 a (c1, ty, e) = stepDeref σ F2 a (c2, ty, e)
    rw [own_deref F1 a h1, own_deref F2 a h2]

theorem rr_flag (k : Bool) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.map (relFlag k)) (o2.map (relFlag k)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c1, c2, ty, k, w, rfl, rfl, h1, h2⟩

theorem rr_isSome {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) : o1.isSome = o2.isSome := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, -, -⟩ <;> rfl

theorem rr_value {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) : relValueOf o1 = relValueOf o2 := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · have e1 : relValueOf (some (c1, ty, e)) = (c1.value?).map Val.ofOwned := rfl
    have e2 : relValueOf (some (c2, ty, e)) = (c2.value?).map Val.ofOwned := rfl
    rw [e1, e2, ownedAt_value h1, ownedAt_value h2]

theorem rr_curV {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) : o1.bind curVal = o2.bind curVal := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · show c1.value? = c2.value?
    rw [ownedAt_value h1, ownedAt_value h2]

theorem rr_measure (m : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    relMeasureOf σ m o1 = relMeasureOf σ m o2 := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · have e1 : relMeasureOf σ m (some (c1, ty, e)) = (c1.measure σ ty m).map Val.int := rfl
    have e2 : relMeasureOf σ m (some (c2, ty, e)) = (c2.measure σ ty m).map Val.int := rfl
    rw [e1, e2, ownedAt_measure h1, ownedAt_measure h2]

theorem rr_isV (neg : Bool) (v : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    o1.bind (isVOf σ neg v) = o2.bind (isVOf σ neg v) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · show isVOf σ neg v (c1, ty, e) = isVOf σ neg v (c2, ty, e)
    simp only [isVOf, ownedAt_value h1, ownedAt_value h2]

theorem rr_readIndex {F1 F2 : RelFrame σ} {a : Bool} {u u' i i' : Term}
    (hu : RR (readAt σ F1 a u) (readAt σ F2 a u')) (hi : evalVal σ F1 i = evalVal σ F2 i') :
    RR (readAt σ F1 a (.index u i)) (readAt σ F2 a (.index u' i')) := by
  cases hz : (evalVal σ F1 i).bind Val.asInt with
  | none =>
    have hz2 : (evalVal σ F2 i').bind Val.asInt = none := by rw [← hi]; exact hz
    rw [rel_readAt_index_none σ F1 hz, rel_readAt_index_none σ F2 hz2]
    exact Or.inl rfl
  | some z =>
    have hz2 : (evalVal σ F2 i').bind Val.asInt = some z := by rw [← hi]; exact hz
    rw [rel_readAt_index_some σ F1 hz, rel_readAt_index_some σ F2 hz2]
    exact rr_index z hu
/-- The reads of a route's payload: frames with one store at entry, one at
the point and one history, whose reads are one read or read one value
(`RR`), under the entry former too. -/
def ownedSim {F1 F2 : RelFrame σ} (hs : Same F1 F2) : ReadSim F1 F2 True where
  W := RR
  D := RR
  S := RR
  weak := fun h => h
  strong := fun h => h
  empty := Or.inl rfl
  flag := by
    intro _ o1 o2 h
    exact rr_flag true h
  flagged := by
    intro _ o1 o2 h
    exact rr_flag true h
  field := by
    intro fl o1 o2 h
    exact rr_field fl h
  payload := by
    intro v fl o1 o2 h
    exact rr_payload v fl h
  index := by
    intro z o1 o2 h
    exact rr_index z h
  deref := by
    intro a _ o1 o2 h
    exact rr_deref hs a h
  value := by
    intro o1 o2 h
    exact rr_value h
  measure := by
    intro m o1 o2 h
    exact rr_measure m h
  variant := by
    intro neg v o1 o2 h
    exact rr_isV neg v h
  whole := by
    intro _ o1 o2 h
    exact rr_curV h

/-! ## A name read alike as its image -/

/-- The name `y` read in the first frame as the term `u` is read in the
second: one type, reads read alike under each former, one value, and the
same in the form formation gives them; `u` is a name or a payload read of
one. -/
structure NRT (F1 F2 : RelFrame σ) (y : String) (u : Term) : Prop where
  ty : F1.tyOf y = typeOf σ F2.tyOf u
  rd : ∀ a, RR (readAt σ F1 a (.name y)) (readAt σ F2 a u)
  val : evalVal σ F1 (.name y) = evalVal σ F2 u
  ent : evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.entry u)
  nrd : ∀ e, RR (readAt σ F1 false ((Term.name y).normAt e)) (readAt σ F2 false (u.normAt e))
  nval : ∀ e, evalVal σ F1 ((Term.name y).normAt e) = evalVal σ F2 (u.normAt e)
  shape : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)

theorem operand_shape {u : Term} (h : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)) :
    u.isOperand = true := by
  rcases h with ⟨x, rfl⟩ | ⟨x, v, fl, rfl⟩ <;> rfl

theorem ends_shape {u : Term} (h : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)) :
    u.endsInMeasure = false := by
  rcases h with ⟨x, rfl⟩ | ⟨x, v, fl, rfl⟩ <;> rfl

theorem nrt_congr {F1 F2 : RelFrame σ} {y : String} {u u' : Term} (he : u = u') (h : NRT F1 F2 y u') :
    NRT F1 F2 y u := by
  rw [he]
  exact h

theorem NRT.toSim {F1 F2 : RelFrame σ} (hs : Same F1 F2) {φ : String → Term} {y : String}
    (h : NRT F1 F2 y (φ y)) : NameSim (ownedSim hs) φ y :=
  ⟨h.ty, h.val, h.rd false, operand_shape h.shape, fun _ => ⟨h.rd true, h.ent, ends_shape h.shape⟩⟩

mutual
/-- A term and its image, in the form formation gives each, are read alike at
the point and have one value (`sim_of` says so of the terms as written). -/
theorem sim2 {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ (t : Term) (e : Bool), (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) →
      RR (readAt σ F1 false (t.normAt e)) (readAt σ F2 false ((mapT φ t).normAt e)) ∧
      evalVal σ F1 (t.normAt e) = evalVal σ F2 ((mapT φ t).normAt e)
  | .lit b s z, e, _ => by
    simp only [mapT, Term.normAt]
    refine ⟨?_, rfl⟩
    rw [rel_readAt_lit, rel_readAt_lit]
    exact Or.inl rfl
  | .flt b p, e, _ => by
    simp only [mapT, Term.normAt]
    refine ⟨?_, rfl⟩
    rw [rel_readAt_flt, rel_readAt_flt]
    exact Or.inl rfl
  | .name y, e, hN => by
    have h := hN y (by simp [Frames.occ])
    exact ⟨h.nrd e, h.nval e⟩
  | .entry u, _, hN => by
    simp only [mapT, Term.normAt]
    exact sim2 hs u true hN
  | .field u fl, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.field (u.normAt e) fl))
        (readAt σ F2 false (.field ((mapT φ u).normAt e) fl)) := by
      rw [rel_readAt_field, rel_readAt_field]
      exact rr_field fl ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_field, rel_evalVal_field]
    exact rr_value hr
  | .payload u v fl, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.payload (u.normAt e) v fl))
        (readAt σ F2 false (.payload ((mapT φ u).normAt e) v fl)) := by
      rw [rel_readAt_payload, rel_readAt_payload]
      exact rr_payload v fl ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_payload, rel_evalVal_payload]
    exact rr_value hr
  | .deref u, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.deref (u.normAt e)))
        (readAt σ F2 false (.deref ((mapT φ u).normAt e))) := by
      rw [rel_readAt_deref, rel_readAt_deref]
      exact rr_deref hs false ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_deref, rel_evalVal_deref]
    exact rr_value hr
  | .index u i, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, ihv⟩ := sim2 hs i false (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.index (u.normAt e) (i.normAt false)))
        (readAt σ F2 false (.index ((mapT φ u).normAt e) ((mapT φ i).normAt false))) :=
      rr_readIndex ihr ihv
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_index, rel_evalVal_index]
    exact rr_value hr
  | .measure u m, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_measure, rel_readAt_measure]
      exact Or.inl rfl
    · rw [rel_evalVal_measure, rel_evalVal_measure]
      exact rr_measure m ihr
  | .row r tys args, e, hN => by
    have hargs := sim2s hs args hN
    have hts : typesOf σ F1.tyOf (Terms.normAt args) = typesOf σ F2.tyOf (Terms.normAt (mapTs φ args)) := by
      rw [rel_typesOf_norm, rel_typesOf_norm]
      exact typesOf_map φ args (fun y hy => (hN y hy).ty)
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_row, rel_readAt_row]
      exact Or.inl rfl
    · simp only [evalVal, hargs, hts]
  | .add a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_add, rel_readAt_add]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
  | .sub a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_sub, rel_readAt_sub]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
  | .mul a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_mul, rel_readAt_mul]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]

/-- The same, for operands' values. -/
theorem sim2s {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, NRT F1 F2 y (φ y)) →
      evalVals σ F1 (Terms.normAt ts) = evalVals σ F2 (Terms.normAt (mapTs φ ts))
  | .nil, _ => rfl
  | .cons t r, hN => by
    obtain ⟨-, ht⟩ := sim2 hs t false (fun y hy => hN y (by simp [Frames.occs, hy]))
    have hr := sim2s hs r (fun y hy => hN y (by simp [Frames.occs, hy]))
    simp only [mapTs, Terms.normAt, evalVals, ht, hr]
end

/-! ## The reads a term forms are defined where its image's are -/

theorem definedIn_step (F : RelFrame σ) (t : Term) (hs : t.hasStep = true) (hm : t.endsInMeasure = false) :
    t.definedIn σ F = (readAt σ F false t).isSome := by
  simp [Term.definedIn, hs, hm]

theorem definedIn_meas (F : RelFrame σ) (t : Term) (hs : t.hasStep = true) (hm : t.endsInMeasure = true) :
    t.definedIn σ F = (evalVal σ F t).isSome := by
  simp [Term.definedIn, hs, hm]

mutual
/-- Each read a term forms, in the form formation gives it, is defined in
the first frame where each read its image forms is defined in the second. -/
theorem defT {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ (t : Term) (e : Bool), (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) →
      (∀ r ∈ ((mapT φ t).normAt e).formedReads, r.definedIn σ F2 = true) →
      ∀ r ∈ (t.normAt e).formedReads, r.definedIn σ F1 = true
  | .lit .., _, _, _ => by
    intro r hr
    simp [Term.normAt, Term.formedReads] at hr
  | .flt .., _, _, _ => by
    intro r hr
    simp [Term.normAt, Term.formedReads] at hr
  | .name y, e, _, _ => by
    intro r hr
    cases e
    · simp [Term.normAt, Term.formedReads] at hr
      subst hr
      exact definedIn_noStep F1 (.name y) rfl
    · simp [Term.normAt, Term.formedReads] at hr
      subst hr
      exact definedIn_noStep F1 (.entry (.name y)) rfl
  | .entry u, _, hN, h => by
    simp only [mapT, Term.normAt] at h ⊢
    exact defT hs u true hN h
  | .field u fl, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.field ((mapT φ u).normAt e) fl) rfl rfl, rel_readAt_field] at hd
      rw [definedIn_step F1 (.field (u.normAt e) fl) rfl rfl, rel_readAt_field, rr_isSome (rr_field fl ihr)]
      exact hd
  | .payload u v fl, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.payload ((mapT φ u).normAt e) v fl) rfl rfl, rel_readAt_payload] at hd
      rw [definedIn_step F1 (.payload (u.normAt e) v fl) rfl rfl, rel_readAt_payload,
        rr_isSome (rr_payload v fl ihr)]
      exact hd
  | .deref u, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.deref ((mapT φ u).normAt e)) rfl rfl, rel_readAt_deref] at hd
      rw [definedIn_step F1 (.deref (u.normAt e)) rfl rfl, rel_readAt_deref,
        rr_isSome (rr_deref hs false ihr)]
      exact hd
  | .index u i, e, hN, h => by
    intro r hr
    have hNu : ∀ y ∈ Frames.occ u, NRT F1 F2 y (φ y) := fun y hy => hN y (by simp [Frames.occ, hy])
    have hNi : ∀ y ∈ Frames.occ i, NRT F1 F2 y (φ y) := fun y hy => hN y (by simp [Frames.occ, hy])
    obtain ⟨ihr, -⟩ := sim2 hs u e hNu
    obtain ⟨-, ihv⟩ := sim2 hs i false hNi
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact defT hs u e hNu
          (fun r' hr' => h r' (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hr'))))) r hr
      · exact defT hs i false hNi
          (fun r' hr' => h r' (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hr'))))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.index ((mapT φ u).normAt e) ((mapT φ i).normAt false)) rfl rfl] at hd
      rw [definedIn_step F1 (.index (u.normAt e) (i.normAt false)) rfl rfl,
        rr_isSome (rr_readIndex ihr ihv)]
      exact hd
  | .measure u m, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_meas F2 (.measure ((mapT φ u).normAt e) m) rfl rfl, rel_evalVal_measure] at hd
      rw [definedIn_meas F1 (.measure (u.normAt e) m) rfl rfl, rel_evalVal_measure, rr_measure m ihr]
      exact hd
  | .row q tys args, _, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    exact defTs hs args hN h r hr
  | .add a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .sub a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .mul a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr

/-- The same, for operands. -/
theorem defTs {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, NRT F1 F2 y (φ y)) →
      (∀ r ∈ (Terms.normAt (mapTs φ ts)).formedReads, r.definedIn σ F2 = true) →
      ∀ r ∈ (Terms.normAt ts).formedReads, r.definedIn σ F1 = true
  | .nil, _, _ => by
    intro r hr
    simp [Terms.normAt, Terms.formedReads] at hr
  | .cons t rest, hN, h => by
    intro r hr
    simp only [mapTs, Terms.normAt, Terms.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs t false (fun y hy => hN y (by simp [Frames.occs, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defTs hs rest (fun y hy => hN y (by simp [Frames.occs, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
end

/-- The same, for the reads a relation forms. -/
theorem defR {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ R : Rel, (∀ y ∈ relNames R, NRT F1 F2 y (φ y)) →
      (∀ r ∈ (mapR φ R).reads, r.definedIn σ F2 = true) → ∀ r ∈ R.reads, r.definedIn σ F1 = true
  | .truth1 _ a, hN, h => defR hs a hN h
  | .truth2 _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defR hs a (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defR hs b (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .cmp _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .paired a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .defined _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .isV t _ _, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    exact defT hs t false hN h r hr
  | .unchanged t, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm, Term.normAt] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs t false hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs t true hN (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .bare t, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    exact defT hs t false hN h r hr

/-! ## Binding a range clause's bound variables -/

theorem lookup_bind_ne {g : RelFrame σ} {x y : String} {z : Int} (h : y ≠ x) :
    List.lookup y (g.bind x z).bound = List.lookup y g.bound :=
  lookup_cons_ne h

theorem evalVal_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    evalVal σ (g.bind x z) t = evalVal σ g t :=
  Frames.evalVal_agree (g.bind x z) g.bound t fun _ hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem evalVal_entry_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    evalVal σ (g.bind x z) (.entry t) = evalVal σ g (.entry t) :=
  Frames.evalVal_entry_agree (g.bind x z) g.bound t fun _ hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem typeOf_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    typeOf σ (g.bind x z).tyOf t = typeOf σ g.tyOf t :=
  Frames.typeOf_agree (g.bind x z) g.bound t fun _ hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem not_occ_norm {x : String} {u : Term}
    (hs : (∃ w, u = .name w) ∨ (∃ w v fl, u = .payload (.name w) v fl)) (h : x ∉ Frames.occ u) (e : Bool) :
    x ∉ Frames.occ (u.normAt e) := by
  rcases hs with ⟨w, rfl⟩ | ⟨w, v, fl, rfl⟩ <;> cases e <;> simpa [Term.normAt, Frames.occ] using h

/-- A name other than a bound variable, whose image holds no name the second
frame binds, is read alike after both frames bind. -/
theorem nrt_bind {F1 F2 : RelFrame σ} {y x v : String} {u : Term} (z : Int) (h : NRT F1 F2 y u)
    (hyx : y ≠ x) (hv : v ∉ Frames.occ u) : NRT (F1.bind x z) (F2.bind v z) y u := by
  have hxy : x ∉ Frames.occ (.name y) := by
    simp only [Frames.occ, List.mem_singleton]
    exact fun he => hyx he.symm
  refine ⟨?_, fun a => ?_, ?_, ?_, fun e => ?_, fun e => ?_, h.shape⟩
  · rw [tyOf_bind_ne F1 z hyx, typeOf_bind F2 v z u hv]
    exact h.ty
  · rw [Frames.readAt_bind F1 x z _ a hxy, Frames.readAt_bind F2 v z u a hv]
    exact h.rd a
  · rw [evalVal_bind F1 x z _ hxy, evalVal_bind F2 v z u hv]
    exact h.val
  · rw [evalVal_entry_bind F1 x z _ hxy, evalVal_entry_bind F2 v z u hv]
    exact h.ent
  · rw [Frames.readAt_bind F1 x z _ false (not_occ_norm (Or.inl ⟨y, rfl⟩) hxy e),
      Frames.readAt_bind F2 v z _ false (not_occ_norm h.shape hv e)]
    exact h.nrd e
  · rw [evalVal_bind F1 x z _ (not_occ_norm (Or.inl ⟨y, rfl⟩) hxy e), evalVal_bind F2 v z _ (not_occ_norm h.shape hv e)]
    exact h.nval e

theorem readAt_bound (g : RelFrame σ) (x : String) (z : Int) (a : Bool) :
    readAt σ (g.bind x z) a (.name x) = none := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [readAt, hl]

theorem evalVal_bound (g : RelFrame σ) (x : String) (z : Int) :
    evalVal σ (g.bind x z) (.name x) = some (.int z) := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [evalVal, hl]

theorem evalVal_entry_bound (g : RelFrame σ) (x : String) (z : Int) :
    evalVal σ (g.bind x z) (.entry (.name x)) = none := by
  rw [Frames.evalVal_entry_name, readAt_bound]
  rfl

theorem tyOf_bound (g : RelFrame σ) (x : String) (z : Int) :
    (g.bind x z).tyOf x = some (σ.int 64 true) := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [RelFrame.tyOf, hl]

/-- A bound variable is read alike as the bound variable its renaming gives
it. -/
theorem nrt_bound (F1 F2 : RelFrame σ) (x v : String) (z : Int) :
    NRT (F1.bind x z) (F2.bind v z) x (.name v) := by
  refine ⟨?_, fun a => ?_, ?_, ?_, fun e => ?_, fun e => ?_, Or.inl ⟨v, rfl⟩⟩
  · show (F1.bind x z).tyOf x = (F2.bind v z).tyOf v
    rw [tyOf_bound, tyOf_bound]
  · rw [readAt_bound, readAt_bound]
    exact Or.inl rfl
  · rw [evalVal_bound, evalVal_bound]
  · rw [evalVal_entry_bound, evalVal_entry_bound]
  · cases e
    · show RR (readAt σ (F1.bind x z) false (.name x)) (readAt σ (F2.bind v z) false (.name v))
      rw [readAt_bound, readAt_bound]
      exact Or.inl rfl
    · show RR (readAt σ (F1.bind x z) false (.entry (.name x))) (readAt σ (F2.bind v z) false (.entry (.name v)))
      rw [rel_readAt_entry, rel_readAt_entry, readAt_bound, readAt_bound]
      exact Or.inl rfl
  · cases e
    · show evalVal σ (F1.bind x z) (.name x) = evalVal σ (F2.bind v z) (.name v)
      rw [evalVal_bound, evalVal_bound]
    · show evalVal σ (F1.bind x z) (.entry (.name x)) = evalVal σ (F2.bind v z) (.entry (.name v))
      rw [evalVal_entry_bound, evalVal_entry_bound]

/-! ## A clause read through a route's payload -/

theorem boundsIn_all : ∀ (bs : List Binder) (S : List String), BoundsIn (fun _ => True) (fun _ => True) S bs
  | [], _ => trivial
  | _ :: bs, _ =>
    ⟨⟨⟨trivial, fun _ _ => Or.inr trivial⟩, trivial, fun _ _ => Or.inr trivial⟩, boundsIn_all bs _⟩

/-- Substitution only needs agreement on the free names of the clause.
The condition on bounds can come from formation or be trivial. -/
theorem holds_subst_on {Ok : String → Prop} {TOk : Term → Prop} {F1 F2 : RelFrame σ} (hs : Same F1 F2) (m : List (String × Term))
    (hN : ∀ y, Ok y → NRT F1 F2 y (img m y)) : ∀ s : Stated,
      (match s with
       | .rel r => ∀ y ∈ relNames r, Ok y
       | .range c => BoundsIn Ok TOk [] c.binders ∧ ∀ r ∈ c.guards ++ c.concl,
           ∀ y ∈ relNames r, y ∈ c.binders.map (·.var) ∨ Ok y) →
      Holds σ F1 s → Holds σ F2 (s.substMany m)
  | .rel R, names, h => by
    show evalRel σ F2 (R.substMany m) = some true
    rw [substR_eq_map, ← simRel_of (ownedSim hs) R (Or.inr trivial) (fun y hy => (hN y (names y hy)).toSim hs)]
    exact h
  | .range cl, names, h => by
    show holdsFrom σ (callerClause m cl) F2 (callerClause m cl).binders
    rw [callerClause_binders]
    have h' : holdsFrom σ cl F1 cl.binders := h
    revert h'
    refine walk_of (A := fun F1 F2 φ y => NRT F1 F2 y (φ y)) (Fr := Same) (Ok := Ok)
      (TOk := TOk) (D := fun p q => p → q)
      (fun _ _ x v z h => h.bind x v z)
      (fun F1 F2 _ x v z hφ => nrt_congr hφ (nrt_bound F1 F2 x v z))
      (fun _ _ _ _ _ _ z h hyx hv => nrt_bind z h hyx hv)
      (fun _ _ _ _ _ he h => nrt_congr he.symm h)
      (fun _ _ _ t hF _ hA => (sim_of (ownedSim hF) t (Or.inr trivial) (fun y hy => (hA y hy).toSim hF)).1)
      (fun _ _ _ _ h hp => by
        obtain ⟨lo, hi, h1, h2, hz⟩ := hp
        exact ⟨lo, hi, h1, h2, fun z hl hh => h z (hz z hl hh)⟩)
      m cl (callerClause m cl) _ ?_ cl.binders [] (usedOf (avoidOf m) cl) [] F1 F2
      names.1 (fun b hb => hb) (fun y hy => Or.inr hy) (fun w hw => hw)
      (fun y w hw => (img_names m y w hw).imp id Or.inl) (fun y _ hy => hN y (hy.resolve_left (by simp))) hs rfl
    intro F1 F2 hs hA Hc
    have hNR : ∀ R ∈ cl.guards ++ cl.concl, ∀ y ∈ relNames R, NRT F1 F2 y (comp m
        (renameBinders (avoidOf m) [] (usedOf (avoidOf m) cl) cl.binders).2 y) :=
      fun R hR y hy => hA y (used_guard hR hy) (names.2 R hR y hy)
    have hrel : ∀ R ∈ cl.guards ++ cl.concl, evalRel σ F1 R = evalRel σ F2 (mapR (comp m
        (renameBinders (avoidOf m) [] (usedOf (avoidOf m) cl) cl.binders).2) R) :=
      fun R hR => simRel_of (ownedSim hs) R (Or.inr trivial) (fun y hy => (hNR R hR y hy).toSim hs)
    rw [callerClause_guards, callerClause_concl]
    intro r2 hr2 hdef hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr2
    have hrin : r ∈ cl.guards ++ cl.concl := List.mem_append.2 (Or.inr hr)
    rw [← hrel r hrin]
    refine Hc r hr ?_ ?_
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨g, hgm, htg⟩ := List.mem_flatMap.1 ht
        have hgin : g ∈ cl.guards ++ cl.concl := List.mem_append.2 (Or.inl hgm)
        exact defR hs g (hNR g hgin)
          (fun s hs' => hdef s (List.mem_append.2 (Or.inl (List.mem_flatMap.2
            ⟨_, List.mem_map.2 ⟨g, hgm, rfl⟩, hs'⟩)))) t htg
      · exact defR hs r (hNR r hrin) (fun s hs' => hdef s (List.mem_append.2 (Or.inr hs'))) t ht
    · intro g hgm
      rw [hrel g (List.mem_append.2 (Or.inl hgm))]
      exact hg _ (List.mem_map.2 ⟨g, hgm, rfl⟩)

/-- A clause holds in the second frame with each name the substitution maps
replaced, where it holds in the first and each name is read in the first as
its image is in the second. It is the substitution a routed postcondition
needs: the clause may read entry versions and `P unchanged`, and no premise
says that an integer has no measure. -/
theorem holds_subst {F1 F2 : RelFrame σ} (hs : Same F1 F2) (m : List (String × Term))
    (hN : ∀ y, NRT F1 F2 y (img m y)) : ∀ s : Stated, Holds σ F1 s → Holds σ F2 (s.substMany m)
  | .rel r => holds_subst_on (Ok := fun _ => True) (TOk := fun _ => True) hs m
      (fun y _ => hN y) (.rel r) (fun _ _ => trivial)
  | .range c => holds_subst_on (Ok := fun _ => True) (TOk := fun _ => True) hs m
      (fun y _ => hN y) (.range c) ⟨boundsIn_all _ _, fun _ _ _ _ => Or.inr trivial⟩

/-! ## The two kinds of name a routed postcondition reads -/

/-- A name the two frames give one root. -/
theorem nrt_same {F1 F2 : RelFrame σ} (hs : Same F1 F2) {y : String}
    (hb : List.lookup y F1.bound = List.lookup y F2.bound) (hl : F1.lookup y = F2.lookup y) :
    NRT F1 F2 y (.name y) := by
  have hc : ∀ a, constRead σ F1 a y = constRead σ F2 a y := by
    intro a
    simp only [constRead, hs.entry, hs.now]
  have hr : ∀ a, readAt σ F1 a (.name y) = readAt σ F2 a (.name y) := by
    intro a
    simp only [readAt, hb, hl, hc]
  have hv : evalVal σ F1 (.name y) = evalVal σ F2 (.name y) := by
    simp only [evalVal, hb, hl, hc]
  have he : evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.entry (.name y)) := by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name, hr true]
  refine ⟨?_, fun a => Or.inl (hr a), hv, he, fun e => ?_, fun e => ?_, Or.inl ⟨y, rfl⟩⟩
  · simp only [typeOf, RelFrame.tyOf, hb, hl]
  · cases e
    · exact Or.inl (hr false)
    · show RR (readAt σ F1 false (.entry (.name y))) (readAt σ F2 false (.entry (.name y)))
      rw [rel_readAt_entry, rel_readAt_entry, hr true]
      exact Or.inl rfl
  · cases e
    · exact hv
    · exact he

theorem readAt_root {F : RelFrame σ} {x : String} {e : RootEntry σ} (hb : List.lookup x F.bound = none)
    (hl : F.lookup x = some e) (a : Bool) : readAt σ F a (.name x) = some (.held e.root e.held, e.ty, false) := by
  simp only [readAt, hb, hl]

theorem held_part_value {r : Root} {h : Held} {i : Nat} {pre : Path} {c : Cursor}
    (hp : (Cursor.held r h).part i pre = some c) : ∃ w, c = .value w := by
  cases h with
  | owned v =>
    simp only [Cursor.part] at hp
    obtain ⟨w, -, hw⟩ := rel_map_some hp
    exact ⟨w, hw.symm⟩
  | ref p => simp [Cursor.part] at hp
  | range b es => simp [Cursor.part] at hp

theorem payload_ownedAt {v fl : String} {r : Root} {h : Held} {ty0 ty : σ.Ty} {e0 e : Bool} {c : Cursor}
    {w : Owned} (hp : stepPayload σ v fl (.held r h, ty0, e0) = some (c, ty, e)) (hc : c.value? = some w) :
    OwnedAt c w := by
  have hp' := hp
  rw [stepPayload_eq] at hp'
  simp only [partStep] at hp'
  obtain ⟨⟨k, t'⟩, -, h2⟩ := rel_bind_some hp'
  obtain ⟨c', hc', h3⟩ := rel_map_some h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, -, -⟩ := h3
  obtain ⟨w', rfl⟩ := held_part_value hc'
  have : w' = w := Option.some.inj hc
  subst this
  exact Or.inl rfl

/-- A root holding the payload field the second frame's payload read gives
is read alike as that read. -/
theorem nrt_payload {F1 F2 : RelFrame σ} {y x v fl : String} {r : Root} {w : Owned} {ty : σ.Ty}
    {e : RootEntry σ} {c : Cursor}
    (hb1 : List.lookup y F1.bound = none) (hl1 : F1.lookup y = some ⟨y, r, .owned w, ty⟩)
    (hb2 : List.lookup x F2.bound = none) (hl2 : F2.lookup x = some e)
    (hp : stepPayload σ v fl (.held e.root e.held, e.ty, false) = some (c, ty, false))
    (hc : c.value? = some w) : NRT F1 F2 y (.payload (.name x) v fl) := by
  have hown : OwnedAt c w := payload_ownedAt hp hc
  have hheld : OwnedAt (.held r (.owned w)) w := Or.inr ⟨r, rfl⟩
  have hp1 : stepPayload σ v fl (.held e.root e.held, e.ty, true) = some (c, ty, true) := by
    rw [rel_stepPayload_flagFree σ v fl, hp] <;> rfl
  have r1 : ∀ a, readAt σ F1 a (.name y) = some (.held r (.owned w), ty, false) :=
    fun a => readAt_root hb1 hl1 a
  have r2 : ∀ a, readAt σ F2 a (.payload (.name x) v fl) = some (c, ty, false) := by
    intro a
    rw [rel_readAt_payload, readAt_root hb2 hl2 a]
    exact hp
  have r1e : readAt σ F1 false (.entry (.name y)) = some (.held r (.owned w), ty, true) := by
    rw [rel_readAt_entry, r1 true] <;> rfl
  have r2e : readAt σ F2 false (.payload (.entry (.name x)) v fl) = some (c, ty, true) := by
    rw [rel_readAt_payload, rel_readAt_entry, readAt_root hb2 hl2 true]
    exact hp1
  have hval : ∀ {o : Option (ReadSoFar σ)} {c' : Cursor} {k : Bool}, o = some (c', ty, k) → c'.value? = some w →
      relValueOf o = some (Val.ofOwned w) := by
    intro o c' k ho hv
    rw [ho]
    show (c'.value?).map Val.ofOwned = some (Val.ofOwned w)
    simp [hv]
  have v1 : evalVal σ F1 (.name y) = some (Val.ofOwned w) := by
    simp only [evalVal, hb1, hl1]
  have v1e : evalVal σ F1 (.entry (.name y)) = some (Val.ofOwned w) := by
    rw [Frames.evalVal_entry_name]
    exact hval (r1 true) rfl
  have v2 : evalVal σ F2 (.payload (.name x) v fl) = some (Val.ofOwned w) := by
    rw [rel_evalVal_payload]
    exact hval (r2 false) hc
  have v2e : evalVal σ F2 (.entry (.payload (.name x) v fl)) = some (Val.ofOwned w) := by
    rw [rel_evalVal_entry_payload]
    exact hval (r2 true) hc
  have v2n : evalVal σ F2 (.payload (.entry (.name x)) v fl) = some (Val.ofOwned w) := by
    rw [rel_evalVal_payload]
    exact hval r2e hc
  refine ⟨?_, fun a => ?_, v1.trans v2.symm, v1e.trans v2e.symm, fun e' => ?_, fun e' => ?_,
    Or.inr ⟨x, v, fl, rfl⟩⟩
  · have hp' := hp
    rw [stepPayload_eq] at hp'
    obtain ⟨k, hk⟩ := partStep_ty hp'
    have hpf := selPayload_ty hk
    have ht1 : F1.tyOf y = some ty := by simp only [RelFrame.tyOf, hb1, hl1]
    have ht2 : F2.tyOf x = some e.ty := by simp only [RelFrame.tyOf, hb2, hl2]
    rw [ht1]
    show some ty = (F2.tyOf x).bind fun t => (σ.payloadField t v fl).map (·.2)
    rw [ht2]
    simp [hpf]
  · rw [r1 a, r2 a]
    exact Or.inr ⟨_, c, ty, false, w, rfl, rfl, hheld, hown⟩
  · cases e'
    · show RR (readAt σ F1 false (.name y)) (readAt σ F2 false (.payload (.name x) v fl))
      rw [r1 false, r2 false]
      exact Or.inr ⟨_, c, ty, false, w, rfl, rfl, hheld, hown⟩
    · show RR (readAt σ F1 false (.entry (.name y))) (readAt σ F2 false (.payload (.entry (.name x)) v fl))
      rw [r1e, r2e]
      exact Or.inr ⟨_, c, ty, true, w, rfl, rfl, hheld, hown⟩
  · cases e'
    · show evalVal σ F1 (.name y) = evalVal σ F2 (.payload (.name x) v fl)
      exact v1.trans v2.symm
    · show evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.payload (.entry (.name x)) v fl)
      exact v1e.trans v2n.symm

/-! ## The two conjuncts of `OwedInstancesHold` -/

/-- At a point, each clause whose obligations are derived holds, with its owed
reads defined. -/
theorem owed_point (D : Derivation σ) (st : D.State) (k : PlaceKind) (f : RelFrame σ)
    (hD : DerivationSound σ D) (hm : D.models st f) :
    ∀ (i : Nat) (clauses : List Stated), (∀ o ∈ owedFrom k i clauses, D.derives st o = true) →
      ∀ s ∈ clauses, Holds σ f s ∧ ∀ r ∈ s.owedSelections, definedFrom σ r.term f r.binders
  | _, [], _, s, hs => by simp at hs
  | i, c :: rest, h, s, hs => by
    rcases List.mem_cons.1 hs with hsc | hs
    · rw [hsc]
      refine ⟨hD st (.holds k i c none) f (h _ ?_) hm, ?_⟩
      · exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))))
      · rintro ⟨bs, t⟩ ht
        have hread := hD st (ScopedRead.obligation k i ⟨bs, t⟩) f
          (h _ (List.mem_append.2 (Or.inl (List.mem_append.2
            (Or.inl (List.mem_map.2 ⟨⟨bs, t⟩, ht, rfl⟩)))))) hm
        cases bs <;> exact hread
    · exact owed_point D st k f hD hm (i + 1) rest (fun o ho => h o (List.mem_append.2 (Or.inr ho))) s hs

/-- At a call, each requirement of the callee holds in its entry frame. -/
theorem call_holds {D : Derivation σ} {st : D.State} {c : Contract} {args : List Term}
    {caller callee : RelFrame σ} {ctx : PlaceCtx σ} (hmeas : σ.IntsHaveNoMeasure)
    (hparams : ctx.params.map (·.1) = c.params)
    (hform : ∀ s ∈ c.requires, statedFailure σ ctx .requirement s = none)
    (hD : DerivationSound σ D) (hder : ∀ o ∈ owedAtCall c args, D.derives st o = true)
    (hmod : D.models st caller) (hargs : ArgsBind σ caller callee c.params args) :
    ∀ s ∈ c.requires, Holds σ callee s := by
  intro s hs
  have hholds : Holds σ caller (s.substMany (c.params.zip args)) := by
    obtain ⟨i, hi⟩ := mem_zipIdx (c.requires.map (·.substMany (c.params.zip args))) 0
      (s.substMany (c.params.zip args)) (List.mem_map.2 ⟨s, hs, rfl⟩)
    have hmem : Obligation.holds .requirement i (s.substMany (c.params.zip args)) none ∈
        owedAtCall c args := List.mem_map.2 ⟨(s.substMany (c.params.zip args), i), hi, rfl⟩
    exact hD st _ caller (hder _ hmem) hmod
  refine stated_call (.of_setting hmeas callee) hargs s
    (statedOver_of_formed req_ne_post (fun B x h => ?_) s (hform s hs)) hholds
  exact (rootTy_cases h).imp id (Or.imp (fun h => by rw [← hparams]; exact h) id)

end RelSubst

open RelSubst in
/-- REL-3's instance is its substitution (`InstanceIsSubstitution`): the
frame with the root bound reads each name of the relation as the substituted
relation reads its image. -/
theorem instanceIsSubstitution : InstanceIsSubstitution := by
  intro σ f r u e v hmeas hu he hv hty hent hb
  rw [substR_eq_map]
  refine simRel (g1 := { f with roots := e :: f.roots }) (g2 := f) (φ := img [(e.name, u)]) rfl r
    (relOk_of_reads r hent) ?_
  intro y _
  by_cases hy : e.name = y
  · subst hy
    have hφ : img [(e.name, u)] e.name = u := by
      simp only [img, Term.substMany, lookup_cons_eq]
      try rfl
    have hl : ({ f with roots := e :: f.roots } : RelFrame σ).lookup e.name = some e := by
      simp [RelFrame.lookup]
    exact nameRel_value hb hl he (by rw [hφ]; exact Term.isOperand_of_isRead hu)
      (by rw [hφ]; exact hv) (by rw [hφ]; exact hty) fun _ _ _ _ _ _ _ => hmeas _ _ _ _ _
  · have hφ : img [(e.name, u)] y = .name y := by
      have hne : (y == e.name) = false := by simp [Ne.symm hy]
      simp only [img, Term.substMany, List.lookup, hne]
    have hl : ({ f with roots := e :: f.roots } : RelFrame σ).lookup y = f.lookup y := by
      have hne : (e.name == y) = false := by simp [hy]
      simp only [RelFrame.lookup, List.find?, hne]
    exact nameRel_same hφ rfl hl rfl rfl rfl

open RelSubst in
/-- Owed instances hold (`OwedInstancesHold`): at a point, the clauses whose
obligations are derived hold; at a call, the requirements whose instances are
derived in the caller hold in the callee's entry frame. -/
theorem owedInstancesHold : OwedInstancesHold := by
  refine ⟨fun σ D st k clauses f hD hder hm => owed_point D st k f hD hm 0 clauses hder, ?_⟩
  intro σ D st c args caller callee ctx hmeas hparams hform hD hder hmod hargs
  exact call_holds hmeas hparams hform hD hder hmod hargs

open RelSubst in
/-- A binding judged as one call refines (`FormalBindingRefines`): each state
describes every frame its call has, so what is derived there holds in it. -/
theorem formalBindingRefines : FormalBindingRefines := by
  intro σ D before after typed params formal actual carried needed granted promised unwritten hD hcall hexit hbefore
    hafter g hg
  refine ⟨fun r hr => ?_, fun f hf => ⟨fun e he hv => ?_, fun s hs => ?_⟩⟩
  · rcases List.mem_append.1 hr with hr | hr
    case inr =>
      obtain ⟨i, hi⟩ := mem_zipIdx needed 0 r hr
      have hmem : Obligation.holds .typeInvariant i
          (r.substMany (actual.params.zip (formal.params.map Term.name))) none ∈
          (bindingOwed formal actual needed promised).1 :=
        List.mem_append_right _ (List.mem_map.2 ⟨(r, i), hi, rfl⟩)
      exact hD before _ g (hcall _ hmem) (hbefore g hg)
    have hr' : r.substMany (actual.params.zip (formal.params.map Term.name)) ∈
        actual.requires.map (·.substMany (actual.params.zip (formal.params.map Term.name))) :=
      List.mem_map.2 ⟨r, hr, rfl⟩
    obtain ⟨i, hi⟩ := mem_zipIdx _ 0 _ hr'
    have hmem : Obligation.holds .requirement i
        (r.substMany (actual.params.zip (formal.params.map Term.name))) none ∈
        owedAtCall actual (formal.params.map Term.name) :=
      List.mem_map.2 ⟨(r.substMany (actual.params.zip (formal.params.map Term.name)), i), hi, rfl⟩
    exact hD before _ g (hcall _ (List.mem_append_left _ hmem)) (hbefore g hg)
  · obtain ⟨i, hi⟩ := mem_zipIdx formal.ensures 0 e he
    have hmem : ((e.atResult formal.result).2,
        owedFrom .postcondition i [(e.atResult formal.result).1]) ∈ (bindingOwed formal actual needed promised).2 :=
      List.mem_append_left _ (List.mem_map.2 ⟨(e, i), hi, rfl⟩)
    exact owed_point D (after (e.atResult formal.result).2) .postcondition f hD
      (hafter _ g f hg hf hv) i [(e.atResult formal.result).1] (hexit _ hmem) _
      (List.mem_singleton.2 rfl)
  · obtain ⟨i, hi⟩ := mem_zipIdx promised 0 s hs
    have hmem : ((none : Option String), [Obligation.holds .typeInvariant i s none]) ∈
        (bindingOwed formal actual needed promised).2 :=
      List.mem_append_right _ (List.mem_map.2 ⟨(s, i), hi, rfl⟩)
    exact hD (after none) _ f (hexit _ hmem _ (List.mem_singleton.2 rfl))
      (hafter none g f hg hf fun _ h => nomatch h)

end Kernel
