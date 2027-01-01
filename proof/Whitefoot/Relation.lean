module

public import Whitefoot.RelSetting

/-!
# The relation language's syntax (REL-1, REL-2)

The tree each production of chapter 10 yields. Which token sequences derive
it is chapter 4's grammar, which part L2 models with a recognizer over the
same productions; the map from L2's node to this tree is owed by whichever of
the two parts merges second. A written read keeps its names: a field, a
variant and a measure are named as written, and the setting resolves them
when the read is formed or evaluated.
-/

@[expose] public section


namespace Kernel

-- spec REL-1 2d5631e4fe406573
-- spec REL-1 3a88dc8bd023d0a0
-- spec REL-1 31248b662b8487dc
-- spec REL-1 d0ee6f5382b5318f
-- spec REL-1 696d6c627e770c37
-- spec REL-2 b170446c0ce6d27a
mutual
/-- A term of a relation: an `affine_expr`, `affine_term` or
`affine_factor`. A factor is an `atom` of chapter 4's grammar (a typed integer
or float literal, or a read) or a `call`, which in a relation applies one operation
table row to values; the truth rows are terminals of their own, never a
callee, so no term begins with one. A read is a root followed by steps: a
field selection, a payload selection `.V.f`, a referent selection, a
subscript by a value, and, last, a measure; `entry` is the entry former
[MSR-3]. `add` and `sub` associate from left to right as the source writes
them, and parentheses only group, so they leave no node. -/
inductive Term where
  | lit (bits : Nat) (signed : Bool) (z : Int)
  /-- A float literal: its format's width and the bits of the float it denotes. -/
  | flt (width bits : Nat)
  | name (x : String)
  | entry (t : Term)
  | field (t : Term) (f : String)
  | payload (t : Term) (v f : String)
  | deref (t : Term)
  | index (t : Term) (i : Term)
  | measure (t : Term) (m : String)
  | row (r : String) (tys : List String) (args : Terms)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)

/-- The operands of a row, in order. -/
inductive Terms where
  | nil
  | cons (t : Term) (rest : Terms)
end

-- spec REL-1 ce58590c19065ec6
/-- A `truth_row`: the four rows of the operation table that combine truth
values [OP-17]. -/
inductive TruthRow where
  | band
  | bor
  | bxor
  | bnot
  deriving DecidableEq, Repr

-- spec REL-1 73284a0531e82de7
/-- The comparisons of `compare_op`, chapter 4's, which `clause_op` admits. -/
inductive Cmp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

-- spec REL-1 e8ad10d4c785378c
/-- A comparison compares the mathematical values of its two sides. -/
def Cmp.eval : Cmp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

-- spec REL-1 a894097c7581c3d4
-- spec REL-1 193d41a5db697d50
-- spec REL-1 e4f1d3156e0fea38
-- spec REL-1 70d548a9d7d52d27
-- spec REL-1 73284a0531e82de7
/-- A `relation`: a Boolean combination of atoms. `truth1` and `truth2` are a
`truth_call` with one or two relations, which formation holds to the row's
arity; `cmp` is a comparison; `defined` is one infix `defined` row between two
values, the row named by its spelling (`+defined`); `isV` is a variant atom,
`e is V` or, with `neg`, `e is not V`; `unchanged` compares two versions of
one place; and `bare` is a relation that is a value alone, which is formed
only as a domain query row applied to values, the domain atom's other
spelling, or as a definition's name. A value equality is a `cmp` whose sides
are not integers. -/
inductive Rel where
  | truth1 (r : TruthRow) (a : Rel)
  | truth2 (r : TruthRow) (a b : Rel)
  | cmp (op : Cmp) (a b : Term)
  | defined (q : String) (a b : Term)
  | isV (t : Term) (neg : Bool) (v : String)
  | unchanged (t : Term)
  /-- Internal MSR-3 selection pair after mapping the two versions. -/
  | paired (current initial : Term)
  | bare (t : Term)

-- spec REL-1 31c62e59581c5c93
/-- A `range_binder`: a bound variable and its half-open range. -/
structure Binder where
  var : String
  lo : Term
  hi : Term

-- spec REL-1 1d88bed8e1b7e559
-- spec REL-1 7e70d2c33a6cdcbf
-- spec REL-1 a894097c7581c3d4
/-- A `range_clause`: one bounded `forall` outside a combination, with its
name, its bound variables, its guards and its conclusions. -/
structure RangeClause where
  name : String
  binders : List Binder
  guards : List Rel
  concl : List Rel

/-- What a clause states: a relation, or a range clause. -/
inductive Stated where
  | rel (r : Rel)
  | range (c : RangeClause)

-- spec REL-1 5d443ce7a4b05673
/-- A `contract_define`: a name for the relation or the value its right-hand
side states. -/
structure Define where
  name : String
  rhs : Rel

/-- A `fieldbind` of a route, chapter 4's production: a declared field of the
routed variant and the fresh name bound to it. -/
structure FieldBind where
  field : String
  bound : String

-- spec REL-1 a8da4a0bb67d5946
/-- A `result_route`: the result it names, if written, the variant, and the
fields it binds. -/
structure Route where
  result : Option String
  variant : String
  binds : List FieldBind

-- spec REL-1 a554ce157ac8e1f4
/-- An `ensures_clause`, with its route if it has one. -/
structure Ensures where
  route : Option Route
  body : Stated

-- spec REL-1 aabe8f56b01f91af
-- spec REL-1 d5e49afe3f4edabf
/-- A `contract_block`: its definitions, its `requires_clause`s and its
`ensures_clause`s, each in written order. -/
structure ContractBlock where
  defines : List Define
  requires : List Stated
  ensures : List Ensures

-- spec REL-1 d1761d24de3cc2e2
/-- A `type_invariant`: a named relation over its binder, or a range clause,
which carries its own name. -/
inductive TypeInvariant where
  | rel (name binder : String) (r : Rel)
  | range (binder : String) (c : RangeClause)

-- spec REL-1 9fa8a89674e07d0e
/-- A `header_invariant`: a named relation, or a range clause. -/
inductive HeaderInvariant where
  | rel (name : String) (r : Rel)
  | range (c : RangeClause)

/-- A `proof_use`, one step of a certificate [PRF-1]: a comparison in
parentheses, a name applied to values, or a multiplicity, a name, and then a
comparison in parentheses. Which token sequences derive it is chapter 4's
production, which part L2 marks; what each step states is part L10's
(`Certificate.lean`, `NamedStep.lean`). -/
inductive ProofUse where
  | cmp (op : Cmp) (a b : Term)
  | named (name : String) (args : List Term)
  | scaled (mult : String) (op : Cmp) (a b : Term)

-- spec REL-1 8621e662be5e551e
/-- An `invariant_stmt`: a named relation, with the `proof_use` steps of its
certificate when it writes one, in source order. -/
structure LocalInvariant where
  name : String
  rel : Rel
  certificate : Option (List ProofUse)
  /-- Offset of the invariant name in the numbered source. It identifies
  the lexical scope even for two certificates with identical text. -/
  proofOffset : Nat := 0

/-- An `apart_clause`, the separation certificate of a counted loop [PAR-3]:
its two names, of which the first stands for the lower of two iterations and
the second for the higher, and its `proof_use` steps in source order. -/
structure SeparationCertificate where
  lower : String
  higher : String
  steps : List ProofUse

-- spec REL-1 a894097c7581c3d4
/-- A domain atom: the domain predicate of one row of the operation table,
the row's selected type arguments in order, the identities of its operand
values in order, and a polarity. -/
structure DomAtom (Ty : Type) where
  row : String
  tys : List Ty
  operands : List Term
  positive : Bool

mutual
/-- Whether two terms are written identically. -/
def Term.beq : Term → Term → Bool
  | .lit b s z, .lit b' s' z' => b == b' && s == s' && z == z'
  | .flt w b, .flt w' b' => w == w' && b == b'
  | .name x, .name y => x == y
  | .entry t, .entry t' => Term.beq t t'
  | .field t f, .field t' f' => Term.beq t t' && f == f'
  | .payload t v f, .payload t' v' f' => Term.beq t t' && v == v' && f == f'
  | .deref t, .deref t' => Term.beq t t'
  | .index t i, .index t' i' => Term.beq t t' && Term.beq i i'
  | .measure t m, .measure t' m' => Term.beq t t' && m == m'
  | .row r tys args, .row r' tys' args' => r == r' && tys == tys' && Terms.beq args args'
  | .add a b, .add a' b' => Term.beq a a' && Term.beq b b'
  | .sub a b, .sub a' b' => Term.beq a a' && Term.beq b b'
  | .mul a b, .mul a' b' => Term.beq a a' && Term.beq b b'
  | _, _ => false

/-- Whether two operand lists are written identically. -/
def Terms.beq : Terms → Terms → Bool
  | .nil, .nil => true
  | .cons t r, .cons t' r' => Term.beq t t' && Terms.beq r r'
  | _, _ => false
end

instance : BEq Term := ⟨Term.beq⟩

mutual
/-- The term with each name the list maps replaced by its term, at once. -/
def Term.substMany (m : List (String × Term)) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name y =>
    match List.lookup y m with
    | some u => u
    | none => .name y
  | .entry t => .entry (Term.substMany m t)
  | .field t f => .field (Term.substMany m t) f
  | .payload t v f => .payload (Term.substMany m t) v f
  | .deref t => .deref (Term.substMany m t)
  | .index t i => .index (Term.substMany m t) (Term.substMany m i)
  | .measure t k => .measure (Term.substMany m t) k
  | .row r tys args => .row r tys (Terms.substMany m args)
  | .add a b => .add (Term.substMany m a) (Term.substMany m b)
  | .sub a b => .sub (Term.substMany m a) (Term.substMany m b)
  | .mul a b => .mul (Term.substMany m a) (Term.substMany m b)

/-- The operands with each name the list maps replaced. -/
def Terms.substMany (m : List (String × Term)) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.substMany m t) (Terms.substMany m r)
end

mutual
-- spec REL-2 85ee313613d73ae3
/-- The number of expression nodes of a term, which formation holds to at
most 4096 once definitions are substituted [REL-5 condition 1]. -/
def Term.size : Term → Nat
  | .lit .. => 1
  | .flt .. => 1
  | .name _ => 1
  | .entry t => Term.size t + 1
  | .field t _ => Term.size t + 1
  | .payload t _ _ => Term.size t + 1
  | .deref t => Term.size t + 1
  | .index t i => Term.size t + Term.size i + 1
  | .measure t _ => Term.size t + 1
  | .row _ _ args => Terms.size args + 1
  | .add a b => Term.size a + Term.size b + 1
  | .sub a b => Term.size a + Term.size b + 1
  | .mul a b => Term.size a + Term.size b + 1

/-- The number of expression nodes of operands. -/
def Terms.size : Terms → Nat
  | .nil => 0
  | .cons t r => Term.size t + Terms.size r
end

mutual
-- spec MSR-3 4453b32a20e27e4c
/-- The term in the form formation gives it, with the entry former moved to
the root of each read it encloses: the steps inside the former apply before
those after it and the whole read is at its entry version, so
`entry(buf^.len)` and `entry(buf)^.len` are both `entry(buf)^.len`, one read.
A subscript is a value of its own, read at the version its own spelling
selects, as `unchanged` reads each subscript as written. `e` says the former
encloses the term. -/
def Term.normAt (e : Bool) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => if e then .entry (.name x) else .name x
  | .entry t => Term.normAt true t
  | .field t f => .field (Term.normAt e t) f
  | .payload t v f => .payload (Term.normAt e t) v f
  | .deref t => .deref (Term.normAt e t)
  | .index t i => .index (Term.normAt e t) (Term.normAt false i)
  | .measure t m => .measure (Term.normAt e t) m
  | .row r tys args => .row r tys (Terms.normAt args)
  | .add a b => .add (Term.normAt e a) (Term.normAt e b)
  | .sub a b => .sub (Term.normAt e a) (Term.normAt e b)
  | .mul a b => .mul (Term.normAt e a) (Term.normAt e b)

/-- The operands in the form formation gives them. -/
def Terms.normAt : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.normAt false t) (Terms.normAt r)
end

/-- The term in the form formation gives it (`Term.normAt`). -/
def Term.norm (t : Term) : Term := t.normAt false

mutual
-- spec REL-4 3a2001c04aa248ee
/-- The reads a term in formation's form forms: each read with its prefixes,
down to its root, and the reads of its subscripts and of a row's operands,
each read after its prefixes and its subscripts' reads, left to right. A
root alone is a read with no step, and in this form the entry former
encloses only a root, so each prefix of a read at the entry version is at
the entry version too. -/
def Term.formedReads : Term → List Term
  | .lit .. => []
  | .flt .. => []
  | .name x => [.name x]
  | .entry t => [.entry t]
  | .field t f => Term.formedReads t ++ [.field t f]
  | .payload t v f => Term.formedReads t ++ [.payload t v f]
  | .deref t => Term.formedReads t ++ [.deref t]
  | .index t i => Term.formedReads t ++ Term.formedReads i ++ [.index t i]
  | .measure t m => Term.formedReads t ++ [.measure t m]
  | .row _ _ args => Terms.formedReads args
  | .add a b => Term.formedReads a ++ Term.formedReads b
  | .sub a b => Term.formedReads a ++ Term.formedReads b
  | .mul a b => Term.formedReads a ++ Term.formedReads b

/-- The reads operands form. -/
def Terms.formedReads : Terms → List Term
  | .nil => []
  | .cons t r => Term.formedReads t ++ Terms.formedReads r
end

/-- The reference parameter whose referent a read of a root selects, and
whether it selects it at the function's entry. -/
def Term.throughParameter? : Term → Option (String × Bool)
  | .deref (.name x) => some (x, false)
  | .deref (.entry (.name x)) => some (x, true)
  | _ => none

/-- A direct count, after MSR-3 normalization. The type of the
parameter determines whether this count was captured [EFF-5]. -/
def Term.directLength? : Term → Option (String × Bool)
  | .measure t "len" => t.throughParameter?
  | _ => none

theorem Term.measure_of_directLength {t : Term} {x : String} {early : Bool} (h : t.directLength? = some (x, early)) :
    ∃ b, t = .measure (.deref b) "len" := by
  unfold Term.directLength? at h
  split at h
  · unfold Term.throughParameter? at h
    split at h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- The reads a term forms [REL-4], each in the form formation gives it, so
that a read under the entry former and its prefixes are all at the entry
version [MSR-3]. -/
def Term.reads (t : Term) : List Term := t.norm.formedReads

mutual
/-- The payload selections a term in formation's form makes, each keyed by
the read up to the value with variants, with the variant it requires [REL-5
condition 5]. -/
def Term.formedPayloads : Term → List (Term × String)
  | .lit .. => []
  | .flt .. => []
  | .name _ => []
  | .entry _ => []
  | .field t _ => Term.formedPayloads t
  | .payload t v _ => (t, v) :: Term.formedPayloads t
  | .deref t => Term.formedPayloads t
  | .index t i => Term.formedPayloads t ++ Term.formedPayloads i
  | .measure t _ => Term.formedPayloads t
  | .row _ _ args => Terms.formedPayloads args
  | .add a b => Term.formedPayloads a ++ Term.formedPayloads b
  | .sub a b => Term.formedPayloads a ++ Term.formedPayloads b
  | .mul a b => Term.formedPayloads a ++ Term.formedPayloads b

/-- The payload selections operands make. -/
def Terms.formedPayloads : Terms → List (Term × String)
  | .nil => []
  | .cons t r => Term.formedPayloads t ++ Terms.formedPayloads r
end

/-- The payload selections a term makes, keyed in the form formation gives
a read, so that two keys are one exactly where they are written identically
after formation: `entry(ops^[x].Jump.t)` and `entry(ops^[x]).Jump.t` have
one key, which is not the key of `ops^[x].Branch.t` [REL-5 condition 5,
MSR-3]. -/
def Term.payloads (t : Term) : List (Term × String) := t.norm.formedPayloads

/-- The operands as a list. -/
def Terms.toList : Terms → List Term
  | .nil => []
  | .cons t r => t :: Terms.toList r

namespace Term

/-- The root name a read begins at. -/
def root? : Term → Option String
  | .name x => some x
  | .entry t => root? t
  | .field t _ => root? t
  | .payload t _ _ => root? t
  | .deref t => root? t
  | .index t _ => root? t
  | .measure t _ => root? t
  | _ => none

/-- Whether a term is a read: a root followed by steps. -/
def isRead : Term → Bool
  | .name _ => true
  | .entry t => isRead t
  | .field t _ => isRead t
  | .payload t _ _ => isRead t
  | .deref t => isRead t
  | .index t _ => isRead t
  | .measure t _ => isRead t
  | _ => false

/-- Whether a term is what a call passes for a parameter: a read, or an
integer literal, which reads nothing. -/
def isOperand : Term → Bool
  | .lit .. => true
  | t => isRead t

/-- Whether a term is an operation table row applied to values. -/
def isRow : Term → Bool
  | .row .. => true
  | _ => false

/-- The names a term reads, its roots and its bound variables. -/
def names (t : Term) : List String :=
  (t.reads.filterMap root?).eraseDups

/-- Whether a referent selection is on a read's spine, the step that reads
a reference's referent [MSR-3]. -/
def selectsReferent : Term → Bool
  | .deref _ => true
  | .entry t => selectsReferent t
  | .field t _ => selectsReferent t
  | .payload t _ _ => selectsReferent t
  | .index t _ => selectsReferent t
  | .measure t _ => selectsReferent t
  | _ => false

/-- Whether a read takes at least one step, so that its definedness is owed
[REL-4]. -/
def hasStep : Term → Bool
  | .field .. | .payload .. | .deref _ | .index .. | .measure .. => true
  | .entry t => hasStep t
  | _ => false

/-- Whether a read's last step is a measure, whose value is no place. -/
def endsInMeasure : Term → Bool
  | .measure .. => true
  | .entry t => endsInMeasure t
  | _ => false

/-- Whether the entry former appears on a read's spine [MSR-3]. -/
def hasEntry : Term → Bool
  | .entry _ => true
  | .field t _ => hasEntry t
  | .payload t _ _ => hasEntry t
  | .deref t => hasEntry t
  | .index t _ => hasEntry t
  | .measure t _ => hasEntry t
  | _ => false

/-- The read with the entry former taken off its spine. -/
def dropEntry : Term → Term
  | .entry t => dropEntry t
  | .field t f => .field (dropEntry t) f
  | .payload t v f => .payload (dropEntry t) v f
  | .deref t => .deref (dropEntry t)
  | .index t i => .index (dropEntry t) i
  | .measure t m => .measure (dropEntry t) m
  | t => t

-- spec REL-2 c6f8891273b45f51
/-- The one mathematical integer a constant expression folds to, exactly and
with no bound on its size: an affine expression whose values are all integer
constants, a typed integer literal, a named const of an integer type or an
integer const generic. `none` for a term that is not a constant expression. -/
def foldConst (σ : RelSetting) : Term → Option Int
  | .lit _ _ z => some z
  | .name x => (σ.constant x).bind (·.2)
  | .add a b => do
    let x ← foldConst σ a
    let y ← foldConst σ b
    pure (x + y)
  | .sub a b => do
    let x ← foldConst σ a
    let y ← foldConst σ b
    pure (x - y)
  | .mul a b => do
    let x ← foldConst σ a
    let y ← foldConst σ b
    pure (x * y)
  | _ => none

-- spec REL-2 925ca5c8a9cda859
/-- Whether a term is a constant expression: an affine expression whose
values are all integer constants. At a symbolic instance a const generic has
its integer type and no integer (`RelSetting.constant`), so an expression that
names one folds to none (`foldConst`) and is a constant expression still. What
a product by it is, `Term.products` says. -/
def isConstExpr (σ : RelSetting) : Term → Bool
  | .lit .. => true
  | .name x => (σ.constant x).any fun c => σ.isInteger c.1
  | .add a b | .sub a b | .mul a b => isConstExpr σ a && isConstExpr σ b
  | _ => false

/-- A term with the value definitions of its block substituted, each later
definition first. -/
def expand (ds : List Define) (t : Term) : Term :=
  ds.foldr (fun d acc =>
    match d.rhs with
    | .bare u => acc.substMany [(d.name, u)]
    | _ => acc) t

end Term

namespace Rel

/-- The term each operand names, with each name the list maps replaced. -/
def substMany (m : List (String × Term)) : Rel → Rel
  | .truth1 k a => .truth1 k (substMany m a)
  | .truth2 k a b => .truth2 k (substMany m a) (substMany m b)
  | .cmp op a b => .cmp op (a.substMany m) (b.substMany m)
  | .paired a b => .paired (a.substMany m) (b.substMany m)
  | .defined q a b => .defined q (a.substMany m) (b.substMany m)
  | .isV t neg v => .isV (t.substMany m) neg v
  | .unchanged t => .unchanged (t.substMany m)
  | .bare t => .bare (t.substMany m)

/-- The reads a relation forms; those of `P unchanged` include its entry
selection [REL-4]. -/
def reads : Rel → List Term
  | .truth1 _ a => reads a
  | .truth2 _ a b => reads a ++ reads b
  | .cmp _ a b | .paired a b => a.reads ++ b.reads
  | .defined _ a b => a.reads ++ b.reads
  | .isV t _ _ => t.reads
  | .unchanged t => t.reads ++ (Term.entry t).reads
  | .bare t => t.reads

/-- The number of expression nodes of a relation. -/
def size : Rel → Nat
  | .truth1 _ a => size a + 1
  | .truth2 _ a b => size a + size b + 1
  | .cmp _ a b | .paired a b => a.size + b.size + 1
  | .defined _ a b => a.size + b.size + 1
  | .isV t _ _ => t.size + 1
  | .unchanged t => t.size + 1
  | .bare t => t.size

/-- The payload selections a relation's reads make. -/
def payloads : Rel → List (Term × String)
  | .truth1 _ a => payloads a
  | .truth2 _ a b => payloads a ++ payloads b
  | .cmp _ a b | .paired a b => a.payloads ++ b.payloads
  | .defined _ a b => a.payloads ++ b.payloads
  | .isV t _ _ => t.payloads
  | .unchanged t => t.payloads
  | .bare t => t.payloads

/-- The names a relation reads. -/
def names (r : Rel) : List String :=
  (r.reads.filterMap Term.root?).eraseDups

/-- Whether a relation reads a root of a name. -/
def mentions (x : String) (r : Rel) : Bool :=
  r.reads.any fun t => t.root? == some x

-- spec REL-1 ceb352addba0a9eb
/-- A definition's name stands for its right-hand side: a relation where the
name is a relation, and the value where the name is a term and the
right-hand side is a value. -/
def substDefine (d : Define) : Rel → Rel
  | .truth1 k a => .truth1 k (substDefine d a)
  | .truth2 k a b => .truth2 k (substDefine d a) (substDefine d b)
  | .bare (.name y) => if y == d.name then d.rhs else .bare (.name y)
  | r =>
    match d.rhs with
    | .bare u => r.substMany [(d.name, u)]
    | _ => r

/-- A relation with the definitions of its block substituted, each later
definition's name first, so that a definition that uses an earlier one is
expanded before the earlier one is. -/
def expand (ds : List Define) (r : Rel) : Rel :=
  ds.foldr (fun d acc => substDefine d acc) r

end Rel

/-- A name not in `used`: `x` itself, or `x` with primes added, which no
written name has. -/
def freshName (used : List String) (x : String) : String :=
  let rec go : Nat → String → String
    | 0, y => y
    | n + 1, y => if used.contains y then go n (y ++ "'") else y
  go (used.length + 1) x

/-- The binders of a range clause, each that `avoid` names renamed to a
fresh name, with the renaming of the binders so far applied to each later
range, in which the earlier binders are in scope [REL-3]; and the whole
renaming, which the guards and conclusions take. -/
def renameBinders (avoid : List String) :
    List (String × Term) → List String → List Binder → List Binder × List (String × Term)
  | ren, _, [] => ([], ren)
  | ren, used, b :: bs =>
    let v := if avoid.contains b.var then freshName used b.var else b.var
    let b' : Binder := { var := v, lo := b.lo.substMany ren, hi := b.hi.substMany ren }
    let kept := ren.filter (·.1 != b.var)
    let ren' := if v == b.var then kept else (b.var, Term.name v) :: kept
    let (bs', ren'') := renameBinders avoid ren' (v :: used) bs
    (b' :: bs', ren'')

namespace RangeClause

/-- The clause with each bound variable that `avoid` names renamed to a name
fresh for the clause and for `avoid`, so that a substitution of the names
`avoid` lists neither replaces a bound variable nor has a bound variable
capture a name it puts in. The clause means the same: a bound variable is
the clause's own root [REL-3]. -/
def renameApart (avoid : List String) (c : RangeClause) : RangeClause :=
  let used := avoid ++ c.binders.flatMap (fun b => b.var :: (b.lo.names ++ b.hi.names)) ++
    c.guards.flatMap Rel.names ++ c.concl.flatMap Rel.names
  let (bs, ren) := renameBinders avoid [] used c.binders
  { c with binders := bs, guards := c.guards.map (·.substMany ren), concl := c.concl.map (·.substMany ren) }

end RangeClause

/-- An occurrence whose domain is owed, in the scope of exactly the
earlier ranges. The binders retain both endpoints in source order. -/
structure ScopedRead where
  binders : List Binder
  term : Term

namespace Stated

/-- What a clause states, with each name the list maps replaced, at once. A
range clause's bound variables are renamed apart from the names replaced and
from the names the replacing terms read first, so a bound variable is never
replaced and captures no name of a replacing term. -/
def substMany (m : List (String × Term)) : Stated → Stated
  | .rel r => .rel (r.substMany m)
  | .range c =>
    let c := c.renameApart (m.map (·.1) ++ m.flatMap fun (_, u) => u.names)
    .range { c with
      binders := c.binders.map fun b => { b with lo := b.lo.substMany m, hi := b.hi.substMany m },
      guards := c.guards.map (·.substMany m),
      concl := c.concl.map (·.substMany m) }

/-- What a clause states, with the definitions of its block substituted. A
range clause's bound variables are renamed apart from the definitions' names
and from the names their right-hand sides read first, as in `substMany`. -/
def expand (ds : List Define) : Stated → Stated
  | .rel r => .rel (r.expand ds)
  | .range c =>
    let c := c.renameApart (ds.map (·.name) ++ ds.flatMap fun d => d.rhs.names)
    .range { c with
      binders := c.binders.map fun b => { b with lo := b.lo.expand ds, hi := b.hi.expand ds },
      guards := c.guards.map (·.expand ds),
      concl := c.concl.map (·.expand ds) }

/-- The reads whose definedness a clause owes [REL-4]: outside a range
clause every read with a step, and in a range clause those of its ranges. -/
def owedSelections : Stated → List ScopedRead
  | .rel r => (r.reads.filter Term.hasStep).map fun t => ⟨[], t⟩
  | .range c => go [] c.binders
where
  go (prev : List Binder) : List Binder → List ScopedRead
    | [] => []
    | b :: bs =>
      let ts := (b.lo.reads ++ b.hi.reads).filter Term.hasStep
      (ts.map fun t => ⟨prev, t⟩) ++ go (prev ++ [b]) bs

/-- Forget scope only for consumers of the underlying sequence of reads. -/
def owedReads (s : Stated) : List Term := s.owedSelections.map (·.term)

end Stated

end Kernel
