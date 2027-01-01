module

public import Whitefoot.Rows
public import Whitefoot.RelMeaning

/-!
# Chapter 10's relations read off the derivation tree

Part L2 recognizes the productions of chapter 10's fence over the same
grammar data as every other production, and builds one node for each
production it expands, its children in order [GRAM-1]. This reads such a
node as the tree part L7 gives each production (`Relation.lean`): a
`relation`, a `range_clause`, a `contract_block` and its clauses, a
`header_invariant`, an `invariant_stmt`, an `apart_clause` and a `type_invariant`, with the
`affine_expr`, `atom`, `place` and `call` nodes under them read as terms.

A read keeps its names as written. A last step `.m` of a read is written
like a field, so the tree gives a field step; `Rel.measures` makes it the
measure `m` where the type of the place before it has a measure of that name
in its row's measures column and no field of it [TYPE-12], and two last steps
`.pages.len` the page count [MSR-1]. It takes a setting and the types of the
read's roots. A value that is no constant, read
or row result, a `move` or a borrow, and a run of elements give none, as no
production of chapter 10 yields them [REL-2].
-/

@[expose] public section


namespace Kernel
namespace RelRead

/-- The bytes of a node's tokens. -/
def text (n : Tree) : String := String.join (n.tokens.map (·.text))

/-- A bound on the nesting of a node's subtrees. -/
def fuelOf (n : Tree) : Nat := n.tokens.length * 4 + 8

/-- Operands in order. -/
def termsOf : List Term → Terms
  | [] => .nil
  | t :: ts => .cons t (termsOf ts)

/-- The comparison a `compare_op` spelling names. -/
def cmpOf : String → Option Cmp
  | "==" => some .eq
  | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

/-- The truth row a `truth_row` spelling names. -/
def truthRowOf : String → Option TruthRow
  | "band" => some .band
  | "bor" => some .bor
  | "bxor" => some .bxor
  | "bnot" => some .bnot
  | _ => none

mutual
/-- An `affine_expr`: its terms, combined from left to right by the
`affine_add_op` between them. -/
def affineExpr : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | t :: rest =>
      match affineTerm fuel t with
      | some first => addTail fuel first rest
      | none => none
    | [] => none

/-- The rest of an `affine_expr` after its first term. -/
def addTail : Nat → Term → List Tree → Option Term
  | 0, _, _ => none
  | _ + 1, acc, [] => some acc
  | fuel + 1, acc, op :: t :: rest =>
    match affineTerm fuel t with
    | some b => addTail fuel (if text op == "+" then Term.add acc b else Term.sub acc b) rest
    | none => none
  | _ + 1, _, [_] => none

/-- An `affine_term`: a factor, or the product of two. -/
def affineTerm : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | [f] => affineFactor fuel f
    | [f, _, g] =>
      match affineFactor fuel f, affineFactor fuel g with
      | some a, some b => some (.mul a b)
      | _, _ => none
    | _ => none

/-- An `affine_factor`: an atom, a call, or a parenthesized `affine_expr`,
whose parentheses only group. -/
def affineFactor : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | [a] => if a.prod == "atom" then atom fuel a else if a.prod == "call" then call fuel a else none
    | [_, e, _] => affineExpr fuel e
    | _ => none

/-- An `atom` as a value: a typed integer or float literal, or a read of its
place. -/
def atom : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok (.int bits signed z) => some (.lit bits signed z)
      | .ok (.float width bits) => some (.flt width bits)
      | _ => none
    | [p] => if p.prod == "place" then place fuel p else none
    | _ => none

/-- A `place` as a read: its base, then each step in order. -/
def place : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | b :: steps =>
      match pbase fuel b.kids with
      | some t => stepsOn fuel t steps
      | none => none
    | [] => none

/-- A `pbase`: a name, or the entry former over a name and its steps. -/
def pbase : Nat → List Tree → Option Term
  | 0, _ => none
  | _ + 1, [.leaf x] => some (.name x.text)
  | fuel + 1, .leaf _ :: .leaf _ :: .leaf x :: rest =>
    (stepsOn fuel (.name x.text) (rest.filter (·.prod == "psuffix"))).map Term.entry
  | _ + 1, _ => none

/-- A read extended by `psuffix` steps: a field, a variant's payload field,
a subscript by a value, or the referent. -/
def stepsOn : Nat → Term → List Tree → Option Term
  | 0, _, _ => none
  | _ + 1, t, [] => some t
  | fuel + 1, t, s :: rest =>
    let next : Option Term :=
      match s.kids with
      | [.leaf _, .leaf f] => some (.field t f.text)
      | [.leaf _, .leaf v, .leaf _, .leaf f] => some (.payload t v.text f.text)
      | [.leaf _] => some (.deref t)
      | [.leaf _, a, .leaf _] => (atom fuel a).map (Term.index t)
      | _ => none
    match next with
    | some t' => stepsOn fuel t' rest
    | none => none

/-- A `call` in a relation: one operation table row, named by its callee's
spelling, at the type arguments it writes, applied to its atoms in order. -/
def call : Nat → Tree → Option Term
  | 0, _ => none
  | fuel + 1, n =>
    let ck := n.kids
    if hasLeaf ck "musttail" || hasLeaf ck "spawn" || hasNode ck "fieldinit_list" then none
    else
      match ck.find? (·.prod == "callee") with
      | some c =>
        let args := match ck.find? (·.prod == "atom_list") with
          | some al => al.kids.filter (·.prod == "atom")
          | none => []
        (atoms fuel args).map fun ts => .row (text c) (callTargs ck) (termsOf ts)
      | none => none

/-- Atoms as values, in order. -/
def atoms : Nat → List Tree → Option (List Term)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, a :: rest =>
    match atom fuel a, atoms fuel rest with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

mutual
/-- A `relation`: a `truth_call`; a value alone; a comparison or an infix
`defined` row between two values, by its `clause_op`'s spelling; a variant
atom, with `not` its negation; or an `unchanged` atom. -/
def relation : Nat → Tree → Option Rel
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | [k] =>
      if k.prod == "truth_call" then truthCall fuel k else (affineExpr fuel k).map Rel.bare
    | [e, .leaf u] => if u.text == "unchanged" then (affineExpr fuel e).map Rel.unchanged else none
    | [e, op, f] =>
      if op.prod == "clause_op" then
        match affineExpr fuel e, affineExpr fuel f with
        | some a, some b =>
          match cmpOf (text op) with
          | some c => some (.cmp c a b)
          | none => some (.defined (text op) a b)
        | _, _ => none
      else if text op == "is" then (affineExpr fuel e).map fun a => .isV a false (text f)
      else none
    | [e, _, _, .leaf v] => (affineExpr fuel e).map fun a => .isV a true v.text
    | _ => none

/-- A `truth_call`: its row over one or two relations. -/
def truthCall : Nat → Tree → Option Rel
  | 0, _ => none
  | fuel + 1, n =>
    match n.kids with
    | row :: rest =>
      match truthRowOf (text row), rest.filter (·.prod == "relation") with
      | some r, [a] => (relation fuel a).map (Rel.truth1 r)
      | some r, [a, b] =>
        match relation fuel a, relation fuel b with
        | some x, some y => some (.truth2 r x y)
        | _, _ => none
      | _, _ => none
    | [] => none
end

/-- Relations in order. -/
def relations (fuel : Nat) (ns : List Tree) : Option (List Rel) := ns.mapM (relation fuel)

/-- A `range_binder`: its variable and the two ends of its half-open range. -/
def binder (fuel : Nat) (n : Tree) : Option Binder :=
  match n.kids with
  | [.leaf x, _, a, _, b] =>
    match affineExpr fuel a, affineExpr fuel b with
    | some lo, some hi => some { var := x.text, lo, hi }
    | _, _ => none
  | _ => none

/-- A `range_clause`: its name, its binders, the guards before its `:` and
the conclusions after it. -/
def rangeClause (n : Tree) : Option RangeClause :=
  let fuel := fuelOf n
  let kids := n.kids
  match kids, kids.findIdx? (·.isLeafOf ":") with
  | _ :: .leaf x :: _, some colon =>
    let before := kids.take colon
    let after := kids.drop (colon + 1)
    match (before.filter (·.prod == "range_binder")).mapM (binder fuel),
        relations fuel (before.filter (·.prod == "relation")),
        relations fuel (after.filter (·.prod == "relation")) with
    | some binders, some guards, some concl => some { name := x.text, binders, guards, concl }
    | _, _, _ => none
  | _, _ => none

/-- What a clause node states: its `relation` or its `range_clause`. -/
def stated (n : Tree) : Option Stated :=
  match n.kids.find? fun k => k.prod == "relation" || k.prod == "range_clause" with
  | some k =>
    if k.prod == "relation" then (relation (fuelOf k) k).map Stated.rel
    else (rangeClause k).map Stated.range
  | none => none

/-- A `result_route`: the result it names, its variant and its field
binders. -/
def route (n : Tree) : Option Route :=
  let kids := n.kids
  let (result, rest) : Option String × List Tree := match kids with
    | .leaf x :: .leaf i :: rest => if i.text == "is" then (some x.text, rest) else (none, kids)
    | _ => (none, kids)
  match rest with
  | .leaf v :: _ =>
    some { result, variant := v.text,
           binds := (rest.filter (·.prod == "fieldbind")).filterMap fun fb =>
             match fb.kids with
             | [.leaf f, _, .leaf b] => some { field := f.text, bound := b.text }
             | _ => none }
  | _ => none

/-- A `contract_block`: its definitions, requirements and postconditions in
written order. -/
def contractBlock (n : Tree) : Option ContractBlock :=
  let defines := (n.kids.filter (·.prod == "contract_define")).mapM fun d =>
    match d.kids with
    | [_, .leaf x, _, r, _] => (relation (fuelOf r) r).map fun rhs => ({ name := x.text, rhs } : Define)
    | _ => none
  let requires := (n.kids.filter (·.prod == "requires_clause")).mapM stated
  let ensures := (n.kids.filter (·.prod == "ensures_clause")).mapM fun e =>
    let rt : Option (Option Route) := match e.kids.find? (·.prod == "result_route") with
      | some r => (route r).map some
      | none => some none
    match rt, stated e with
    | some route, some body => some ({ route, body } : Ensures)
    | _, _ => none
  match defines, requires, ensures with
  | some defines, some requires, some ensures => some { defines, requires, ensures }
  | _, _, _ => none

/-- A `header_invariant`: a named relation, or a range clause. -/
def headerInvariant (n : Tree) : Option HeaderInvariant :=
  match n.kids with
  | [_, .leaf x, _, r] => (relation (fuelOf r) r).map (HeaderInvariant.rel x.text)
  | [_, c] => (rangeClause c).map HeaderInvariant.range
  | _ => none

/-- A `proof_use`, one step of a certificate: a name applied to atoms, a
comparison of two `affine_expr`s in parentheses by its `compare_op`, or a
multiplicity, `times` and such a comparison. -/
def proofUse (n : Tree) : Option ProofUse :=
  let fuel := fuelOf n
  let comparison (e op f : Tree) : Option (Cmp × Term × Term) :=
    match affineExpr fuel e, cmpOf (text op), affineExpr fuel f with
    | some a, some c, some b => some (c, a, b)
    | _, _, _ => none
  match n.kids with
  | [_, .leaf x, _, al, _, _] =>
    if al.prod == "atom_list" then
      (atoms fuel (al.kids.filter (·.prod == "atom"))).map (ProofUse.named x.text)
    else none
  | [_, _, e, op, f, _, _] => (comparison e op f).map fun (c, a, b) => ProofUse.cmp c a b
  | [_, .leaf m, .leaf t, _, e, op, f, _, _] =>
    if t.text == "times" then (comparison e op f).map fun (c, a, b) => ProofUse.scaled m.text c a b
    else none
  | _ => none

/-- An `invariant_stmt`: its name, its relation and the `proof_use` steps of
its certificate, in source order. -/
def localInvariant (n : Tree) : Option LocalInvariant :=
  match n.kids with
  | _ :: .leaf x :: _ :: r :: rest =>
    let uses := rest.filter (·.prod == "proof_use")
    match relation (fuelOf r) r, uses.mapM proofUse with
    | some rel, some steps =>
      some { name := x.text, rel, certificate := if uses.isEmpty then none else some steps
             proofOffset := if uses.isEmpty then 0 else x.start }
    | _, _ => none
  | _ => none

/-- An `apart_clause`: its two names and its `proof_use` steps, in source
order. -/
def apartClause (n : Tree) : Option SeparationCertificate :=
  match n.kids with
  | _ :: _ :: .leaf a :: _ :: .leaf b :: rest =>
    ((rest.filter (·.prod == "proof_use")).mapM proofUse).map fun steps =>
      { lower := a.text, higher := b.text, steps }
  | _ => none

/-- The separation certificate a statement writes in its header, if it writes
one [PAR-3]. -/
def separation (stmt : Tree) : Option SeparationCertificate :=
  (stmt.kids.find? (·.prod == "apart_clause")).bind apartClause

/-- A `type_invariant`: a named relation over its binder, or a range clause
over it. -/
def typeInvariant (n : Tree) : Option TypeInvariant :=
  match n.kids with
  | [_, .leaf x, _, .leaf b, _, _, r, _] => (relation (fuelOf r) r).map (TypeInvariant.rel x.text b.text)
  | [_, _, .leaf b, _, _, c, _] => (rangeClause c).map (TypeInvariant.range b.text)
  | _ => none

end RelRead

mutual
/-- A term with each last step `.m` that names a measure of the type before
it, and no field of it, read as that measure [TYPE-12]. The page count is
named by two steps, `.pages.len`, of which the first gives no place [MSR-1]. -/
def Term.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : Term → Term
  | .field t m =>
    let t' := Term.measures σ tyOf t
    match typeOf σ tyOf t' with
    | some ty => if (σ.field ty m).isNone && σ.hasMeasure ty m then .measure t' m else .field t' m
    | none =>
      match t' with
      | .field p g =>
        match typeOf σ tyOf p with
        | some ty => if σ.hasMeasure ty s!"{g}.{m}" then .measure p s!"{g}.{m}" else .field t' m
        | none => .field t' m
      | _ => .field t' m
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => .name x
  | .entry t => .entry (Term.measures σ tyOf t)
  | .payload t v f => .payload (Term.measures σ tyOf t) v f
  | .deref t => .deref (Term.measures σ tyOf t)
  | .index t i => .index (Term.measures σ tyOf t) (Term.measures σ tyOf i)
  | .measure t m => .measure (Term.measures σ tyOf t) m
  | .row r tys args => .row r tys (Terms.measures σ tyOf args)
  | .add a b => .add (Term.measures σ tyOf a) (Term.measures σ tyOf b)
  | .sub a b => .sub (Term.measures σ tyOf a) (Term.measures σ tyOf b)
  | .mul a b => .mul (Term.measures σ tyOf a) (Term.measures σ tyOf b)

/-- Operands with their measures read. -/
def Terms.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.measures σ tyOf t) (Terms.measures σ tyOf r)
end

/-- A relation with its measures read. -/
def Rel.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : Rel → Rel
  | .truth1 r a => .truth1 r (Rel.measures σ tyOf a)
  | .truth2 r a b => .truth2 r (Rel.measures σ tyOf a) (Rel.measures σ tyOf b)
  | .cmp op a b => .cmp op (a.measures σ tyOf) (b.measures σ tyOf)
  | .defined q a b => .defined q (a.measures σ tyOf) (b.measures σ tyOf)
  | .isV t neg v => .isV (t.measures σ tyOf) neg v
  | .unchanged t => .unchanged (t.measures σ tyOf)
  | .paired a b => .paired (a.measures σ tyOf) (b.measures σ tyOf)
  | .bare t => .bare (t.measures σ tyOf)

/-- A range clause with its measures read, its bound variables integers in
its guards and conclusions [REL-1]. -/
def RangeClause.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) (c : RangeClause) : RangeClause :=
  let inner := fun (x : String) => if c.binders.any (·.var == x) then some (σ.int 64 true) else tyOf x
  { c with
    binders := c.binders.map fun b => { b with lo := b.lo.measures σ tyOf, hi := b.hi.measures σ tyOf },
    guards := c.guards.map (Rel.measures σ inner),
    concl := c.concl.map (Rel.measures σ inner) }

/-- What a clause states, with its measures read. -/
def Stated.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : Stated → Stated
  | .rel r => .rel (r.measures σ tyOf)
  | .range c => .range (c.measures σ tyOf)

end Kernel
