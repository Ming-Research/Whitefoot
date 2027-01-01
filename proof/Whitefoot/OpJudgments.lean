module

public import Whitefoot.OpMeaning
public import Whitefoot.Places
public import Whitefoot.Judgments

/-!
# The judgments of chapter 8 (OP-17, OP-18, OP-7, OP-4, OP-5, OP-15, OP-10 to
OP-14)

Each judgment takes what it reads of a program as data and gives a verdict:
acceptance, or the rejection the rule states, with its stage, site, payload
and repair. What other parts decide is a parameter here: the one derivation
and the basis (DER-1, DER-3, part L9), the state's facts (part L8), the
possible pairs of targets (OWN-7, part L4), a type's drop bound (PROV-6, part
L4) and a function's declared row (EFF-1, part L6).
-/

@[expose] public section


namespace Kernel

/-! ## OP-17: the obligation of an occurrence -/

/-- What the one derivation [DER-1, part L9] gives a relation in a state: it
derives it, refutes it, or leaves it unproved. A parameter of the judgments
here, which never read how it decides. -/
inductive DerivedAs where
  | derived
  | refuted
  | unproved
  deriving DecidableEq, Repr

/-- An occurrence of a value row: its family, its written type arguments and
operand types, what the state before the step holds of its operands
(`FactCtx`), and each operand's value where the state holds it as one value. -/
structure Occurrence where
  op : Op
  targs : List Ty := []
  tys : List Ty
  ctx : FactCtx
  consts : List (Option Owned) := []

-- spec OP-17 78a2458a55974ee2
-- spec OP-17 d37ddd7e3d13193e
-- spec ERR-4 d527f0d024ccb63f
/-- The obligation an occurrence owes: a row with a domain predicate owes its
positive domain atom, that predicate with the row's selected type arguments
and its operand values in order [REL-1]; a row with no domain predicate owes
its Domain cell's relation over its operands, which a Domain of always makes
no obligation. -/
def obligationOf (row : ScalarRow) (occ : Occurrence) : Option OpObligation :=
  match row.pred occ.op with
  | some p =>
    let sel := if occ.targs.isEmpty then occ.tys.take 1 else occ.targs
    some (.atom p.spelling sel (List.range occ.tys.length))
  | none =>
    match row.route occ.op occ.ctx with
    | .always => none
    | _ => some (.domain occ.op.spelling)

-- spec OP-17 6fdb795c94c7db46
-- spec OP-17 554e243d000fb80d
/-- How an occurrence's obligation stands: when every operand is constant, the
domain atom has its predicate's value at those values, of either sign;
otherwise a positive domain atom is derived from a positive fact with the
same components [REL-1] (`hasFact`), or by deriving the row's Domain cell
over the operand values, a cell that is no relation being derived by the
relation or the products it names (`route`). -/
def obligationStands (derive : Rel → DerivedAs) (hasFact : Bool) (route : DomRoute) (constValue : Option Bool) :
    DerivedAs :=
  match constValue with
  | some true => .derived
  | some false => .refuted
  | none =>
    if hasFact then .derived
    else
      match route with
      | .always => .derived
      | .rel r =>
        match derive r with
        | .derived => .derived
        | .refuted => .refuted
        | .unproved => .unproved
      | .corners ok => if ok then .derived else .unproved
      | .atomOnly => .unproved

/-- The Domain's value at constant operands, when every operand is constant. -/
def constDomain (row : ScalarRow) (occ : Occurrence) : Option Bool :=
  if occ.consts.length == occ.tys.length && occ.consts.all Option.isSome then
    row.domainAt occ.op occ.targs (occ.consts.filterMap id)
  else none

-- spec OP-17 7f72a885b5ed60d0
-- spec OP-17 f011798e16209898
/-- A conversion whose written endpoints include a type parameter, its operand
constant, judged at every pair the parameters' bounds admit (`convPairs`): its
Domain is always when it is always at every pair, and its domain atom, whose
operand's value at each source type `constAt` gives, is derived when it holds
at every pair, refuted when it fails at every pair, and otherwise unproved.
The judgment inspects at most the 100 ordered pairs. -/
def genericConv (bounds : List Bound) (ts td : Ty) (constAt : NumTy → Option Owned) : DerivedAs :=
  let ps := convPairs bounds ts td
  if ps.all fun (s, d) => cvtAlways s d then .derived
  else
    let vals := ps.map fun (s, d) => (constAt s).map (cvtDomain s d)
    if vals.all (· == some true) then .derived
    else if vals.all (· == some false) then .refuted
    else .unproved

-- spec OP-17 7f72a885b5ed60d0
/-- The same conversion, its operand not constant: its domain atom is derived
from a positive fact with the same components (`hasFact`), or at every pair,
where the Domain is always or the Domain cell of the row the pair selects is
derived over the operand (`atPair`); it is refuted when it is refuted at every
pair, and otherwise unproved. No pair's row stands for the others. -/
def genericConvOpen (bounds : List Bound) (ts td : Ty) (hasFact : Bool)
    (atPair : NumTy → NumTy → DerivedAs) : DerivedAs :=
  if hasFact then .derived
  else
    let ds := (convPairs bounds ts td).map fun (s, d) => if cvtAlways s d then DerivedAs.derived else atPair s d
    if ds.all (· == .derived) then .derived
    else if ds.all (· == .refuted) then .refuted
    else .unproved

/-- The value a constant conversion operand has at each source type its
written endpoint stands for: an integer at each integer type whose range holds
it, and a float at the format of its width. -/
def constAtOf (occ : Occurrence) : NumTy → Option Owned := fun s =>
  let c : Option Owned := occ.consts[0]?.join
  match c, s with
  | some (.int _ _ z), .int t => if t.mem z then some (t.val z) else none
  | some (.float w b), .float f => if f.width == w then some (f.val b) else none
  | _, _ => none

/-- The row of `cvt` a pair of numeric types selects. -/
def cvtRowAt (s d : NumTy) : Option ScalarRow :=
  Op.cvt.rows.find? (·.selects [] .cvt [s.ty, d.ty])

/-- How a conversion's domain atom stands at one pair, its operand not
constant: the Domain cell of the row the pair selects, derived over the
operand in the state before the step. -/
def cvtPairStands (derive : Rel → DerivedAs) (occ : Occurrence) (s d : NumTy) : DerivedAs :=
  match cvtRowAt s d with
  | some row =>
    obligationStands derive false (row.route .cvt { occ.ctx with tys := [s.ty], targs := [s.ty, d.ty] }) none
  | none => .unproved

/-- Whether a type is a type parameter. -/
def Ty.isParam : Ty → Bool
  | .param _ => true
  | _ => false

/-- How an occurrence's obligation stands: by the judgment at every pair for a
conversion whose written endpoints include a type parameter, and otherwise
over the row the occurrence selects. -/
def occurrenceStands (bounds : List Bound) (derive : Rel → DerivedAs) (hasFact : Bool)
    (row : ScalarRow) (occ : Occurrence) : DerivedAs :=
  let generic : Option (Ty × Ty) :=
    match occ.op, occ.targs with
    | .cvt, [ts, td] => if ts.isParam || td.isParam then some (ts, td) else none
    | _, _ => none
  match generic with
  | some (ts, td) =>
    if occ.consts.length == occ.tys.length && occ.consts.all Option.isSome then
      genericConv bounds ts td (constAtOf occ)
    else genericConvOpen bounds ts td hasFact (cvtPairStands derive occ)
  | none => obligationStands derive hasFact (row.route occ.op occ.ctx) (constDomain row occ)

-- spec OP-17 458b0a45f7a04a49
-- spec OP-17 21ab60044be41602
-- spec OP-17 68822fe8001d4f96
/-- OP-17 at an occurrence, in the semantic stage: its obligation is derived
in the state before the step by the one derivation, never from the row's own
result facts, which `derive` and `hasFact` read; one refuted or unproved is
rejected at the occurrence's node, payload the obligation and its
disposition, with a repair. -/
def judgeOp17 (inv : Inventory) (bounds : List Bound) (derive : Rel → DerivedAs) (hasFact : Bool)
    (occ : Occurrence) : Verdict :=
  match occ.op.select? inv bounds occ.targs occ.tys with
  | none => .accept
  | some (row, _) =>
    match obligationOf row occ with
    | none => .accept
    | some ob =>
      match occurrenceStands bounds derive hasFact row occ with
      | .derived => .accept
      | .refuted => .reject "OP-17" .semantic "node" (.obligation ob .refuted) (some .given)
      | .unproved => .reject "OP-17" .semantic "node" (.obligation ob .unproved) (some .given)

/-! ## OP-18: the interval of a value -/

/-- The greatest integer in [lo, hi] at which `p` holds, `p` holding at `lo`
and holding below each place it holds; `fuel` steps of halving. -/
def searchMax (p : Int → Bool) : Nat → Int → Int → Int
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := lo + ((hi - lo + 1).toNat / 2 : Nat)
      if p mid then searchMax p fuel mid hi else searchMax p fuel lo (mid - 1)

-- spec OP-18 dffc836a03b17c5e
/-- lo, the greatest integer c for which the facts together with v <= c - 1
are contradictory by the theory step of the one derivation with no case
tried (`refutes`, part L9). -/
def IsIntervalLo (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (lo : Int) : Prop :=
  refutes (facts ++ [rLe v (tK (lo - 1))]) = true ∧
    ∀ c, lo < c → refutes (facts ++ [rLe v (tK (c - 1))]) = false

/-- hi, the least integer c for which the facts together with v >= c + 1 are
contradictory. -/
def IsIntervalHi (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (hi : Int) : Prop :=
  refutes (facts ++ [rLe (tK (hi + 1)) v]) = true ∧
    ∀ c, c < hi → refutes (facts ++ [rLe (tK (c + 1)) v]) = false

-- spec OP-18 dffc836a03b17c5e
-- spec OP-18 2181d2a5ae66f9cb
-- spec OP-18 e2203bad0448c273
/-- The interval of an integer value v of type t at a point whose facts are
`facts`, searched over t's range [m, M]: the range is among the facts
[STATE-2], so lo and hi lie in it. At a point whose facts are contradictory
with no case tried no interval is read. `IntervalSound` states that this is the
interval where `refutes` is monotone and refutes a bound just outside the
range but not one at its ends. -/
def intervalOf (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (t : IntTy) : Option Itv :=
  if refutes facts then none
  else
    let lo := searchMax (fun c => refutes (facts ++ [rLe v (tK (c - 1))])) (t.bits + 2) t.lo t.hi
    let hi := -searchMax (fun c => refutes (facts ++ [rLe (tK (-c + 1)) v])) (t.bits + 2) (-t.hi) (-t.lo)
    some ⟨lo, hi⟩

/-! ## OP-7: names and resolution -/

/-- How an operation's spelling is written: an operator token, a dotted
operation name, or a callee name. -/
inductive SpellingKind where
  | operator
  | dotted
  | callee
  deriving DecidableEq, Repr

/-- What a resolved spelling is: a value row's family or a window row with the
selected row's Result type, or a function, which a callee name that spells no
family admits. -/
inductive Resolved where
  | op (o : Op) (result : Ty)
  | window (w : WinOp) (result : Ty)
  | function
  deriving Repr

-- spec OP-7 d9d1d8f7c13e0303
-- spec OP-7 3562de291c187d9a
-- spec OP-7 74ee63aa6b4d7b13
-- spec OP-7 ba3cd4dd1314f752
-- spec OP-7 a351ad8a63c25197
-- spec OP-7 4225a16527d21510
/-- The resolution of an occurrence of a spelling with operands of types `tys`
and written type arguments `targs`. An operator token resolves to its family
by the operator table [GRAM-5], consulting no name domain; a dotted operation
name resolves to its family, and so does a callee name that is a dotless
spelling of a family, while a callee name that spells no family admits a
function, operand types never selecting between them. Operands to which the
family's rows give one type T agree when they have one identical exact type
or one live type parameter whose bound admits only integer types, agreement
never widening, converting or consulting an expected result; the agreeing
types and the written type arguments select the row (`Op.select?`), whose
Result type is exact. A row selected by its operands' signedness or nominal
type is one row per type, as the right shift's value is arithmetic for a
signed T and logical for an unsigned one (`ishrValue`). The failure, where
there is one, is the operand at which it is reported, if any, and its kind. -/
def resolveOp (inv : Inventory) (bounds : List Bound) (kind : SpellingKind) (spelling : String)
    (tys targs : List Ty) : Except (Option Nat × ResolveFailure) Resolved :=
  match OpFamily.ofSpelling? spelling, kind with
  | none, .callee => .ok .function
  | none, _ => .error (none, .noFamily)
  | some (.win w), _ =>
    match (WinOp.row w).bind (fun row => row.admits tys) with
    | some rt => if targs.isEmpty then .ok (.window w rt) else .error (none, .writtenArg)
    | none => .error (none, .noRow tys targs)
  | some (.op o), _ =>
    let (n, k) := o.arity
    if n < tys.length then .error (some n, .argCount n tys.length)
    else if tys.length < n then .error (none, .argCount n tys.length)
    else if k != targs.length then .error (none, .writtenArg)
    else
      match o.select? inv bounds targs tys with
      | some (_, rt) => .ok (.op o rt)
      | none =>
        let takes := fun (t : Ty) => o.rows.any fun row =>
          (List.range tys.length).any fun i => (row.admits inv bounds o targs (tys.set i t)).isSome
        match (List.range tys.length).find? (fun i => !(takes (tys.getD i .unit))) with
        | some i => .error (some i, .noRow tys targs)
        | none => .error (none, .noRow tys targs)

-- spec OP-7 c44612c027a8e0ca
-- spec OP-7 eb794da00704630f
/-- OP-7 at an occurrence: a spelling that names no family is judged in the
resolution stage, every other failed resolution in the semantic stage; the
rejection is at the occurrence's call or infix node, or, for an extra operand
or an operand of a type no row of the family takes, at the first such operand
in source order, payload the spelling and the failed resolution. -/
def judgeOp7 (inv : Inventory) (bounds : List Bound) (kind : SpellingKind) (spelling : String)
    (tys targs : List Ty) : Verdict :=
  match resolveOp inv bounds kind spelling tys targs with
  | .ok _ => .accept
  | .error (at_, f) =>
    let stage := match f with
      | .noFamily => Modules.Stage.resolution
      | _ => .semantic
    let site := match at_ with
      | some i => s!"operand {i}"
      | none => "node"
    .reject "OP-7" stage site (.resolution spelling f) none

/-- The roles a name takes: each kind of declaration that introduces it, and
the names outside the reservation. -/
inductive NameRole where
  | function | constant | parameter | resultBinding | localBinding | loopBinding
  | atomicBinding | contractDefinition | fieldBinder | field | variantField | dependentField
  | typeGeneric | constGeneric | label | interfaceMember | headerInvariant | localInvariant
  deriving DecidableEq, Repr

-- spec OP-7 a2295e70e4ee1128
-- spec OP-7 5eb828d028279555
-- spec OP-7 49a1c39af710dbdf
/-- Whether a name in a role is in the reservation's covered roles: every name
a declaration introduces, of any kind, a dependent field declaration among
them though its duplicates are judged later; and not a type-generic name, a
const-generic name, a label, an interface-member signature name or an
invariant's name. A reserved name in a covered role is rejected by TYPE-6's
inventory (part L3), judged before freshness ownership, so that resolving an
operation or a function never reads context and a field-access place is never
read as a dotted operation name. -/
def NameRole.covered : NameRole → Bool
  | .typeGeneric | .constGeneric | .label | .interfaceMember | .headerInvariant | .localInvariant => false
  | _ => true

/-- Whether a name in a role is a reserved name the reservation refuses. -/
def reservedIn (role : NameRole) (name : String) : Bool := role.covered && reservedNames.contains name

/-! ## OP-4: subscripts -/

/-- How the place a subscript selects is used: as the complete place of a
borrow, as the base of its length measure, as the base of a further subscript,
or otherwise. -/
inductive SubscriptUse where
  | borrowPlace
  | lengthBase
  | subscriptBase
  | other
  deriving DecidableEq, Repr

/-- A subscript: the base place's type, the offset's type and whether its value
mode is exact, whether it selects a run, how the place it selects is used, the
offset's and the base's terms for the bounds obligation, the term its type fixes for the
base's length where its state setting gives one, and whether it is an
assignment target, whose place it forms without reading its value. A
reference offset has its referent's type, so a byte-run reference `&[u8]` has
the run's (`byteRunTy`). Which measure of the base the bound compares with
is the judgment's choice, by the base's cell, and never the caller's. -/
structure SubscriptSite where
  base : Ty
  offset : Ty
  exact : Bool := true
  run : Bool := false
  use : SubscriptUse := .other
  offsetTerm : Term
  baseTerm : Term
  /-- The length a type fixes for every value of it (part L8's `fixedLen`),
  where the base's type fixes one; otherwise the length is the base's measure
  `len`. -/
  lenTerm : Option Term := none
  inTarget : Bool := false

/-- The base a subscript selects in: a cell's content, which the field step
selecting it names, subscripted as every base is. -/
def subscriptBase (inv : Inventory) (t : Ty) : Ty :=
  match isCell inv t, t with
  | true, .named _ (c :: _) _ _ => c
  | _, _ => t

/-- The run a byte-run reference `&[u8]` names. -/
def byteRunTy : Ty := .run false Ty.u8

-- spec OP-4 8a25a4d6f250f9db
-- spec OP-4 8a72aca0541d9ae8
-- spec OP-4 338848a7866c96ea
/-- What a subscript's types require: the types its base's Subscript cell
[TYPE-12] admits for the offset, or none where the cell admits no subscript.
A base that a cell holds is the cell's content, never the cell. A key cell
takes the byte-run reference `&[u8]`, here by the run it names, or a key-set
place [OP-4]; every other cell takes `u64`. Typing judges the offset's mode
and type by it (`subscriptFault`), and `judgeOp4` a site. -/
def offsetTypes (inv : Inventory) (t : Ty) : Option (List Ty) :=
  let cells := (rowOf inv t).subscript
  if cells.all (· == .noSubscript) then none
  else if cells.contains .key then some [byteRunTy, keySetTy]
  else some [Ty.u64]

/-- Whether a subscript of a base of the type is a run selector [REF-4]: one
that selects a segment, or a page where the page selector precedes the
subscript (`page`). -/
def subscriptSelectsRun (inv : Inventory) (page : Bool) (t : Ty) : Bool :=
  page || (rowOf inv t).subscript.contains .segmentOffset

-- spec OP-4 7e48e39d79f30bd8
-- spec OP-4 338848a7866c96ea
/-- OP-4's conditions on a subscript's position, with where the failure is and
what it is: a run selector (`run`) used otherwise than as a borrow's complete
place, its length's base or a further subscript's base fails at the selector,
and a key-set offset (`keySet`) whose subscript is not a borrow's complete
place at the offset. Typing judges a program's places by it
(`subscriptFault`), and `judgeOp4` a site. -/
def positionFault (types : List Ty) (run keySet : Bool) (use : SubscriptUse) :
    Option (String × SubscriptFailure) :=
  if run && use == .other then some ("selector", .runSelectorUse)
  else if keySet && use != .borrowPlace then some ("offset", .offset types)
  else none

-- spec TYPE-12 94d32252d4fa6652
/-- The type of the place a subscript selects [OP-4]: under a key the entry
`Option<V>`, and under a key-set place (`keySet`) the entries `Entries<V>`
[PRE-1]; at an entry offset the entry `Option<V>`; a run of the elements of one
segment or page [REF-4]; and the element otherwise. -/
def subscriptType (inv : Inventory) (page keySet : Bool) (t : Ty) : Ty :=
  let cells := (rowOf inv t).subscript
  let element := (elementType inv t).getD .unit
  if subscriptSelectsRun inv page t then .run false element
  else if cells.contains .key || cells.contains .entryOffset then
    match t with
    | .named _ (v :: _) _ _ => if keySet then Ty.entries v else Ty.option v
    | _ => .unit
  else element

-- spec OP-4 1c0cac0e07344a56
-- spec OP-4 98885602a15b9de6
-- spec OP-4 f370190adba446e8
/-- The bounds obligation of a subscript whose cell bounds it by the base's
length: its logical offset is below the base's element or segment length, or
below the initialized page count for a page selector. The slot map's
injectivity carries it to storage (`SubscriptInBoundsSelectsFilled`), so
there is no other, and a chain owes one per subscript. A derived bound is a
fact about the offset's value and changes neither its type, `u64`, nor any
offset derived from it; how an address is formed is STOR-6's (part L14). -/
def boundsObligation (cells : List SubscriptCell) (s : SubscriptSite) : Rel :=
  if s.run && cells.contains .page then rLt s.offsetTerm (.measure s.baseTerm MeasureCell.pageCount.name)
  else rLt s.offsetTerm (s.lenTerm.getD (.measure s.baseTerm "len"))

-- spec OP-4 1dc188f6a7405639
-- spec OP-4 7e48e39d79f30bd8
-- spec OP-4 e76b1d35fbf6bcd0
-- spec OP-4 df12ec22157d6592
-- spec OP-4 072ad8df9353bf66
-- spec OP-4 c8813c9266860483
-- spec OP-4 21ab60044be41602
-- spec OP-4 445ae202521628bf
/-- OP-4 at a subscript, in the semantic stage. The base's type, already fixed,
names its Subscript cell [TYPE-12], a cell's content standing for the cell
and a constant array subscripted on the same terms; a base whose cell admits
no subscript is refused at the selector. A run selector, denoting exactly the
place its borrow resolves to, is admitted only as a borrow's complete place,
a length's base or a further subscript's base, and takes the judgments an
element subscript takes. The offset has its cell's offset type, `u64`, in
exact value mode, or is refused at the offset; a key subscript takes the
byte-run reference or the key-set place its cell names, the key-set place
only as a borrow's complete place, owes nothing, and is otherwise refused at
the offset. A subscript bounded by the base's
length owes the bounds obligation, derived by the one derivation alone and
the same in an assignment target; one not derived is refused with its
disposition. Every rejection carries a repair. The selected place has the
cell's element type. -/
def judgeOp4 (inv : Inventory) (derive : Rel → DerivedAs) (s : SubscriptSite) : Verdict :=
  let cells := (rowOf inv (subscriptBase inv s.base)).subscript
  let reject (at_ : String) (f : SubscriptFailure) : Verdict :=
    .reject "OP-4" .semantic at_ (.subscript f) (some .given)
  match offsetTypes inv (subscriptBase inv s.base) with
  | none => reject "selector" (.noSubscript (subscriptBase inv s.base))
  | some types =>
    match positionFault types s.run (s.offset == keySetTy) s.use with
    | some (at_, failure) => reject at_ failure
    | none =>
      if !types.contains s.offset then reject "offset" (.offset types)
      else if cells.contains .key then .accept
      else if !s.exact then reject "offset" (.offset types)
      else match derive (boundsObligation cells s) with
        | .derived => .accept
        | .refuted => reject "offset" (.bounds .refuted)
        | .unproved => reject "offset" (.bounds .unproved)

/-! ## OP-5: branch conditions -/

/-- What deleting a decided test and its dead branch leaves of the selected
branch. `inEnclosing` says that it leaves the branch's statements in the
enclosing block, and not a block or a link of the chain; `binds` that a value
is bound to what the chain delivers; `delivers` that the selected branch
delivers; `lastAlone` that only its last statement does, and that this
statement is a delivery or a form the binding can take [GIVE-1, GRAM-7];
`workingRelease` that some binding of the branch's block is released at the
block's end by a release that does work [TYPE-12, STOR-3]; `competes` that a
name the branch's block declares competes with the binding its delivery gives a
value to, or with a declaration of a reachable later statement of the enclosing
block [TYPE-6]; and `delaysJoin`
that some started strand joined before an executable statement the deletion
leaves is not joined before it any more [WAIT-3], whichever block started the
strand. -/
structure KeptBranch where
  inEnclosing : Bool := false
  binds : Bool := false
  delivers : Bool := false
  lastAlone : Bool := false
  workingRelease : Bool := false
  competes : Bool := false
  delaysJoin : Bool := false

-- spec OP-5 859ce869bd0c66a7
/-- Whether the deletion alone, with nothing written in its place, leaves an
admitted form that does what the program did: it delays no join, and it leaves
a block or a link of the chain, or statements that deliver what the binding
needs without delaying a release that does work or declaring a name twice where
it is visible. The statements it leaves unreachable [FN-11] are deleted too
before the form is judged admitted, so none of them counts against it. -/
def KeptBranch.deletes (k : KeptBranch) : Bool :=
  !k.delaysJoin &&
    (!k.inEnclosing || ((!k.binds || !k.delivers || k.lastAlone) && !k.workingRelease && !k.competes))

/-- A branch condition: its type and whether its value mode is exact, whether
it is the use of a reference binding where its referent's value is required,
and, at its query point, whether the basis finds the state contradictory and
which relations it decides (DER-3, part L9), with the relations its true and
false edges publish [STATE-2], whether it calls a function and what its deletion leaves of the branch each
truth selects. -/
structure Condition where
  ty : Ty
  exact : Bool := true
  implicitRead : Bool := false
  contradictory : Bool := false
  decides : Rel → Bool
  trueEdge : Rel
  falseEdge : Rel
  callsFunction : Bool := false
  kept : Bool → KeptBranch := fun _ => {}

-- spec OP-5 2660066bd8a2b8a9
-- spec OP-5 51ef10dbf847549c
-- spec OP-5 5cfa757965a7ac62
-- spec OP-5 6d3cf9938310d9d5
-- spec OP-5 dfdf614cc7f1c10f
-- spec OP-5 dffae64d09190fe9
-- spec OP-5 408b40a6bb01eacf
-- spec OP-5 c886478740935348
-- spec OP-5 21ab60044be41602
-- spec OP-5 8e5bba0a30ce3115
/-- OP-5 at the condition of a branch statement or branch value, each further
conditional link included, in the semantic stage. The condition has exact
own value mode and `Bool`, the comparison rows' Result type, with no
conversion; the use of a reference binding where its referent's value is
required is TYPE-7's, for which this rule forms no candidate. Its basis is
read at the query point, after the condition's own evaluation, obligations,
effects and facts and before its edges' facts, at a nongeneric body's own
instance or once at a generic body's symbolic instance. In a contradictory
state the condition is admitted; otherwise it is rejected when the basis
decides the relation its true edge publishes, tried first, or its false
edge's, with no certificate and publishing nothing: as redundant where the
condition calls no function and the deletion alone does what the program did
(`KeptBranch.deletes`), and as decided where it does not. The repair removes the test, its dead branch and what that
leaves unreachable, and keeps the selected branch. The judgment adds no runtime check or effect. -/
def judgeOp5 (c : Condition) : Verdict :=
  let failure (truth : Bool) : ConditionFailure :=
    if !c.callsFunction && (c.kept truth).deletes then .redundant truth else .decided truth
  if c.implicitRead then .accept
  else if !c.exact || !(c.ty == Ty.bool) then
    .reject "OP-5" .semantic "expression" (.condition (.modeAndType c.exact c.ty)) none
  else if c.contradictory then .accept
  else if c.decides c.trueEdge then
    .reject "OP-5" .semantic "expression" (.condition (failure true)) (some (.removeTest true))
  else if c.decides c.falseEdge then
    .reject "OP-5" .semantic "expression" (.condition (failure false)) (some (.removeTest false))
  else .accept

/-! ## OP-15: measure reads -/

-- spec OP-15 6095c43dcfacf038
-- spec OP-15 b5f33e5d8bbddda1
-- spec OP-15 3567af981031b828
-- spec OP-15 b2089ec6fb94054e
/-- A measure read is a field read: the measure's value, read from the storage
that holds it alone, with no operation and no allocation, of the measure's
type `u64` in exact own value mode. The measures with field declarations and
the others, a range's or a run selection's length and the page count, are
read the same way, none being a call, and no operation of the table reads a
measure: one quantity has one spelling. A measure read is a value and no
place, so no target and no argument written through writes it, and a measure
changes only through the rows that write its storage (the window rows'
facts). -/
def measureRead (lay : Layouts) (t : Ty) (w : Owned) (m : String) : Option Owned :=
  (measureValue lay t m w).map fun z => .int 64 false z

/-- Where a measure is read from: through a reference parameter or in a
binding rooted in a local. -/
inductive MeasureRoot where
  | referenceParam (path : List String)
  | localBinding
  deriving DecidableEq, Repr

-- spec OP-15 c89087e402fab5e5
/-- The effect a measure read exhibits, by the ordinary attribution [EFF-2]: a
read of the measure's path below a reference parameter, a page count's being
a read of the length word, and nothing for a read rooted in a local. -/
def measureEffect (root : MeasureRoot) (m : String) : List (List String) :=
  match root with
  | .referenceParam path => [path ++ [if m == "pages.len" then "len" else m]]
  | .localBinding => []

/-! ## OP-10 and OP-14: window rows at a call -/

/-- A shape's name, as a payload names it. -/
def WinShape.text : WinShape → String
  | .slotsConst => "Slots<T, n>"
  | .slots => "Slots<T>"
  | .ringConst => "Ring<T, n>"
  | .ring => "Ring<T>"
  | .paged => "Paged<T>"

-- spec OP-10 e24b503e9ececc59
-- spec OP-10 97ba7d1172aa72f3
-- spec OP-10 f88b1b15910670ce
-- spec OP-10 21ab60044be41602
-- spec OP-10 43d9a949d0727603
/-- OP-10 at a call of a window row that leaves its windows, in the semantic
stage: the argument at the window parameter is admitted exactly when its
shape is among the row's shapes, and is refused at the call with its shape
and the admitted shapes, with a repair. The window parameter is
compiler-owned: the operand supplies it and the call writes no type argument
(OP-7 refuses one). A bound the row's record places on the element type, as
clearing's drop bound, is judged against the window's element type at every
call by PROV-6 (part L4), whatever the window's length. -/
def judgeOp10 (row : WindowRow) (arg : Ty) : Verdict :=
  let inner := if row.boxed then (boxContent arg).getD arg else arg
  match shapeOf inner with
  | some s => if row.shapes.contains s then .accept else
      .reject "OP-10" .semantic "call" (.shape arg (row.shapes.map WinShape.text)) (some .given)
  | none => .reject "OP-10" .semantic "call" (.shape arg (row.shapes.map WinShape.text)) (some .given)

-- spec OP-14 d0c446307abb4359
-- spec OP-14 2018d5a9fc31557f
-- spec OP-14 3955f21841fe2e48
-- spec OP-14 21ab60044be41602
-- spec OP-14 88135722da81dcf7
/-- OP-14 at a call of `free_empty`, in the semantic stage: its compiler-owned
shape parameter admits a window or a box holding a runtime-capacity window or
paged storage, of an affine and of a linear element type alike, the element's
class never entering: that the length is zero is its record's requirement
[PRE-1, REL-6], about the runtime length, a box's content's, and no condition
of this judgment. Another shape is
refused at the call with the admitted shapes, with a repair. -/
def judgeOp14 (arg : Ty) : Verdict :=
  if freeEmptyAdmits arg then .accept
  else
    .reject "OP-14" .semantic "call"
      (.shape arg ["Slots<T, n>", "Ring<T, n>", "Box<Slots<T>>", "Box<Ring<T>>",
        "Box<Paged<T>>"]) (some .given)

/-! ## OP-11: exchange -/

-- spec OP-11 759eec25830ef0c3
-- spec OP-11 80619ef21f1b113c
-- spec OP-11 4819fd5fb9e20e66
/-- An exchange of two places of one type: in one step, the first place holds
the second's old value and the second the first's. Each place holds exactly
one owner before and after, with no hole and no vacancy, and neither root is
consumed: the exchange is built in because no source body can write it
without a hole [WIN-3]. -/
def exchange (s : Store) (p q : Place) : Option Store :=
  match s.get? p, s.get? q with
  | some a, some b =>
    match s.put p (some b) with
    | some s1 => s1.put q (some a)
    | none => none
  | _, _ => none

/-- The construct row performs exactly the store transition of OP-11,
including when a member reaches redirected places. Both reads and both
writes must be admitted by the ordinary access checks. -/
theorem execExchange {P : Type} (r : StrandReach) (p q : Place) (s : Store)
    (acc : List RowEvent) (next : Row P) (a b : Held) (mid after : Store)
    (ha : s.get? (p.redirectBy r.redirect) = some a)
    (hb : s.get? (q.redirectBy r.redirect) = some b)
    (hp : s.put (p.redirectBy r.redirect) (some b) = some mid)
    (hq : mid.put (q.redirectBy r.redirect) (some a) = some after)
    (rp : Access.defined ⟨.read, p.redirectBy r.redirect, false, false, []⟩ s r.holding = true)
    (rq : Access.defined ⟨.read, q.redirectBy r.redirect, false, false, []⟩ s r.holding = true)
    (wp : Access.defined ⟨.write, p.redirectBy r.redirect, false, false, []⟩ s r.writeHolding = true)
    (wq : Access.defined ⟨.write, q.redirectBy r.redirect, false, false, []⟩ mid r.writeHolding = true) :
    exchange s (p.redirectBy r.redirect) (q.redirectBy r.redirect) = some after ∧
    ∃ es, execRow r (.exchange p q next) s acc = execRow r next after es := by
  constructor
  · simp [exchange, ha, hb, hp, hq]
  · simp only [Row.exchange, execRow, rp, rq, wp, wq, ha, hb, hp, hq]
    exact ⟨_, rfl⟩

/-- One possible pair of an exchange's targets: how each is written in a
report, and OWN-7's verdict on the two (`exchangeVerdict`). -/
structure ExchangePair where
  first : String
  second : String
  verdict : PathVerdict

/-- An exchange: whether its operands' type is a copy type at its written
bound, and every possible pair of its two targets, judged by OWN-7. -/
structure Exchange where
  copy : Bool
  first : String
  pairs : List ExchangePair

-- spec OP-11 350e37930c620a1f
-- spec OP-11 2f24688545b828aa
-- spec OP-11 21ab60044be41602
-- spec OP-11 5acc1f1bbcd68aeb
/-- OP-11 at an exchange, in the semantic stage: an exchange over a copy place
is refused once at the written bound, at its first operand, and not again at
a concrete instance; otherwise every possible pair of its targets must be
equal or disjoint, which equal captured targets and slots of equal depth
under paths identical step for step or differing only in index steps meet,
and equal descendant covers alone do not. The exclusion unproved is refused
at the exchange with its two targets, with a repair. -/
def judgeOp11 (x : Exchange) : Verdict :=
  if x.copy then .reject "OP-11" .semantic "first operand" (.exchange [x.first] true) (some .given)
  else
    match x.pairs.find? (·.verdict == .overlap) with
    | none => .accept
    | some b => .reject "OP-11" .semantic "exchange" (.exchange [b.first, b.second] false) (some .given)

/-! ## OP-12: in-place update -/

/-- A call `p = f(p, ...)`: p's type, the types of f's declared result
ordinals, whether a routed postcondition of f removes a normal return, and
the substituted path of a prefix of p that f's declared row writes, moves out
of or frees, if any (EFF-1, EFF-5, part L6). -/
structure InPlace where
  ty : Ty
  results : List Ty
  removesReturn : Bool := false
  touched : Option (List String) := none

-- spec OP-12 739da636bb1537bd
-- spec OP-12 b1877d8f62a70b6f
/-- Whether f has no failure exit: every declared result ordinal has p's type
and no routed postcondition removes a normal return. Nothing is said about
termination, and a failure is a variant held in the place. -/
def InPlace.noFailureExit (u : InPlace) : Bool :=
  !u.results.isEmpty && u.results.all (· == u.ty) && !u.removesReturn

-- spec OP-12 e30496f2571b8ed7
-- spec OP-12 092803ea2d31e51b
-- spec OP-12 8c5694d81bcf46d1
-- spec OP-12 b99377fb9028b53d
-- spec OP-12 21ab60044be41602
-- spec OP-12 8bf8e50f7640587a
/-- OP-12 at a call whose first argument is the owned place p it assigns, in
the semantic stage. When f has no failure exit, the call is an in-place
update, atomic, p's old value entering f by value and f's result committed to
p with no program point between [GRAM-13], its effect a write of p; it is
refused at the call, payload the substituted path, where f's declared row
writes, moves out of or frees a prefix of p, p being located once, at the
first argument. A call whose f has a failure exit is no in-place update and
is judged as an ordinary assignment [SET-1], which this rule accepts. -/
def judgeOp12 (u : InPlace) : Verdict :=
  if !u.noFailureExit then .accept
  else
    match u.touched with
    | some path => .reject "OP-12" .semantic "call" (.inPlace path) none
    | none => .accept

/-! ## OP-13: constructions -/

-- spec OP-13 9eb8f62decab4dbe
/-- The page length B of paged storage of an element type whose stride
ceiling is `stride` [OP-9]: the largest power of two whose product with it is
at most 4096, or 1 when it exceeds 4096. It depends on the element type
alone. -/
def pageLength (stride : Nat) : Nat :=
  if stride == 0 || 4096 < stride then 1
  else
    let rec go : Nat → Nat → Nat
      | 0, b => b
      | n + 1, b => if 2 * b * stride ≤ 4096 then go n (2 * b) else b
    go 13 1

-- spec OP-13 21406d57559466bf
-- spec OP-13 bad54ac3e4b3f533
-- spec OP-13 2ad0a6a561e5026d
/-- A construction of a window of a written type with `count` slots of
capacity and the elements `elems`: a new value with new storage, which the
layout gives at that capacity, the capacity 0 of a runtime-capacity shape or
of paged storage taking the content the type property table states for it;
it requests storage of `count` elements, whose size OP-9 computes at run
time, and allocation is total. -/
def construct (lay : Layouts) (t : Ty) (template : Owned) (count : Nat) (elems : List Owned) :
    Option WinResult := do
  let L ← lay t
  if elems.length ≤ count then
    let w ← L.store template { elems, cap := count, head := 0 }
    pure { windows := [w], result := w, allocates := [count] }
  else none

-- spec OP-13 f18f18adfe4b46b3
/-- The construction of segments from a list of lengths: segment k holds as
many copies of the supplied value as the list's k-th length, and the block
holds one more boundary than the list has lengths. -/
def segmentsOf (lengths : List Nat) (v : Owned) : List (List Owned) :=
  lengths.map fun n => List.replicate n v

-- spec OP-13 8009f965a9014ff8
/-- The construction into an array consumes a window whose length equals its
capacity, giving its elements in order; the construction from a full array
gives a full window of its elements. -/
def intoArray (v : View) : Option (List Owned) := if v.len == v.cap then some v.elems else none

end Kernel
