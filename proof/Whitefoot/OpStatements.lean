import Whitefoot.OpJudgments
import Whitefoot.Sparse

/-!
# The statements of part L5

What the operation table's model claims of itself, each a closed `Prop`
listed in `theorems.txt` with part L5, which marks each statement proved or
open. A statement with no proof here belongs to a file under `OpProof/`, of
the item `research/investigations/spec-redesign/LEAN-L5.md` names with the
statements that item may take as premises. The lemmas before the proofs
compute which rows a family has (`Op.rows`), by evaluation.
-/

namespace Kernel

/-! ## The statements -/

/-- The exact error that reaches the machine for a false Domain. In
particular, a spelling or operands that select no row give a different error. -/
def TableDomainFailure : Prop :=
  ∀ n sp targs vs, tableOperation n sp targs vs = .error (domainFailureText sp) ↔
    ∃ (o : Op) (ts : List Ty), OpFamily.ofSpelling? sp = some (.op o) ∧
      targs.mapM numTyNamed? = some ts ∧ o.apply n ts vs = none ∧ o.domainAt ts vs = some false

/-- Every value row is defined exactly on its Domain: at operand values of its
Operand types its value is defined where its Domain holds and not where it
fails, and at other values it gives none [OP-17]. -/
def RowsDefinedOnDomain : Prop :=
  ∀ row ∈ scalarRows, ∀ (n : NanRule) (o : Op) (targs : List Ty) (vs : List Owned),
    (∀ d, row.decode o targs vs = some d →
      (row.domain o d = true → row.eval n o targs vs = some (row.valueAt n o d)) ∧
      (row.domain o d = false → row.eval n o targs vs = none)) ∧
    (row.decode o targs vs = none → row.eval n o targs vs = none)

/-- The values of a step's operands lie in the type of each operand. -/
def OperandsTyped (inv : Inventory) (tys : List Ty) (vs : List Owned) : Prop :=
  tys.length = vs.length ∧ ∀ p ∈ tys.zip vs, HasType inv p.1 p.2

/-- A row's value at operands of its Operand types is a value of its Result
type, at a program's inventory: the prelude's, the host modules' and the
program's own declarations (`Inventory.of`), among them the prelude's `Bool`
and `Result`, whose values the comparisons, the domain queries and the
checked rows give. -/
def ResultsInResultType : Prop :=
  ∀ (own : List (String × Decl)) (o : Op) (targs tys : List Ty) (row : ScalarRow) (rt : Ty) (n : NanRule)
    (vs : List Owned) (v : Owned),
    o.select? (Inventory.of own) [] targs tys = some (row, rt) → OperandsTyped (Inventory.of own) tys vs →
      row.eval n o targs vs = some v → HasType (Inventory.of own) rt v

/-- The intervals a step reads contain its operands' values. -/
def FactCtx.Admits (c : FactCtx) (vs : List Owned) : Prop :=
  ∀ (i : Nat) (b : Nat) (s : Bool) (z : Int), vs[i]? = some (.int b s z) → (c.itv i).mem z = true

/-- Each Result fact a row publishes at a step (`ScalarRow.stepFacts`) holds of
the application it publishes it for, at operand values in the step's intervals where the Domain holds
[OP-17]. -/
def ResultFactsSound : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (row : ScalarRow) (rt : Ty) (n : NanRule)
    (lay : Layouts) (c : FactCtx) (vs : List Owned) (v : Owned),
    o.select? inv [] targs tys = some (row, rt) → c.tys = tys → c.targs = targs → c.Admits vs →
      OperandsTyped inv tys vs → row.eval n o targs vs = some v →
        ∀ f ∈ row.stepFacts o c, f.Holds inv [] n lay (appEnv tys vs rt v)

/-- Whether a list of integers takes each operand's value from that operand's
parts. -/
def InParts (parts : List (List Itv)) (xs : List Int) : Prop :=
  xs.length = parts.length ∧ ∀ p ∈ xs.zip parts, ∃ i ∈ p.2, i.mem p.1 = true

/-- Whether an expression is monotone in each operand while the others are
fixed, on each part of that operand: for every operand k, every part P of it
and every operand values `base` drawn from the parts, the expression with
operand k set to x is nondecreasing in x over all of P, or nonincreasing in x
over all of P [OP-17]. Which of the two may depend on `base`, as the product
a * b is nondecreasing in a where b >= 0 and nonincreasing where b <= 0. -/
def MonotoneOnParts (g : List Int → Int) (parts : List (List Itv)) : Prop :=
  ∀ (k : Nat) (p : List Itv) (P : Itv) (base : List Int), parts[k]? = some p → P ∈ p →
    InParts parts base →
    (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g (base.set k x) ≤ g (base.set k y)) ∨
    (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g (base.set k y) ≤ g (base.set k x))

/-- The corner hull of an expression monotone in each operand on each part,
over nonempty parts, is exact: it contains the expression's value at every
operand values drawn from the parts, and its ends are values the expression
takes there [OP-17]. -/
def CornerHullExact : Prop :=
  ∀ (g : List Int → Int) (parts : List (List Itv)) (h : Itv),
    MonotoneOnParts g parts → (∀ p ∈ parts, ∀ i ∈ p, i.lo ≤ i.hi) → cornerHull g parts = some h →
      (∀ xs, InParts parts xs → h.mem (g xs) = true) ∧
      (∃ xs, InParts parts xs ∧ g xs = h.lo) ∧ (∃ xs, InParts parts xs ∧ g xs = h.hi)

-- spec OP-17 c4dc1cc8b54b74a0
/-- At operands each of one value, the corner hull is that one value of the
expression. -/
def SingletonHullIsValue : Prop :=
  ∀ (g : List Int → Int) (zs : List Int), fitsI128 (g zs) = true →
    cornerHull g (zs.map fun z => [Itv.single z]) = some (Itv.single (g zs))

/-- For an unsigned T, `ishl(1_T, b)` with b <= K - 1 is a power of two
P with 1 <= P <= 2^(K - 1), which `ishr`'s facts read. -/
def ShiftPowerBounds : Prop :=
  ∀ t : IntTy, t.signed = false → ∀ b, b < t.bits →
    1 ≤ ishlValue t 1 b ∧ ishlValue t 1 b ≤ 2 ^ (t.bits - 1)

/-- A domain query's value is `True()` exactly where the Domain of the row it
names holds [OP-17]. -/
def DomainQueriesAgree : Prop :=
  ∀ (n : NanRule) (q : Op) (targs : List Ty) (vs : List Owned), q.isQuery = true →
    q.apply n targs vs = (q.exactOf.domainAt targs vs).map Owned.bool

/-- A checked row gives `Ok(value: z)` where its exact row gives z, and an
`Err` where that row's Domain fails [OP-17]. -/
def CheckedRowsAgree : Prop :=
  ∀ (n : NanRule) (q : Op) (targs : List Ty) (vs : List Owned), q.isChecked = true →
    (∀ z, q.exactOf.apply n targs vs = some z → q.apply n targs vs = some (okValue z)) ∧
    (q.exactOf.domainAt targs vs = some false → (q.apply n targs vs).map isErrValue = some true)

/-- `cvt.nearest` gives `cvt`'s value wherever `cvt` is defined, at a float
Dst. -/
def NearestAgreesWithExact : Prop :=
  ∀ (n : NanRule) (targs : List Ty) (vs : List Owned) (s d : NumTy) (a z : Owned),
    decodeConv targs vs = some (s, d, a) → d.isInt = false →
      Op.apply n .cvt targs vs = some z → Op.apply n .cvtNearest targs vs = some z

/-- `roundBits` computes the rounding of a finite nonzero value to the
format, nearest with ties to even [OP-17]. -/
def RoundIsRounding : Prop :=
  ∀ (f : FloatFmt) (neg : Bool) (n d : Nat) (e : Int), 0 < n → 0 < d →
    IsRounding f neg n d e (roundBits f neg n d e)

/-- The derived domain of an integer-to-float `cvt`: an integer with
-2^p <= a <= 2^p is exactly representable in the float type. -/
def IntToFloatDerivedDomainSound : Prop :=
  ∀ (t : IntTy) (f : FloatFmt) (x : Int), t.mem x = true →
    -((2 ^ f.prec : Nat) : Int) ≤ x → x ≤ ((2 ^ f.prec : Nat) : Int) →
      cvtDomain (.int t) (.float f) (t.val x) = true

-- spec OP-17 31c585bca9e100e5
/-- Where a conversion into a float format falls outside its Domain, its
operand is finite: an integer, or a finite value of the wider format, so
`cvt.nearest` rounds a finite value there. -/
def FloatConversionOutsideDomainFinite : Prop :=
  ∀ (s : NumTy) (f : FloatFmt) (a : Owned), isValueOf s a = true → cvtDomain s (.float f) a = false →
    s.isInt = true ∨
      ∃ b, s = .float .f64 ∧ f = .f32 ∧ a = FloatFmt.f64.val b ∧ isNonFinite .f64 b = false

/-- A row that takes the NaN rule gives, under two rules, one result or two
NaNs of one format: the rule picks only the bits of a NaN. -/
def NanRuleAffectsOnlyNanBits : Prop :=
  ∀ row ∈ scalarRows, ∀ (n n' : NanRule) (o : Op) (targs : List Ty) (vs : List Owned),
    row.eval n o targs vs = row.eval n' o targs vs ∨
    ∃ (f : FloatFmt) (x y : Nat), row.eval n o targs vs = some (f.val x) ∧
      row.eval n' o targs vs = some (f.val y) ∧ isNaNBits f x = true ∧ isNaNBits f y = true

/-- Exactly the strict arithmetic, `fmin` and `fmax`, the four integral
roundings and `frem` take the NaN rule, and every other value row gives the
same result under any two rules. A window row's value takes no rule at all
(`WindowRow.eval`). -/
def TableFixedNanBits : Prop :=
  (scalarRows.filter (·.readsNanRule)).map (·.ops) =
      [[.fadd, .fsub, .fmul, .fdiv], [.fsqrt], [.ffma], [.fmin, .fmax],
       [.ffloor, .fceil, .ftrunc, .froundeven], [.frem]] ∧
    ∀ row ∈ scalarRows, row.readsNanRule = false →
      ∀ (n n' : NanRule) (o : Op) (targs : List Ty) (vs : List Owned),
        row.eval n o targs vs = row.eval n' o targs vs

/-- A conversion judged at every pair its endpoints stand for: a domain atom
the judgment derives over a constant operand holds at every such pair, and
one it derives over another operand comes from a fact with its components or
from the Domain derived at every pair [OP-17]. -/
def GenericConversionJudgmentSound : Prop :=
  (∀ (bounds : List Bound) (ts td : Ty) (constAt : NumTy → Option Owned),
    genericConv bounds ts td constAt = .derived →
      ∀ p ∈ convPairs bounds ts td, cvtAlways p.1 p.2 = true ∨ (constAt p.1).map (cvtDomain p.1 p.2) = some true) ∧
  (∀ (bounds : List Bound) (ts td : Ty) (hasFact : Bool) (atPair : NumTy → NumTy → DerivedAs),
    genericConvOpen bounds ts td hasFact atPair = .derived →
      hasFact = true ∨ ∀ p ∈ convPairs bounds ts td, cvtAlways p.1 p.2 = true ∨ atPair p.1 p.2 = .derived)

/-- Where the derivation's refutation is monotone and the type's range is
among the facts [STATE-2], so that a bound just outside the range is refuted
and a bound at its ends is not, `intervalOf` gives the interval OP-18
defines. -/
def IntervalSound : Prop :=
  ∀ (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (t : IntTy) (i : Itv),
    (∀ c c', c ≤ c' → refutes (facts ++ [rLe v (tK (c' - 1))]) = true →
      refutes (facts ++ [rLe v (tK (c - 1))]) = true) →
    (∀ c c', c ≤ c' → refutes (facts ++ [rLe (tK (c + 1)) v]) = true →
      refutes (facts ++ [rLe (tK (c' + 1)) v]) = true) →
    refutes (facts ++ [rLe v (tK (t.lo - 1))]) = true → refutes (facts ++ [rLe (tK (t.hi + 1)) v]) = true →
    refutes (facts ++ [rLe v (tK t.hi)]) = false → refutes (facts ++ [rLe (tK t.lo) v]) = false →
    intervalOf refutes facts v t = some i → IsIntervalLo refutes facts v i.lo ∧ IsIntervalHi refutes facts v i.hi

/-- No spelling names two families: each family's spelling resolves to it
[OP-7]. -/
def ResolutionUnique : Prop := ∀ x : OpFamily, OpFamily.ofSpelling? x.spelling = some x

/-- A family with an accumulation identity at a type: its row is total there,
associative and commutative, with the identity on both sides, of the type
[PAR-4]. -/
def IdentityLaws (inv : Inventory) (o : Op) (t : Ty) : Prop :=
  ∃ e comb, Family.ofRow inv o t = some (.op e comb) ∧ HasType inv t e ∧
    ∀ x y z, HasType inv t x → HasType inv t y → HasType inv t z →
      (o.apply NanRule.canonical [] [x, y]).isSome = true ∧ HasType inv t (comb x y) ∧
      comb e x = x ∧ comb x e = x ∧ comb x y = comb y x ∧ comb (comb x y) z = comb x (comb y z)

/-- `band`, `bor` and `bxor` at `Bool`, at a program's inventory, the
prelude's and the host modules' declarations fixed (`Inventory.of`): a value
has the type `Bool` only where the inventory holds the prelude's declaration
of `Bool` (`HasType.enum_`), as every program's does. -/
def AccumulationIdentityBool : Prop :=
  ∀ own, ∀ o ∈ [Op.band, .bor, .bxor], IdentityLaws (Inventory.of own) o Ty.bool

def AccumulationIdentityMinMax : Prop :=
  ∀ inv, ∀ o ∈ [Op.imin, .imax], ∀ t ∈ IntTy.all, IdentityLaws inv o t.ty

def AccumulationIdentityWrap : Prop :=
  ∀ inv, ∀ o ∈ [Op.addWrap, .mulWrap], ∀ t ∈ IntTy.all, IdentityLaws inv o t.ty

def AccumulationIdentityBitwise : Prop :=
  ∀ inv, ∀ o ∈ [Op.iand, .ior, .ixor], ∀ t ∈ IntTy.all, IdentityLaws inv o t.ty

def AccumulationIdentitySatUnsigned : Prop :=
  ∀ inv, ∀ t ∈ IntTy.all, t.signed = false → IdentityLaws inv .addSat t.ty

/-- Every family the table gives an overlapped run satisfies the laws, at a
program's inventory, the prelude's and the host modules' declarations fixed
(`Inventory.of`). -/
def AccumulationIdentityLaws : Prop :=
  ∀ own o t fam, Family.ofRow (Inventory.of own) o t = some fam → IdentityLaws (Inventory.of own) o t

/-- Whether a layout gives a window type a head exactly when its shape is a
ring [TYPE-12], as the machine's does (`Layouts.machine`). -/
def Layouts.HeadsFollowShapes (lay : Layouts) : Prop :=
  ∀ (t : Ty) (L : WindowLayout), lay t = some L → L.head.isSome = isRingTy t

/-- Whether a layout reads back each window it stores into a content it reads:
a window whose length is at most its capacity, whose head is zero or below
the capacity, and whose head is 0 where the layout has none, stored into a
well-formed content, is the window the new content holds [WIN-1]. The
machine's layout does (`machine_readsBack`). -/
def Layouts.ReadsBack (lay : Layouts) : Prop :=
  ∀ (t : Ty) (L : WindowLayout) (w w' : Owned) (v0 v : View), lay t = some L → L.view w = some v0 →
    v.len ≤ v.cap → (v.head = 0 ∨ v.head < v.cap) → (L.head = none → v.head = 0) →
      L.store w v = some w' → L.view w' = some v

/-- The facts of a window row hold of the windows before and after an
application its Operand types cell admits [OP-17], under a layout that gives a
head exactly to a ring and reads back each window it stores [OP-10]. -/
def WindowRowFactsSound : Prop :=
  ∀ (inv : Inventory) (lay : Layouts) (row : WindowRow) (tys : List Ty) (vs : List Owned) (res : WinResult),
    Layouts.HeadsFollowShapes lay → Layouts.ReadsBack lay → row ∈ windowRows → (row.admits tys).isSome = true →
      row.eval lay tys vs = some res →
        ∀ r ∈ row.facts tys, relHolds inv [] NanRule.canonical lay (winEnv row tys vs res) r

-- spec OP-11 dcabcda3d92b3b12
/-- An exchange of a place with itself leaves every root's content unchanged,
so exchanging two elements of one window needs no test that their indices
differ [OP-11]. -/
def ExchangeSamePlaceUnchanged : Prop :=
  ∀ (s s' : Store) (p : Place), exchange s p p = some s' → ∀ r, s'.root? r = s.root? r

/-- Growing paged storage copies at most min(len, B) elements: only a first
page shorter than B is replaced [OP-10]. -/
def PagedReplacementCopiesBounded : Prop :=
  ∀ b len cap cap', 0 < b → pagedGrowthCopies b len cap cap' ≤ min len b

/-- The page length B fits a page of 4096 bytes, and is the largest power of
two that does [OP-13]. -/
def PageLengthBound : Prop :=
  ∀ stride, 0 < stride → stride ≤ 4096 →
    pageLength stride * stride ≤ 4096 ∧ 4096 < 2 * pageLength stride * stride

/-- A subscript whose logical offset is below the length selects a slot that
holds that element, the slot map being injective [OP-4]. -/
def SubscriptInBoundsSelectsFilled : Prop :=
  ∀ (L : WindowLayout) (w : Owned) (v : View) (i : Nat), L.view w = some v → i < v.len →
    ∃ x, v.get? i = some x ∧ (v.slots[(v.head + i) % v.cap]?).join = some x

/-- In every well-formed window the length and the head have the bounds their
Measures cells state [TYPE-12, WIN-1]: each is at most the capacity, which at
capacity zero makes the head zero. -/
def WindowMeasuresBounded : Prop :=
  ∀ (L : WindowLayout) (w : Owned) (v : View), L.view w = some v →
    MeasureCell.Bounds (some v.cap) v.len v.len .lenExact ∧
    MeasureCell.Bounds (some v.cap) v.len v.head .headBounded

/-- Distinct offsets below the length of the entries a key set selects select
the entries under distinct keys [TYPE-12, PRE-1]. Every key set the machine
reads is valid (`KeySet.ofOwned`), so its keys are distinct. -/
def EntryOffsetsInjective : Prop :=
  ∀ (m : Place) (ks : Prelude.KeySet), ks.valid = true → ∀ (i j : Nat) (p : Place),
    (Sel.entries m ks).places[i]? = some p → (Sel.entries m ks).places[j]? = some p → i = j

/-- The measures a window's layout reads are its view's [OP-15]. -/
def LayoutMeasuresAgree : Prop :=
  ∀ (L : WindowLayout) (w : Owned) (v : View), L.view w = some v →
    L.measure w "len" = some (v.len : Int) ∧ L.measure w "cap" = some (v.cap : Int)

/-- `clear` releases the window's elements from the front, in order [OP-10]. -/
def ClearReleasesInOrder : Prop :=
  ∀ (lay : Layouts) (t : Ty) (w : Owned) (res : WinResult) (L : WindowLayout) (v : View),
    viewOf lay t w = some (L, v) → winClear.eval lay [t] [w] = some res →
      res.released = v.elems.filter Owned.releaseWork

/-- `free_empty` releases no element [OP-14]. -/
def FreeEmptyReleasesNoElement : Prop :=
  ∀ (lay : Layouts) (tys : List Ty) (vs : List Owned) (res : WinResult),
    winFreeEmpty.eval lay tys vs = some res → res.released = []

-- spec OP-5 6613ebffcc03d600
/-- Removing a test OP-5 finds decided keeps the branch whose edge relation
the basis decides [OP-5]. -/
def DecidedTestRemovalKeepsFacts : Prop :=
  ∀ (c : Condition) (st : Modules.Stage) (site : String) (p : Payload) (keeps : Bool),
    judgeOp5 c = .reject "OP-5" st site p (some (.removeTest keeps)) →
      c.decides (if keeps then c.trueEdge else c.falseEdge) = true

/-! ## Each family's rows, by evaluation -/

theorem rows_add : Op.rows .add = [rowAdd] := rfl
theorem rows_sub : Op.rows .sub = [rowSub] := rfl
theorem rows_mul : Op.rows .mul = [rowMul] := rfl
theorem rows_div : Op.rows .div = [rowDiv] := rfl
theorem rows_rem : Op.rows .rem = [rowRem] := rfl
theorem rows_ineg : Op.rows .ineg = [rowIneg] := rfl
theorem rows_iabs : Op.rows .iabs = [rowIabs] := rfl
theorem rows_ishl : Op.rows .ishl = [rowIshl] := rfl
theorem rows_ishr : Op.rows .ishr = [rowIshr] := rfl
theorem rows_addDefined : Op.rows .addDefined = [rowDefined2] := rfl
theorem rows_subDefined : Op.rows .subDefined = [rowDefined2] := rfl
theorem rows_mulDefined : Op.rows .mulDefined = [rowDefined2] := rfl
theorem rows_divDefined : Op.rows .divDefined = [rowDefined2] := rfl
theorem rows_remDefined : Op.rows .remDefined = [rowDefined2] := rfl
theorem rows_inegDefined : Op.rows .inegDefined = [rowDefined1] := rfl
theorem rows_iabsDefined : Op.rows .iabsDefined = [rowDefined1] := rfl
theorem rows_ishlDefined : Op.rows .ishlDefined = [rowDefinedShift] := rfl
theorem rows_ishrDefined : Op.rows .ishrDefined = [rowDefinedShift] := rfl
theorem rows_addChecked : Op.rows .addChecked = [rowChecked3] := rfl
theorem rows_subChecked : Op.rows .subChecked = [rowChecked3] := rfl
theorem rows_mulChecked : Op.rows .mulChecked = [rowChecked3] := rfl
theorem rows_divChecked : Op.rows .divChecked = [rowCheckedDiv] := rfl
theorem rows_remChecked : Op.rows .remChecked = [rowCheckedDiv] := rfl
theorem rows_inegChecked : Op.rows .inegChecked = [rowChecked1] := rfl
theorem rows_iabsChecked : Op.rows .iabsChecked = [rowChecked1] := rfl
theorem rows_cvt :
    Op.rows .cvt = [rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32] :=
  rfl
theorem rows_cvtChecked : Op.rows .cvtChecked = [rowCvtChecked] := rfl
theorem rows_cvtDefined : Op.rows .cvtDefined = [rowCvtDefined] := rfl
theorem rows_cvtNearest : Op.rows .cvtNearest = [rowCvtNearest] := rfl

/-! ## Applying a family -/

theorem Op.apply_single {o : Op} {row : ScalarRow} (h : o.rows = [row]) (n : NanRule) (targs : List Ty)
    (vs : List Owned) : o.apply n targs vs = row.eval n o targs vs := by
  unfold Op.apply
  rw [h]
  cases hd : row.decode o targs vs <;> simp [List.find?, hd, ScalarRow.eval]

theorem Op.domainAt_single {o : Op} {row : ScalarRow} (h : o.rows = [row]) (targs : List Ty)
    (vs : List Owned) : o.domainAt targs vs = row.domainAt o targs vs := by
  unfold Op.domainAt
  rw [h]
  cases hd : row.decode o targs vs <;> simp [List.find?, hd, ScalarRow.domainAt]

/-- `cvt` at operands: the one of its six rows that the written pair's class
selects. -/
theorem Op.apply_cvt (n : NanRule) (targs : List Ty) (vs : List Owned) :
    Op.apply n .cvt targs vs =
      (decodeConv targs vs).bind fun x =>
        if cvtDomain x.1 x.2.1 x.2.2 then some (cvtValue x.1 x.2.1 x.2.2) else none := by
  unfold Op.apply
  rw [rows_cvt]
  cases h : decodeConv targs vs with
  | none =>
    simp [List.find?, rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt,
      rowCvtF32F64, rowCvtF64F32, cvtRow, h]
  | some x =>
    obtain ⟨s, d, a⟩ := x
    cases hc : convClass s d <;>
      simp [List.find?, ScalarRow.eval, ScalarRow.valueAt, rowCvtSame, rowCvtIntInt, rowCvtIntFloat,
        rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32, cvtRow, h, hc]

/-- `cvt`'s Domain at operands. -/
theorem Op.domainAt_cvt (targs : List Ty) (vs : List Owned) :
    Op.domainAt .cvt targs vs = (decodeConv targs vs).map fun x => cvtDomain x.1 x.2.1 x.2.2 := by
  unfold Op.domainAt
  rw [rows_cvt]
  cases h : decodeConv targs vs with
  | none =>
    simp [List.find?, rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt,
      rowCvtF32F64, rowCvtF64F32, cvtRow, h]
  | some x =>
    obtain ⟨s, d, a⟩ := x
    cases hc : convClass s d <;>
      simp [List.find?, ScalarRow.domainAt, rowCvtSame, rowCvtIntInt, rowCvtIntFloat,
        rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32, cvtRow, h, hc]

/-! ## The proofs -/

theorem rowsDefinedOnDomain : RowsDefinedOnDomain := by
  intro row _ n o targs vs
  refine ⟨fun d hd => ⟨fun hdom => ?_, fun hdom => ?_⟩, fun hd => ?_⟩
  · simp [ScalarRow.eval, hd, hdom]
  · simp [ScalarRow.eval, hd, hdom]
  · simp [ScalarRow.eval, hd]

theorem tableFixedNanBits : TableFixedNanBits := by
  refine ⟨by first | decide +kernel | rfl, ?_⟩
  intro row _ h n n' o targs vs
  unfold ScalarRow.eval ScalarRow.valueAt
  cases hv : row.value with
  | fixed f => rfl
  | nanRule f => simp [ScalarRow.readsNanRule, hv] at h

theorem shiftPowerBounds : ShiftPowerBounds := by
  intro t
  cases t <;> first | decide +kernel | decide

theorem resolutionUnique : ResolutionUnique := by
  intro x
  cases x with
  | op o =>
    cases o <;> first
      | decide +kernel
      | decide
      | simp [OpFamily.ofSpelling?, OpFamily.all, Op.all, WinOp.all, OpFamily.spelling, Op.spelling,
          Op.mode, Op.base, Op.symbolic, ModeWord.text, WinOp.spelling]
  | win w =>
    cases w <;> first
      | decide +kernel
      | decide
      | simp [OpFamily.ofSpelling?, OpFamily.all, Op.all, WinOp.all, OpFamily.spelling, Op.spelling,
          Op.mode, Op.base, Op.symbolic, ModeWord.text, WinOp.spelling]

theorem domainQueriesAgree : DomainQueriesAgree := by
  intro n q targs vs hq
  cases q <;> first | exact absurd hq (by decide) | skip
  case addDefined =>
    show Op.apply n .addDefined targs vs = (Op.domainAt .add targs vs).map Owned.bool
    rw [Op.apply_single rows_addDefined, Op.domainAt_single rows_add]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined2, rowAdd]
    cases int2? vs <;> simp [Op.exactOf]
  case subDefined =>
    show Op.apply n .subDefined targs vs = (Op.domainAt .sub targs vs).map Owned.bool
    rw [Op.apply_single rows_subDefined, Op.domainAt_single rows_sub]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined2, rowSub]
    cases int2? vs <;> simp [Op.exactOf]
  case mulDefined =>
    show Op.apply n .mulDefined targs vs = (Op.domainAt .mul targs vs).map Owned.bool
    rw [Op.apply_single rows_mulDefined, Op.domainAt_single rows_mul]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined2, rowMul]
    cases int2? vs <;> simp [Op.exactOf]
  case divDefined =>
    show Op.apply n .divDefined targs vs = (Op.domainAt .div targs vs).map Owned.bool
    rw [Op.apply_single rows_divDefined, Op.domainAt_single rows_div]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined2, rowDiv]
    cases int2? vs <;> simp [Op.exactOf]
  case remDefined =>
    show Op.apply n .remDefined targs vs = (Op.domainAt .rem targs vs).map Owned.bool
    rw [Op.apply_single rows_remDefined, Op.domainAt_single rows_rem]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined2, rowRem]
    cases int2? vs <;> simp [Op.exactOf]
  case inegDefined =>
    show Op.apply n .inegDefined targs vs = (Op.domainAt .ineg targs vs).map Owned.bool
    rw [Op.apply_single rows_inegDefined, Op.domainAt_single rows_ineg]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined1, rowIneg]
    cases sint1? vs <;> simp
  case iabsDefined =>
    show Op.apply n .iabsDefined targs vs = (Op.domainAt .iabs targs vs).map Owned.bool
    rw [Op.apply_single rows_iabsDefined, Op.domainAt_single rows_iabs]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefined1, rowIabs]
    cases sint1? vs <;> simp
  case ishlDefined =>
    show Op.apply n .ishlDefined targs vs = (Op.domainAt .ishl targs vs).map Owned.bool
    rw [Op.apply_single rows_ishlDefined, Op.domainAt_single rows_ishl]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefinedShift, rowIshl]
    cases intShift? vs <;> simp
  case ishrDefined =>
    show Op.apply n .ishrDefined targs vs = (Op.domainAt .ishr targs vs).map Owned.bool
    rw [Op.apply_single rows_ishrDefined, Op.domainAt_single rows_ishr]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowDefinedShift, rowIshr]
    cases intShift? vs <;> simp
  case cvtDefined =>
    show Op.apply n .cvtDefined targs vs = (Op.domainAt .cvt targs vs).map Owned.bool
    rw [Op.apply_single rows_cvtDefined, Op.domainAt_cvt]
    simp only [ScalarRow.eval, ScalarRow.valueAt, rowCvtDefined]
    cases decodeConv targs vs <;> simp

theorem checkedRowsAgree : CheckedRowsAgree := by
  intro n q targs vs hq
  cases q <;> first | exact absurd hq (by decide) | skip
  case addChecked =>
    show (∀ z, Op.apply n .add targs vs = some z → Op.apply n .addChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .add targs vs = some false → (Op.apply n .addChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_addChecked, Op.apply_single rows_add, Op.domainAt_single rows_add]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowChecked3, rowAdd]
    cases int2? vs with
    | none => simp
    | some d =>
      by_cases h : exactDomain .add d.1 d.2.1 d.2.2 = true <;>
        simp [Op.exactOf, h, isErrValue, errValue, okValue]
  case subChecked =>
    show (∀ z, Op.apply n .sub targs vs = some z → Op.apply n .subChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .sub targs vs = some false → (Op.apply n .subChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_subChecked, Op.apply_single rows_sub, Op.domainAt_single rows_sub]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowChecked3, rowSub]
    cases int2? vs with
    | none => simp
    | some d =>
      by_cases h : exactDomain .sub d.1 d.2.1 d.2.2 = true <;>
        simp [Op.exactOf, h, isErrValue, errValue, okValue]
  case mulChecked =>
    show (∀ z, Op.apply n .mul targs vs = some z → Op.apply n .mulChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .mul targs vs = some false → (Op.apply n .mulChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_mulChecked, Op.apply_single rows_mul, Op.domainAt_single rows_mul]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowChecked3, rowMul]
    cases int2? vs with
    | none => simp
    | some d =>
      by_cases h : exactDomain .mul d.1 d.2.1 d.2.2 = true <;>
        simp [Op.exactOf, h, isErrValue, errValue, okValue]
  case divChecked =>
    show (∀ z, Op.apply n .div targs vs = some z → Op.apply n .divChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .div targs vs = some false → (Op.apply n .divChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_divChecked, Op.apply_single rows_div, Op.domainAt_single rows_div]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowCheckedDiv, rowDiv]
    cases int2? vs with
    | none => simp
    | some d =>
      by_cases h : exactDomain .div d.1 d.2.1 d.2.2 = true
      · have hb : d.2.2 ≠ 0 := by
          intro hb
          simp [exactDomain, divDomain, hb] at h
        simp [Op.exactOf, h, hb, okValue]
      · by_cases hb : d.2.2 = 0
        · simp [hb, isErrValue, errValue, exactDomain, divDomain]
        · simp [Op.exactOf, h, hb, isErrValue, errValue]
  case remChecked =>
    show (∀ z, Op.apply n .rem targs vs = some z → Op.apply n .remChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .rem targs vs = some false → (Op.apply n .remChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_remChecked, Op.apply_single rows_rem, Op.domainAt_single rows_rem]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowCheckedDiv, rowRem]
    cases int2? vs with
    | none => simp
    | some d =>
      by_cases h : exactDomain .rem d.1 d.2.1 d.2.2 = true
      · have hb : d.2.2 ≠ 0 := by
          intro hb
          simp [exactDomain, divDomain, hb] at h
        simp [Op.exactOf, h, hb, okValue]
      · by_cases hb : d.2.2 = 0
        · simp [hb, isErrValue, errValue, exactDomain, divDomain]
        · simp [Op.exactOf, h, hb, isErrValue, errValue]
  case inegChecked =>
    show (∀ z, Op.apply n .ineg targs vs = some z → Op.apply n .inegChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .ineg targs vs = some false → (Op.apply n .inegChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_inegChecked, Op.apply_single rows_ineg, Op.domainAt_single rows_ineg]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowChecked1, rowIneg]
    cases sint1? vs with
    | none => simp
    | some d =>
      by_cases h : unaryDomain d.1 d.2 = true <;> simp [Op.exactOf, h, isErrValue, errValue, okValue]
  case iabsChecked =>
    show (∀ z, Op.apply n .iabs targs vs = some z → Op.apply n .iabsChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .iabs targs vs = some false → (Op.apply n .iabsChecked targs vs).map isErrValue = some true)
    rw [Op.apply_single rows_iabsChecked, Op.apply_single rows_iabs, Op.domainAt_single rows_iabs]
    simp only [ScalarRow.eval, ScalarRow.domainAt, ScalarRow.valueAt, rowChecked1, rowIabs]
    cases sint1? vs with
    | none => simp
    | some d =>
      by_cases h : unaryDomain d.1 d.2 = true <;> simp [Op.exactOf, h, isErrValue, errValue, okValue]
  case cvtChecked =>
    show (∀ z, Op.apply n .cvt targs vs = some z → Op.apply n .cvtChecked targs vs = some (okValue z)) ∧
      (Op.domainAt .cvt targs vs = some false → (Op.apply n .cvtChecked targs vs).map isErrValue = some true)
    rw [Op.apply_cvt, Op.domainAt_cvt, Op.apply_single rows_cvtChecked]
    simp only [ScalarRow.eval, ScalarRow.valueAt, rowCvtChecked]
    cases decodeConv targs vs with
    | none => simp
    | some x =>
      by_cases h : cvtDomain x.1 x.2.1 x.2.2 = true <;> simp [h, isErrValue, errValue, okValue]

theorem nearestAgreesWithExact : NearestAgreesWithExact := by
  intro n targs vs s d a z hd hf hz
  rw [Op.apply_cvt, hd] at hz
  rw [Op.apply_single rows_cvtNearest]
  simp only [ScalarRow.eval, ScalarRow.valueAt, rowCvtNearest, hd, hf, nearestValue]
  by_cases hc : cvtDomain s d a = true <;> simp_all

/-! ## The exchange of a place with itself -/

theorem Parts.set?_of_get? : ∀ (ps : Parts) (i : Nat) (x : Owned),
    ps.get? i = some (some x) → ps.set? i (some x) = some ps
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .vacant r, n + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, Parts.set?_of_get? r n x h]
  | .full v r, 0, x, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    simp [Parts.set?, h]
  | .full v r, n + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, Parts.set?_of_get? r n x h]

theorem Owned.setAt_of_at? : ∀ (rest : Path) (v : Owned) (i : Nat) (x : Owned),
    v.at? (i :: rest) = some x → v.setAt (i :: rest) (some x) = some v := by
  intro rest
  induction rest with
  | nil =>
    intro v i x hx
    cases v
    case agg hp tg ps =>
      cases hg : ps.get? i with
      | none => simp [Owned.at?, hg] at hx
      | some o =>
        cases o with
        | none => simp [Owned.at?, hg] at hx
        | some c =>
          simp [Owned.at?, hg] at hx
          rw [← hx]
          simp [Owned.setAt, Parts.set?_of_get? ps i c hg]
    case keyed s =>
      have e : s.get i = some x := by
        cases hg : s.get i <;> simpa [Owned.at?, hg] using hx
      rw [Owned.setAt, ← e]
      exact s.set_get i
    all_goals simp [Owned.at?] at hx
  | cons j rest ih =>
    intro v i x hx
    cases v
    case agg hp tg ps =>
      cases hg : ps.get? i with
      | none => simp [Owned.at?, hg] at hx
      | some o =>
        cases o with
        | none => simp [Owned.at?, hg] at hx
        | some c =>
          simp only [Owned.at?, hg] at hx
          simp [Owned.setAt, hg, ih c j x hx, Parts.set?_of_get? ps i c hg]
    case keyed s =>
      cases hg : s.get i with
      | none => simp [Owned.at?, hg] at hx
      | some c =>
        simp only [Owned.at?, hg] at hx
        have he := s.set_get i
        rw [hg] at he
        simp [Owned.setAt, hg, ih c j x hx, he]
    all_goals simp [Owned.at?] at hx

/-- Filtering by a predicate every sought element meets leaves the first
sought element where it was. -/
theorem find?_filter_of_imp {β : Type} (l : List β) (p q : β → Bool) (hpq : ∀ b, q b = true → p b = true) :
    (l.filter p).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hq : q a with
    | true =>
      have hp := hpq a hq
      simp only [List.filter, List.find?, hp, hq]
    | false =>
      cases hp : p a with
      | true => simp only [List.filter, List.find?, hp, hq, ih]
      | false => simp only [List.filter, List.find?, hp, hq, ih]

theorem Store.root?_setRoot_ne (s : Store) (r r' : Root) (w : Option Held) (hr : r' ≠ r) :
    (s.setRoot r w).root? r' = s.root? r' := by
  have key : (s.roots.filter fun e => e.1 != r).find? (fun e => e.1 == r') =
      s.roots.find? fun e => e.1 == r' := by
    apply find?_filter_of_imp
    intro e he
    simp at he
    simp [he, hr]
  have hne : (r == r') = false := by simpa using Ne.symm hr
  cases w with
  | none => simp only [Store.setRoot, Store.root?, key]
  | some h => simp only [Store.setRoot, Store.root?, List.find?, hne, key]

theorem Store.root?_setRoot_same (s : Store) (r : Root) (h : Held) :
    (s.setRoot r (some h)).root? r = some h := by
  simp [Store.setRoot, Store.root?]

theorem Store.get?_of_roots {s s' : Store} (e : ∀ r, s'.root? r = s.root? r) (p : Place) :
    s'.get? p = s.get? p := by
  unfold Store.get?
  rw [e p.root]

/-- Putting into a place the value it holds leaves every root's content
unchanged. -/
theorem Store.put_same (s : Store) (p : Place) (a : Held) (s' : Store) (hg : s.get? p = some a)
    (hp : s.put p (some a) = some s') : ∀ r, s'.root? r = s.root? r := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    simp only [Store.get?] at hg
    simp only [Store.put, Option.some.injEq] at hp
    subst hp
    intro r
    by_cases hr : r = root
    · rw [hr, Store.root?_setRoot_same, hg]
    · exact Store.root?_setRoot_ne s root r _ hr
  | cons i rest =>
    cases hroot : s.root? root with
    | none => simp [Store.get?, hroot] at hg
    | some held =>
      cases held with
      | ref q => simp [Store.get?, hroot] at hg
      | range b es => simp [Store.get?, hroot] at hg
      | owned v =>
        cases hat : v.at? (i :: rest) with
        | none => simp [Store.get?, hroot, hat] at hg
        | some x =>
          simp [Store.get?, hroot, hat] at hg
          subst hg
          have hset := Owned.setAt_of_at? rest v i x hat
          simp [Store.put, hroot, hset] at hp
          subst hp
          intro r
          by_cases hr : r = root
          · rw [hr, Store.root?_setRoot_same, hroot]
          · exact Store.root?_setRoot_ne s root r _ hr

theorem exchangeSamePlaceUnchanged : ExchangeSamePlaceUnchanged := by
  intro s s' p h
  unfold exchange at h
  cases hg : s.get? p with
  | none => simp [hg] at h
  | some a =>
    cases h1 : s.put p (some a) with
    | none => simp [hg, h1] at h
    | some s1 =>
      simp only [hg, h1] at h
      have e1 := Store.put_same s p a s1 hg h1
      have hg1 : s1.get? p = some a := by rw [Store.get?_of_roots e1]; exact hg
      have e2 := Store.put_same s1 p a s' hg1 h
      intro r
      rw [e2 r, e1 r]

end Kernel
