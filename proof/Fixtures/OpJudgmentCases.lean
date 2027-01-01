import Fixtures.WindowVectors

/-!
# Chapter 8's judgments and facts at type parameters, mixed windows and keys

Guards of part L5 at the places where a judgment or a fact list depends on
more than one concrete type: a conversion whose written endpoint is a type
parameter, judged at every pair its bound admits [OP-17]; the facts a row
publishes at a type parameter, which read no one type's range, and the
separate "when" clauses of `iand` and `ior` [OP-17]; the facts of `append`
and `split_off` between windows of two shapes, each window's head kept only
where it is a ring [OP-10], and page and key subscripts [OP-4]. Each expected
result is read from the specification's rule or table row the comment names.
-/

namespace OpJudgmentCases

open Kernel

def inv0 : Inventory := Inventory.of []

/-- The type parameter T, bounded to admit only integer types. -/
def tT : Ty := .param 0
def intBound : List Bound := [.int]

def i8t : Ty := IntTy.i8.ty
def i32t : Ty := IntTy.i32.ty
def u32t : Ty := IntTy.u32.ty

/-- A derivation that derives nothing, and one that derives every relation. -/
def deriveNone (_ : Rel) : DerivedAs := .unproved
def deriveAll (_ : Rel) : DerivedAs := .derived

/-! ## A conversion at a type parameter (OP-17) -/

/-- `cvt::<T, d>(x)`, x constant where `consts` holds its value. -/
def genericCvt (d : Ty) (consts : List (Option Owned) := []) : Occurrence :=
  { op := .cvt, targs := [tT, d], tys := [tT], ctx := { tys := [tT], targs := [tT, d] }, consts := consts }

-- At T = i64 the Domain of `cvt::<T, i8>` is -128 <= x <= 127, which nothing
-- derives for a non-constant x: unproved, though T = i8 is one of the pairs.
#guard match judgeOp17 inv0 intBound deriveNone false (genericCvt i8t) with
  | .reject "OP-17" .semantic "node" (.obligation _ .unproved) _ => true
  | _ => false
-- Where every pair's Domain is derived, the atom is derived.
#guard (judgeOp17 inv0 intBound deriveAll false (genericCvt i8t)).accepts
-- A constant 5 is in i8's range at every pair; a constant 300 is not.
#guard (judgeOp17 inv0 intBound deriveNone false (genericCvt i8t [some (.int 64 true 5)])).accepts
#guard match judgeOp17 inv0 intBound deriveNone false (genericCvt i8t [some (.int 64 true 300)]) with
  | .reject "OP-17" .semantic "node" (.obligation _ _) _ => true
  | _ => false

/-- The relation language's setting with the table's rows, T bounded. -/
def settingT : RelSetting := factSetting inv0 intBound Layouts.machine

-- `cvt::<T, T>` is always at every pair, so a relation may name its value;
-- `cvt::<T, i8>` is not.
#guard settingT.rowTotal "cvt" [tT, tT]
#guard !settingT.rowTotal "cvt" [tT, i8t]
-- Between two integer types it is a value where the destination's range holds
-- the source's [REL-2], and to a float type where that type represents every
-- integer of the source: 2^24 bounds `f32`'s and 2^53 `f64`'s.
#guard settingT.rowTotal "cvt" [IntTy.u32.ty, IntTy.u64.ty]
#guard settingT.rowTotal "cvt" [IntTy.u8.ty, IntTy.i16.ty]
#guard !settingT.rowTotal "cvt" [IntTy.u64.ty, IntTy.u32.ty]
#guard !settingT.rowTotal "cvt" [IntTy.i8.ty, IntTy.u64.ty]
#guard !settingT.rowTotal "cvt" [IntTy.u32.ty, IntTy.i32.ty]
#guard settingT.rowTotal "cvt" [IntTy.i16.ty, FloatFmt.f32.ty]
#guard !settingT.rowTotal "cvt" [IntTy.i32.ty, FloatFmt.f32.ty]
#guard settingT.rowTotal "cvt" [IntTy.u32.ty, FloatFmt.f64.ty]
#guard !settingT.rowTotal "cvt" [IntTy.u64.ty, FloatFmt.f64.ty]

/-! ## Facts at a type parameter, and separate clauses (OP-17) -/

/-- The facts a step publishes: each "when C" fact whose condition held,
opened, and every other fact as it is. -/
def published : ResultFact → List ResultFact
  | .whenC true f => published f
  | .whenC false _ => []
  | f => [f]

def isWhenG : ResultFact → Bool
  | .whenG _ _ => true
  | _ => false

/-- How many "when G" clauses a row publishes at a step. -/
def clauses (row : ScalarRow) (o : Op) (c : FactCtx) : Nat :=
  ((row.facts o c).flatMap published).countP isWhenG

/-- Two operands of type T with no interval read. -/
def atT : FactCtx := { tys := [tT, tT] }

-- The "when G" clauses of each row's Result facts read only the operand values,
-- not T's width or range, so they are published at T: `/` 1, `%` 3, `ishr` and
-- `ishr.wrap` 1, `+sat` 2, `-sat` 1, `*sat` 2, `imulhi` 2, `iand` 2, `ior` 2.
#guard [clauses rowDiv .div atT, clauses rowRem .rem atT,
        clauses rowIshr .ishr { tys := [tT, u32t] }, clauses rowIshrWrap .ishrWrap { tys := [tT, u32t] },
        clauses rowAddSat .addSat atT, clauses rowSubSat .subSat atT, clauses rowMulSat .mulSat atT,
        clauses rowImulhi .imulhi atT, clauses rowIand .iand atT, clauses rowIor .ior atT] ==
  [1, 3, 1, 1, 2, 1, 2, 2, 2, 2]
-- `ipopcount`'s "when a0 >= 0" interval names a `u32` result and a's interval
-- alone, so at T with a in [1, 7] it is published: 1 <= r and r <= 3.
#guard ((rowIpopcount.facts .ipopcount { tys := [tT], itvs := [some ⟨1, 7⟩] }).flatMap published).length == 2

/-- Two `i32` operands each in [-5, 5]. -/
def mixedSigns : FactCtx := { tys := [i32t, i32t], itvs := [some ⟨-5, 5⟩, some ⟨-5, 5⟩] }

-- `iand`'s "when a >= 0" and "when b >= 0" clauses, and `ior`'s "when a >= 0
-- and b >= 0", are their own clauses, published whatever the intervals.
#guard clauses rowIand .iand mixedSigns == 2
#guard clauses rowIor .ior mixedSigns == 2

/-! ## Windows of two shapes (OP-10) -/

/-- The relation language's setting with the machine's layout. -/
def setting0 : RelSetting := factSetting inv0 [] Layouts.machine

-- A `Slots` window has no head measure; a `Ring` has one.
#guard !setting0.hasMeasure WindowVectors.slotsTy "head"
#guard setting0.hasMeasure WindowVectors.ringTy "head"

/-- The facts of a row that hold of its windows before and after it, or the
failures. -/
def factFails (what : String) (row : WindowRow) (tys : List Ty) (vs : Option (List Owned)) : List String :=
  match vs with
  | none => [s!"{what}: a window not stored"]
  | some vs =>
    match row.eval Layouts.machine tys vs with
    | none => [s!"{what}: the row gives no value"]
    | some res =>
      (row.facts tys).filterMap fun r =>
        let env := winEnv row tys vs res
        if evalRel setting0 (factFrame inv0 [] Layouts.machine env) r == some true then none
        else some s!"{what}: a fact does not hold"

/-- `append` and `split_off` between a `Slots` and a `Ring`, each way. -/
def mixedFails : List String :=
  let slots := WindowVectors.mk WindowVectors.slotsTy [1, 2] 6 0
  let ring := WindowVectors.mk WindowVectors.ringTy [3, 4] 5 3
  factFails "append a ring to slots" winAppend [WindowVectors.slotsTy, WindowVectors.ringTy]
      ([slots, ring].mapM id) ++
    factFails "append slots to a ring" winAppend [WindowVectors.ringTy, WindowVectors.slotsTy]
      ([ring, slots].mapM id) ++
    factFails "split_off a ring into slots" winSplitOff
      [WindowVectors.ringTy, WindowVectors.u64t, WindowVectors.slotsTy]
      ([ring, some (WindowVectors.u64 1), slots].mapM id) ++
    factFails "split_off slots into a ring" winSplitOff
      [WindowVectors.slotsTy, WindowVectors.u64t, WindowVectors.ringTy]
      ([slots, some (WindowVectors.u64 1), ring].mapM id)

#guard mixedFails == []

/-! ## A page selector and an element of the same window [TYPE-12, OP-4] -/

-- Both sites select from the same base. The judgment supplies its measure.
private def pagedSite (run : Bool) : SubscriptSite :=
  { base := Ty.prelude "Paged" [Ty.u64], offset := Ty.u64, run, use := .borrowPlace,
    offsetTerm := .name "k", baseTerm := .name "w" }

private def answerBound (measure : String) (answer : DerivedAs) : Rel → DerivedAs
  | .cmp .lt (.name "k") (.measure (.name "w") m) => if m == measure then answer else .unproved
  | _ => .unproved

#guard match judgeOp4 inv0 deriveNone (pagedSite true) with
  | .reject "OP-4" .semantic "offset" (.subscript (.bounds .unproved)) _ => true
  | _ => false
#guard match judgeOp4 inv0 (answerBound "len" .derived) (pagedSite true) with
  | .reject "OP-4" .semantic "offset" (.subscript (.bounds .unproved)) _ => true
  | _ => false
#guard (judgeOp4 inv0 (answerBound "pages.len" .derived) (pagedSite true)).accepts
#guard match judgeOp4 inv0 (answerBound "pages.len" .refuted) (pagedSite true) with
  | .reject "OP-4" .semantic "offset" (.subscript (.bounds .refuted)) _ => true
  | _ => false

-- A type-fixed length term is for a base with a fixed length: a page
-- selector over Paged owes the page count whatever term the site carries.
#guard (judgeOp4 inv0 (answerBound "pages.len" .derived)
  { pagedSite true with lenTerm := some (.lit 64 false 4) }).accepts
#guard match judgeOp4 inv0 (answerBound "pages.len" .refuted)
    { pagedSite true with lenTerm := some (.lit 64 false 4) } with
  | .reject "OP-4" .semantic "offset" (.subscript (.bounds .refuted)) _ => true
  | _ => false
-- The page count is owed at the selector alone: an offset of another
-- type is refused at the offset before any derivation is asked.
#guard match judgeOp4 inv0 (answerBound "pages.len" .derived) { pagedSite true with offset := Ty.u8 } with
  | .reject "OP-4" .semantic "offset" (.subscript (.offset _)) _ => true
  | _ => false

-- A flat element and a segment index both owe a bound against len.
#guard (judgeOp4 inv0 (answerBound "len" .derived) (pagedSite false)).accepts
#guard !(judgeOp4 inv0 (answerBound "pages.len" .derived) (pagedSite false)).accepts
#guard (judgeOp4 inv0 (answerBound "len" .derived)
  { pagedSite true with base := Ty.prelude "Segments" [Ty.u64] }).accepts

private def projectedPageBound : Bool :=
  let base := Term.field (.deref (.name "boxed")) "inner"
  let page := Term.index (.field base "pages") (.name "k")
  let first : SubscriptSite := { pagedSite true with baseTerm := base }
  let second : SubscriptSite :=
    { first with base := .run false Ty.u64, baseTerm := page, offsetTerm := .name "i",
                 run := false, inTarget := true }
  let derive : Rel → DerivedAs := fun
    | .cmp .lt (.name "k") (.measure (.field (.deref (.name "boxed")) "inner") "pages.len") => .derived
    | .cmp .lt (.name "i") (.measure (.index (.field (.field (.deref (.name "boxed")) "inner") "pages") (.name "k")) "len") => .derived
    | _ => .unproved
  ([SubscriptUse.borrowPlace, .lengthBase, .subscriptBase].all fun use =>
    (judgeOp4 inv0 derive { first with use }).accepts) &&
    !(judgeOp4 inv0 derive { first with use := .other }).accepts &&
    (judgeOp4 inv0 derive second).accepts

#guard projectedPageBound

/-! ## A key subscript's offset (OP-4) -/

/-- A subscript of a `ConcurrentHashMap<u64>`, whose cell holds an entry under
every key, with an offset of the given type. -/
def keySite (offset : Ty) : SubscriptSite :=
  { base := Ty.prelude "ConcurrentHashMap" [Ty.u64], offset := offset, offsetTerm := .name "k",
    baseTerm := .name "map" }

-- A `u64` offset is outside the key cell's offset types, and is refused at the
-- offset whatever the derivation gives.
#guard match judgeOp4 inv0 deriveAll (keySite Ty.u64) with
  | .reject "OP-4" .semantic "offset" (.subscript (.offset _)) _ => true
  | _ => false
-- A byte-run reference `&[u8]` is admitted and owes nothing.
#guard (judgeOp4 inv0 deriveNone (keySite (.run false Ty.u8))).accepts
-- A key-set place that is not a borrow's complete place is refused.
#guard match judgeOp4 inv0 deriveAll (keySite (Ty.prelude "KeySet")) with
  | .reject "OP-4" .semantic "offset" (.subscript (.offset _)) _ => true
  | _ => false
-- A key-set place written as the complete place of a borrow is admitted and
-- owes nothing.
#guard (judgeOp4 inv0 deriveNone { keySite (Ty.prelude "KeySet") with use := .borrowPlace }).accepts

/-! ## What a decided condition's disposition is (OP-5) -/

/-- A condition the basis decides true, whose deletion leaves `kept` of the
branch it selects. -/
def decidedCondition (kept : KeptBranch) : Condition :=
  { ty := Ty.bool, decides := fun | .cmp .eq _ _ => true | _ => false,
    trueEdge := .cmp .eq (.lit 8 false 0) (.lit 8 false 0),
    falseEdge := .cmp .ne (.lit 8 false 0) (.lit 8 false 0), kept := fun _ => kept }

def redundantAt (kept : KeptBranch) : Bool :=
  match judgeOp5 (decidedCondition kept) with
  | .reject "OP-5" .semantic "expression" (.condition (.redundant true)) (some (.removeTest true)) => true
  | _ => false

def decidedAt (kept : KeptBranch) : Bool :=
  match judgeOp5 (decidedCondition kept) with
  | .reject "OP-5" .semantic "expression" (.condition (.decided true)) (some (.removeTest true)) => true
  | _ => false

-- The deletion leaves a block of its own, whatever the block ends.
#guard redundantAt { workingRelease := true, competes := true, binds := true, delivers := true }
-- The statements move out: nothing bound, or one last delivery.
#guard redundantAt { inEnclosing := true }
#guard redundantAt { inEnclosing := true, binds := true }
#guard redundantAt { inEnclosing := true, binds := true, delivers := true, lastAlone := true }
-- A delivery before the last statement, and a release or a join that would
-- run later.
#guard decidedAt { inEnclosing := true, binds := true, delivers := true }
#guard decidedAt { inEnclosing := true, workingRelease := true }
-- A name of the branch that a later statement of the enclosing block declares.
#guard decidedAt { inEnclosing := true, competes := true }
#guard decidedAt { inEnclosing := true, delaysJoin := true }
-- A call the condition makes would go with the test, whatever the branch is.
#guard match judgeOp5 { decidedCondition {} with callsFunction := true } with
  | .reject "OP-5" .semantic "expression" (.condition (.decided true)) (some (.removeTest true)) => true
  | _ => false
-- A join moves whatever the deletion leaves the branch, as where a dead later
-- link of a chain is all that joins a strand started before the chain.
#guard decidedAt { delaysJoin := true }
#guard decidedAt { inEnclosing := true, binds := true, delivers := true, lastAlone := true, workingRelease := true }

end OpJudgmentCases
