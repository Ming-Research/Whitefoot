module

public import Whitefoot.Types

/-!
# The type property table (TYPE-12)

Each column of the table is an inductive whose constructors are exactly the
column's values in the table of values; each value's meaning is the
definition below that reads it. Each row of the table is one `TypeRow`, and
`rowOf` gives every type exactly one row: the row that names it, or the row of
its class. `lake exe theorems` checks each row and each column's values
against the specification's text, cell by cell (`Theorems.lean`).
-/

@[expose] public section


namespace Kernel

/-- The values of the column Parts. -/
inductive PartsCell where
  | noStep
  | fieldsOwned
  | payloadFieldsOwned
  | elementsOwned
  | contentOwned
  | entriesOwned
  | stateReached
  | valueReached
  | entriesReached
  | elementsReached
  | byArgument
  deriving DecidableEq, Repr

/-- The values of the column Copy; `na` is `-`. -/
inductive CopyCell where
  | yes
  | no
  | byParts
  | byBound
  | na
  deriving DecidableEq, Repr

/-- The values of the column Drop. -/
inductive DropCell where
  | yes
  | byParts
  | asState
  | byBound
  | na
  deriving DecidableEq, Repr

/-- The values of the column `==`. -/
inductive EqCell where
  | yes
  | no
  | byParts
  | byBound
  | na
  deriving DecidableEq, Repr

/-- The values of the column Placement. -/
inductive PlacementCell where
  | any
  | anyButConst
  | cellContent
  | byArgument
  | noPlace
  deriving DecidableEq, Repr

/-- The values of the column Storage. -/
inductive StorageCell where
  | inline
  | cell
  | inACell
  | inACellWithPages
  | staticAtZero
  | runtime
  | byArgument
  | na
  deriving DecidableEq, Repr

/-- The values of the column Subscript. -/
inductive SubscriptCell where
  | noSubscript
  | offset
  | entryOffset
  | key
  | segmentOffset
  | page
  | injective
  | contiguous
  deriving DecidableEq, Repr

/-- The values of the column Measures. -/
inductive MeasureCell where
  | noMeasure
  | lenConstant
  | lenExact
  | lenBounded
  | capConstant
  | capExact
  | headBounded
  | bytesBounded
  | runLen
  | pageCount
  deriving DecidableEq, Repr

/-- The values of the column Release does work. -/
inductive ReleaseCell where
  | no
  | parts
  | partsThenCell
  | partsThenPages
  | partsThenStorage
  | storage
  | handle
  | byBound
  | na
  deriving DecidableEq, Repr

/-- The values of the column Changes by itself. -/
inductive ChangesCell where
  | yes
  | no
  | byHostTable
  | byArgument
  | na
  deriving DecidableEq, Repr

/-- The values of the column Settles once. -/
inductive SettlesCell where
  | yes
  | no
  | byHostTable
  | na
  deriving DecidableEq, Repr

/-- The values of the column Shared access. -/
inductive SharedCell where
  | noAccess
  | sharedHandle
  | oneWordCell
  | hostHandle
  | byArgument
  | na
  deriving DecidableEq, Repr

/-- The values of the column Layout ceiling; `pair` is `(N, N)`. -/
inductive LayoutCell where
  | pair (size align : Nat)
  | fieldsInSequence
  | tagThenPayloads
  | elementsRepeated
  | elementsRepeatedThenWord
  | elementsRepeatedThenTwoWords
  | byArgument
  | na
  deriving DecidableEq, Repr

/-- The values of the column Reference origin. -/
inductive OriginCell where
  | noOrigin
  | range
  | run
  deriving DecidableEq, Repr

-- spec TYPE-12 c58c07a90a1972fa
-- spec TYPE-12 e4362c315be83e78
/-- A row of the type property table. `form` is its Type form cell as
written: type forms in code with their arguments, or a class of types in
words. Every other cell is one value of its column, or, in the columns
Storage, Subscript and Measures, several joined by `; `; a cell holds a value
when it is that value or has it among its values. -/
structure TypeRow where
  form : String
  parts : PartsCell
  copy : CopyCell
  drop : DropCell
  eq : EqCell
  placement : PlacementCell
  storage : List StorageCell
  subscript : List SubscriptCell
  measures : List MeasureCell
  release : ReleaseCell
  changes : ChangesCell
  settles : SettlesCell
  shared : SharedCell
  layout : LayoutCell
  origin : OriginCell
  deriving Repr

/-! ## The rows -/

namespace Rows

-- spec TYPE-12 89535ced807395cd
def i8 : TypeRow :=
  { form := "`i8`, `u8`", parts := .noStep, copy := .yes, drop := .yes, eq := .yes,
    placement := .any, storage := [.inline], subscript := [.noSubscript], measures := [.noMeasure],
    release := .no, changes := .no, settles := .no, shared := .noAccess, layout := .pair 1 1, origin := .noOrigin }

-- spec TYPE-12 8e27bd5e1c6bdcb3
def i16 : TypeRow := { i8 with form := "`i16`, `u16`", layout := .pair 2 2 }

-- spec TYPE-12 17d7a331f305aacb
def i32 : TypeRow := { i8 with form := "`i32`, `u32`", layout := .pair 4 4 }

-- spec TYPE-12 55a32f03e268b52d
def i64 : TypeRow := { i8 with form := "`i64`, `u64`", layout := .pair 8 8 }

-- spec TYPE-12 0d3c881f65791aa8
def f32 : TypeRow := { i8 with form := "`f32`", eq := .no, layout := .pair 4 4 }

-- spec TYPE-12 7a57f4181c4c05e7
def f64 : TypeRow := { i8 with form := "`f64`", eq := .no, layout := .pair 8 8 }

-- spec TYPE-12 3a1d98cc1d3816db
def unit : TypeRow := { i8 with form := "`unit`" }

-- spec TYPE-12 b4bc15604936d779
def struct_ : TypeRow :=
  { form := "a struct that is not opaque", parts := .fieldsOwned, copy := .byParts,
    drop := .byParts, eq := .byParts, placement := .any, storage := [.inline],
    subscript := [.noSubscript], measures := [.noMeasure], release := .parts, changes := .no, settles := .no,
    shared := .noAccess, layout := .fieldsInSequence, origin := .noOrigin }

-- spec TYPE-12 4e9a35b31bf6cf1d
def enum_ : TypeRow :=
  { struct_ with form := "an enum", parts := .payloadFieldsOwned, layout := .tagThenPayloads }

-- spec TYPE-12 78a1e7c0c4829931
def opaqueFields : TypeRow :=
  { struct_ with
    form := "an opaque struct with fields that no row names",
    placement := .anyButConst, changes := .byHostTable, settles := .byHostTable }

-- spec TYPE-12 4111fabcac97f7ae
def opaqueFieldless : TypeRow :=
  { struct_ with
    form := "a fieldless opaque struct that no row names", parts := .noStep,
    placement := .anyButConst, release := .no, changes := .byHostTable, settles := .byHostTable, layout := .pair 32 16 }

-- spec TYPE-12 989d01e5ad5b77af
def arrayConst : TypeRow :=
  { form := "`Array<T, N>`", parts := .elementsOwned, copy := .byParts, drop := .byParts,
    eq := .byParts, placement := .any, storage := [.inline],
    subscript := [.offset, .injective, .contiguous], measures := [.lenConstant],
    release := .parts, changes := .no, settles := .no, shared := .noAccess, layout := .elementsRepeated,
    origin := .range }

-- spec TYPE-12 c0dd4abc89c77c43
def arrayRuntime : TypeRow :=
  { arrayConst with
    form := "`Array<T>`", copy := .no, eq := .no, placement := .cellContent,
    storage := [.inACell, .staticAtZero], measures := [.lenExact], layout := .pair 16 8 }

-- spec TYPE-12 dfca338b921482ba
def slotsConst : TypeRow :=
  { arrayConst with
    form := "`Slots<T, N>`", eq := .no, placement := .anyButConst,
    measures := [.lenExact, .capConstant], layout := .elementsRepeatedThenWord }

-- spec TYPE-12 4583e18de3a81d88
def slotsRuntime : TypeRow :=
  { arrayRuntime with
    form := "`Slots<T>`", copy := .byParts, measures := [.lenExact, .capExact],
    layout := .pair 24 8 }

-- spec TYPE-12 323aa31911addb81
def ringConst : TypeRow :=
  { slotsConst with
    form := "`Ring<T, N>`", subscript := [.offset, .injective],
    measures := [.lenExact, .capConstant, .headBounded], layout := .elementsRepeatedThenTwoWords,
    origin := .noOrigin }

-- spec TYPE-12 4898ed220359ba44
def ringRuntime : TypeRow :=
  { slotsRuntime with
    form := "`Ring<T>`", subscript := [.offset, .injective],
    measures := [.lenExact, .capExact, .headBounded], layout := .pair 32 8, origin := .noOrigin }

-- spec TYPE-12 f2453b54efd49d80
def segments : TypeRow :=
  { arrayRuntime with
    form := "`Segments<T>`", copy := .byParts, storage := [.inACell],
    subscript := [.segmentOffset, .injective, .contiguous], measures := [.lenExact],
    origin := .noOrigin }

-- spec TYPE-12 2d8d9c9bbacf781c
def paged : TypeRow :=
  { arrayRuntime with
    form := "`Paged<T>`", copy := .byParts, storage := [.inACellWithPages, .staticAtZero],
    subscript := [.offset, .injective, .page], measures := [.lenExact, .capExact, .pageCount],
    release := .partsThenPages, layout := .pair 32 8, origin := .run }

-- spec TYPE-12 3553a65bb5b4dfd6
def box : TypeRow :=
  { form := "`Box<T>`", parts := .contentOwned, copy := .byParts, drop := .byParts, eq := .no,
    placement := .anyButConst, storage := [.cell], subscript := [.noSubscript],
    measures := [.noMeasure], release := .partsThenCell, changes := .no, settles := .no, shared := .noAccess,
    layout := .pair 8 8, origin := .noOrigin }

-- spec TYPE-12 172f3b3841ee947f
def shared : TypeRow :=
  { box with
    form := "`Shared<T>`", parts := .stateReached, drop := .asState, eq := .byParts,
    storage := [.runtime], release := .handle, shared := .sharedHandle }

-- spec TYPE-12 1711d46344425a85
def sharedRead : TypeRow := { shared with form := "`SharedRead<T>`", drop := .byParts }

-- spec TYPE-12 4e1908570bc05987
def frozen : TypeRow :=
  { sharedRead with form := "`Frozen<T>`", parts := .valueReached, shared := .noAccess }

-- spec TYPE-12 089add23f56cd05d
def concurrentHashMap : TypeRow :=
  { frozen with
    form := "`ConcurrentHashMap<V>`", parts := .entriesOwned, subscript := [.key],
    release := .partsThenStorage }

-- spec TYPE-12 3e47eb284fba2a5e
def keySet : TypeRow :=
  { frozen with
    form := "`KeySet`", parts := .noStep,
    measures := [.lenBounded, .bytesBounded], release := .storage, layout := .pair 16 8 }

-- spec TYPE-12 5a7b882a49423f42
def entries : TypeRow :=
  { frozen with
    form := "`Entries<V>`", parts := .entriesReached, subscript := [.entryOffset, .injective],
    measures := [.lenExact], release := .no, layout := .pair 24 8 }

-- spec TYPE-12 e6a419b19ad6749d
def decisionCell : TypeRow :=
  { frozen with form := "`DecisionCell`", parts := .noStep, shared := .oneWordCell }

-- spec TYPE-12 29ff733f421ceeb9
def runSlice : TypeRow :=
  { form := "the run a `&[T]` names", parts := .elementsReached, copy := .na, drop := .na,
    eq := .na, placement := .noPlace, storage := [.na], subscript := [.offset, .injective, .contiguous],
    measures := [.runLen], release := .na, changes := .na, settles := .na, shared := .na, layout := .na,
    origin := .range }

-- spec TYPE-12 e70bb6703bcc4f93
def runPaged : TypeRow :=
  { runSlice with
    form := "the run a `&Run<T>` names", subscript := [.offset, .injective],
    origin := .run }

-- spec TYPE-12 48e92b1ecee5afa0
def param : TypeRow :=
  { form := "a type parameter", parts := .byArgument, copy := .byBound, drop := .byBound,
    eq := .byBound, placement := .byArgument, storage := [.byArgument],
    subscript := [.noSubscript], measures := [.noMeasure], release := .byBound,
    changes := .byArgument, settles := .no, shared := .byArgument, layout := .byArgument, origin := .noOrigin }

-- spec LEAD.b-host-module-interfaces ee1ddbe3dcfb3b33
-- spec LEAD.b-host-module-interfaces 826b84cd698d8d2c
/-- Appendix B's row: the fieldless opaque structs of the host modules. -/
def host : TypeRow :=
  { opaqueFieldless with
    form := "`std::time::Clock`, `std::time::WallClock`, `std::process::MemoryMeter`, " ++
      "`std::io::HandleFactory`, `std::io::InputStream`, `std::io::OutputStream`, " ++
      "`std::text::Args`, `std::text::HostString`, `std::fs::DirectoryRead`, " ++
      "`std::fs::DirectorySource`, `std::fs::DirectoryWrite`, `std::fs::HostPaths`, " ++
      "`std::fs::ReadFile`, `std::fs::RelativePath`, `std::fs::WriteFile`, " ++
      "`std::net::SocketAddress`, `std::net::TcpListener`, `std::net::TcpReceive`, " ++
      "`std::net::TcpSend`, `std::process::ExitStatus`, `std::process::ProcessExit`, " ++
      "`std::process::StopListener`, `std::process::StopSignals`",
    shared := .hostHandle }

/-- The host types appendix B's row names, in its order. -/
def hostNames : List String :=
  ["std::time::Clock", "std::time::WallClock", "std::process::MemoryMeter",
    "std::io::HandleFactory", "std::io::InputStream", "std::io::OutputStream",
    "std::text::Args", "std::text::HostString", "std::fs::DirectoryRead",
    "std::fs::DirectorySource", "std::fs::DirectoryWrite", "std::fs::HostPaths",
    "std::fs::ReadFile", "std::fs::RelativePath", "std::fs::WriteFile",
    "std::net::SocketAddress", "std::net::TcpListener", "std::net::TcpReceive",
    "std::net::TcpSend", "std::process::ExitStatus", "std::process::ProcessExit",
    "std::process::StopListener", "std::process::StopSignals"]

end Rows

/-- The rows of chapter 6's table, in its order. -/
def table : List TypeRow :=
  [Rows.i8, Rows.i16, Rows.i32, Rows.i64, Rows.f32, Rows.f64, Rows.unit, Rows.struct_,
    Rows.enum_, Rows.opaqueFields, Rows.opaqueFieldless, Rows.arrayConst, Rows.arrayRuntime,
    Rows.slotsConst, Rows.slotsRuntime, Rows.ringConst, Rows.ringRuntime, Rows.segments,
    Rows.paged, Rows.box, Rows.shared, Rows.sharedRead, Rows.frozen, Rows.concurrentHashMap,
    Rows.keySet, Rows.entries, Rows.decisionCell, Rows.runSlice, Rows.runPaged, Rows.param]

/-- The rows of appendix B's table. -/
def hostTable : List TypeRow := [Rows.host]

-- spec TYPE-12 5556f59d8d5c502d
/-- The row that names a prelude or host type, if one does. A storage shape
written with its const argument `N` has constant capacity and takes the row
whose form is written with `N`; written without it, the row of the form whose
capacity its construction gives it. -/
def namedRow : DeclId → List CArg → Option TypeRow
  | .prelude "Array", [] => some Rows.arrayRuntime
  | .prelude "Array", _ => some Rows.arrayConst
  | .prelude "Slots", [] => some Rows.slotsRuntime
  | .prelude "Slots", _ => some Rows.slotsConst
  | .prelude "Ring", [] => some Rows.ringRuntime
  | .prelude "Ring", _ => some Rows.ringConst
  | .prelude "Segments", _ => some Rows.segments
  | .prelude "Paged", _ => some Rows.paged
  | .prelude "Box", _ => some Rows.box
  | .prelude "Shared", _ => some Rows.shared
  | .prelude "SharedRead", _ => some Rows.sharedRead
  | .prelude "Frozen", _ => some Rows.frozen
  | .prelude "ConcurrentHashMap", _ => some Rows.concurrentHashMap
  | .prelude "KeySet", _ => some Rows.keySet
  | .prelude "Entries", _ => some Rows.entries
  | .prelude "DecisionCell", _ => some Rows.decisionCell
  | .host p, _ => if Rows.hostNames.contains p then some Rows.host else none
  | _, _ => none

/-- The row of a nominal type's class: an enum, a struct that is not opaque,
an opaque struct with fields, or a fieldless opaque struct. -/
def classRow (decl : Decl) : TypeRow :=
  match decl.kind with
  | .enum => Rows.enum_
  | .struct =>
    if !decl.isOpaque then Rows.struct_
    else if decl.fields.isEmpty then Rows.opaqueFieldless
    else Rows.opaqueFields

-- spec TYPE-12 dbb94e62826e73e9
-- spec TYPE-12 e4539f92543a08f7
/-- The one row of a type: the row that names it, or the row of its class.
Every rule reads a type only through this row. An integer of a width the
table does not list has no type; it takes the 64-bit row. A nominal type
whose declaration the inventory lacks takes the struct row. -/
def rowOf (inv : Inventory) : Ty → TypeRow
  | .int 8 _ => Rows.i8
  | .int 16 _ => Rows.i16
  | .int 32 _ => Rows.i32
  | .int _ _ => Rows.i64
  | .float 32 => Rows.f32
  | .float _ => Rows.f64
  | .unit => Rows.unit
  | .param _ => Rows.param
  | .run false _ => Rows.runSlice
  | .run true _ => Rows.runPaged
  | .named d _ cs _ =>
    match namedRow d cs with
    | some r => r
    | none =>
      match inv.find? d with
      | some decl => classRow decl
      | none => Rows.struct_

/-! ## The meaning of each value -/

/-- Whether a form is one of constant capacity zero, whose elements no value
holds. -/
def zeroCapacity : Ty → Bool
  | .named _ _ [.lit 0] _ => true
  | _ => false

/-- The field types of the declaration a nominal type names, read at its
arguments: a struct's fields, or every payload field of an enum. -/
def declFieldTys (inv : Inventory) (t : Ty) (ts : List Ty) (cs : List CArg) (fas : List FnTy) : List Ty :=
  match inv.declOf t with
  | some decl => decl.allFields.map fun f => f.ty.subst ts cs fas
  | none => []

/-- The types a Parts cell selects one step below a place of a nominal type
at its arguments `ts`, as owned parts [OWN-15]: a struct's field types and an
enum's payload field types, the element type `T` of a storage shape, the
content type `T` of a cell, and the entry type `Option<V>` of a map. A handle
reaches a root of its own (`state reached`, `value reached`), and a
reference's run or an `Entries` reaches storage it does not own, so none of
them selects an owned part; a type parameter's parts are its argument's, in
each instance, and none at the parameter itself. -/
def partsStepTys (inv : Inventory) (t : Ty) (ts : List Ty) (cs : List CArg) (fas : List FnTy) :
    PartsCell → List Ty
  | .fieldsOwned | .payloadFieldsOwned => declFieldTys inv t ts cs fas
  | .elementsOwned | .contentOwned => ts.take 1
  | .entriesOwned => (ts.take 1).map Ty.option
  | _ => []

-- spec TYPE-12 8695478ca400315f
-- spec TYPE-12 227f863e7b4f6952
-- spec TYPE-12 805dbdf74fd5adb6
-- spec TYPE-12 6119dc5f2febf8a1
-- spec TYPE-12 479fa3fe3ca9291f
-- spec TYPE-12 a40f904ce2adbba2
-- spec TYPE-12 f2a728884bd98d68
-- spec TYPE-12 20832209fbe48ab8
-- spec TYPE-12 346326009d48864a
-- spec TYPE-12 fdade15f4012111b
-- spec TYPE-12 29c656946bda239e
/-- The types of a type's owned parts one step below a place of it, as its
Parts cell gives them (`partsStepTys`). -/
def ownedStepTys (inv : Inventory) (t : Ty) : List Ty :=
  match t with
  | .named _ ts cs fas => partsStepTys inv t ts cs fas (rowOf inv t).parts
  | _ => []

/-- A form with owned elements and constant capacity zero holds no elements. -/
def hasZeroElementCapacity (inv : Inventory) (t : Ty) : Bool :=
  zeroCapacity t && (rowOf inv t).parts == .elementsOwned

/-- The owned parts a value of the type can hold one step below it: its owned
parts' types, but no element of a form of constant capacity zero. -/
def holdingStepTys (inv : Inventory) (t : Ty) : List Ty :=
  if hasZeroElementCapacity inv t then [] else ownedStepTys inv t

/-- From a handle whose Drop cell is `as state`, its state type. -/
def stateStepTys (inv : Inventory) (t : Ty) : List Ty :=
  match t, (rowOf inv t).drop with
  | .named _ ts _ _, .asState => ts.take 1
  | _, _ => []

/-- The steps the column Drop follows: the owned parts, and from a handle whose
Drop cell is `as state` to its state type. -/
def dropStepTys (inv : Inventory) (t : Ty) : List Ty :=
  ownedStepTys inv t ++ stateStepTys inv t

/-- A type reachable from another by zero or more steps of `next`. -/
inductive Reach (next : Ty → List Ty) : Ty → Ty → Prop where
  | refl (t : Ty) : Reach next t t
  | step (t u w : Ty) : u ∈ next t → Reach next u w → Reach next t w

/-- The owned parts of a type, the type itself among them [OWN-15]. -/
def OwnedPart (inv : Inventory) (t u : Ty) : Prop := Reach (ownedStepTys inv) t u

/-- The bound of a type parameter among the bounds `ctx` of the parameters in
scope; a parameter with no bound in scope has none. -/
def boundOf (ctx : List Bound) (k : Nat) : Bound := ctx.getD k .none

-- spec TYPE-12 411f4292ba285a17
-- spec TYPE-12 ecb6b9d99a70efbf
-- spec TYPE-12 31821f84c1a95054
-- spec TYPE-12 f27c3c90c2e0fc79
-- spec TYPE-12 aa449762f8522415
/-- Whether a type has copy as far as its own row decides it: `yes`; never
for `no`, whatever its owned parts and its declaration's modifier; `by
parts` when its declaration carries neither `nocopy` nor `nodrop`, its proper
owned parts being judged each by its own row (`HasCopy`); `by bound` when the
parameter's bound grants copy; never where the column does not apply. -/
def copyLocal (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  match (rowOf inv t).copy, t with
  | .yes, _ => true
  | .byParts, _ => inv.modifierOf t == .none
  | .byBound, .param k => (boundOf ctx k).grantsCopy
  | _, _ => false

-- spec TYPE-12 bb4979c45412d8b3
/-- A type has copy when each of its owned parts, the type itself among them,
has copy as its own row decides it. -/
def HasCopy (inv : Inventory) (ctx : List Bound) (t : Ty) : Prop :=
  ∀ u, OwnedPart inv t u → copyLocal inv ctx u = true

-- spec TYPE-12 e9c56b6b6566f6bf
-- spec TYPE-12 e3a653e532424a25
-- spec TYPE-12 bc637fa4d624a0b1
-- spec TYPE-12 c67955228241c734
-- spec TYPE-12 c93d64d95031da06
/-- Whether a type has drop as far as its own row decides it: `yes`; `by
parts` when its declaration does not carry `nodrop`; `as state` always, its
state type being one of the types `dropStepTys` reaches; `by bound` when the
parameter's bound grants drop; never where the column does not apply. -/
def dropLocal (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  match (rowOf inv t).drop, t with
  | .yes, _ => true
  | .byParts, _ => inv.modifierOf t != .nodrop
  | .asState, _ => true
  | .byBound, .param k => (boundOf ctx k).grantsDrop
  | _, _ => false

-- spec TYPE-12 bb4979c45412d8b3
/-- A type has drop when each type `dropStepTys` reaches from it, the type
itself among them, has drop as its own row decides it. The element type of a
form of constant capacity zero is among them. -/
def HasDrop (inv : Inventory) (ctx : List Bound) (t : Ty) : Prop :=
  ∀ u, Reach (dropStepTys inv) t u → dropLocal inv ctx u = true

-- spec TYPE-12 7121f2baa0a5b3e1
-- spec TYPE-12 5ccea5bc8c43ad01
-- spec TYPE-12 9193909968dcf0b4
-- spec TYPE-12 1d7a99240aa5f993
-- spec TYPE-12 0633c8fc44c9bbb5
/-- Whether a type is an equality type as far as its own row decides it [OP-16]. -/
def eqLocal (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  match (rowOf inv t).eq, t with
  | .yes, _ => true
  | .byParts, _ => inv.modifierOf t == .none
  | .byBound, .param k => (boundOf ctx k).grantsEq
  | _, _ => false

-- spec OP-16 d4b977d55d449c7c
/-- An equality type [OP-16]: its `==` cell is `yes`; or `by parts`, its
declaration removes no capability and each of its proper owned parts is an
equality type; or `by bound` with the bound `Int` or `Eq`. A generic form's
instance is judged with its arguments substituted. -/
def IsEqType (inv : Inventory) (ctx : List Bound) (t : Ty) : Prop :=
  ∀ u, OwnedPart inv t u → eqLocal inv ctx u = true

/-- The places of TYPE-9. -/
inductive ValuePlace where
  | binding
  | valueParam
  | result
  | field
  | payloadField
  | element
  | entry
  | cellContent
  | sharedState
  | frozenValue
  | exchangeOperand
  | constItem
  deriving DecidableEq, Repr

-- spec TYPE-12 e84eb0d9d05ce636
-- spec TYPE-12 431275ab7a613ed5
-- spec TYPE-12 a85482cd054624d7
-- spec TYPE-12 6f39b0a7aa46e5a5
-- spec TYPE-12 191502cb6285c76e
/-- Whether a Placement cell admits a place: `any` every place, `any but
const item` every place but a const item, `cell content` only the content of
a cell, `by argument` the places its argument's row admits, judged at each
instance, and `none` no place. -/
def PlacementCell.admits : PlacementCell → ValuePlace → Bool
  | .any, _ => true
  | .anyButConst, s => s != .constItem
  | .cellContent, s => s == .cellContent
  | .byArgument, _ => true
  | .noPlace, _ => false

-- spec TYPE-12 0de6de7b4598455a
-- spec TYPE-12 8bcf190fd06c4f9f
-- spec TYPE-12 6136b1d35f49aea1
-- spec TYPE-12 fc6fe1ebf8e19aad
-- spec TYPE-12 aa4734ffe0a12da3
-- spec TYPE-12 bc262b8dcba7a0ec
-- spec TYPE-12 bb5facc8e86e55c4
-- spec TYPE-12 c14133fe38107888
/-- How many heap allocations of its own a value of a storage class holds, the
`Owned.allocations` the machine counts: one cell for `cell`, the pages for
`in a cell, with pages` (a number only the value gives), none inline, as a
cell's content, in the runtime's storage or in the shared empty header at
capacity 0. `none` where the number is not fixed by the class. -/
def StorageCell.ownAllocations : StorageCell → Option Nat
  | .inline | .inACell | .staticAtZero | .runtime => some 0
  | .cell => some 1
  | .inACellWithPages | .byArgument | .na => none

-- spec TYPE-12 e889ff152913657a
-- spec TYPE-12 f95f898a8c4805b4
-- spec TYPE-12 bf6f9f924e5c7d7d
-- spec TYPE-12 94d32252d4fa6652
-- spec TYPE-12 565263f63c747a84
/-- The slot a subscript at logical offset `i` selects: slot (`head` + i) mod
`cap` of a window, `head` being zero where the row gives no `head` measure;
slot `i` where the row gives no `cap`. A subscript owes that `i` is below the
base's `len` (`offsetOwed`), and a key subscript owes nothing. An entry
offset selects the entry under the key at that offset of the key set whose
place formed the reference, whose keys are distinct [PRE-1]. -/
def slotOf (head cap : Option Nat) (i : Nat) : Nat :=
  match cap with
  | some c => (head.getD 0 + i) % c
  | none => i

/-- Both storage layouts select within capacity. For a storage with no
capacity word, the length itself is the bound. -/
theorem slotOf_lt (head : Option Nat) (cap i : Nat) (hi : i < cap) :
    slotOf head none i < cap ∧ slotOf head (some cap) i < cap :=
  ⟨hi, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩

/-- The element `i` places after the start of the run a reference names. -/
def runSlot (start i : Nat) : Nat := start + i

/-- What a subscript of the cell's kind owes of its offset: below the base's
`len` for an offset, an entry offset and a segment offset, below the page
count for a page, nothing for a key. -/
def offsetOwed : SubscriptCell → Nat → Nat → Prop
  | .offset, len, i => i < len
  | .entryOffset, len, i => i < len
  | .segmentOffset, len, i => i < len
  | .page, pages, i => i < pages
  | _, _, _ => True

-- spec TYPE-12 04bdb387043666a8
/-- Slot `i` of paged storage of page length `b`: slot `i mod b` of page
`i div b`. -/
def pageOf (b i : Nat) : Nat × Nat := (i / b, i % b)

-- spec TYPE-12 6a1c5ac2d07591bf
/-- The slot map is injective below `len`, which is at most the capacity in
every state (`MeasureCell.Bounds`): distinct offsets select distinct slots, or,
for entries, the entries under distinct keys (`EntryOffsetsInjective`). -/
def SlotsInjective (slot : Nat → Nat) (len : Nat) : Prop :=
  ∀ i j, i < len → j < len → slot i = slot j → i = j

-- spec TYPE-12 cc13e7db2d7a55ac
/-- Consecutive offsets select adjacent slots. -/
def SlotsContiguous (slot : Nat → Nat) (len : Nat) : Prop :=
  ∀ i, i + 1 < len → slot (i + 1) = slot i + 1

-- spec TYPE-12 6b143ea541fdb488
-- spec TYPE-12 9851e52eeacb029e
-- spec TYPE-12 e7511ce2f854eea3
-- spec TYPE-12 8e1de2060ee78378
-- spec TYPE-12 1f763cf381df95c6
-- spec TYPE-12 518b2edf968ec58b
-- spec TYPE-12 5bad46fe55e89e43
-- spec TYPE-12 b132ff42c9bf8352
-- spec TYPE-12 1008a7f2ffed77d9
-- spec TYPE-12 4cc54c0059ce4278
/-- The name a measure is read by, and whether a readonly field declares it:
`len`, `cap`, `head` and `bytes` are readonly fields; a run's length and a
page count (`pages.len`, `len` divided by the page length rounded up) are
declared by no field. `exact` measures are published exactly by every
operation that writes them, `bounded` ones only as a two-sided range, and
`constant` ones equal the const argument in every state. -/
def MeasureCell.name : MeasureCell → String
  | .lenConstant | .lenExact | .lenBounded | .runLen => "len"
  | .capConstant | .capExact => "cap"
  | .headBounded => "head"
  | .bytesBounded => "bytes"
  | .pageCount => "pages.len"
  | .noMeasure => ""

/-- Whether a readonly field declares the measure. -/
def MeasureCell.isField : MeasureCell → Bool
  | .runLen | .pageCount | .noMeasure => false
  | _ => true

/-- How an operation that writes the measure publishes it. -/
inductive Publication where
  | constant
  | exact
  | bounded
  deriving DecidableEq, Repr

/-- How each measure is published. -/
def MeasureCell.publication : MeasureCell → Option Publication
  | .lenConstant | .capConstant => some .constant
  | .lenExact | .capExact | .runLen | .pageCount => some .exact
  | .lenBounded | .headBounded | .bytesBounded => some .bounded
  | .noMeasure => none

/-- The page count of `len` elements in pages of `b`: `len` divided by `b`,
rounded up. -/
def pageCount (b len : Nat) : Nat := (len + b - 1) / b

-- spec TYPE-12 e7511ce2f854eea3
-- spec TYPE-12 5bad46fe55e89e43
-- spec TYPE-12 4cc54c0059ce4278
/-- What a Measures cell states of the measure's value `v` in every state, by
the length `len` of the same value and, where the type's row gives a `cap`
measure, its capacity: an exact `len` and `head` are at most that capacity;
a page count is zero where `len` is zero, above zero where `len` is above
zero, and at most `len`. -/
def MeasureCell.Bounds (cap : Option Nat) (len v : Nat) : MeasureCell → Prop
  | .lenExact | .headBounded => ∀ c, cap = some c → v ≤ c
  | .pageCount => (len = 0 → v = 0) ∧ (0 < len → 0 < v) ∧ v ≤ len
  | _ => True

/-- The page count of every length has the bounds its cell states, at every
page length above zero. -/
theorem pageCount_bounds (cap : Option Nat) (b len : Nat) (hb : 0 < b) :
    MeasureCell.Bounds cap len (pageCount b len) .pageCount := by
  simp only [MeasureCell.Bounds, pageCount]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact Nat.div_eq_of_lt (by omega)
  · intro h
    exact Nat.div_pos (by omega) hb
  · rcases Nat.eq_zero_or_pos len with rfl | h
    · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).2 ?_)
      have : len + b ≤ len.succ * b := by
        have h1 : len ≤ len * b := Nat.le_mul_of_pos_right len hb
        rw [Nat.succ_mul]
        omega
      omega

/-- The measures of a type, those its Measures cell names. -/
def measuresOf (inv : Inventory) (t : Ty) : List MeasureCell :=
  (rowOf inv t).measures.filter (· != .noMeasure)

-- spec TYPE-12 1cbcaa64c46945fb
-- spec TYPE-12 3ebae1c9267264da
-- spec TYPE-12 844df92bee9356f6
-- spec TYPE-12 c5e920c0c062ef86
-- spec TYPE-12 c7dda388beea480f
-- spec TYPE-12 8538408021a9d7d4
-- spec TYPE-12 de7ede4c0eda8bdf
-- spec TYPE-12 d4a40f3e39844daf
-- spec TYPE-12 6001ca528372d082
/-- Whether a type's own row gives its release an action: freeing its cell,
its pages or the runtime's storage, or ending a handle; at a type parameter,
unless its bound grants copy. `no` and `parts` have no action of their own:
`parts` does work exactly when a part a value can hold does (`ReleaseWorks`). -/
def releaseAction (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  match (rowOf inv t).release, t with
  | .partsThenCell, _ | .partsThenPages, _ | .partsThenStorage, _ | .storage, _
  | .handle, _ => true
  | .byBound, .param k => !(boundOf ctx k).grantsCopy
  | _, _ => false

/-- Whether a type's release does work: some owned part a value of it can
hold, the type itself among them, has an action of its own. -/
def ReleaseWorks (inv : Inventory) (ctx : List Bound) (t : Ty) : Prop :=
  ∃ u, Reach (holdingStepTys inv) t u ∧ releaseAction inv ctx u = true

-- spec TYPE-12 7f3307350acc3634
-- spec TYPE-12 d1eeb0dcab82b62c
-- spec TYPE-12 b8407cbe91fa5424
-- spec TYPE-12 1d82d40d7fb1b0c8
-- spec TYPE-12 ba54d49e32b0d17c
/-- Whether a host function given a value of the type observes a value the host
changes with no write by the program: `yes`; `no`; `by host table`, the
declaring host module's table, `no` for a type no such table names; `by
argument`, its argument's, in each instance, so `none` at the parameter. -/
def changesByItself (inv : Inventory) (t : Ty) : Option Bool :=
  match (rowOf inv t).changes with
  | .yes => some true
  | .no => some false
  | .byHostTable => some ((inv.declOf t).map (·.changes) |>.getD false)
  | .byArgument | .na => none

-- spec TYPE-12 566697cca90494d5
-- spec TYPE-12 b74f8e5d550c2bd1
-- spec TYPE-12 f2dc4274b5ddf09e
-- spec TYPE-12 40cb33a9b08c0eba
/-- Whether the state of a shared object of the type changes at most once, and
only by a function of the host module that declares the type: `yes`; `no`;
`by host table`, the declaring host module's table, `no` for a type no such table
names; and `none` where the column does not apply. -/
def settlesOnce (inv : Inventory) (t : Ty) : Option Bool :=
  match (rowOf inv t).settles with
  | .yes => some true
  | .no => some false
  | .byHostTable => some ((inv.declOf t).map (·.settles) |>.getD false)
  | .na => none

-- spec TYPE-12 50feeeb6a70d2cef
-- spec TYPE-12 d8100b882e990824
-- spec TYPE-12 29b21d2c49cc2ee0
-- spec TYPE-12 d1a8a231cf0315bd
-- spec TYPE-12 26ca3a117e18b987
-- spec TYPE-12 f366fcb7588ed473
/-- Whether a Shared access cell is filled: the value is a handle through
which another strand or the host changes what it names, a shared handle, a
one-word cell or a host handle. -/
def SharedCell.filled : SharedCell → Bool
  | .sharedHandle | .oneWordCell | .hostHandle => true
  | _ => false

-- spec TYPE-12 78ef5cda77cae8df
-- spec TYPE-12 37e3a8c1b7dc0a71
-- spec TYPE-12 c908e6f0fb5a932b
/-- The reference a range step over a place of the type forms: none, a
contiguous range reference `&[T]`, or a run reference `&Run<T>`, which may
cross page boundaries. -/
def rangeReference (inv : Inventory) (t : Ty) : Option Ty :=
  match (rowOf inv t).origin, t with
  | .range, .named _ (e :: _) _ _ => some (.run false e)
  | .range, .run _ e => some (.run false e)
  | .run, .named _ (e :: _) _ _ => some (.run true e)
  | .run, .run _ e => some (.run true e)
  | _, _ => none

-- spec TYPE-12 d989a829e0d040a1
/-- A type's element type, the type its Parts cell names as elements. -/
def elementType (inv : Inventory) (t : Ty) : Option Ty :=
  match (rowOf inv t).parts, t with
  | .elementsOwned, .named _ (e :: _) _ _ => some e
  | .elementsReached, .run _ e => some e
  | _, _ => none

/-- A cell: a type whose Parts cell is `content owned`. -/
def isCell (inv : Inventory) (t : Ty) : Bool := (rowOf inv t).parts == .contentOwned

-- spec TYPE-12 2c857c3e5ce261fd
/-- A cell of a generic form read at the form's arguments: the row of the
declaration's form at its parameters, with each `by argument` cell read at the
argument that instance gives. `cellAt` takes the instance's arguments into the
form, and every property above reads its type through `rowOf` after this
substitution, so each instance takes the cells its own arguments give it. -/
def cellAt (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (t : Ty) : Ty := t.subst σ ρ φ

/-! ## The text of each value, as the table of values writes it -/

def PartsCell.text : PartsCell → String
  | .noStep => "none" | .fieldsOwned => "fields owned"
  | .payloadFieldsOwned => "payload fields owned" | .elementsOwned => "elements owned"
  | .contentOwned => "content owned" | .entriesOwned => "entries owned"
  | .stateReached => "state reached" | .valueReached => "value reached"
  | .entriesReached => "entries reached" | .elementsReached => "elements reached"
  | .byArgument => "by argument"

def PartsCell.all : List PartsCell :=
  [.noStep, .fieldsOwned, .payloadFieldsOwned, .elementsOwned, .contentOwned, .entriesOwned,
    .stateReached, .valueReached, .entriesReached, .elementsReached, .byArgument]

def CopyCell.text : CopyCell → String
  | .yes => "yes" | .no => "no" | .byParts => "by parts" | .byBound => "by bound" | .na => "-"

def CopyCell.all : List CopyCell := [.yes, .no, .byParts, .byBound, .na]

def DropCell.text : DropCell → String
  | .yes => "yes" | .byParts => "by parts" | .asState => "as state" | .byBound => "by bound"
  | .na => "-"

def DropCell.all : List DropCell := [.yes, .byParts, .asState, .byBound, .na]

def EqCell.text : EqCell → String
  | .yes => "yes" | .no => "no" | .byParts => "by parts" | .byBound => "by bound" | .na => "-"

def EqCell.all : List EqCell := [.yes, .no, .byParts, .byBound, .na]

def PlacementCell.text : PlacementCell → String
  | .any => "any" | .anyButConst => "any but const item" | .cellContent => "cell content"
  | .byArgument => "by argument" | .noPlace => "none"

def PlacementCell.all : List PlacementCell :=
  [.any, .anyButConst, .cellContent, .byArgument, .noPlace]

def StorageCell.text : StorageCell → String
  | .inline => "inline" | .cell => "cell" | .inACell => "in a cell"
  | .inACellWithPages => "in a cell, with pages" | .staticAtZero => "static at capacity 0"
  | .runtime => "runtime" | .byArgument => "by argument" | .na => "-"

def StorageCell.all : List StorageCell :=
  [.inline, .cell, .inACell, .inACellWithPages, .staticAtZero, .runtime, .byArgument, .na]

def SubscriptCell.text : SubscriptCell → String
  | .noSubscript => "none" | .offset => "offset" | .entryOffset => "entry offset"
  | .key => "key" | .segmentOffset => "segment offset" | .page => "page"
  | .injective => "injective" | .contiguous => "contiguous"

def SubscriptCell.all : List SubscriptCell :=
  [.noSubscript, .offset, .entryOffset, .key, .segmentOffset, .page, .injective, .contiguous]

def MeasureCell.text : MeasureCell → String
  | .noMeasure => "none" | .lenConstant => "len constant" | .lenExact => "len exact"
  | .lenBounded => "len bounded" | .capConstant => "cap constant" | .capExact => "cap exact"
  | .headBounded => "head bounded" | .bytesBounded => "bytes bounded" | .runLen => "run len"
  | .pageCount => "page count"

def MeasureCell.all : List MeasureCell :=
  [.noMeasure, .lenConstant, .lenExact, .lenBounded, .capConstant, .capExact, .headBounded,
    .bytesBounded, .runLen, .pageCount]

def ReleaseCell.text : ReleaseCell → String
  | .no => "no" | .parts => "parts" | .partsThenCell => "parts, then cell"
  | .partsThenPages => "parts, then pages" | .partsThenStorage => "parts, then storage"
  | .storage => "storage" | .handle => "handle" | .byBound => "by bound" | .na => "-"

def ReleaseCell.all : List ReleaseCell :=
  [.no, .parts, .partsThenCell, .partsThenPages, .partsThenStorage, .storage, .handle, .byBound, .na]

def ChangesCell.text : ChangesCell → String
  | .yes => "yes" | .no => "no" | .byHostTable => "by host table" | .byArgument => "by argument"
  | .na => "-"

def ChangesCell.all : List ChangesCell := [.yes, .no, .byHostTable, .byArgument, .na]

def SettlesCell.text : SettlesCell → String
  | .yes => "yes" | .no => "no" | .byHostTable => "by host table" | .na => "-"

def SettlesCell.all : List SettlesCell := [.yes, .no, .byHostTable, .na]

def SharedCell.text : SharedCell → String
  | .noAccess => "none" | .sharedHandle => "shared handle" | .oneWordCell => "one-word cell"
  | .hostHandle => "host handle" | .byArgument => "by argument" | .na => "-"

def SharedCell.all : List SharedCell :=
  [.noAccess, .sharedHandle, .oneWordCell, .hostHandle, .byArgument, .na]

def LayoutCell.text : LayoutCell → String
  | .pair s a => s!"({s}, {a})" | .fieldsInSequence => "fields in sequence"
  | .tagThenPayloads => "tag then payloads" | .elementsRepeated => "elements repeated"
  | .elementsRepeatedThenWord => "elements repeated, then a word"
  | .elementsRepeatedThenTwoWords => "elements repeated, then two words"
  | .byArgument => "by argument" | .na => "-"

/-- The value names of the column Layout ceiling, `(N, N)` standing for every
pair. -/
def LayoutCell.names : List String :=
  ["(N, N)", "fields in sequence", "tag then payloads", "elements repeated",
    "elements repeated, then a word", "elements repeated, then two words", "by argument", "-"]

def OriginCell.text : OriginCell → String
  | .noOrigin => "none" | .range => "range" | .run => "run"

def OriginCell.all : List OriginCell := [.noOrigin, .range, .run]

/-- A cell of several values, joined by `; `. -/
def joinCell {α : Type} (text : α → String) (vs : List α) : String :=
  "; ".intercalate (vs.map text)

/-- A row's cells as the table writes them, the Type form cell first. -/
def TypeRow.cells (r : TypeRow) : List String :=
  [r.form, r.parts.text, r.copy.text, r.drop.text, r.eq.text, r.placement.text,
    joinCell StorageCell.text r.storage, joinCell SubscriptCell.text r.subscript,
    joinCell MeasureCell.text r.measures, r.release.text, r.changes.text, r.settles.text, r.shared.text,
    r.layout.text, r.origin.text]

/-- Each column's header and its values, as the table of values names them. -/
def columnValues : List (String × List String) :=
  [("Parts", PartsCell.all.map PartsCell.text),
    ("Copy", CopyCell.all.map CopyCell.text),
    ("Drop", DropCell.all.map DropCell.text),
    ("`==`", EqCell.all.map EqCell.text),
    ("Placement", PlacementCell.all.map PlacementCell.text),
    ("Storage", StorageCell.all.map StorageCell.text),
    ("Subscript (slot map injective; contiguous)", SubscriptCell.all.map SubscriptCell.text),
    ("Measures", MeasureCell.all.map MeasureCell.text),
    ("Release does work", ReleaseCell.all.map ReleaseCell.text),
    ("Changes by itself", ChangesCell.all.map ChangesCell.text),
    ("Settles once", SettlesCell.all.map SettlesCell.text),
    ("Shared access (shared handle; one-word cell; host handle)", SharedCell.all.map SharedCell.text),
    ("Layout ceiling", LayoutCell.names),
    ("Reference origin", OriginCell.all.map OriginCell.text)]

end Kernel
