import Whitefoot.Numeric

/-!
# The operations and their spellings (OP-7, OP-3)

Every operation family of the operation table, with its spelling and its mode
word. A family whose row applies to values is an `Op`; a family the table
marks as called through its record is a `WinOp`, a window row. The rows
themselves are `OpRows.lean`'s and `OpWindows.lean`'s, and `OpTable.lean`
gives each family its row.
-/

namespace Kernel

-- spec OP-17 807ad4b45c7e3fc7
/-- The operation families whose rows apply to values, one constructor for
each distinct spelling of the Operation column that the table does not mark
as called through its record. The table is the complete inventory: no
operation exists beside these and `WinOp`'s. -/
inductive Op where
  | add | sub | mul | div | rem | ineg | iabs | ishl | ishr
  | addWrap | subWrap | mulWrap | inegWrap | iabsWrap | ishlWrap | ishrWrap
  | addDefined | subDefined | mulDefined | divDefined | remDefined
  | inegDefined | iabsDefined | ishlDefined | ishrDefined
  | addChecked | subChecked | mulChecked | divChecked | remChecked
  | inegChecked | iabsChecked
  | addSat | subSat | mulSat
  | imin | imax | imulhi | iand | ior | ixor | inot | irotl | irotr
  | ipopcount | iclz | ictz | ibswap
  | eq | ne | lt | le | gt | ge
  | reinterpret
  | fadd | fsub | fmul | fdiv | fsqrt | ffma
  | fneg | fabs | fcopysign | fmin | fmax
  | ffloor | fceil | ftrunc | froundeven | frem
  | feq | flt | fle | fgt | fge | fne | finf | fnan
  | band | bor | bxor | bnot
  | cvt | cvtChecked | cvtDefined | cvtWrap | cvtNearest
  deriving DecidableEq, Repr

-- spec OP-10 60a42952cc6d0426
/-- The window rows, each called through its record [PRE-1]. Writing one
element is no window row: it is the ordinary assignment [SET-1], so no
constructor here writes an element in place. -/
inductive WinOp where
  | placeBack | takeBack | insertAt | removeAt | append | splitOff
  | grow | growPaged | placeFront | takeFront | clear | freeEmpty
  deriving DecidableEq, Repr

/-- An operation family: a value row or a window row. -/
inductive OpFamily where
  | op (o : Op)
  | win (w : WinOp)
  deriving DecidableEq, Repr

/-- The mode words [OP-7]. -/
inductive ModeWord where
  | wrap | defined | checked | sat | strict | nearest
  deriving DecidableEq, Repr

/-- Every mode word. -/
def ModeWord.all : List ModeWord := [.wrap, .defined, .checked, .sat, .strict, .nearest]

/-- A mode word's spelling. -/
def ModeWord.text : ModeWord → String
  | .wrap => "wrap"
  | .defined => "defined"
  | .checked => "checked"
  | .sat => "sat"
  | .strict => "strict"
  | .nearest => "nearest"

namespace Op

def all : List Op :=
  [.add, .sub, .mul, .div, .rem, .ineg, .iabs, .ishl, .ishr,
   .addWrap, .subWrap, .mulWrap, .inegWrap, .iabsWrap, .ishlWrap, .ishrWrap,
   .addDefined, .subDefined, .mulDefined, .divDefined, .remDefined,
   .inegDefined, .iabsDefined, .ishlDefined, .ishrDefined,
   .addChecked, .subChecked, .mulChecked, .divChecked, .remChecked,
   .inegChecked, .iabsChecked, .addSat, .subSat, .mulSat,
   .imin, .imax, .imulhi, .iand, .ior, .ixor, .inot, .irotl, .irotr,
   .ipopcount, .iclz, .ictz, .ibswap, .eq, .ne, .lt, .le, .gt, .ge,
   .reinterpret, .fadd, .fsub, .fmul, .fdiv, .fsqrt, .ffma,
   .fneg, .fabs, .fcopysign, .fmin, .fmax, .ffloor, .fceil, .ftrunc, .froundeven, .frem,
   .feq, .flt, .fle, .fgt, .fge, .fne, .finf, .fnan, .band, .bor, .bxor, .bnot,
   .cvt, .cvtChecked, .cvtDefined, .cvtWrap, .cvtNearest]

-- spec OP-7 3eccac1aebc14c3e
/-- The spelling of the family's base, before any mode word: an arithmetic,
logic, bit or comparison family carries its domain prefix, `i`, `f` or `b`,
whether or not a twin exists in another domain; the conversions and the
reinterpretation carry none; and the integer arithmetic and ordering symbols
and the two value-equality symbols are the prefix-free class, each arithmetic
and ordering symbol naming an integer-only row and the equality symbols the one
value equality. -/
def base : Op → String
  | .add | .addWrap | .addDefined | .addChecked | .addSat => "+"
  | .sub | .subWrap | .subDefined | .subChecked | .subSat => "-"
  | .mul | .mulWrap | .mulDefined | .mulChecked | .mulSat => "*"
  | .div | .divDefined | .divChecked => "/"
  | .rem | .remDefined | .remChecked => "%"
  | .ineg | .inegWrap | .inegDefined | .inegChecked => "ineg"
  | .iabs | .iabsWrap | .iabsDefined | .iabsChecked => "iabs"
  | .ishl | .ishlWrap | .ishlDefined => "ishl"
  | .ishr | .ishrWrap | .ishrDefined => "ishr"
  | .imin => "imin" | .imax => "imax" | .imulhi => "imulhi"
  | .iand => "iand" | .ior => "ior" | .ixor => "ixor" | .inot => "inot"
  | .irotl => "irotl" | .irotr => "irotr"
  | .ipopcount => "ipopcount" | .iclz => "iclz" | .ictz => "ictz" | .ibswap => "ibswap"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .reinterpret => "reinterpret"
  | .fadd => "fadd" | .fsub => "fsub" | .fmul => "fmul" | .fdiv => "fdiv"
  | .fsqrt => "fsqrt" | .ffma => "ffma"
  | .fneg => "fneg" | .fabs => "fabs" | .fcopysign => "fcopysign"
  | .fmin => "fmin" | .fmax => "fmax"
  | .ffloor => "ffloor" | .fceil => "fceil" | .ftrunc => "ftrunc" | .froundeven => "froundeven"
  | .frem => "frem"
  | .feq => "feq" | .flt => "flt" | .fle => "fle" | .fgt => "fgt" | .fge => "fge" | .fne => "fne"
  | .finf => "finf" | .fnan => "fnan"
  | .band => "band" | .bor => "bor" | .bxor => "bxor" | .bnot => "bnot"
  | .cvt | .cvtChecked | .cvtDefined | .cvtWrap | .cvtNearest => "cvt"

-- spec OP-3 6aaffe8da85b7774
-- spec OP-7 086f38e548f2a4cf
/-- The family's mode word [OP-3]: a bare infix or dotless spelling is exact,
and `defined` names the total domain query of the same row, no result mode,
applying no partial row (`rowDefined2`). A float row whose result is rounded
carries strict, a float row whose result is exact or selects one of its
operands carries none, and the conversion that rounds into a float format
carries nearest; the integer rows' wrap, defined, checked and sat name their
policies. -/
def mode : Op → Option ModeWord
  | .addWrap | .subWrap | .mulWrap | .inegWrap | .iabsWrap | .ishlWrap | .ishrWrap
  | .cvtWrap => some .wrap
  | .addDefined | .subDefined | .mulDefined | .divDefined | .remDefined
  | .inegDefined | .iabsDefined | .ishlDefined | .ishrDefined | .cvtDefined => some .defined
  | .addChecked | .subChecked | .mulChecked | .divChecked | .remChecked
  | .inegChecked | .iabsChecked | .cvtChecked => some .checked
  | .addSat | .subSat | .mulSat => some .sat
  | .fadd | .fsub | .fmul | .fdiv | .fsqrt | .ffma => some .strict
  | .cvtNearest => some .nearest
  | _ => none

/-- Whether the infix spelling joins its mode word with no dot: `+wrap`, but
`ineg.wrap` and `fadd.strict`. -/
def symbolic (o : Op) : Bool :=
  ["+", "-", "*", "/", "%"].contains o.base

/-- The family's spelling. -/
def spelling (o : Op) : String :=
  match o.mode with
  | none => o.base
  | some m => if o.symbolic then o.base ++ m.text else o.base ++ "." ++ m.text

/-- The families that produce a NaN whose bits the table does not state, so
that the `NanRule` picks them: the strict arithmetic, `fmin` and `fmax`,
`frem` and the four integral roundings. -/
def nanRow : Op → Bool
  | .fadd | .fsub | .fmul | .fdiv | .fsqrt | .ffma | .fmin | .fmax | .frem
  | .ffloor | .fceil | .ftrunc | .froundeven => true
  | _ => false

end Op

namespace WinOp

def all : List WinOp :=
  [.placeBack, .takeBack, .insertAt, .removeAt, .append, .splitOff,
   .grow, .growPaged, .placeFront, .takeFront, .clear, .freeEmpty]

def spelling : WinOp → String
  | .placeBack => "place_back" | .takeBack => "take_back"
  | .insertAt => "insert_at" | .removeAt => "remove_at"
  | .append => "append" | .splitOff => "split_off"
  | .grow => "grow" | .growPaged => "grow_paged"
  | .placeFront => "place_front" | .takeFront => "take_front"
  | .clear => "clear" | .freeEmpty => "free_empty"

end WinOp

/-- The number of operands a family's rows take, and the number of type
arguments they write. -/
def Op.arity : Op → Nat × Nat
  | .ineg | .iabs | .inegWrap | .iabsWrap | .inegDefined | .iabsDefined | .inegChecked | .iabsChecked
  | .inot | .ipopcount | .iclz | .ictz | .ibswap | .fsqrt | .fneg | .fabs
  | .ffloor | .fceil | .ftrunc | .froundeven | .bnot => (1, 0)
  | .ffma => (3, 0)
  | .finf | .fnan => (0, 1)
  | .reinterpret | .cvt | .cvtChecked | .cvtDefined | .cvtWrap | .cvtNearest => (1, 2)
  | _ => (2, 0)

namespace OpFamily

/-- Every family. -/
def all : List OpFamily := Op.all.map .op ++ WinOp.all.map .win

/-- The family's spelling. -/
def spelling : OpFamily → String
  | .op o => o.spelling
  | .win w => w.spelling

-- spec OP-7 132be9e92f4a4d46
/-- The family a spelling names: each distinct spelling of the Operation
column declares one family, a spelling the table marks as called through its
record naming that record, and no spelling outside the table names one.
`ResolutionUnique` states that no spelling names two. -/
def ofSpelling? (s : String) : Option OpFamily := all.find? (·.spelling == s)

end OpFamily

/-- Whether a spelling is an identifier: a letter or `_`, then letters,
digits and `_`. -/
def isIdentifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun d => d.isAlphanum || d == '_'

-- spec OP-7 60f8d2336f9c4478
/-- The reserved names: the dotless spellings of the table's families that are
identifiers, together with the mode words. `fadd.strict` is dotted, so `fadd`
is no reserved name, while `ineg`, `cvt` and `place_back` are. -/
def reservedNames : List String :=
  ((OpFamily.all.map OpFamily.spelling).filter fun s => isIdentifier s) ++ ModeWord.all.map ModeWord.text

end Kernel
