import Whitefoot.Contract
import Whitefoot.Products
import Whitefoot.StateSetting

/-!
# Probes of part L7's relation language

`#guard`s that fail the build when part L7 gives a relation another meaning
than chapter 10 states, in a small setting of its own: unsigned and signed
integers, `Bool`, a struct `Pair` with an inaccessible field, an enum `Insn`
with variants `Jump { t }`, `Branch { t, c }` and `Halt`, arrays with their
`len` measure, references whose validity is the list of roots the history
holds, two domain query rows, and named consts: an integer one the stores do
not hold, which stands for an integer const generic, an integer one they do,
and an array and a struct, whose values are only in the stores. For each comparison a probe at equal
operands and at operands one apart takes each truth value it can; each other
atom and each truth row is probed true and false; each formation condition
of REL-5 fails once, with its stage; and the examples of chapter 10 and of
`research/investigations/spec-redesign/CHAPTER-10.md` are judged as they
state. The runs of `Runs.lean` catch a meaning that makes a true instance
false; these probes are what catch one that makes a false instance true.
-/

namespace RelProbe

open Kernel

/-- The setting's types. -/
inductive T where
  | int (bits : Nat) (signed : Bool)
  | bool
  | pair
  | insn
  | arr (e : T)
  | ref (t : T)
  /-- A private vector in capture order, without a machine descriptor. -/
  | projection (e : T)
  /-- Backing storage for the range formation probes. -/
  | wordStorage
  deriving DecidableEq, Repr

def u64 : T := .int 64 false

/-- Whether an integer is in an integer type's range. -/
def fits : T → Int → Bool
  | .int b false, z => decide (0 ≤ z) && decide (z < (2 : Int) ^ b)
  | .int b true, z => decide (-((2 : Int) ^ (b - 1)) ≤ z) && decide (z < (2 : Int) ^ (b - 1))
  | _, _ => false

/-- Whether a type is an integer type. -/
def isInt : T → Bool
  | .int _ _ => true
  | _ => false

def tNamed : String → Option T
  | "u64" => some u64
  | "u8" => some (.int 8 false)
  | "i64" => some (.int 64 true)
  | _ => none

def tEquality : T → Bool
  | .arr _ | .projection _ | .ref _ | .wordStorage => false
  | _ => true

def tVariants : T → Option (List String)
  | .bool => some ["False", "True"]
  | .insn => some ["Jump", "Branch", "Halt"]
  | _ => none

def tField : T → String → Option (Nat × T)
  | .pair, "lo" => some (0, u64)
  | .pair, "hi" => some (1, u64)
  | .pair, "secret" => some (2, u64)
  | _, _ => none

def tPayloadField : T → String → String → Option (Nat × T)
  | .insn, "Jump", "t" => some (0, u64)
  | .insn, "Branch", "t" => some (0, u64)
  | .insn, "Branch", "c" => some (1, u64)
  | _, _, _ => none

/-- The fields and payload fields, as declared, each with its type. -/
def tPartSteps : T → List (SStep × T)
  | .pair => [(.field "lo", u64), (.field "hi", u64), (.field "secret", u64)]
  | .insn => [(.payload "Jump" "t", u64), (.payload "Branch" "t", u64), (.payload "Branch" "c", u64)]
  | _ => []

def tAccessible : T → String → Bool
  | .pair, "secret" => false
  | _, _ => true

def tReferent : T → Option T
  | .ref t => some t
  | _ => none

def tElement : T → Option T
  | .arr e | .projection e => some e
  | .wordStorage => some u64
  | _ => none

def tSlotsPath : T → Path
  | .projection _ => []
  | _ => [Layout.slots]

def tMeasure : T → String → Owned → Option Int
  | .arr _, "len", w | .wordStorage, "len", w => do
    let some (.int 64 false n) := w.at? [Layout.len] | none
    return n
  | .projection _, "len", .agg _ _ ps => some (ps.length : Int)
  | _, _, _ => none

def tSlot (t : T) (w : Owned) (z : Int) : Option Nat := do
  let n ← tMeasure t "len" w
  guard (0 ≤ z ∧ z < n)
  return z.toNat

def tHasMeasure : T → String → Bool
  | .arr _, "len" | .projection _, "len" | .wordStorage, "len" => true
  | _, _ => false

/-- Two domain query rows, `+defined` and `/defined`, which are total, and
two value rows: `/`, whose domain is a nonzero divisor, and `widen` to an
integer type. -/
def tRowType : String → List T → List T → Option T
  | "+defined", [t], [a, b] => if t == a && a == b && isInt t then some .bool else none
  | "/defined", [t], [a, b] => if t == a && a == b && isInt t then some .bool else none
  | "/", [t], [a, b] => if t == a && a == b && isInt t then some t else none
  | "widen", [t], [a] => if isInt t && isInt a then some t else none
  | _, _, _ => none

def tRowTotal : String → List T → Bool
  | "+defined", _ => true
  | "/defined", _ => true
  | "widen", [.int 64 _] => true
  | _, _ => false

def tRowQuery : String → Bool
  | "+defined" => true
  | "/defined" => true
  | _ => false

def tRowValue : String → List T → List T → List Val → Option Val
  | "+defined", [t], _, [.int x, .int y] => some (.other (Owned.bool (fits t (x + y))))
  | "/defined", [_], _, [.int _, .int y] => some (.other (Owned.bool (y != 0)))
  | "/", [_], _, [.int x, .int y] => if y == 0 then none else some (.int (x / y))
  | "widen", [t], _, [.int x] => if fits t x then some (.int x) else none
  | _, _, _, _ => none

/-- The consts' types, and the integers the integer ones fold to. -/
def tConstant : String → Option (T × Option Int)
  | "BIG" => some (u64, some 18446744073709551615)
  | "N" => some (u64, some 8)
  | "TABLE" => some (.arr u64, none)
  | "ORIGIN" => some (.pair, none)
  | _ => none

/-- The invariants a type carries: `Pair`'s `ordered`. -/
def tCarries : T → List String
  | .pair => ["ordered"]
  | _ => []

/-- The probes' setting. The history is the list of roots whose references
are valid. -/
def setting : RelSetting where
  Ty := T
  sameTy a b := a == b
  named := tNamed
  int := T.int
  isInteger := isInt
  unsigned
    | .int _ false => true
    | _ => false
  isEquality := tEquality
  variants := tVariants
  field := tField
  payloadField := tPayloadField
  accessible := tAccessible
  referent := tReferent
  element := tElement
  slotsPath := tSlotsPath
  slot := tSlot
  hasMeasure := tHasMeasure
  measure := tMeasure
  History := List Root
  refValid h r := h.contains r
  rowType := tRowType
  rowTotal := tRowTotal
  rowQuery := tRowQuery
  rowValue := tRowValue
  constant := tConstant
  Carried := String
  carries := tCarries

/-! ## Values, stores and the frame -/

def act0 : ActId := ([], 0)

def rootOf (x : String) : Root := .binding act0 x

def u (z : Int) : Owned := .int 64 false z

def arrV (xs : List Int) : Owned := .fullArray (xs.map u)

def projV (xs : List Int) : Owned := .agg false 0 (Parts.ofList (xs.map fun x => some (u x)))

def pairV (lo hi s : Int) : Owned := .agg false 0 (Parts.ofList [some (u lo), some (u hi), some (u s)])

def jump (t : Int) : Owned := .agg false 0 (Parts.ofList [some (u t)])

def branch (t c : Int) : Owned := .agg false 1 (Parts.ofList [some (u t), some (u c)])

def entryOf (x : String) (ty : T) (h : Held) : RootEntry setting :=
  { name := x, root := rootOf x, held := h, ty }

/-- The place `buf` and `stale` refer to, which grows from three elements at
entry to four, and the place `keep` refers to, which no step changes. -/
def grown : Place := ⟨rootOf "grown", []⟩
def fixed : Place := ⟨rootOf "fixed", []⟩

/-- The named consts the stores hold at their `Root.constant` places, the
same in both: `N`, `TABLE` and `ORIGIN`, not `BIG`. -/
def constRoots : List (Root × Held) :=
  [(.constant "N", .owned (u 8)), (.constant "TABLE", .owned (arrV [10, 20, 30, 40])),
   (.constant "ORIGIN", .owned (pairV 4 5 6))]

def atEntry : Store :=
  { roots := [(rootOf "grown", .owned (arrV [1, 2, 3])), (rootOf "fixed", .owned (arrV [5]))] ++ constRoots }
def atPoint : Store :=
  { roots := [(rootOf "grown", .owned (arrV [1, 2, 3, 4])), (rootOf "fixed", .owned (arrV [5]))] ++ constRoots }

/-- The frame the probes read in. `stale` holds a reference the history does
not make valid. -/
def fr : RelFrame setting :=
  { entry := atEntry, now := atPoint, history := [rootOf "buf", rootOf "keep"],
    roots := [
      entryOf "i" u64 (.owned (u 2)),
      entryOf "j" u64 (.owned (u 5)),
      entryOf "k" u64 (.owned (u 0)),
      entryOf "s" (.int 64 true) (.owned (.int 64 true (-3))),
      entryOf "values" (.arr u64) (.owned (arrV [3, 10, 11])),
      entryOf "buf" (.ref (.arr u64)) (.ref grown),
      entryOf "stale" (.ref (.arr u64)) (.ref grown),
      entryOf "keep" (.ref (.arr u64)) (.ref fixed),
      entryOf "p" .pair (.owned (pairV 1 2 3)),
      entryOf "q" .pair (.owned (pairV 1 2 3)),
      entryOf "op" .insn (.owned (jump 7)),
      entryOf "same" .insn (.owned (jump 7)),
      entryOf "other" .insn (.owned (branch 7 9)),
      entryOf "flag" .bool (.owned (Owned.bool true)),
      entryOf "off" .bool (.owned (Owned.bool false)),
      entryOf "code" (.arr .insn) (.owned (.fullArray [jump 1, branch 2 3]))] }

def n (x : String) : Term := .name x
def lit (z : Int) : Term := .lit 64 false z
def deref (x : String) : Term := .deref (n x)
def len (t : Term) : Term := .measure t "len"
def args2 (a b : Term) : Terms := .cons a (.cons b .nil)

def isTrue (r : Rel) : Bool := evalRel setting fr r == some true
def isFalse (r : Rel) : Bool := evalRel setting fr r == some false
def noValue (r : Rel) : Bool := evalRel setting fr r == none

/-! ## A defined read names a place that exists

`DefinedReadIsMachineRead` takes frames whose stores hold only roots that
exist [EXEC-2]. The stores of `fr` list no activation, so the place `buf`
refers to holds a value at the point but does not exist there: the statement
without that premise is false of `fr`. With `act0` begun in both stores, the
read names a place that exists. -/

#guard match readAt setting fr false (deref "buf") with
  | some (.place s p, _, _) => s.holds p && !s.rootExists p.root && !s.placeExists p
  | _ => false
#guard match readAt setting
    { fr with entry := atEntry.beginActivation act0, now := atPoint.beginActivation act0 }
    false (deref "buf") with
  | some (.place s p, _, _) => s.holds p && s.placeExists p
  | _ => false

/-! ## Comparisons at their boundaries -/

#guard isTrue (.cmp .eq (n "i") (lit 2))
#guard isFalse (.cmp .eq (n "i") (lit 3))
#guard isFalse (.cmp .ne (n "i") (lit 2))
#guard isTrue (.cmp .ne (n "i") (lit 3))
#guard isFalse (.cmp .lt (n "i") (lit 2))
#guard isTrue (.cmp .lt (n "i") (lit 3))
#guard isFalse (.cmp .lt (lit 3) (n "i"))
#guard isTrue (.cmp .le (n "i") (lit 2))
#guard isTrue (.cmp .le (n "i") (lit 3))
#guard isFalse (.cmp .le (lit 3) (n "i"))
#guard isFalse (.cmp .gt (n "i") (lit 2))
#guard isTrue (.cmp .gt (lit 3) (n "i"))
#guard isFalse (.cmp .gt (n "i") (lit 3))
#guard isTrue (.cmp .ge (n "i") (lit 2))
#guard isFalse (.cmp .ge (n "i") (lit 3))
#guard isTrue (.cmp .ge (lit 3) (n "i"))

-- Every integer is its mathematical value: a signed and an unsigned side
-- compare as integers, with no conversion.
#guard isTrue (.cmp .lt (n "s") (n "k"))
#guard isFalse (.cmp .gt (n "s") (n "k"))
-- `+`, `-` and `*` are the mathematical operations, with no bound.
#guard isTrue (.cmp .eq (.add (n "j") (lit 18446744073709551615)) (lit 18446744073709551620))
#guard isTrue (.cmp .eq (.sub (n "k") (n "j")) (.lit 64 true (-5)))

/-! ## The other atoms and the truth rows, each true and false -/

-- A domain atom, positive and under `bnot`.
#guard isTrue (.defined "+defined" (n "i") (n "j"))
#guard isFalse (.defined "+defined" (n "j") (lit 18446744073709551615))
#guard isTrue (.truth1 .bnot (.defined "+defined" (n "j") (lit 18446744073709551615)))
#guard isFalse (.truth1 .bnot (.defined "+defined" (n "i") (n "j")))
-- A domain query row applied to values, the domain atom's other spelling.
#guard isTrue (.bare (.row "/defined" ["u64"] (args2 (n "i") (n "j"))))
#guard isFalse (.bare (.row "/defined" ["u64"] (args2 (n "i") (n "k"))))
-- A total row's result is a value.
#guard isTrue (.cmp .eq (.row "widen" ["u64"] (.cons (n "i") .nil)) (lit 2))
#guard isFalse (.cmp .eq (.row "widen" ["u64"] (.cons (n "i") .nil)) (lit 3))
-- A variant atom, `is` and `is not`, and a truth value read only through one.
#guard isTrue (.isV (n "op") false "Jump")
#guard isFalse (.isV (n "op") false "Branch")
#guard isTrue (.isV (n "op") true "Branch")
#guard isFalse (.isV (n "op") true "Jump")
#guard isTrue (.isV (n "flag") false "True")
#guard isFalse (.isV (n "flag") false "False")
#guard isFalse (.isV (n "off") false "True")
#guard isTrue (.isV (n "off") false "False")
-- Value equality: tags, then each part of the payload; and its negation.
#guard isTrue (.cmp .eq (n "op") (n "same"))
#guard isFalse (.cmp .eq (n "op") (n "other"))
#guard isTrue (.cmp .ne (n "op") (n "other"))
#guard isFalse (.cmp .ne (n "op") (n "same"))
#guard isTrue (.cmp .eq (n "p") (n "q"))
-- `unchanged`, of a referent and of its measure.
#guard isTrue (.unchanged (deref "keep"))
#guard isFalse (.unchanged (deref "buf"))
#guard isTrue (.unchanged (len (deref "keep")))
#guard isFalse (.unchanged (len (deref "buf")))
-- The truth rows.
#guard isTrue (.truth2 .band (.cmp .eq (n "i") (lit 2)) (.cmp .eq (n "j") (lit 5)))
#guard isFalse (.truth2 .band (.cmp .eq (n "i") (lit 2)) (.cmp .eq (n "j") (lit 6)))
#guard isTrue (.truth2 .bor (.cmp .eq (n "i") (lit 3)) (.cmp .eq (n "j") (lit 5)))
#guard isFalse (.truth2 .bor (.cmp .eq (n "i") (lit 3)) (.cmp .eq (n "j") (lit 6)))
#guard isTrue (.truth2 .bxor (.cmp .eq (n "i") (lit 2)) (.cmp .eq (n "j") (lit 6)))
#guard isFalse (.truth2 .bxor (.cmp .eq (n "i") (lit 2)) (.cmp .eq (n "j") (lit 5)))
#guard isTrue (.truth1 .bnot (.cmp .eq (n "i") (lit 3)))
#guard isFalse (.truth1 .bnot (.cmp .eq (n "i") (lit 2)))

/-! ## Reads and their definedness [REL-4] -/

#guard (Term.index (n "values") (n "i")).definedIn setting fr
#guard !(Term.index (n "values") (n "j")).definedIn setting fr
#guard isTrue (.cmp .eq (.index (n "values") (n "i")) (lit 11))
#guard noValue (.cmp .eq (.index (n "values") (n "j")) (lit 11))
#guard (Term.payload (n "op") "Jump" "t").definedIn setting fr
-- A payload read of another variant than the value holds is not defined.
#guard !(Term.payload (n "op") "Branch" "t").definedIn setting fr
#guard noValue (.cmp .eq (.payload (n "op") "Branch" "t") (lit 7))
#guard isTrue (.cmp .eq (.payload (n "other") "Branch" "c") (lit 9))
-- A referent selection follows a valid reference only.
#guard (deref "buf").definedIn setting fr
#guard !(deref "stale").definedIn setting fr
#guard noValue (.cmp .eq (len (deref "stale")) (lit 4))
-- A field selection.
#guard isTrue (.cmp .eq (.field (n "p") "hi") (lit 2))
#guard isFalse (.cmp .eq (.field (n "p") "hi") (lit 1))
-- A read rooted at a named const starts at its place in the store, whatever
-- its type: a subscript of a const array, defined at its last slot and not one
-- past it, the array's measure, a field of a const struct, a const read at
-- entry, and an integer const the store holds.
#guard (Term.index (n "TABLE") (lit 3)).definedIn setting fr
#guard !(Term.index (n "TABLE") (lit 4)).definedIn setting fr
#guard isTrue (.cmp .eq (.index (n "TABLE") (lit 3)) (lit 40))
#guard isFalse (.cmp .eq (.index (n "TABLE") (lit 3)) (lit 30))
#guard noValue (.cmp .eq (.index (n "TABLE") (lit 4)) (lit 40))
#guard evalInt setting fr (len (n "TABLE")) == some 4
#guard (Term.field (n "ORIGIN") "hi").definedIn setting fr
#guard isTrue (.cmp .eq (.field (n "ORIGIN") "hi") (lit 5))
#guard isFalse (.cmp .eq (.field (n "ORIGIN") "hi") (lit 4))
#guard evalInt setting fr (.entry (.index (n "TABLE") (lit 0))) == some 10
#guard evalInt setting fr (n "N") == some 8
-- MSR-3: `entry(buf^.len)` and `entry(buf)^.len` are one read, at entry,
-- and the read with no entry former reads the point's store.
#guard evalInt setting fr (.entry (len (deref "buf"))) == some 3
#guard evalInt setting fr (len (.deref (.entry (n "buf")))) == some 3
#guard evalInt setting fr (len (deref "buf")) == some 4

/-! ## Range clauses -/

def overValues (concl : Rel) : RangeClause :=
  { name := "r", binders := [{ var := "x", lo := lit 0, hi := len (n "values") }], guards := [],
    concl := [concl] }

#guard decideRange setting fr (overValues (.cmp .le (.index (n "values") (n "x")) (lit 11)))
#guard !decideRange setting fr (overValues (.cmp .le (.index (n "values") (n "x")) (lit 10)))
-- A guard restricts the tuples a conclusion is stated at.
#guard decideRange setting fr
  { overValues (.cmp .le (.index (n "values") (n "x")) (lit 10)) with
    guards := [.cmp .lt (n "x") (lit 2)] }
-- Two conclusions over different variants each hold where their own variant
-- is held.
def overCode (concl : List Rel) : RangeClause :=
  { name := "c", binders := [{ var := "x", lo := lit 0, hi := len (n "code") }], guards := [],
    concl }
def jumpT : Term := .payload (.index (n "code") (n "x")) "Jump" "t"
def branchT : Term := .payload (.index (n "code") (n "x")) "Branch" "t"
def branchC : Term := .payload (.index (n "code") (n "x")) "Branch" "c"
#guard decideRange setting fr (overCode [.cmp .lt jumpT (lit 100), .cmp .gt branchC (lit 0)])
#guard !decideRange setting fr (overCode [.cmp .lt jumpT (lit 100), .cmp .gt branchC (lit 5)])
-- A range whose end is not defined does not hold.
#guard !decideRange setting fr
  { overValues (.cmp .le (lit 0) (lit 1)) with
    binders := [{ var := "x", lo := lit 0, hi := len (deref "stale") }] }

/-! ## Formation [REL-5] -/

def reqCtx : PlaceCtx setting :=
  { params := [("i", u64), ("j", u64), ("k", u64), ("values", .ref (.arr u64)),
               ("source", .ref (.arr u64)), ("p", .pair), ("op", .insn), ("other", .insn),
               ("code", .arr .insn)],
    written := ["values"], consts := ["BIG", "N", "TABLE", "ORIGIN"], results := [("res", .insn)] }

def formed (k : PlaceKind) (s : Stated) : Bool := (statedFailure setting reqCtx k s).isNone

def failsWith (k : PlaceKind) (s : Stated) (condition : Nat) (stage : Modules.Stage) : Bool :=
  (statedFailure setting reqCtx k s).map (fun e => (e.condition, e.stage)) == some (condition, stage)

-- Chapter 10's example of a product with a constant-expression factor.
#guard formed .requirement
  (.rel (.cmp .le (.mul (.mul (lit 2) (lit 3)) (.mul (.index (deref "source") (n "k")) (lit 1)))
    (lit 60)))
-- Condition 1: a product with no constant factor.
#guard failsWith .requirement
  (.rel (.cmp .le (.mul (.index (deref "source") (n "k")) (n "k")) (lit 60))) 1 .semantic
-- Condition 1: a root the place does not admit; at an invariant, its lookup
-- is judged in the resolution stage.
#guard failsWith .requirement (.rel (.cmp .lt (n "zz") (lit 1))) 1 .semantic
#guard failsWith .localInvariant (.rel (.cmp .lt (n "zz") (lit 1))) 1 .resolution
-- Condition 1: a field not accessible where the relation is written.
#guard failsWith .requirement (.rel (.cmp .lt (.field (n "p") "secret") (lit 1))) 1 .semantic
#guard formed .requirement (.rel (.cmp .lt (.field (n "p") "lo") (lit 1)))
-- Condition 1: a row whose domain does not hold for every operand is no value.
#guard failsWith .requirement (.rel (.cmp .lt (.row "/" ["u64"] (args2 (n "i") (n "j"))) (lit 1)))
  1 .semantic
#guard formed .requirement (.rel (.cmp .lt (.row "widen" ["u64"] (.cons (n "i") .nil)) (lit 1)))
-- Condition 1: a value alone is no relation, a domain query row is.
#guard failsWith .requirement (.rel (.bare (n "i"))) 1 .semantic
#guard formed .requirement (.rel (.bare (.row "/defined" ["u64"] (args2 (n "i") (n "j")))))
-- Condition 2: a variant atom of a type with no variants, and of a variant the
-- type does not have.
#guard failsWith .requirement (.rel (.isV (n "i") false "Jump")) 2 .semantic
#guard failsWith .requirement (.rel (.isV (n "op") false "Nope")) 2 .semantic
#guard formed .requirement (.rel (.isV (n "op") false "Jump"))
-- Condition 1: an ordered comparison of two sides that are no integers is
-- no form of REL-1.
#guard failsWith .requirement (.rel (.cmp .lt (n "op") (n "other"))) 1 .semantic
-- Condition 2: a value equality of two types, and of a type with no `==`.
#guard failsWith .requirement (.rel (.cmp .eq (n "op") (n "p"))) 2 .semantic
#guard failsWith .requirement (.rel (.cmp .eq (deref "values") (deref "source"))) 2 .semantic
#guard formed .requirement (.rel (.cmp .eq (n "op") (n "other")))
-- Condition 2: the entry former and `unchanged` only in a postcondition, of
-- a reference parameter whose row writes it.
#guard failsWith .requirement (.rel (.cmp .eq (len (.deref (.entry (n "values")))) (lit 1))) 2 .semantic
#guard failsWith .postcondition (.rel (.cmp .eq (len (.deref (.entry (n "source")))) (lit 1))) 2
  .semantic
#guard formed .postcondition (.rel (.cmp .eq (len (deref "values")) (len (.deref (.entry (n "values"))))))
#guard failsWith .requirement (.rel (.unchanged (deref "values"))) 2 .semantic
#guard formed .postcondition (.rel (.unchanged (deref "values")))
-- Condition 2: `unchanged` of the reference itself reads no referent, which
-- alone has two versions.
#guard failsWith .postcondition (.rel (.unchanged (n "values"))) 2 .semantic
-- Condition 5: one or two bound variables and a conclusion.
#guard failsWith .requirement (.range { overCode [] with concl := [] }) 5 .semantic
#guard failsWith .requirement
  (.range { overCode [.cmp .lt jumpT (lit 1)] with
    binders := [{ var := "x", lo := lit 0, hi := lit 1 }, { var := "y", lo := lit 0, hi := lit 1 },
                { var := "z", lo := lit 0, hi := lit 1 }] }) 5 .semantic
-- Condition 5: `code[j].Jump.t < code[j].Branch.t` requires two variants at
-- one key, and a conclusion may not require a variant its guards exclude.
#guard failsWith .requirement (.range (overCode [.cmp .lt jumpT branchT])) 5 .semantic
#guard failsWith .requirement
  (.range { overCode [.cmp .lt jumpT (lit 1)] with
    guards := [.isV (.index (n "code") (n "x")) true "Jump"] }) 5 .semantic
#guard formed .requirement (.range (overCode [.cmp .lt jumpT (lit 100), .cmp .gt branchC (lit 0)]))
-- A bound variable is in scope in the ranges after its own.
#guard formed .requirement
  (.range { overCode [.cmp .lt (n "y") (lit 9)] with
    binders := [{ var := "x", lo := lit 0, hi := lit 2 }, { var := "y", lo := n "x", hi := lit 2 }] })
#guard failsWith .requirement
  (.range { overCode [.cmp .lt (n "y") (lit 9)] with
    binders := [{ var := "y", lo := n "x", hi := lit 2 }, { var := "x", lo := lit 0, hi := lit 2 }] })
  1 .semantic
-- Condition 3: a route names a variant of one result, and fresh, declared,
-- distinct fields.
def route (variant : String) (binds : List FieldBind) : Route := { result := none, variant, binds }
#guard (routeFailure setting reqCtx (route "Branch" [{ field := "c", bound := "cc" }])).isNone
#guard (routeFailure setting reqCtx (route "Nope" [])).map
  (fun e => (e.condition, e.stage)) == some (3, .resolution)
#guard (routeFailure setting reqCtx (route "Branch" [{ field := "c", bound := "i" }])).map
  (·.condition) == some 3
#guard (routeFailure setting reqCtx (route "Branch" [{ field := "zz", bound := "cc" }])).map
  (·.condition) == some 3
#guard (routeFailure setting reqCtx
  (route "Branch" [{ field := "c", bound := "cc" }, { field := "c", bound := "dd" }])).map
  (·.condition) == some 3
-- A routed postcondition reads the route's field binders, not the routed
-- result.
#guard (statedFailure setting
  (routedCtx setting reqCtx (route "Branch" [{ field := "c", bound := "cc" }]))
  .postcondition (.rel (.cmp .lt (n "cc") (lit 3)))).isNone
#guard (statedFailure setting
  (routedCtx setting reqCtx (route "Branch" [{ field := "c", bound := "cc" }]))
  .postcondition (.rel (.isV (n "res") false "Jump"))).isSome
-- Condition 4: distinct names in the inventory stage, the binder read, and a
-- declaring type that admits invariants.
def ordered : TypeInvariant := .rel "ordered" "w" (.cmp .le (.field (n "w") "lo") (.field (n "w") "hi"))
def orderedAgain : TypeInvariant := .rel "ordered" "w" (.cmp .le (.field (n "w") "lo") (lit 9))
def invCtx : PlaceCtx setting := { binder := some ("w", .pair) }
#guard (typeInvariantFailure setting invCtx [ordered] ordered).isNone
#guard (typeInvariantFailure setting invCtx [ordered, orderedAgain] ordered).map
  (fun e => (e.condition, e.stage)) == some (4, .inventory)
#guard (typeInvariantFailure setting invCtx [] (.rel "loose" "w" (.cmp .le (lit 0) (lit 9)))).map
  (fun e => (e.condition, e.stage)) == some (4, .semantic)
#guard (typeInvariantFailure setting { invCtx with declAdmits := false } [ordered] ordered).map
  (·.condition) == some 4
-- REL-3's type invariant row at a function boundary: each parameter whose
-- type, or whose referent's type, carries an invariant owes it as a
-- requirement; each result whose type carries one, and each written reference
-- whose referent's type does, gives it as a postcondition; in parameter or
-- result order, then the carried set's; a supplied definition gains none, and
-- the exchange owes none either.
def boundaryCtx : PlaceCtx setting :=
  { params := [("p", .pair), ("i", u64), ("r", .ref .pair), ("k", .ref .pair)],
    results := [("res", .pair)], written := ["r"] }
def positions (c : PlaceCtx setting) : List (String × String × PlaceKind) :=
  (invariantPositions setting c).map fun (x, inv, k) => (x, (inv : String), k)
#guard positions boundaryCtx ==
  [("p", "ordered", .requirement), ("r", "ordered", .requirement), ("k", "ordered", .requirement),
   ("res", "ordered", .postcondition), ("r", "ordered", .postcondition)]
#guard positions { boundaryCtx with supplied := true } ==
  [("p", "ordered", .requirement), ("r", "ordered", .requirement), ("k", "ordered", .requirement)]
#guard positions { boundaryCtx with supplied := true, exchange := true } == []
-- Condition 6, in the contract presence stage.
#guard (blockFailure { defines := [], requires := [], ensures := [] }).map
  (fun e => (e.condition, e.stage)) == some (6, .contractPresence)
#guard (blockFormed setting reqCtx
  { defines := [], requires := [.rel (.cmp .lt (n "i") (n "j"))], ensures := [] }).isNone
-- A definition is substituted before formation, and the expanded relation is
-- held to the 4096-node bound.
#guard (blockFormed setting reqCtx
  { defines := [{ name := "small", rhs := .cmp .lt (n "i") (n "j") }],
    requires := [.rel (.bare (n "small"))], ensures := [] }).isNone
def wide : Nat → Term
  | 0 => n "i"
  | k + 1 => .add (wide k) (n "i")
#guard (Rel.cmp .lt (wide 2048) (lit 1)).size > 4096
#guard failsWith .requirement (.rel (.cmp .lt (wide 2048) (lit 1))) 1 .semantic
#guard formed .requirement (.rel (.cmp .lt (wide 2000) (lit 1)))
-- The bound's own sides: 4,096 nodes are formed and 4,097 are not.
#guard (Rel.cmp .lt (wide 2046) (.field (n "p") "lo")).size == 4096
#guard formed .requirement (.rel (.cmp .lt (wide 2046) (.field (n "p") "lo")))
#guard (Rel.cmp .lt (wide 2047) (lit 1)).size == 4097
#guard failsWith .requirement (.rel (.cmp .lt (wide 2047) (lit 1))) 1 .semantic
-- In a range clause each end of a range, each guard and each conclusion is
-- held to the bound on its own: two guards of 2,203 nodes each are formed, and one
-- conclusion of 4,099 is not.
def overI (guards concl : List Rel) : RangeClause :=
  { name := "wide", binders := [{ var := "x", lo := lit 0, hi := lit 1 }], guards, concl }
#guard (Rel.cmp .lt (wide 1100) (lit 1)).size == 2203
#guard formed .requirement
  (.range (overI [.cmp .lt (wide 1100) (lit 1), .cmp .lt (wide 1100) (lit 2)] [.cmp .lt (n "x") (lit 1)]))
#guard failsWith .requirement (.range (overI [] [.cmp .lt (wide 2048) (lit 1)])) 1 .semantic
#guard failsWith .requirement (.range (overI [.cmp .lt (wide 2047) (lit 1)] [.cmp .lt (n "x") (lit 1)])) 1 .semantic
def endingAt (hi : Term) : Stated :=
  .range { overI [.cmp .lt (wide 1100) (lit 1)] [.cmp .lt (n "x") (lit 1)] with
    binders := [{ var := "x", lo := wide 1100, hi }] }
#guard (Term.add (wide 2046) (.field (n "p") "lo")).size == 4096
#guard formed .requirement (endingAt (.add (wide 2046) (.field (n "p") "lo")))
#guard failsWith .requirement (endingAt (wide 2048)) 1 .semantic
-- Condition 7: each written postcondition is selected by some exit, unless
-- the entry state is contradictory.
#guard (selectionFailure false [{ mayHold := some [0] }] [some 1] 0).map (·.condition) == some 7
#guard (selectionFailure false [{ mayHold := some [0] }, { mayHold := some [1] }] [some 1, none] 0).isNone
#guard (selectionFailure true [{ mayHold := some [0] }] [some 1] 0).isNone
#guard (selectionFailure false [] [] 1).map (·.condition) == some 7

/-! ## Constants [REL-2] -/

def maxU64 : Int := 18446744073709551615
-- `(2^64-1)*((2^64-1)*1) - (2^64-1)*(2^63*1)`, judged by its mathematical value.
def bigBound : Term :=
  .sub (.mul (lit maxU64) (.mul (lit maxU64) (lit 1))) (.mul (lit maxU64) (.mul (lit 9223372036854775808) (lit 1)))
#guard bigBound.foldConst setting == some (maxU64 * (9223372036854775808 - 1))
#guard evalInt setting fr bigBound == some (maxU64 * (9223372036854775808 - 1))
#guard (Term.mul (n "BIG") (.mul (n "BIG") (lit 1))).foldConst setting == some (maxU64 * maxU64)
#guard (Term.add (n "N") (n "i")).foldConst setting == none
#guard formed .requirement (.rel (.cmp .le (.mul (n "N") (n "i")) (n "BIG")))
-- REL-3 admits the same constant roots in all three invariant rows.
-- TABLE[4] forms too. Its separate REL-4 check above fails.
private def constantReads (k : PlaceKind) : Bool :=
  let ctx := { reqCtx with binder := invCtx.binder }
  let lhs := if k == .typeInvariant then Term.field (n "w") "lo" else n "i"
  [n "N", n "BIG", len (n "TABLE"), .field (n "ORIGIN") "lo",
    .index (n "TABLE") (lit 3), .index (n "TABLE") (lit 4)].all fun rhs =>
      (statedFailure setting ctx k (.rel (.cmp .le lhs rhs))).isNone
#guard constantReads .headerInvariant
#guard constantReads .localInvariant
#guard constantReads .typeInvariant
-- A const parameter is an integer. Scope and step typing still apply.
#guard failsWith .headerInvariant (.rel (.cmp .lt (n "i") (len (n "BIG")))) 1 .semantic
#guard failsWith .localInvariant (.rel (.cmp .lt (.field (n "unknown") "lo") (n "i"))) 1 .resolution
#guard failsWith .typeInvariant (.rel (.cmp .lt (n "i") (lit 1))) 1 .resolution
-- A domain atom is formed at the operands of one row: `+` has one at two
-- `u64`s.
#guard formed .requirement (.rel (.defined "+defined" (n "i") (n "j")))

/-! ## What is owed, and in which order [REL-4, REL-6] -/

def tag : Obligation → String
  | .defined _ i _ | .scopedDefined _ i _ _ => s!"defined {i}"
  | .holds _ i _ _ => s!"holds {i}"
  | .routed i v _ => s!"routed {i} {v}"
  | .entails _ _ => "entails"

-- At a point, each clause's reads are owed before its instance, and the
-- clauses in written order.
def boundsClauses : List Stated :=
  [.rel (.cmp .lt (n "i") (len (deref "values"))),
   .rel (.cmp .le (.index (deref "values") (n "i")) (lit 10))]
#guard (owedFrom .headerInvariant 0 boundsClauses).map tag ==
  ["defined 0", "defined 0", "holds 0", "defined 1", "defined 1", "holds 1"]
#guard boundsClauses.all fun s => formed .requirement s
-- Each read is owed after its prefixes: the referent selection before the
-- subscript below it.
#guard match (Stated.rel (.cmp .le (.index (deref "values") (n "i")) (lit 10))).owedReads with
  | [.deref _, .index _ _] => true
  | _ => false
-- `requires i < values^.len; requires values^[i] <= 10_u64;`: a call owes
-- each instance, and the body's entry each read's definedness, requirement
-- by requirement, in the state after the requirements before it [REL-3].
def boundsContract : Contract :=
  { params := ["i", "values"], result := "res", requires := boundsClauses, ensures := [] }
#guard (owedAtCall boundsContract [n "i", n "values"]).map tag == ["holds 0", "holds 1"]
#guard (owedAtEntry boundsContract).map (fun (fs, o) => (fs.length, tag o)) ==
  [(0, "defined 0"), (0, "defined 0"), (1, "defined 1"), (1, "defined 1")]
-- The same pair over a const array: formed, and its subscript owed at entry
-- after the first requirement.
def tableClauses : List Stated :=
  [.rel (.cmp .lt (n "i") (len (n "TABLE"))),
   .rel (.cmp .le (.index (n "TABLE") (n "i")) (lit 10))]
#guard tableClauses.all fun s => formed .requirement s
#guard (owedAtEntry { boundsContract with requires := tableClauses }).map
  (fun (fs, o) => (fs.length, tag o)) == [(0, "defined 0"), (1, "defined 1")]
-- Every read of a postcondition is owed at the exit, before the instance, a
-- read at the entry version included, and none at the body's entry:
-- `values^[i] <= entry(values^[i])`.
def grownPost : Contract :=
  { boundsContract with
    ensures := [{ route := none,
                  body := .rel (.cmp .le (.index (deref "values") (n "i"))
                    (.entry (.index (deref "values") (n "i")))) }] }
#guard (owedAtEntry grownPost).map (fun (fs, o) => (fs.length, tag o)) ==
  [(0, "defined 0"), (0, "defined 0"), (1, "defined 1"), (1, "defined 1")]
#guard (owedAtExit grownPost { mayHold := none } false (fun _ => none)).map tag ==
  ["defined 0", "defined 0", "defined 0", "defined 0", "holds 0"]
#guard (owedAtExit grownPost { mayHold := none } false (fun _ => none)).filterMap (fun o =>
  match o with
  | .defined .postcondition 0 t => some t.hasEntry
  | _ => none) == [false, false, true, true]
-- At a call the arguments' values replace the parameters.
def callee : Contract :=
  { params := ["x"], result := "res", requires := [.rel (.cmp .lt (n "x") (lit 5))], ensures := [] }
#guard match owedAtCall callee [n "i"] with
  | [.holds _ 0 (.rel r) none] => isTrue r
  | _ => false
#guard match owedAtCall callee [n "j"] with
  | [.holds _ 0 (.rel r) none] => isFalse r
  | _ => false
-- An argument whose read names a requirement's bound variable is not
-- captured by it: `all(j in 0..3): a[j] > m` at `a: values, m: j` is
-- `values[j'] > 5`, false at `values[0] = 3`, where the captured
-- `values[j] > j` would hold.
def overA : RangeClause :=
  { name := "above", binders := [{ var := "j", lo := lit 0, hi := lit 3 }], guards := [],
    concl := [.cmp .gt (.index (n "a") (n "j")) (n "m")] }
def rangeCallee : Contract := { params := ["a", "m"], result := "res", requires := [.range overA], ensures := [] }
#guard match owedAtCall rangeCallee [n "values", n "j"] with
  | [.holds _ 0 (.range c) none] => !decideRange setting fr c
  | _ => false
#guard match owedAtCall rangeCallee [n "values", n "k"] with
  | [.holds _ 0 (.range c) none] => decideRange setting fr c
  | _ => false
-- The first obligation not derived names the rejection.
def onlyInstances : Derivation setting :=
  { State := Unit, derives := fun _ o => (tag o).startsWith "holds", models := fun _ _ => True }
#guard ((rejectAt onlyInstances () "entry" ((owedAtEntry boundsContract).map (·.2))).map
  (tag ·.obligation)) == some "defined 0"
#guard (rejectAt onlyInstances () "call" (owedAtCall boundsContract [n "i", n "values"])).isNone
-- An unrouted postcondition is owed at every exit; a routed one at an exit
-- whose returned value may hold its variant, and at no other.
def posts : Contract :=
  { params := [], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.cmp .lt (n "i") (lit 9)) },
                { route := some { result := none, variant := "Branch", binds := [] },
                  body := .rel (.cmp .lt (n "i") (lit 9)) }] }
def branchNumber (rt : Route) : Option Nat := indexIn rt.variant ["Jump", "Branch", "Halt"]
#guard (owedAtExit posts { mayHold := some [0] } false branchNumber).map tag == ["holds 0"]
#guard (owedAtExit posts { mayHold := some [1] } false branchNumber).map tag == ["holds 0", "routed 1 1"]
#guard (owedAtExit posts { mayHold := none } false branchNumber).map tag == ["holds 0", "routed 1 1"]
#guard (owedAtExit posts { mayHold := some [1] } true branchNumber).isEmpty
-- A route whose variant is the error variant is owed at each error exit,
-- where the returned value holds that variant, and another route is not.
#guard (owedAtExit posts (ExitInfo.propagated 1) false branchNumber).map tag == ["holds 0", "routed 1 1"]
#guard (owedAtExit posts (ExitInfo.propagated 0) false branchNumber).map tag == ["holds 0"]
-- A binding owes what one call of the actual on the formal's parameters owes:
-- the actual's requirement over the formal's parameter, and at the exit each
-- of the formal's postconditions after the definedness of its reads.
def framed : Contract :=
  { params := ["x"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.cmp .eq (len (deref "x")) (.entry (len (deref "x")))) }] }
def actual : Contract :=
  { params := ["y"], result := "out", requires := [.rel (.cmp .lt (n "y") (lit 1))], ensures := [] }
#guard match bindingOwed framed actual with
  | ([.holds .requirement 0 (.rel (.cmp .lt (.name "x") _)) none], [(none, owed)]) =>
    owed.map tag == ["defined 0", "defined 0", "defined 0", "defined 0", "holds 0"]
  | _ => false
-- A requirement of the formal is owed at the formal's declaration, not here.
#guard (bindingOwed actual framed).1.isEmpty && (bindingOwed actual framed).2.isEmpty
-- A routed postcondition of the formal is owed where the result holds its
-- variant, and reads its field through the result.
def routedFormal : Contract :=
  { params := [], result := "r", requires := [],
    ensures := [{ route := some { result := none, variant := "Branch", binds := [{ field := "c", bound := "x" }] },
                  body := .rel (.cmp .lt (n "x") (lit 10)) }] }
#guard match bindingOwed routedFormal { params := [], result := "out", requires := [], ensures := [] } with
  | ([], [(some "Branch", owed)]) =>
    match owed.getLast? with
    | some (.holds .postcondition 0 (.rel (.cmp .lt (.payload (.name "r") "Branch" "c") _)) none) =>
      owed.map tag == ["defined 0", "holds 0"]
    | _ => false
  | _ => false

/-! ## Products by a constant expression [REL-2] -/

-- `S` is a const generic at a symbolic instance: an integer constant that
-- nothing fixes.
def symbolic : RelSetting :=
  { setting with constant := fun x => if x == "S" || x == "M" then some (u64, none) else setting.constant x }
def oneSum (a b : Term) : Bool :=
  (Monomials.plus (a.products symbolic) (Monomials.times (-1, []) (b.products symbolic))).isEmpty
#guard ((n "S").foldConst symbolic).isNone
#guard (Term.add (n "S") (.mul (n "M") (lit 2))).isConstExpr symbolic
#guard !(Term.add (n "S") (n "i")).isConstExpr symbolic
-- One product in either order and any grouping, and distributed over a sum.
#guard oneSum (.mul (n "S") (n "i")) (.mul (n "i") (n "S"))
#guard oneSum (.mul (.mul (n "S") (n "M")) (n "i")) (.mul (n "S") (.mul (n "i") (n "M")))
#guard oneSum (.mul (n "S") (.add (n "i") (lit 1))) (.add (.mul (n "S") (n "i")) (n "S"))
#guard !oneSum (.mul (n "S") (.add (n "i") (lit 1))) (.mul (n "S") (n "i"))
-- Two sums are the two factors of one value.
def twoSums : Term := .mul (.add (n "S") (lit 1)) (.add (n "i") (lit 1))
#guard (twoSums.products symbolic).length == 1
#guard !oneSum twoSums (.add (.add (.mul (n "S") (n "i")) (n "S")) (.add (n "i") (lit 1)))

end RelProbe
