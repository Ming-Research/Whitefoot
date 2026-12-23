import Fixtures.RelRead
import Fixtures.OpJudgmentCases

/-!
# What a contract writes of a truth value (REL-1, REL-2, REL-5)

A value whose type is a truth value states a relation as the operand of a
variant atom or as a side of a value equality, and one domain query row
applied to values is a relation already and no value. Each clause here is
read from source text through part L2's front end and formed or refused in
the setting of the operation table's own rows (`factSetting`), and the
accepted ones are evaluated at floats whose comparisons differ.
-/

namespace ContractTruthValues

open Kernel OpJudgmentCases

def src : String :=
  "fn probe(v: f64, on: Bool, s: i32, count: u64) -> result: u64 pure contract {\n" ++
  "  define positive = fge(v, 0.0_f64);\n" ++
  "  define negatable = ineg.defined(s);\n" ++
  "  requires fge(v, 0.0_f64) is True;\n" ++
  "  requires fge(v, 0.0_f64) is not True;\n" ++
  "  requires fge(v, 0.0_f64) == on;\n" ++
  "  requires positive is True;\n" ++
  "  requires forall small(k in 0_u64..4_u64) when fge(v, 0.0_f64) is True: k < count;\n" ++
  "  requires ineg.defined(s);\n" ++
  "  requires negatable;\n" ++
  "  requires fge(v, 0.0_f64);\n" ++
  "  requires positive;\n" ++
  "  requires ineg.defined(s) is True;\n" ++
  "  requires ineg.defined(s) == on;\n" ++
  "  requires 1_u64 is True;\n" ++
  "  requires 0.0_f64 is True;\n" ++
  "  requires fge(v, 0.0_f64) is Some;\n" ++
  "} {\n" ++
  "  return count;\n" ++
  "}\n"

def tree : Tree :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ => t
  | _ => .node "" []

def block : ContractBlock :=
  ((RelReadProbe.collect (tree.tokens.length * 16 + 16) "contract_block" tree)[0]?.bind
    RelRead.contractBlock).getD { defines := [], requires := [], ensures := [] }

/-- A requirement with the block's definitions substituted. -/
def req (i : Nat) : Stated := (block.requires[i]?.map (·.expand block.defines)).getD (.rel (.bare (.lit 1 false 0)))

def σ : RelSetting := factSetting inv0 [] .canonical Layouts.machine

def ctx : PlaceCtx σ :=
  { params := [("v", .float 64), ("on", Ty.bool), ("s", i32t), ("count", .int 64 false)] }

def formed (i : Nat) : Bool := (statedFailure σ ctx .requirement (req i)).isNone
def failsWith (i condition : Nat) : Bool := (statedFailure σ ctx .requirement (req i)).map (·.condition) == some condition

#guard block.defines.length == 2
#guard block.requires.length == 14
#guard req 0 == .rel (.isV (.row "fge" [] (.cons (.name "v") (.cons (.flt 64 0) .nil))) false "True")

/-! ## Formation -/

-- A comparison row's result under a variant atom, its negation, as a side of
-- an equality with a truth value, through a definition, and in a guard.
#guard formed 0 && formed 1 && formed 2 && formed 3 && formed 4
-- A domain query is a relation as it stands, and through a definition.
#guard formed 5 && formed 6
#guard block.defines.all fun d => (defineFailure σ ctx [] d).isNone
-- A comparison row's result alone is no relation, a definition's included.
#guard failsWith 7 1 && failsWith 8 1
-- A domain query is no value: no operand of a variant atom, no side of an
-- equality in a clause or in a certificate's step.
#guard failsWith 9 1 && failsWith 10 1
#guard (relFailure σ ctx .requirement [] (.cmp .eq (.row "ineg.defined" [] (.cons (.name "s") .nil)) (.name "on"))).isSome
-- A literal's type has no variants, and `Bool` has no variant `Some`.
#guard failsWith 11 2 && failsWith 12 2 && failsWith 13 2

/-! ## Meaning -/

/-- 1.0, -1.0 and a NaN in binary64. -/
def one : Nat := 0x3FF0000000000000
def minusOne : Nat := 0xBFF0000000000000
def nan : Nat := 0x7FF8000000000000

def frame (v : Nat) (on : Bool) (s : Int) : RelFrame σ :=
  factFrame inv0 [] .canonical Layouts.machine
    [("v", .float 64 v, .float 64), ("on", Owned.bool on, Ty.bool), ("s", .int 32 true s, i32t),
     ("count", .int 64 false 4, .int 64 false), ("c", Owned.bool (v == one), Ty.bool)]

def holds (i v : Nat) (on : Bool := true) (s : Int := 0) : Bool := decideStated σ (frame v on s) (req i)

#guard holds 0 one && !holds 0 minusOne && !holds 0 nan
#guard !holds 1 one && holds 1 minusOne && holds 1 nan
#guard holds 2 one && !holds 2 one false && holds 2 nan false
#guard holds 3 one && !holds 3 minusOne
#guard holds 4 one && holds 4 minusOne
#guard holds 5 one && !holds 5 one true (-2147483648)

/-! ## A branch's fact and a clause's goal

A branch on a value `c` states that `c` holds `True` [STATE-2], and a clause
states the same of the row whose result `c` is. The two have one truth
value. -/

theorem branch_fact_is_row_goal {τ : RelSetting} {f : RelFrame τ} {c r v : String} {neg : Bool}
    {tys : List String} {args : Terms} {e : RootEntry τ} {w : Owned}
    (hb : List.lookup c f.bound = none) (he : f.lookup c = some e) (hh : e.held = .owned w)
    (hv : evalVal τ f (.row r tys args) = some (.other w))
    (ht : typeOf τ f.tyOf (.row r tys args) = some e.ty) :
    evalRel τ f (.isV (.name c) neg v) = evalRel τ f (.isV (.row r tys args) neg v) := by
  have h1 : variantOperand τ f (.name c) = some (e.ty, w) := by
    simp [variantOperand, Term.isRow, readAt, hb, he, hh, Cursor.value?]
  have h2 : variantOperand τ f (.row r tys args) = some (e.ty, w) := by
    simp only [variantOperand, Term.isRow, hv, ht, ↓reduceIte]
  simp only [evalRel, h1, h2]

#guard [one, minusOne, nan].all fun v =>
  evalRel σ (frame v true 0) (.isV (.name "c") false "True") == some (holds 0 v)

/-! ## Two guards on one comparison

REL-5 condition 5 keys a guard's variant by the value as it is written: one
comparison is not both true and not true, and two comparisons may differ. -/

def atLeast (bits : Nat) : Term := .row "fge" [] (.cons (.name "v") (.cons (.flt 64 bits) .nil))

/-- `forall g(k in 0..4) when v >= 0.0 is True, v >= <bits> is not True: k < count`. -/
def guarded (bits : Nat) : Stated :=
  .range { name := "g", binders := [{ var := "k", lo := .lit 64 false 0, hi := .lit 64 false 4 }],
           guards := [.isV (atLeast 0) false "True", .isV (atLeast bits) true "True"],
           concl := [.cmp .lt (.name "k") (.name "count")] }

#guard (statedFailure σ ctx .requirement (guarded 0)).map (·.condition) == some 5
#guard (statedFailure σ ctx .requirement (guarded one)).isNone

end ContractTruthValues
