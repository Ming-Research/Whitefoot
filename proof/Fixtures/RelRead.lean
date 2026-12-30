import Fixtures.FragmentRelations

/-!
# Probes of the map from part L2's derivation tree to part L7's tree

`RelRead.lean` reads each relation a source writes off the node part L2's
front end builds for it. The run of `lake exe runs` evaluates what it reads
only where the fragment's cases reach, and a monitor that finds every
instance true cannot tell a reading that weakens a relation from a right
one. So each `#guard` here reads one clause of `src` through the front end
and compares what `RelRead` gives with part L7's tree written by hand: the
six comparisons, an infix `defined` row, the four truth rows, sums,
differences and products of terms, a parenthesized term, the four steps of
a read and the entry former, a row call with its type arguments, the
variant atom and its negation, `unchanged`, range clauses with their
binders, guards and conclusions, a contract's definitions, postconditions
with a route, with and without the result's name, loop and counted loop
header invariants, invariant statements without a certificate and with one
whose steps are a comparison, a named step and a scaled step [PRF-1], and
type invariants. The counts of a block's clauses catch a clause that is
dropped. Last, the fragment's fixture reads a `.len` step as the measure
where the type before it is an array, and as a field where it is not, and
substitutes a contract's definitions, as the monitor reads them.
-/

namespace RelReadProbe

open Kernel

deriving instance BEq for Kernel.Binder, Kernel.Rel, Kernel.RangeClause, Kernel.Stated, Kernel.Define,
  Kernel.FieldBind, Kernel.Route, Kernel.Ensures, Kernel.ContractBlock, Kernel.HeaderInvariant,
  Kernel.ProofUse, Kernel.LocalInvariant, Kernel.TypeInvariant

/-- The source every probe reads. It derives; whether it is formed or runs
is no concern of these probes. -/
def src : String :=
  "struct Span {\n" ++
  "  low: u64;\n" ++
  "  high: u64;\n" ++
  "  invariant ordered(s): s.low <= s.high;\n" ++
  "  invariant (s): forall each(k in 0_u64..s.low): k < s.high;\n" ++
  "}\n\n" ++
  "fn probe(count: u64, limit: u64, data: &Store) -> result: Result<u64, Overflow> pure contract {\n" ++
  "  define small = count < 4_u64;\n" ++
  "  requires small;\n" ++
  "  requires count == limit;\n" ++
  "  requires count != 1_u64;\n" ++
  "  requires count <= 2_u64 * limit + 1_u64 - count;\n" ++
  "  requires count > 0_u64;\n" ++
  "  requires count >= (limit - 1_u64);\n" ++
  "  requires count +defined limit;\n" ++
  "  requires band(count < 3_u64, bnot(count == 2_u64));\n" ++
  "  requires bor(count < 3_u64, bxor(count == 2_u64, limit == 2_u64));\n" ++
  "  requires cvt.defined::<u64, u8>(count);\n" ++
  "  requires data^.inner[count] == entry(data)^.inner[0_u64];\n" ++
  "  requires forall spread(k in 0_u64..count, j in 1_u64..limit) when k < j: data^.inner[k] <= data^.inner[j];\n" ++
  "  ensures when Ok(value: granted): granted <= count;\n" ++
  "  ensures when result is Ok(value: got): got >= 0_u64;\n" ++
  "  ensures result is not Err;\n" ++
  "  ensures result is Ok;\n" ++
  "  ensures data unchanged;\n" ++
  "  ensures result.Ok.value <= count;\n" ++
  "} {\n" ++
  "  let cursor = 0_u64;\n" ++
  "  loop (\n" ++
  "    invariant bounded: cursor <= limit,\n" ++
  "    invariant forall seen(q in 0_u64..cursor): data^.inner[q] == q\n" ++
  "  ) {\n" ++
  "    invariant tight: cursor <= limit;\n" ++
  "    break;\n" ++
  "  }\n" ++
  "  for (\n" ++
  "    i in 0_u64..count,\n" ++
  "    invariant below: i < count\n" ++
  "  ) {\n" ++
  "    invariant held: i >= 0_u64 {\n" ++
  "      use (i >= 0_u64);\n" ++
  "      use bounded(i, count);\n" ++
  "      use count times (i + 1_u64 <= count);\n" ++
  "    }\n" ++
  "  }\n" ++
  "  return result;\n" ++
  "}\n\n" ++
  "fn sized(buf: Array<u64, 4>, count: u64) -> total: u64 pure contract {\n" ++
  "  define whole = buf.len == 4_u64;\n" ++
  "  requires whole;\n" ++
  "  requires forall every(k in 0_u64..buf.len): buf[k] >= 0_u64;\n" ++
  "  requires count.len == 0_u64;\n" ++
  "  ensures when Ok(value: kept): kept == count;\n" ++
  "} {\n" ++
  "  return count;\n" ++
  "}\n"

/-- The derivation tree of `src`, if the front end derives it. -/
def tree? : Option Tree :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ => some t
  | _ => none

def tree : Tree := tree?.getD (.node "" [])

/-- The nodes of a production under a node, in document order. -/
def collect : Nat → String → Tree → List Tree
  | 0, _, _ => []
  | fuel + 1, p, n => (if n.prod == p then [n] else []) ++ n.kids.flatMap (collect fuel p)

def nodes (p : String) : List Tree := collect (tree.tokens.length * 16 + 16) p tree

/-- An integer literal of `u64`, and a name. -/
def u (z : Int) : Term := .lit 64 false z
def n (x : String) : Term := .name x

/-- `data^.inner`, `data^.inner[t]` and `s.f`. -/
def inner : Term := .field (.deref (n "data")) "inner"
def at_ (t : Term) : Term := .index inner t
def sf (f : String) : Term := .field (n "s") f

/-- The first contract block, `probe`'s, and its clauses. -/
def block : Option ContractBlock := (nodes "contract_block")[0]?.bind RelRead.contractBlock
def req (i : Nat) : Option Stated := block.bind (·.requires[i]?)
def ens (i : Nat) : Option Ensures := block.bind (·.ensures[i]?)
def hdr (i : Nat) : Option HeaderInvariant := (nodes "header_invariant")[i]?.bind RelRead.headerInvariant
def local_ (i : Nat) : Option LocalInvariant := (nodes "invariant_stmt")[i]?.bind RelRead.localInvariant
def typeInv (i : Nat) : Option TypeInvariant := (nodes "type_invariant")[i]?.bind RelRead.typeInvariant

def defines : List Define := [{ name := "small", rhs := .cmp .lt (n "count") (u 4) }]
def spread : RangeClause :=
  { name := "spread", binders := [{ var := "k", lo := u 0, hi := n "count" }, { var := "j", lo := u 1, hi := n "limit" }],
    guards := [.cmp .lt (n "k") (n "j")], concl := [.cmp .le (at_ (n "k")) (at_ (n "j"))] }
def seen : RangeClause :=
  { name := "seen", binders := [{ var := "q", lo := u 0, hi := n "cursor" }], guards := [],
    concl := [.cmp .eq (at_ (n "q")) (n "q")] }
def each : RangeClause :=
  { name := "each", binders := [{ var := "k", lo := u 0, hi := sf "low" }], guards := [],
    concl := [.cmp .lt (n "k") (sf "high")] }
def okValue (bound : String) (result : Option String) : Route :=
  { result, variant := "Ok", binds := [{ field := "value", bound }] }

#guard tree?.isSome
#guard block.map (·.defines) == some defines
#guard block.map (·.requires.length) == some 12
#guard block.map (·.ensures.length) == some 6
#guard req 0 == some (.rel (.bare (n "small")))
#guard req 1 == some (.rel (.cmp .eq (n "count") (n "limit")))
#guard req 2 == some (.rel (.cmp .ne (n "count") (u 1)))
#guard req 3 == some (.rel (.cmp .le (n "count") (.sub (.add (.mul (u 2) (n "limit")) (u 1)) (n "count"))))
#guard req 4 == some (.rel (.cmp .gt (n "count") (u 0)))
#guard req 5 == some (.rel (.cmp .ge (n "count") (.sub (n "limit") (u 1))))
#guard req 6 == some (.rel (.defined "+defined" (n "count") (n "limit")))
#guard req 7 == some (.rel (.truth2 .band (.cmp .lt (n "count") (u 3)) (.truth1 .bnot (.cmp .eq (n "count") (u 2)))))
#guard req 8 == some (.rel (.truth2 .bor (.cmp .lt (n "count") (u 3)) (.truth2 .bxor (.cmp .eq (n "count") (u 2)) (.cmp .eq (n "limit") (u 2)))))
#guard req 9 == some (.rel (.bare (.row "cvt.defined" ["u64", "u8"] (.cons (n "count") .nil))))
#guard req 10 == some (.rel (.cmp .eq (at_ (n "count")) (.index (.field (.deref (.entry (n "data"))) "inner") (u 0))))
#guard req 11 == some (.range spread)
#guard ens 0 == some { route := some (okValue "granted" none), body := .rel (.cmp .le (n "granted") (n "count")) }
#guard ens 1 == some { route := some (okValue "got" (some "result")), body := .rel (.cmp .ge (n "got") (u 0)) }
#guard ens 2 == some { route := none, body := .rel (.isV (n "result") true "Err") }
#guard ens 3 == some { route := none, body := .rel (.isV (n "result") false "Ok") }
#guard ens 4 == some { route := none, body := .rel (.unchanged (n "data")) }
#guard ens 5 == some { route := none, body := .rel (.cmp .le (.payload (n "result") "Ok" "value") (n "count")) }
#guard (nodes "header_invariant").length == 3
#guard hdr 0 == some (.rel "bounded" (.cmp .le (n "cursor") (n "limit")))
#guard hdr 1 == some (.range seen)
#guard hdr 2 == some (.rel "below" (.cmp .lt (n "i") (n "count")))
#guard (nodes "invariant_stmt").length == 2
#guard local_ 0 == some { name := "tight", rel := .cmp .le (n "cursor") (n "limit"), certificate := none }
def heldSteps : List ProofUse :=
  [.cmp .ge (n "i") (u 0), .named "bounded" [n "i", n "count"], .scaled "count" .le (.add (n "i") (u 1)) (n "count")]
#guard (tree.tokens.find? (·.text == "held")).any fun tok =>
  local_ 1 == some { name := "held", rel := .cmp .ge (n "i") (u 0),
                     certificate := some heldSteps, proofOffset := tok.start }
#guard (nodes "type_invariant").length == 2
#guard typeInv 0 == some (.rel "ordered" "s" (.cmp .le (sf "low") (sf "high")))
#guard typeInv 1 == some (.range "s" each)

/-! ## As the monitor reads them

`Fixture.fnRelations` substitutes a block's definitions and reads a routed
postcondition as none, and `Written.resolved` reads a last step `.len` as
the measure where the type before it has that measure and no such field. -/

def written (fn : String) : List Fixture.Written :=
  ((Fixture.fnInfos tree (readSource tree)).find? (·.fn.name == fn)).map Fixture.fnRelations |>.getD []

def resolved (fn : String) (i : Nat) : Option Stated := (written fn)[i]?.bind (·.resolved)

#guard (written "probe").length == 12 + 6 + 3 + 2
#guard resolved "probe" 0 == some (.rel (.cmp .lt (n "count") (u 4)))
#guard ((written "probe")[12]?.map (·.stated.isNone)) == some true
#guard (written "sized").length == 4
#guard resolved "sized" 0 == some (.rel (.cmp .eq (.measure (n "buf") "len") (u 4)))
#guard resolved "sized" 1 == some (.range { name := "every", binders := [{ var := "k", lo := u 0, hi := .measure (n "buf") "len" }], guards := [], concl := [.cmp .ge (.index (n "buf") (n "k")) (u 0)] })
#guard resolved "sized" 2 == some (.rel (.cmp .eq (.field (n "count") "len") (u 0)))

end RelReadProbe
