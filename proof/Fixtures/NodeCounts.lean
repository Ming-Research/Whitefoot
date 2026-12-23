import Fixtures.RelRead

/-!
# The expression nodes of each form (REL-2)

A relation is formed over at most 4096 expression nodes once its definitions
are substituted. The compiler's test `node_forms` pads each form below to
4096 and to 4097 nodes and expects the size guarded here. The forms are read
from source text through part L2's front end.
-/

namespace NodeCounts

open Kernel

def src : String :=
  "fn probe(i: u64, small: u32, p: Span, r: &Span, a: &Array<u64, 16>) -> result: u64 reads(a), writes(r) contract {\n" ++
  "  define d0 = i;\n" ++
  "  define d1 = d0 + d0;\n" ++
  "  define d2 = d1 + d1;\n" ++
  "  define wrapped = i +wrap i;\n" ++
  "  define wide = cvt::<u32, u64>(small);\n" ++
  "  define below = i < i;\n" ++
  "  requires i <= i;\n" ++
  "  requires 7_u64 <= i;\n" ++
  "  requires p.low <= i;\n" ++
  "  requires r^.low <= i;\n" ++
  "  requires a^.len <= i;\n" ++
  "  requires a^[1_u64] <= i;\n" ++
  "  requires a^[d2] <= i;\n" ++
  "  requires wrapped <= i;\n" ++
  "  requires wide <= i;\n" ++
  "  requires 2_u64 * d2 <= i;\n" ++
  "  requires 2_u64 * (i + d0) <= i;\n" ++
  "  requires bnot(below);\n" ++
  "  requires i +defined i;\n" ++
  "  ensures result <= i;\n" ++
  "  ensures entry(r)^.low <= i;\n" ++
  "  ensures entry(r^.low) <= i;\n" ++
  "} {\n" ++
  "  return i;\n" ++
  "}\n"

def tree : Tree :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ => t
  | _ => .node "" []

def block : ContractBlock :=
  ((RelReadProbe.collect (tree.tokens.length * 16 + 16) "contract_block" tree)[0]?.bind
    RelRead.contractBlock).getD { defines := [], requires := [], ensures := [] }

def nodes (s : Stated) : Nat :=
  match s.expand block.defines with
  | .rel r => r.size
  | .range _ => 0

#guard block.requires.length == 13 && block.ensures.length == 3
-- A comparison with `i` is two nodes over its form.
#guard block.requires.map nodes == [3, 3, 4, 5, 5, 6, 12, 5, 4, 11, 7, 4, 3]
#guard block.ensures.map (fun e => nodes e.body) == [3, 6, 6]

end NodeCounts
