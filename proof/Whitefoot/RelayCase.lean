module

public meta import Whitefoot.FirstCase
public import Whitefoot.FirstCase

/-!
# The relay case: a second program for a context waiting at its guard

The conformance case
`tests/conformance/cases/share-pos-guard-progress-through-relay.wf` starts a
context in `run` that calls `consume` through `relay`, passing it handles of
two shared objects, and waits at `consume`'s guard until `run` sets the first
object's state. This file states of it what `FirstCase.lean` states of the
first case about that wait (`WaitingChildKept`, `WaitingChildMet`): the
started context has two frames and holds handles of two objects while the
root context's step writes the state.

Its tree is a literal, computed once from its bytes by the model's own
judgment (`lit%`), as the first case's is; `lake exe runs` compares the
literal bytes with the file, the literal tree with the judgment's tree, and
runs the code to its status, 7. Its parameters are the first case's, with the
releases of its own edges.
-/

@[expose] public section


namespace Kernel

/-- The lines of `tests/conformance/cases/share-pos-guard-progress-through-relay.wf`,
without their line ends. -/
def relayLines : List String := [
  "fn consume(cell: Shared<u8>, total: Shared<u8>) -> result: unit pure waits {",
  "  let seen = 0_u8;",
  "  atomic value = &cell when value^ != 0_u8 {",
  "    set seen = value^;",
  "  }",
  "  atomic sum = &total {",
  "    set sum^ = seen;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn relay(cell: Shared<u8>, total: Shared<u8>) -> result: unit pure waits {",
  "  consume(cell: move cell, total: move total);",
  "  return unit;",
  "}",
  "",
  "fn run(cell: &Shared<u8>, total: &Shared<u8>) -> result: unit reads(cell), reads(total) waits {",
  "  let watched = shared_share::<u8>(shared: cell);",
  "  let summed = shared_share::<u8>(shared: total);",
  "  spawn relay(cell: move watched, total: move summed);",
  "  atomic value = &cell^ {",
  "    set value^ = 7_u8;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let total = shared_new::<u8>(value: 0_u8);",
  "  run(cell: &cell, total: &total);",
  "  let code = 0_u8;",
  "  atomic sum = &total {",
  "    set code = sum^;",
  "  }",
  "  return std::process::exit_status(code: code);",
  "}"
]

/-- The relay case's bytes, as a literal. -/
def relayBytes : Bytes := nats% linesBytes relayLines

/-- The items of the relay case's derivation tree, as a literal. -/
def relayItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes relayLines))

/-- The relay case's derivation tree. -/
def relayTree : Tree := .node "program" (CTree.toTreeList relayItems)

/-- The relay case as the views and the rows read it. -/
def relaySource : Source := readSource relayTree

/-- The bindings of the relay case that are live on an edge that leaves their
scope, each with its function and type. `relay` moves its parameters into its
call, `run` moves the handles it shares into its start, and the other
parameters of `run`, each `value` and each `sum` are references, which have no
release. -/
def relayLive : List ((String × String) × String) :=
  [(("consume", "cell"), "Shared<u8>"), (("consume", "total"), "Shared<u8>"),
   (("consume", binderName "seen" [0]), "u8"), (("main", binderName "cell" [0]), "Shared<u8>"),
   (("main", binderName "total" [1]), "Shared<u8>"), (("main", binderName "code" [3]), "u8")]

/-- The parameters the rows of the relay case run with: the first case's,
with the releases of the relay's own live bindings [STOR-3]. -/
def relayParams : RowParams := { firstCaseParams with release := releasesOf relayLive }

/-- The relay case's code. -/
def relayCode : SourceCodeK := { source := relaySource, params := relayParams }

/-- `WaitingChildKept` of the relay case: the root context's steps keep the
context it started, waiting at `consume`'s guard above `relay`'s frame, and
its write of the first object's state makes that guard true. -/
def RelayWaitingChildKept : Prop := WaitingChildKept relayCode

/-- `WaitingChildMet` of the relay case: one execution reaches the root
context's write while the started context, in its two frames, waits at its
guard. -/
def RelayWaitingChildMet : Prop := WaitingChildMet relayCode firstCaseEnv 2

end Kernel
