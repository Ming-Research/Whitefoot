# What can be counted on the switched checker?

These are feasibility probes for the [candidate rules](README.md#candidate-rules),
run on 2026-12-27. The active [specification](../../../spec/kernel-spec.md)
still gives partial correctness to recursive calls (CALL-6) and requires
no termination proof (EFF-3). A count of possible annotations depends on
which sites the writer chooses to measure.

## Two baselines for Firn

[Run 52101314441](https://github.com/Ming-Research/Whitefoot/actions/runs/52101314441)
used the switched compiler of `3cf43d951141f796d5a08bd0921e4d17a849135b`.
It ran `whitefootc --graph firn/modules.wfg --check-modules --report` with
separate fresh caches for the [pinned Firn](https://github.com/Ming-Research/Firn-wf/tree/97b419016c6759161e8b990f5812fba67166b579)
and [Firn main at the time](https://github.com/Ming-Research/Firn-wf/tree/4ae418e0d61dde1d6069189796a4b3193045abf3).
Both bind [Halo 4a03a89002ba](https://github.com/Ming-Research/Halo-wf/tree/4a03a89002baf9090aec4e773626bea92b50a895).
The separate Halo benchmark pin would select different code.

Both commands exited 1. Each accepted 19 modules and rejected 10 modules
and the entry. The first errors agree with the Firn rows of the
[switch inventory](../downstream-gaps/switch-modules.tsv). In particular
the scripting module stops at the imported `sequence_new` row (EFF-1).
In [run 52102364900](https://github.com/Ming-Research/Whitefoot/actions/runs/52102364900)
on a copy of the pin, `--delete-redundant`, the subsequent module check
and `--check --entry firn` all exited 1. The deletion command and entry
check both reported EFF-1 at Halo's VM interface, line 113. Deletion
alone cannot supply the change of state representation described in
[the switch study](../downstream-gaps/README.md#what-is-left). In
particular SHARE-2 now permits at most one target that does not settle
once. The two old script statements name multiple changing targets.
Neither is a newly rejected v1.0 statement.

The same run built unmodified pinned Firn on Whitefoot
`2137ff44edd2aa7f81d1d39cd039ffb60cd56b09`, the pre-switch compiler
used for the [side-by-side study](../downstream-gaps/README.md#at-the-v10-switch).
The trial printed the completed inventory after concrete checking with
`collect_statement_calls` and `strongly_connected_components` from
`compiler/src/semantic/calls.rs`. The build exited 0. One inventory had
2,574 executable instances with bodies, including dependencies. It
contained two instances of `eval`, each calling `start` and `resume`
twice, the transfer through `answer_call_entries` to
`script_command_entries`, and the path from the embedding layer's
`resume` through the VM's `resume` to `drive`. A cyclic component
contained 80 instances including `iterator_call`. Counting instances as
written declarations would duplicate edits. A module check in isolation
cannot supply this composition. Use this graph for the original program
and label any results that still need confirmation on a migrated graph.

## Can a script keep the statement open?

The [earlier source study](../places-and-progress/SCRIPTS.md) distinguishes
the existing direct script path from a proposed transaction protocol.
The following observations concern direct EVAL only. Run 52102364900
used two drivers, a fresh standalone server per row, an initial PING
control, and separate connections for EVAL, GET x and SCRIPT KILL, in
that order. Each receive had a 0.5 s observation window. The client
stopped each server after observation. The client exited 0. Only the
finite script's result and value were asserted besides startup checks.

| Lua body | EVAL suffix | EVAL | GET x | SCRIPT KILL |
| --- | --- | --- | --- | --- |
| `redis.call('SET',KEYS[1],'v'); return 7` | `1 x` | 7 | v | NOTBUSY |
| `while true do end` | `1 x` | pending, then script killed | nil | OK |
| `redis.call('SET',KEYS[1],'v'); while true do end` | `1 x` | pending | pending | pending |
| `redis.call('SET','x','v'); while true do end` | `0` | pending | pending | pending |

A pending receive says only that no reply arrived in that window.
The two inputs exercise declared and undeclared keys. No runtime trace
identified the physical locks. The control-flow argument rests on the
[script source](https://github.com/Ming-Research/Firn-wf/blob/97b419016c6759161e8b990f5812fba67166b579/firn/scripting/entry.wf#L448-L701)
and the VM, also printed in [run 52101784220](https://github.com/Ming-Research/Whitefoot/actions/runs/52101784220).
That run's second server connection reset, so the table uses only the
subsequent run with distinct ports.

- A [completed command](https://github.com/Ming-Research/Firn-wf/blob/97b419016c6759161e8b990f5812fba67166b579/firn/scripting/entry.wf#L357-L364)
  can set `wrote`. In both statements (lines 511 and 578), a Budget
  outcome with that flag resumes inside the statement with maximum
  `u64`. [Resume](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/calls.wf#L630-L653)
  installs that budget. A [backward jump](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/handlers.wf#L2153-L2160)
  calls [charge_budget](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/state.wf#L752-L764).
  At [unlimited](https://github.com/Ming-Research/Halo-wf/blob/4a03a89002baf9090aec4e773626bea92b50a895/lib/halo/vm/module.wfm#L105)
  this succeeds without subtracting. A repeating jump with no further
  commands or errors can continue indefinitely within one resume. The
  block then never reaches release or the next attempt's kill check.
- Before a write, exhaustion can restore state and retry outside the
  statement, checking for a kill between attempts. Non-fallback retries
  double the initial 1,000 by saturating addition (lines 448 and 697–699).
  The same sentinel is therefore reachable in principle. The read-only
  row observed an early kill, not saturation.

A finite cap would need to cover each attempt and all its resumptions,
including host callbacks and work between charged instructions. Repeating
a fresh finite allowance inside the same statement still permits an
infinite block. A cap needs an explicit policy for prior writes, pending
publications, recovery and the reply. Finite slices with a saved VM can
instead keep control available, provided other readers cannot observe
partial changes. Releasing the physical hold does not itself grant safe
access to the data. [The control study](../places-and-progress/SCRIPTS.md#back-up-one-step-what-must-stay-together)
details the additional admission and isolation costs. These are design
implications. The probes measured no speed difference.

## What the switched checker distinguished

The current-compiler job of run 52102364900 exercised these ordinary
source relations, with the previous value explicitly bound for the scan.

| Comparison | Exit 0 | Exit 1, REL-6 refuted at the comparison |
| --- | --- | --- |
| `n - at < n - before`, before a labeled continue with `at < n` on entry to the body | increment by one | increment by zero |
| `rest < n`, before a self call with `n > 1` | `rest = n / 2_u64` | `rest = n` |

Both callback controls bound `apply` to `visit_client`. Both exited 0.
Only the body calling back to `apply` yielded a two-member cycle.
The [tree](../../../tests/programs/recursive_tree.wf) and
[list](../../../tests/programs/tail_list.wf) checks exited 0, exposing
two self calls of `count` and one of `drain`. Seeing these edges does
not establish preservation of a selected entry subvalue. The integer
controls establish derivability with explicit readings. A report must
still bind both versions without changing source, check each continuing
edge, and distinguish missing evidence from a demonstrated counterexample.

The [first workflow](https://github.com/Ming-Research/Whitefoot/blob/88b12f3f0c423c5a0bb89b7cbf9368383d3964ba/.github/workflows/tmp-termination.yml)
and [follow-up workflow](https://github.com/Ming-Research/Whitefoot/blob/75fcd7981683564cf77142d1fdf05f706da5583b/.github/workflows/tmp-termination.yml)
hold the probes and commands. For the first workflow fix the moving
checkout to the Firn main revision above. For the follow-up use the
workflow commit for the current job. Read the individual command
statuses and the printed graphs, since the workflow records both
accepted and refused source.
