# What the new checker does not prove downstream, and why

## At the v1.0 switch

For the migrations of Firn, Halo and Snowghost and the parallelism review
(#1716), [switch-proofs.tsv](switch-proofs.tsv) lists the missing proofs,
decided conditions, unanswered steps and redundant certificate by function.
[switch-permissions.tsv](switch-permissions.tsv) lists permissions that
differ. Both are from run 52022337770 on `4f3b13f16b`, which added only
the trial workflow and log printer to `2137ff44ed`. The program pins in
`.github/measure-programs.pin` at that revision are Firn `97b419016c67`,
Halo `555dac4f918a` and Snowghost `d807aa7831a5`.

| Program | Records answered by both | Proofs left open | Conditions now decided true | Steps unanswered | Pairs lost / gained | Loops lost / gained |
|---|---:|---:|---:|---:|---:|---:|
| Firn | 19,019 | 27 | 2 | 0 | 2 / 716 | 0 / 25 |
| Halo | 11,168 | 2 | 0 | 0 | 0 / 296 | 0 / 10 |
| Snowghost | 25,638 | 2 | 9 | 11 | 3 / 1,214 | 0 / 33 |

The study checks the old source with the former front end and compares
recorded obligations and permissions where both checkers can judge them.
The keys in the proofs file are the old syntax node, role and ordinal.
Repeated explanations of one obligation are shown once. In Snowghost,
`match_all` has both an open local invariant record and a redundant
certificate for `winners_within`. The unanswered steps use retired syntax.
See [Forms to rewrite at the switch](#forms-to-rewrite-at-the-switch) for
source changes which this method cannot find. The comparison cannot predict
what further failures will appear after rewriting a module.

In the permissions file, old and new name the checker granting the permission.
Sites are source lines, two lines for a pair, and the first line times the
number of statements for a run. A run is listed when no single run of the
other checker contains it. The corpus rows cover the losses and the newly
permitted loops among cases judged by both checkers. The comparison found
four pairs and two loops lost and forty loops gained in that corpus. These
are permissions before lowering, measured on the original sources. In
particular the lost pair inside `rows` is distinct from the loop itself.

### First rejection in each module and entry

[switch-modules.tsv](switch-modules.tsv) gives the first diagnostic in each
rejected unit. Run 52058728205 (`811efa7360`, compiler of `12c8a0aec6`)
ran `whitefootc --check-modules --report` with a fresh cache on each pinned
graph. All three commands exited 1. Every failure was a language rejection
with a rule. A failure in an imported interface appears in each unit that
reads it. A syntax error can precede identification of the function.

| Graph | Modules rejected / checked | Entries rejected / checked | Earlier count reported by #2155 |
|---|---:|---:|---:|
| firn-test | 10 / 29 | 1 / 1 | 18 |
| halo-e2e | 4 / 17 | 5 / 5 | 7 |
| snowghost | 12 / 52 | 9 / 26 | 17 |

The last column preserves the module counts reported during preparation
(#480 message 14). The two inventories have not been matched unit by unit.
The 11 Snowghost proof steps above can be hidden behind the first rejection
in a module. Halo's pinned graph still fails EFF-1, so it gives no elapsed
time for a successful build under both specifications.

### Where lowering stops

[switch-lowering.tsv](switch-lowering.tsv) records every declined split and
every pair narrowed for unknown storage in the same run's `splits` job.
It compiled each single-file corpus source separately with overlap on and
read the permission report. Of 2,428 successful compilations, the reports
gave 225 loop decisions, including 28 declined splits. Those loops update
shared storage in a form the splitter cannot recombine and run in order.
The site of a loop is its syntax path. The last column links 23 of these
loops to the 40 newly permitted loops above by case and function. For
the two map scans it uses the corresponding one-object cases. The original
`x-buffer-borrowed-columns-run` stops at OP-5. Its `-test-undecided`
counterpart splits `fold` under `+wrap`.

The six pairs give the first and last source lines and the statement
whose storage the report could not describe. A release may overlap a
borrow there, so the group ends. A destructuring, propagating or value
match binding, a general match, a loop, an atomic statement or a control
transfer has unknown storage ends. A match on a call can also inherit
unknown ends from its arms. The list sees reported conflicts only. A
statement outside a permitted run or after an earlier stop may give no
line. The lowering test `a_run_over_a_statement_with_no_described_ends_forms_no_group`
also puts a destructuring binding between two calls in a supplied run.

## Earlier investigation

Question: for each obligation and loop permission of Firn, Halo and Snowghost
that only the active checker grants, is the cause a fault of the new checker, a
form the draft (`spec/next/`) drops, or a rule of the draft to change?
Asked by #1704 and, with its changes and those of #1664, #1754 and #1800 merged, again by
#1845. What is left now, and whose it is, stands in "What is left"; the sections after it
say how each cause was found. The programs are at the pins of `.github/measure-programs.pin`;
the instrument is
`compiler/src/driver/tests/shortcut_study.rs`. A result below is of the commit
and run named beside it, on 2026-12-22 to 24. "Inferred" marks a cause no run
has isolated.

`probes/` holds the minimal programs, named by the group below they witness. A
name ending in `-neg` must be refused; the others say in the text what each rule
set answers.

[`CHECKER-GAPS.md`](CHECKER-GAPS.md) holds the later work on fourteen gaps of the
new checker in joins, slices, loops, permission and definitions, with what
closing them changed over the corpus and these programs.

## What is left

Everything only the active checker proves or permits, or the new one does not answer, over
the three programs with the present rules (2026-12-24, run
51557240617; `eval` is from run 51902610785, and unproved since `afd2dcac3`,
`../checking-growth/README.md`). No obligation
the active checker refutes is proved by the new one. "Rewrite" is a change of the program;
"Forms to rewrite at the switch" gives each, and says which can be made now.

| Program | Function | Obligation | Belongs to |
|---|---|---|---|
| Firn, Halo | `move_results` | the domain of `dest + i`; the bound of the subscript `[d]` | rewrite, now |
| Firn | `eval` | `invariant aligned`, `restore_access_entries`' requirement (two), `answer_call_entries`' requirement | bind one object in the `atomic` |
| Firn | `run_del` | `&slots^[at]` | bind one object in the `atomic` |
| Firn | `run_exists` | `invariant aligned`, `invariant group_offset`, `refresh_access_at`'s requirement, `log_group_commit`'s requirement | bind one object in the `atomic` |
| Firn | `run_msetnx` | `invariant aligned`, `invariant group_offset`, `refresh_access_at`'s requirement (two), `&slots^[rank]`, `invariant stored_group_offset`, `log_group_commit`'s requirement | bind one object in the `atomic` |
| Firn | `run_copy` | `copy_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_smove` | `smove_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_rename` | `rename_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_lmove` | `lmove_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_sintercard` | `sintercard_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_zmpop` | `zmpop_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_combine` | `set_combine_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_zalg` | `zalg_body`'s requirement | bind one object in the `atomic` |
| Firn | `run_zrangestore` | `zrangestore_body`'s requirement | bind one object in the `atomic` |
| Snowghost | `classify_n_text` | `digits_span_to_i32_negated`'s requirement `digits_start <= end` | rewrite, now |
| Snowghost | `match_all` | the certificate of `winners_within`, whose step is redundant | rewrite, at the switch |
| Snowghost | `expand_indexed8`, `expand_gray_alpha16`, `expand_rgb8_opaque`, `expand_rgba16`, `expand_indexed_packed`, `expand_rgb16`, `scatter_pixels`, `expand_rgb8`, `intern_one_group`, `verify_group` | unanswered, one each: a step with a decimal multiplicity | rewrite, at the switch |
| Snowghost | `relocate` | unanswered: a step that is a bare name | rewrite, at the switch |

An `atomic` over two objects is refused by SHARE-2 before any of its obligations matters.

| Program | Loop only the active checker permits | Belongs to |
|---|---|---|
| Firn | `log_accept_error`, `sha1hex` | #1945: judge the permission with the fact sources |
| Halo | `sha1hex` | #1945 |
| Snowghost | `match_all`, `store_transparency` | #1945 |

Where the draft's rules judge the modules themselves (run 51536526997) they refuse, beside
the places above: SHARE-2 in five modules of Firn (first at
`connection_events/owners.wf:188`, `scripting/entry.wf:511`,
`commands/collection-scan.wf:484`, `persistence/rewrite-dataset.wf:43` and
`server/promoted.wf:33`), and OP-1 at `store/store.wf:54`, where the program calls
`shared_map_new`, an operation the draft does not have. Each is a form the draft drops, so the
program changes, at the switch.

Of the obligations both checkers answered, the new one leaves 25 of 8,320 not proved in
Firn, 2 of 5,060 in Halo and 2 of 13,968 in Snowghost, with 11 unanswered there. The
compiler is main at `3570f06cea` with the join rule below. With main's own join rule the
same obligations are left (run 51557241682).

## Obligations as #1704 found them

"Unanswered" is a value the new checker's state does not have. The first count is
of main at `e0f3b521f` (runs 51278640517, and 51286425475 for Firn); the second of
#1704's branch at `a498c0a67`, with main at `9e58df49b` (run 51320958353).

| Program | Answered | Not proved | Unanswered | Answered after | Not proved after | Unanswered after |
|---|---:|---:|---:|---:|---:|---:|
| Firn | 8,231 | 11 | 89 | 8,320 | 33 | 0 |
| Halo | 5,060 | 2 | 0 | 5,060 | 2 | 0 |
| Snowghost | 13,964 | 39 | 14 | 13,967 | 39 | 11 |

In neither count is an obligation the active checker refutes proved by the new
one. With #1754 merged into `e0f3b521f` Snowghost has 16 not proved
(run 51278640089).

| Cause | Where | Evidence | Belongs to |
|---|---|---|---|
| The place an `atomic` binds has no place in the checker's form, so no length below it has a value | Firn's 89 unanswered | Fixed: the held state is storage of its own in the analysis phase, and all 89 are answered (run 51320958353); `13-length-below-atomic` | #1704 |
| Length bounds of a payload or field at a join | 23 growth calls in Snowghost and 7 of Firn's postconditions, named below | Gone with #1754 merged (Snowghost, measured); names of #1754's own list (Firn, inferred) | #1754 |
| A bound left after `x != 0` or a growth | `push`, `push_node`, `push_attribute`, `push_item`, `classify_n_text`, `reconstruct_*` | `12-double-one`, `12-double-zero`, `12-previous-wrap` accepted on #1664's branch (run 51292610971) | #1664 |
| A step multiplied by a named constant is redundant under PRF-1 | Snowghost `match_all` | `12-const-multiplicity` refused, `12-const-no-step` accepted under the draft | the switch: delete the step |
| `move_results` clamps with `if` and states no relation | Halo and Firn, 2 each | `09-*` | the program: see below |
| An arm whose inputs contradict each other is counted at a join (STATE-4) | no downstream obligation | Fixed: a join leaves such an input out; `11-one-value-pos` was refused by the new checker (run 51309941515) and is accepted (run 51327000824) | #1704 |
| Two objects in one `atomic` (SHARE-2 allows one) | Firn `run_exists`, `run_msetnx`, `run_del`, `run_copy` and others of the form `atomic slots = &store^.keys[keys], m = &store^.meta` | Appear once the 89 are answered (run 51320958353), named below | the program, at the switch |

The obligations still not proved, by cause:

- #1754, Snowghost, one each: `add_own`, `append_byte`, `emit`,
  `insert_afe_at`, `insert_open_at`, `push_alt`, `push_closer`, `push_compound`,
  `push_index`, `push_instr`, `push_item` (over `items`), `push_order`,
  `push_range`, `push_reach`, `push_within_bytes`, `push_within_codepoints` and
  `push_within_pathspan`; two each: `append_group`, `push_within` and `put`.
  Each grows a full container and then places one value: `length < cap` after
  the join of the grown and the ungrown arm.
- #1754, Firn (inferred): the postcondition of `record_effects`, `incr_log`,
  `expire_meta`, `stream_write_meta`, `getex_meta`, `set_meta` and `zmpop_meta`, and
  the header invariant of `stream_log_rewritten`: the log is no shorter than at entry.
- #1664, Snowghost: `push` (twice), `push_node`, `push_attribute`,
  `push_item` (over `cell`, four times), `classify_n_text`, and
  `reconstruct_start_index` and `reconstruct_active_formatting_elements`
  (three calls, one header invariant and two local invariants).
- The certificate of `match_all`, and `move_results` in Halo and Firn (two each):
  see the table.
- Two objects in one `atomic`, Firn: `run_exists`, `run_msetnx`, `run_del`,
  `run_copy`, `run_smove`, `run_rename`, `run_lmove`, `run_sintercard`,
  `run_zmpop`, `run_combine`, `run_zalg` and `run_zrangestore`. The length of
  `slots` is compared with the keys', and a group's start with the log's length.
  A map's entries and its `meta` are two targets, which SHARE-2 does not admit.
- The postconditions of `answer_call` and `answer_call_entries` (Firn), traced since: see
  "The comparison repeated".

Snowghost's 14 unanswered were 11 `LocalInvariant` records, each a step the
draft's grammar does not have: ten a decimal multiplicity (`relocate` has the
eleventh, a bare name), rewritten at the switch as below; and three `Bounds`.

The three `Bounds` whose length had no value (`afe_attr_at`,
`element_attr_value_is`, `snapshot_element_attributes`) are answered since main at
`ca1877160` (run 51292611463).

## Loop permissions as #1704 found them

Counted loops the two checkers permit, on main at `e0f3b521f` (run 51278640517).
On #1704's branch (run 51320958353) one of Firn's three, `run_config_set`, is
permitted by both; the other counts are the same.

| Program | Both | Only active | Only new | Neither |
|---|---:|---:|---:|---:|
| Firn | 40 | 3 | 20 | 450 |
| Halo | 18 | 1 | 10 | 237 |
| Snowghost | 217 | 6 | 26 | 1,241 |

Only the active checker permits:

- `log_accept_error`, `run_config_set` (Firn), `sha1hex` (Firn and Halo),
  `store_transparency` (Snowghost): the permission is judged without what calls
  and `atomic` guards establish. Judged with those facts Firn keeps 1
  (`run_config_set`, since permitted) and Snowghost 5 (run 51292611463). #480 owns
  that change.
- Five loops of four functions, `build_filters` (two), `collect_stage`, `match_all`
  and `match_elements` (Snowghost): the called function also reads the length of
  what it accumulates into. PAR-4 as drafted before #1800 refused this for `&Box<Array<T>>`
  (`07-marks-through-call`), whose length is a place. For a slice the length is
  the reference's own (MSR-1) and refusing is a fault (`07-marks-through-slice`).
  With that read left out of the summary, no loop is only the active checker's
  (run 51303138099).

The owner decided that such a read keeps the permission, and #1800 changed PAR-4,
the new checker and the cases. With its change four of the five loops are permitted;
`match_all`'s is still refused, because its places are not proved disjoint (run
51312682534, `../draft-gaps/README.md`). The trial permitted that one too, because it
had also read the fact sources: see "The comparison repeated". The two minimal programs are
[`07-marks-through-slice.wf`](probes/07-marks-through-slice.wf) and
[`07-marks-through-call.wf`](probes/07-marks-through-call.wf) (`&Box<Array<T>>`),
`probe`'s loop in each. The active checker permits it in the second only. The
new one permitted neither before the change (run 51292611463) and both with the read
left out (run 51303138099). A read of any other part of the argument does not follow: a call is
judged by its row alone, so two calls with one row, each accumulating the field
the other reads, would be permitted wrongly (by reading, not run).

Filling rows of a fixed width (`07-rows`) is permitted by the active checker
only without a certificate. The draft's way is a multiplied step in `apart`
(`07-rows-apart`): the draft's rules accept it and the new checker proves the
rows apart with it, while the active rules refuse it by RANGE-4. No downstream
loop needs it once the above are fixed.

The 415 loops named in #1704's background are of Snowghost's Paged port, whose
source is not in the pinned revision. They match the port's own ledger,
`research/investigations/structure-edits/runs/paged-layout-ledger.md` on
Snowghost-wf's branch `research/m2-paged-par2`: of the layout loops with a
counterpart before the port, 413 stay denied and 2 become denied, at source
`64e6dbfc4b93` with the compiler of 2026-10-07 (that these are the 415 is
inferred from the sum). The present compiler cannot count them: it refuses the port's source at
`64e6dbfc4b93` and at the branch's last commit `d9a6532b` before any loop is judged, since
the port uses `held`, now a reserved word, as a name (first at
`oracle/style/delta.wf:1019:7`; run 51314294857). Counting them needs the port
brought to today's syntax, which is Snowghost's work.
#1697's five minimal forms of them are permitted by both checkers
(run 51156444130).

## The comparison repeated with #1800 merged

On main at `44e3a8f61`, 2026-12-24 (run 51536526997, commit `9f41645ff`, which adds
only tests and a workflow). No obligation the active checker refutes is proved by
the new one.

| Program | Answered | Not proved | Unanswered | Loops only the active checker permits |
|---|---:|---:|---:|---|
| Firn | 8,320 | 25 | 0 | `log_accept_error`, `sha1hex` |
| Halo | 5,060 | 2 | 0 | `sha1hex` |
| Snowghost | 13,967 | 2 | 11 | `match_all`, `store_transparency` |

Everything given to #1754 and #1664 above is gone but `classify_n_text`. The causes
of what #1704 had left open:

- `classify_n_text`: two `+wrap 1_u64` in a row (`17-wrap-wrap`). OP-17 states the
  first as two bounds, `1 <= r - a` and `r - a <= 1`, not as `r == a + 1`; so
  `r <= end` is only combined from other facts, and DER-1 does not make a combined
  bound strict by `r != end`. The second sum may then wrap as far as OP-18's
  interval says. With either sum written `+` both rule sets accept the program.
  With the first stated as an equality `17-wrap-wrap` is accepted and
  `classify_n_text` is proved (run 51538659372).
- `answer_call` and `answer_call_entries`: each returns after a call through a
  function-kind parameter, whose contract the new checker did not read;
  `18-formal-ensures` shows it (run 51538659372). It reads it since item 1955, and
  both postconditions are proved (run 51902610785,
  `../formal-contracts/README.md`).
- `match_all`'s loop, and the other loops only the active checker permits: the
  permission is judged without the fact sources, so the exact products that keep
  the ranges apart are unknown. With the sources read, no loop of the three
  programs is only the active checker's (Firn and Halo run 51538659372, Snowghost
  run 51543474835, there also with the sources read in `match_all` and
  `store_transparency` alone). #1704's trial had read them; #1800's run had not.
  With them the function `finish_lines` alone takes 548 s.

Two gaps no downstream program meets, both accepted by the active rules and
rejected by the draft's (REL-6, run 51538659372):

- `15-two-bindings`: a join formed a state form for the first binding with a fork
  value only. With one for each such binding the program is accepted, as the draft now has
  it: see the next section.
- `16-checked-two-arms`: two arms compute one checked product under different
  bounds. Matching it in each arm is accepted by both. The owner kept the draft as it is
  (decision `a-checked-result-gets-no-bound-at-a-join`).

## Which relations a join keeps for equal bindings

STATE-4 forms, at a join, the relations of the fork over the joined values. Where
several bindings hold one value x0 at the fork, four readings were compared, on
44e3a8f61 with a trial in `candidates()` (`semantic/kernel/derive/join.rs`). Before
the measurement the criterion was: under five times the work when the program
doubles, and at most 1% more work over the three programs.

- first: x0 becomes the first binding that held it. Main did this.
- one each: one relation for each binding, every other old value becoming the first
  binding that held it.
- one each, or kept: as before, and for each binding one more relation in which
  every other old value stays as it was.
- pairs: any two old values become any of their bindings or stay.

Every choice for every old value was not tried: a relation over t old values with
two bindings each has 2^t of them.

| Program | first | one each | one each, or kept | pairs |
|---|---|---|---|---|
| `15-two-bindings` | REL-6 | accepted | accepted | accepted |
| `20-kept-old-value` | REL-6 | REL-6 | accepted | accepted |
| `21-later-with-later` | REL-6 | REL-6 | REL-6 | accepted |
| `21-later-with-later-said` | accepted | accepted | accepted | accepted |

This is why STATE-4 now has the third reading; decision
`each-place-that-held-a-value-keeps-its-relations`. The active rules accept all four (`15` run 51538659372, the others run 51550831634;
`15` under the last two columns is inferred, since each holds every relation of
"one each"). The last program states the lost relation as an `invariant` between
the joins. With only the first of their two joins, the `20` and `21` programs are
accepted under every reading (run 51550831634): the derivation proves such a goal
by probing the join, and only a later join needs the recorded relation.

Literals of the derivation when a program doubles (run 51550831634):

| Doubled | first | one each | one each, or kept | pairs |
|---|---|---|---|---|
| bindings of each old value: 4, 8, 16, 32 | 1,866; 5,990; 21,150; 79,118 | 2,106; 6,886; 24,510; 92,014 | 2,262; 7,390; 26,286; 98,638 | 2,613; 10,477; 51,261; 297,565 |
| old values in one relation, two bindings each: 2, 4, 8, 16 | 784; 2,494; 8,794; 32,914 | 790; 2,506; 8,818; 32,962 | 930; 2,978; 10,530; 39,458 | 965; 4,158; 21,658; 133,650 |
| bindings over a chain of old values: 4, 8, 16 | 6,011; 21,955; 84,083 | 6,577; 23,705; 89,929 | 7,322; 26,146; 98,354 | 7,833; 27,825; 104,097 |
| three old values, all moved: 8, 16, 32 | 16,305; 60,121; 230,697 | 16,305; 60,121; 230,697 | 18,073; 65,761; 250,225 | 38,409; 196,041; 1,163,721 |

The worst step is 3.84 times for "first", 3.81 for "one each, or kept" and 6.17 for
"pairs". The two generators kept as tests (`q-holders` and `q-held-terms` in `kernel_derive/probes.rs`) fail under "pairs"
(run 51554749757).

The joins' work over the programs, "first" (run 51557241682) and "one each, or kept" (run
51557240617):

| Program | Joins | Theory calls | Literals |
|---|---:|---|---|
| Firn | 5,364 | 63,107 to 63,161 (0.09%) | 701,856 to 702,558 (0.10%) |
| Halo | 2,771 | 35,787 to 35,829 (0.12%) | 380,369 to 381,006 (0.17%) |
| Snowghost | 4,758 | 60,758 to 60,889 (0.22%) | 697,822 to 700,753 (0.42%) |

No obligation of the three programs changes under any reading (run 51548605555).

The first binding that held an old value is the first declared. The checker
ordered them by the numbers of their roots, which follow first use: a
reference passed to a call numbers every binding it may name, one declared
later among them. `q_named_before_declared_k2` in `kernel_derive/probes.rs` was
refused for it (run 51562764279). Ordered by declaration, the three programs
give the same obligations, loops and work (run 51561064840).

## Bindings with different old values that become one value

Where `a` held x and `b` held y, and one branch gives both p and the other both
q, the joined value is one, and the join read the old value of the first
binding alone. It recorded nothing of `b` and y, so `y + y <= b + f` over two
such joins was refused (REL-6, run 51562768352), though STATE-4 bounds each
place. Now the join keeps every old value the places held, and a form says
which of them its joined value stands for. `v - x` can be the transition form of
`a` and a state form of `b`, and the two are kept apart, so that the
second does not take the place of the first.

One join of 4, 8 and 16 such bindings stays under five times the work per
doubling (`q-meeting`, run 51562763881). In the three programs only Snowghost has
such joins: 30,651 to 30,655 forms, 60,889 to 60,897 theory calls, 700,753 to
700,783 literals. No obligation and no loop changes (run 51562767779).

## A loop with `apart`

`08-scatter-slices` stops as unsupported (`RangeOrdinaryGoal`) under the active rules.
Under the draft's rules the new checker proves its four obligations and judges the
certificate itself (#1972), and rejects it at PAR-3 (active id RANGE-5). The requirement
says that no two iterations share both the row and the column, while two places are
separated only where one of their positions is proved to differ (decision
`one-proved-separation`), and here neither is. Under a requirement that no two
iterations share the row, the same loop is accepted, and so is the table as one array
indexed by `8_u64 * r + c` under a requirement that no two iterations share that offset.
The conformance cases `par3-neg-two-positions-only-together-separate`,
`par3-pos-one-position-alone-separates` and `par3-pos-one-offset-of-two-numbers-separates`
hold the three. Without `apart` the draft's rules accept the program (run 51543474835).

## Work without a memo

Three walks repeated shared work before #1704:

- `affine` in `semantic/kernel/derive/join.rs`: 42, 754, 13,530 and 242,786 calls
  for sums of 6, 12, 18 and 24 terms (`05-sum-*`, run 51292611463); each sum's terms
  are now computed once.
- `entry_held` in `semantic/kernel/sources/payloads.rs`: 131,071 reads for a value
  of 16 shared levels (run 51309941515), now 17 (run 51327000824).
- The facts of a checked operation were published again at every branch that could
  see it. They are now published once, where the operation stands, under the
  condition that its result holds `Ok`.

The same shape in `kernel/truth.rs` was fixed by #1653 (`05-band-*`); the seconds
still seen at 24 are the active checker's.

Before the last of these was adopted, a trial compared it with the old way over the
conformance cases (run 51314296569). The criterion was no changed answer and at most
1% more work. All 46,234 answers were the same, probes were equal at 27,674, calls of
the theory rose from 172,370 to 173,296 (0.54%) and literals from 5,438,240 to
5,457,930 (0.36%).

## Forms to rewrite at the switch

- `match_all`: delete the step multiplied by the constant. The active checker
  needs it, so not before.
- The ten `use 3 times (...)` steps of Snowghost: a decimal is no multiplicity in
  the draft. Delete them (`12-decimal-no-step`); the active checker needs them.
- `use filled;` in `relocate`: the draft has no bare name; write the comparison.
- `move_results`: write `invariant fits: filled <= room;` after the first clamp,
  or compute either clamp with `imin`. Both checkers accept these, so this can
  be done now (`09-move-invariant-after-first`, `09-move-imin-filled`,
  `09-move-imin-copied`).
- `classify_n_text`: write one of the two `+wrap 1_u64` as `+`. It says that the sum does
  not wrap, which is provable there, and both checkers accept it (run 51538659372), so
  this can be done now.
- An `atomic` over two objects, such as an entry of `keys` and the store's `meta`: bind
  one object, whose state holds what changes together. These are the five modules of Firn
  that SHARE-2 refuses.
- `store/store.wf:54` in Firn: `shared_map_new` is not in the draft's prelude. The draft
  creates the map as a value, `map_new`, inside the state of a shared object, `shared_new` (OP-1, SHARE-2).

## Reproducing the two-checker comparison

Commit `2137ff44ed` keeps both checkers, the study and its original scripts.
Once the workflow leaves the default branch, selecting that commit in
Actions cannot dispatch it. To reproduce the comparison, use the project's
temporary workflow procedure on that revision with the original jobs from
`.github/workflows/downstream-compare.yml` and the program pins above.
The `compare` and `loops` jobs print `SHORTCUT STUDY` lines for obligations
and permissions respectively.

## Limits

- The seconds DOWNSTREAM.md of `../derivation-shortcuts/` gives for derivation
  alone are an estimate, not a measurement; #480 should not cite them as one.
