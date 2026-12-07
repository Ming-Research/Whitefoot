# Cases the grammar, module, diagnostic and host family hands to the other test items

Item 488 (T8) wrote the verdict ledger of the cases whose first cited rule is in
GRAM, FORM, MOD, PROG, DIAG, PRE, SNAP or SCOPE (`tests/conformance/next/ledger/t8.jsonl`).
A case whose first cited rule is in another family belongs to that family's T
item, and its ledger entry is written there, even when a rule of T8's family
that it cites splits, merges or retires (the owner's rule for items 481 to 488).
This record lists those cases, grouped by the item that writes them, with what
the rule map and the draft's text say about each. A group is deleted once its
item has written its ledger entries, and the file goes at the switch (item 480,
C13) at the latest.

Each row gives the case, the manifest's expected verdict, the cited ids of T8's
families that change with the new ids this item found for them, and a note when
the target changes. The new ids are a default found from the rule map's part
rows (`spec/next/rules/*.tsv`) and the case's source: `PRE-2` stays `PRE-2` for
the declarations of the six host modules, adds `HOST-2` where the source calls
`exit_now` or `sleep_until` (the outcome, completion and end of a host call),
adds `HOST-3` where it instantiates a host function at a type parameter, and
adds `TYPE-12` where a guard reaches a self-changing host handle (the Changes by
itself cell); `DIAG-2` becomes `STATE-2` where the case rests on a recursive
component's induction hypotheses and `FN-5` where it rests on a function-kind
formal; `GRAM-10` becomes `GRAM-8` for named arm binders, with `OWN-13` where a
final `..` covers fields; `GRAM-11` becomes `GRAM-8`; `GRAM-2` becomes `PROG-4`
for a heap declaration's placement; `DIAG-1` becomes `DIAG-4` where the case
pins which rejection is reported at one node. The receiving item reads each case
against its own rules and may choose differently. Line numbers in the notes are
those of `spec/next/kernel-spec.md` at the commit that wrote this record.

`STOR-8` is not an id of T8's families, but its three destinations are T8's:
`PROG-5` for what a source bundle's heap declaration withdraws (the `stor8-*`
cases of a no-heap bundle) and `MOD-17` for a no-heap entry's execution closure
(the `stor8-*` cases of an entry), by the rows of `spec/next/rules/02.tsv`.
Item 484 reaches both sides of `PROG-5` and `MOD-17` through them, which is why
T8 wrote no new case for those two rules.


## #481 (ENT, MSR, CALL, GIVE)

2 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `call4-pos-route-names-a-result-ordinal` | run | GRAM-2 -> GRAM-2, REL-1 |  |
| `msr3-pos-a-construct-field-and-its-destructuring-carry-the-measures` | run | GRAM-10 -> GRAM-8 |  |

## #482 (RANGE)

No case.


## #483 (FN, INV, PRF, HOLD)

44 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `fn8-neg-external-actual-without-fact` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `fn8-pos-external-actual-after-branch` | run | PRE-2 -> PRE-2 |  |
| `fn8-neg-requires-control` | GRAM-2 | GRAM-2 -> GRAM-2 | the expected rule GRAM-2 splits: choose its destination |
| `fn8-neg-requires-set` | GRAM-2 | GRAM-2 -> GRAM-2 | the expected rule GRAM-2 splits: choose its destination |
| `accept-sysentry-command-all-inputs` | accept | PRE-2 -> PRE-2 |  |
| `accept-sysentry-command-no-inputs` | accept | PRE-2 -> PRE-2 |  |
| `reject-sysexit-return-u8-no-conversion` | FN-1 | PRE-2 -> PRE-2 | the expected rule FN-1 splits: choose its destination |
| `reject-sysentry-label-outside-entry` | accept | PRE-2 -> PRE-2 |  |
| `fn4-neg-pure-member-binds-release` | FN-4 | PRE-2 -> PRE-2 |  |
| `run-sysexit-code-0` | run | PRE-2 -> PRE-2 |  |
| `run-sysexit-code-1` | run | PRE-2 -> PRE-2 |  |
| `run-sysexit-code-2` | run | PRE-2 -> PRE-2 |  |
| `fn9-pos-same-scc-summary` | accept | DIAG-2 -> STATE-2 |  |
| `accept-par3-staged-denied-exit-in-remainder` | accept | PRE-2 -> PRE-2 |  |
| `run-sysin-read-to-end` | run | PRE-2 -> PRE-2 |  |
| `fn8-neg-write-range-unproved` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `fn8-neg-write-past-source` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `fn10-neg-position-named-arguments` | GRAM-11 | GRAM-11 -> GRAM-8; DIAG-1 -> DIAG-4 | GRAM-11 becomes GRAM-8 (line 431), defined before FN-10 (line 1355): the target becomes GRAM-8 |
| `fn10-neg-callee-named-arguments` | GRAM-11 | GRAM-11 -> GRAM-8; DIAG-1 -> DIAG-4 | GRAM-11 becomes GRAM-8 (line 431), defined before FN-10 (line 1355): the target becomes GRAM-8 |
| `fn10-neg-reference-requires` | FN-8 | DIAG-1 -> DIAG-4 | FN-8 becomes REL-6 (DIAG-1 lines 285-290 and the requirement part of FN-8), defined at line 1572 of spec/next/kernel-spec.md after FN-10 at line 1355: if both rejections are established at this call, DIAG-4 cites FN-10, so the target may become FN-10 |
| `fn10-neg-release-requires` | FN-8 | DIAG-1 -> DIAG-4 | FN-8 becomes REL-6, defined at line 1572 after FN-10 at line 1355: if both rejections are established at this call, DIAG-4 cites FN-10, so the target may become FN-10 |
| `fn10-neg-callee-effects` | FN-10 | DIAG-1 -> DIAG-4 | FN-10 (line 1355) is defined before EFF-5 (line 1425): the target stays FN-10 |
| `fn9-pos-result-recursive-forward` | accept | DIAG-2 -> STATE-2 |  |
| `fn8-neg-grow-vector-free-after-push` | FN-8 | MOD-6 -> MOD-6 | the expected rule FN-8 splits: choose its destination |
| `cancel-drop-neg-tail-borrow` | FN-10 | PRE-2 -> PRE-2 |  |
| `snapshot-neg-outside-atomic` | HOLD-1 | (no changed id; the case sources use std::snapshot) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `snapshot-neg-local-cut` | HOLD-1 | (no changed id; the case sources use std::snapshot) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `snapshot-neg-shared-write` | HOLD-1 | (no changed id; the case sources use std::snapshot) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `snapshot-neg-projected-write` | HOLD-1 | (no changed id; the case sources use std::snapshot) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `snapshot-pos-function-actual` | accept | SNAP-1 -> (retired) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `snapshot-pos-forwarded-capture` | accept | SNAP-1 -> (retired) | removed, empty replaced_by, class capability-retired: its source uses std::snapshot and its first rule HOLD-1 retires whole |
| `fn9-pos-recursive-written-clause` | accept | DIAG-2 -> STATE-2 |  |
| `fn9-pos-recursive-halves` | run | DIAG-2 -> DIAG-2 |  |
| `fn9-neg-recursive-halves-bound` | FN-9 | DIAG-2 -> DIAG-2 | the expected rule FN-9 splits: choose its destination |
| `fn9-pos-recursive-one` | run | DIAG-2 -> DIAG-2 |  |
| `fn9-pos-recursive-mutual-written` | run | DIAG-2 -> DIAG-2 |  |
| `fn9-neg-recursive-mutual-member-return` | FN-9 | DIAG-2 -> STATE-2 | the expected rule FN-9 splits: choose its destination |
| `fn9-pos-recursive-some-route` | run | DIAG-2 -> DIAG-2 |  |
| `fn9-neg-recursive-field-write` | FN-9 | DIAG-2 -> DIAG-2 | the expected rule FN-9 splits: choose its destination |
| `fn9-neg-recursive-own-postcondition-at-entry` | FN-9 | DIAG-2 -> DIAG-2 | the expected rule FN-9 splits: choose its destination |
| `range2-pos-recursive-zero-fill` | run | DIAG-2 -> DIAG-2 |  |
| `fn9-pos-recursive-cross-module-written` | accept | DIAG-2 -> STATE-2 |  |
| `fn9-neg-recursive-cross-module-member-return` | FN-9 | DIAG-2 -> STATE-2 | the expected rule FN-9 splits: choose its destination |
| `fn9-neg-recursive-formal-stronger-actual` | FN-9 | DIAG-2 -> STATE-2 | the expected rule FN-9 splits: choose its destination |

## #484 (TYPE, STOR, PROV, WIN, LIV, CONST)

54 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `type11-pos-formal-written-length-publication` | accept | DIAG-2 -> FN-5 |  |
| `type11-neg-formal-written-length-strengthening` | FN-9 | DIAG-2 -> FN-5 | the expected rule FN-9 splits: choose its destination |
| `type6-pos-binder-beside-function` | run | GRAM-10 -> GRAM-8 |  |
| `x-enum-payload-give` | run | GRAM-10 -> GRAM-8 |  |
| `x-enum-multiwidth-dispatch` | run | GRAM-10 -> GRAM-8 |  |
| `x-enum-stmt-payload-check` | run | GRAM-10 -> GRAM-8 |  |
| `x-nominal-multifield-payload-run` | run | GRAM-10 -> GRAM-8 |  |
| `win3-neg-arm-rest-covers-linear-payload` | WIN-3 | GRAM-10 -> GRAM-8, OWN-13 | the expected rule WIN-3 splits: choose its destination |
| `sys14-no-path-from-bytes` | TYPE-5 | PRE-2 -> PRE-2 |  |
| `prov6-pos-destructuring-consume-discharges-the-obligation` | run | GRAM-10 -> GRAM-8 |  |
| `prov1-pos-a-nominal-declares-a-store-region` | accept | GRAM-2 -> GRAM-2 |  |
| `systcp-connection-moved-half-kills-binding` | PROV-6 | PRE-2 -> PRE-2 | the expected rule PROV-6 splits: choose its destination |
| `stor8-neg-no-heap-segments-filled` | STOR-8 | GRAM-2 -> PROG-4 | STOR-8 becomes PROG-5 and the expected rule STOR-8 becomes PROG-5 |
| `type5-neg-vector-as-relative-path` | TYPE-5 | PRE-2 -> PRE-2 |  |
| `stor8-neg-no-heap-calls-allocating-row` | STOR-8 | GRAM-2 -> PROG-4 | STOR-8 becomes PROG-5 and the expected rule STOR-8 becomes PROG-5 |
| `stor8-neg-no-heap-names-box` | STOR-8 | GRAM-2 -> PROG-4 | STOR-8 becomes PROG-5 and the expected rule STOR-8 becomes PROG-5 |
| `stor8-pos-no-heap-program` | accept | GRAM-2 -> PROG-4 | STOR-8 becomes PROG-5 |
| `type2-pos-opaque-struct-declarations` | accept | GRAM-2 -> GRAM-2 |  |
| `type2-pos-readonly-field-read-and-whole-replace` | run | MOD-6 -> MOD-6 |  |
| `stor8-neg-entry-closure-allocates` | STOR-8 | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 and the expected rule STOR-8 becomes MOD-17 |
| `stor8-pos-unused-allocating-helper` | accept | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 |
| `stor8-neg-entry-closure-holds-heap-layout` | STOR-8 | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 and the expected rule STOR-8 becomes MOD-17 |
| `stor8-neg-recursive-allocating-component` | STOR-8 | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 and the expected rule STOR-8 becomes MOD-17 |
| `stor8-pos-uncalled-supplied-actual` | accept | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 |
| `stor8-neg-called-allocating-actual` | STOR-8 | MOD-9 -> MOD-9 | STOR-8 becomes MOD-17 and the expected rule STOR-8 becomes MOD-17 |
| `stor8-pos-no-heap-key-set` | run | GRAM-2 -> PROG-4 | STOR-8 becomes PROG-5 |
| `type11-pos-module-boundary` | run | MOD-6 -> MOD-6 |  |
| `type11-neg-writable-public-field` | TYPE-11 | MOD-6 -> MOD-6 | the expected rule TYPE-11 splits: choose its destination |
| `systime-neg-instant-constructed` | TYPE-2 | PRE-2 -> PRE-2 |  |
| `sysappend-neg-append-through-read-half` | TYPE-5 | PRE-2 -> PRE-2 |  |
| `type2-neg-array-destructuring-let` | TYPE-2 | DIAG-1 -> DIAG-1 |  |
| `type2-neg-slots-destructuring-let` | TYPE-2 | DIAG-1 -> DIAG-1 |  |
| `type2-neg-ring-destructuring-let` | TYPE-2 | DIAG-1 -> DIAG-1 |  |
| `type2-neg-segments-destructuring-let` | TYPE-2 | DIAG-1 -> DIAG-1 |  |
| `type9-neg-generic-swap-argument-provenance` | TYPE-9 | DIAG-1 -> DIAG-1 |  |
| `type9-neg-renamed-generic-swap-argument` | TYPE-9 | DIAG-1 -> DIAG-1 |  |
| `syshostpath-neg-directory-is-not-authority` | TYPE-5 | PRE-2 -> PRE-2 |  |
| `syshostpath-neg-authority-not-constructed` | TYPE-2 | PRE-2 -> PRE-2 |  |
| `shared-read-neg-range-consume` | WIN-3 | DIAG-1 -> DIAG-4 | WIN-3 (line 981) is defined before SHARE-2 (line 1662): the target stays WIN-3 |
| `prov6-pos-copy-destructuring-source-live` | run | GRAM-10 -> GRAM-8, OWN-13 |  |
| `win3-neg-frozen-element-take` | WIN-3 | DIAG-1 -> DIAG-4 | WIN-3 (line 981) is defined before SHARE-1 (line 1654): the target stays WIN-3 |
| `stor1-pos-empty-window-header` | run | PRE-2 -> PRE-2 |  |
| `stor1-pos-paged-empty-header` | run | PRE-2 -> PRE-2 |  |
| `type2-neg-entries-readonly-field-written-argument` | TYPE-2 | MOD-6 -> MOD-6 |  |
| `type2-neg-map-readonly-field-written-argument` | TYPE-2 | MOD-6 -> MOD-6 |  |
| `opaque-instant-neg-destructuring-let` | TYPE-2 | PRE-2 -> PRE-2; DIAG-1 -> DIAG-1 |  |
| `type11-pos-recursive-enum-payload-producer` | accept | DIAG-2 -> STATE-2 |  |
| `type11-pos-recursive-struct-producer` | accept | DIAG-2 -> STATE-2 |  |
| `type11-neg-recursive-exit-breaks-invariant` | FN-9 | DIAG-2 -> DIAG-2 | the expected rule FN-9 splits: choose its destination |
| `type11-pos-recursive-mutual-producer` | accept | DIAG-2 -> STATE-2 |  |
| `prov6-neg-copy-bound-call-span` | PROV-6 | DIAG-1 -> DIAG-1 | the expected rule PROV-6 splits: choose its destination |
| `prov6-neg-listener-open-after-exit` | PROV-6 | PRE-2 -> PRE-2, HOST-2 | the expected rule PROV-6 splits: choose its destination |
| `prov6-run-listener-closed-after-exit` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `syscreate-neg-through-read-half` | TYPE-5 | PRE-2 -> PRE-2 |  |

## #485 (OP, SET)

3 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `op4-neg-external-index-without-fact` | OP-4 | PRE-2 -> PRE-2 |  |
| `op4-pos-external-index-after-branch` | run | PRE-2 -> PRE-2 |  |
| `par3-pos-a-per-iteration-run-from-the-store-is-iteration-own` | run | PRE-2 -> PRE-2 |  |

## #486 (OWN, REF, EFF, ERR)

25 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `own13-pos-range-element-payload-match` | run | GRAM-10 -> GRAM-8 |  |
| `x-eff-writes-missing-region` | reject | DIAG-1 -> GRAM-2, DIAG-4 |  |
| `x-enum-borrow-payload-live` | run | GRAM-10 -> GRAM-8 |  |
| `reject-syseff-declared-unexhibited` | EFF-2 | PRE-2 -> PRE-2 | the expected rule EFF-2 splits: choose its destination |
| `accept-syseff-pure-immutable-only` | accept | PRE-2 -> PRE-2 |  |
| `reject-syshost-copybytes-start-after-end` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `reject-syshost-copybytes-start-beyond-buffer` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `reject-syshost-copybytes-end-beyond-buffer` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `run-sysdir-open-notfound` | run | PRE-2 -> PRE-2 |  |
| `sys14-list-outcome-exhaustive` | run | PRE-2 -> PRE-2 |  |
| `reject-sys14-list-end-beyond-buffer` | FN-8 | PRE-2 -> PRE-2 | the expected rule FN-8 splits: choose its destination |
| `sys14-list-handle-affine` | OWN-1 | PRE-2 -> PRE-2 | the expected rule OWN-1 splits: choose its destination |
| `sys14-list-handle-unique` | EFF-5 | PRE-2 -> PRE-2 |  |
| `accept-sysfile-two-permits-shared-directory` | accept | PRE-2 -> PRE-2 |  |
| `reject-sysfile-permit-used-twice` | OWN-1 | PRE-2 -> PRE-2 | the expected rule OWN-1 splits: choose its destination |
| `accept-par3-staged-denied-hoisted-scratch` | accept | PRE-2 -> PRE-2 |  |
| `accept-par3-staged-denied-read-before-write` | accept | PRE-2 -> PRE-2 |  |
| `accept-par3-staged-denied-carried-scratch-byte` | accept | PRE-2 -> PRE-2 |  |
| `accept-par3-staged-denied-opaque-cursor` | accept | PRE-2 -> PRE-2 |  |
| `sysin-read-outcome-exhaustive` | ERR-2 | PRE-2 -> PRE-2 |  |
| `systcp-connection-two-halves` | accept | PRE-2 -> PRE-2 |  |
| `systcp-connection-field-effect-paths` | accept | PRE-2 -> PRE-2 |  |
| `systcp-neg-address-read-undeclared` | EFF-2 | PRE-2 -> PRE-2 | the expected rule EFF-2 splits: choose its destination |
| `systcp-neg-local-address-after-close` | OWN-1 | PRE-2 -> PRE-2 | the expected rule OWN-1 splits: choose its destination |
| `systime-neg-read-without-write` | EFF-2 | PRE-2 -> PRE-2 | the expected rule EFF-2 splits: choose its destination |

## #487 (PAR, SHARE, WAIT)

32 cases.

| Case | Expected today | Changed ids of T8 families, with the new ids | Note |
| --- | --- | --- | --- |
| `accept-par3-staged-iteration-own-scratch` | accept | PRE-2 -> PRE-2 |  |
| `wait1-neg-waiting-call-in-plain-function` | WAIT-1 | PRE-2 -> PRE-2 |  |
| `wait3-pos-spawn-statement` | run | PRE-2 -> PRE-2 |  |
| `share-neg-guard-reads-wall-clock` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-through-a-struct` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-monotonic-clock` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-memory-meter` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-open-files-limit` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-a-box` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-a-payload` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-an-array-element` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-key-set-entries` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-a-map-entry` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-neg-guard-reads-clock-in-a-generic-instance` | SHARE-2 | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-pos-guard-reads-beside-a-clock` | accept | PRE-2 -> PRE-2, TYPE-12 |  |
| `share-run-guard-deadline-through-a-cancel-watch` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `share-pos-map-release-reserve` | run | PRE-2 -> PRE-2 |  |
| `share-neg-map-release-reserve-of-a-state` | TYPE-5 | PRE-2 -> PRE-2 |  |
| `share-neg-map-release-reserve-in-a-guard` | SHARE-2 | PRE-2 -> PRE-2 |  |
| `cancel-guard-neg-fire-in-atomic` | SHARE-2 | PRE-2 -> PRE-2 |  |
| `cancel-guard-neg-fire-nonwaiting` | WAIT-1 | PRE-2 -> PRE-2 |  |
| `share-neg-map-scan-within-missing-limit` | GRAM-11 | GRAM-11 -> GRAM-8 | GRAM-11 becomes GRAM-8: the target becomes GRAM-8 |
| `share1-neg-frozen-host-handle` | SHARE-1 | PRE-2 -> PRE-2 | the expected rule SHARE-1 splits: choose its destination |
| `share1-pos-frozen-release-heap` | run | PRE-2 -> PRE-2 |  |
| `share1-pos-frozen-nested-release-heap` | run | PRE-2 -> PRE-2 |  |
| `share1-pos-linear-state-queue-of-tcp-receive-halves` | accept | PRE-2 -> PRE-2 |  |
| `wait2-run-exit-beside-false-guard` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `wait2-run-exit-from-entry` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `wait2-run-exit-from-nested-call` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `wait1-neg-exit-in-nonwaiting-function` | WAIT-1 | PRE-2 -> PRE-2, HOST-2 |  |
| `wait2-run-exit-status-zero` | run | PRE-2 -> PRE-2, HOST-2 |  |
| `wait2-run-exit-status-max` | run | PRE-2 -> PRE-2, HOST-2 |  |

## Not in any group

No case is unassigned: each of the cases above has a first cited rule in the
families of items 481 to 487. A `hold-*` case is item 483's by its first rule, and appears above only where it cites a
rule that T8's families change.
