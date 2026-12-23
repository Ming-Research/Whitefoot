# What the new checker does not prove downstream, and why

Question: for each obligation and loop permission of Firn, Halo and Snowghost
that only the active checker grants, is the cause a fault of the new checker, a
form the draft (`spec/next/`) drops, or a rule of the draft to change?
Asked by #1704. The programs are at the pins of `.github/measure-programs.pin`;
the instrument is
`compiler/src/driver/tests/shortcut_study.rs`. A result below is of the commit
and run named beside it, on 2026-12-22 or 23. "Inferred" marks a cause no run
has isolated.

`probes/` holds the minimal programs, named by the group below they witness. A
name ending in `-neg` must be refused; the others say in the text what each rule
set answers.

## Obligations

On main at `e0f3b521f` (runs 51278640517, and 51286425475 for Firn).
"Unanswered" is a value the new checker's state does not have.

| Program | Answered | Not proved | Unanswered |
|---|---:|---:|---:|
| Firn | 8,231 | 11 | 89 |
| Halo | 5,060 | 2 | 0 |
| Snowghost | 13,964 | 39 | 14 |

No obligation the active checker refutes is proved by the new one. With #1754
merged Snowghost has 16 not proved (run 51278640089).

| Cause | Where | Evidence | Belongs to |
|---|---|---|---|
| The place an `atomic` binds has no place in the checker's form, so no length below it has a value | Firn's 89 unanswered | A trial that keeps the place answers all 89 (run 51303138099); `13-length-below-atomic` | #1704 |
| Length bounds of a payload or field at a join | 23 growth calls in Snowghost; 9 of Firn's postconditions once the 89 are answered | Gone with #1754 merged (Snowghost, measured); the same nine names as #1754's list (Firn, inferred) | #1754 |
| A bound left after `x != 0` or a growth | `push`, `push_node`, `push_attribute`, `push_item`, `classify_n_text`, `reconstruct_*` | `12-double-one`, `12-double-zero`, `12-previous-wrap` accepted on #1664's branch (run 51292610971) | #1664 |
| A step multiplied by a named constant is redundant under PRF-1 | Snowghost `match_all` | `12-const-multiplicity` refused, `12-const-no-step` accepted under the draft | the switch: delete the step |
| `move_results` clamps with `if` and states no relation | Halo and Firn, 2 each | `09-*` | the program: see below |
| An arm whose inputs contradict each other is counted at a join (STATE-4) | no downstream obligation | `11-one-value-pos` accepted by the active checker, refused by the new one | #1704 |
| Two objects in one `atomic` (SHARE-2 allows one) | Firn `run_exists`, `run_msetnx`, `run_del`, `run_copy` and others of the form `atomic slots = &store^.keys[keys], m = &store^.meta` | Appear once the 89 are answered (run 51303138099) | the program, at the switch |

Snowghost's 14 unanswered are 11 `LocalInvariant` records, each a step the
draft's grammar does not have: ten a decimal multiplicity (`relocate` has the
eleventh, a bare name), rewritten at the switch as below; and three `Bounds`.

The three `Bounds` whose length had no value (`afe_attr_at`,
`element_attr_value_is`, `snapshot_element_attributes`) are answered once main at
`ca1877160` is merged (run 51292611463).

## Loop permissions

Counted loops the two checkers permit, on main at `e0f3b521f` (run 51278640517):

| Program | Both | Only active | Only new | Neither |
|---|---:|---:|---:|---:|
| Firn | 40 | 3 | 20 | 450 |
| Halo | 18 | 1 | 10 | 237 |
| Snowghost | 217 | 6 | 26 | 1,241 |

Only the active checker permits:

- `log_accept_error`, `run_config_set` (Firn), `sha1hex` (Firn and Halo),
  `store_transparency` (Snowghost): the permission is judged without what calls
  and `atomic` guards establish. Judged with those facts Firn keeps 1 and
  Snowghost 5 (run 51292611463). #480 owns that change.
- `build_filters` (twice), `collect_stage`, `match_all`, `match_elements`
  (Snowghost): the called function also reads the length of what it accumulates
  into. PAR-4 as drafted refuses this for `&Box<Array<T>>`
  (`07-marks-through-call`), whose length is a place. For a slice the length is
  the reference's own (MSR-1) and refusing is a fault (`07-marks-through-slice`).
  With that read left out of the summary, no loop is only the active checker's
  (run 51303138099).

The owner decided that such a read keeps the permission; #1800 changes PAR-4, the
new checker and the cases. Its programs to check are
[`07-marks-through-slice.wf`](probes/07-marks-through-slice.wf) and
[`07-marks-through-call.wf`](probes/07-marks-through-call.wf) (`&Box<Array<T>>`),
`probe`'s loop in each. The active checker permits it in the second only. The
new one permits neither before the change (run 51292611463) and both with the read
left out (run 51303138099). A read of any other part of the argument does not follow: a call is
judged by its row alone, so two calls with one row, each accumulating the field
the other reads, would be permitted wrongly (by reading, not run).

Filling rows of a fixed width (`07-rows`) is permitted by the active checker
only. The draft's way, a multiplied step in `apart`, is refused by RANGE-4 in
the front end under both rule sets (`07-rows-apart`). No downstream loop needs it
once the above are fixed.

The 415 loops named in #1704's background are of Snowghost's Paged port, whose
source is not in the pinned revision. They match the port's own ledger,
`research/investigations/structure-edits/runs/paged-layout-ledger.md` on
Snowghost-wf's branch `research/m2-paged-par2`: of the layout loops with a
counterpart before the port, 413 stay denied and 2 become denied, at source
`64e6dbfc4b93` with the compiler of 2026-10-07 (that these are the 415 is
inferred from the sum). They have not been counted with the present compiler.
#1697's five minimal forms of them are permitted by both checkers
(run 51156444130).

## Work without a memo

`affine` in `semantic/kernel/derive/join.rs` recomputes shared subterms: 42, 754,
13,530 and 242,786 calls for sums of 6, 12, 18 and 24 terms (`05-sum-*`). The same
shape in `kernel/truth.rs` was fixed by #1653 (`05-band-*`); the seconds still seen at 24
are the active checker's.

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
- An `atomic` over an object and the store's `meta`: bind one object.

## Limits

- The seconds DOWNSTREAM.md of `../derivation-shortcuts/` gives for derivation
  alone are an estimate, not a measurement; #480 should not cite them as one.
- Counts change with #1664 and #1754; the comparison is made again after them.
