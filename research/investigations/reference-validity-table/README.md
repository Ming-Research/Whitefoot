# Which statements end which references

Question: for each statement form that writes, takes or releases contents, and
each way a reference reaches a place, do both checkers refuse a later use of
the reference as REF-2 asks?

Two programs were written for each pair that could be written: one that uses
the reference after the event (`-N`, to be refused) and a near one that uses it
before the event or writes elsewhere (`-P`, to be accepted). Both rule sets
judged each program through `check_under`, on the compiler of main `d044fed1f`.

| Commit with the programs (`tests/tmp-probe/`) | Files | CI run |
|---|---|---|
| `12daf4aad` | 416 | 51744089877 |
| `8a1733b3e` | 201 | 51744987018 |
| `95f785bac` | 73, mostly templates of the second run corrected | 51745970503 |
| `10291da6c` | 442, window operations against the spellings of the window | 51747675362 |
| `1add1a937` | 1, run with and without AddressSanitizer | 51749026649 |

## Results

- **An in-place update's later argument.** One that selects a map entry by a
  key inside the taken target is accepted by both checkers
  (`key-update-copy-by-alias-N`, `key-update-ref-by-alias-N`), the defect of
  #2044. These two programs only hold the function and never call it; #2044 ran
  callers of the same form, which read the taken bytes (runs 51741954455 and
  51742469017).
- **A window that shrinks below a reference spelled through a range.** The
  active checker alone accepts 20 programs: the reference to a slot or range of
  the window goes through a range of `Slots`, a range of that range, a run of
  `Paged` or a range of a segment, the window is named without that range, and
  a user function's row or `split_off` moves its end. The draft's rules refuse
  all 20.
- **The same below `all`.** Both checkers accept 40 programs whose reference
  goes through `all` or a range of it and whose window is named through its
  segment, for each of `take_back`, `remove_at`, `clear`, `split_off` and a user
  function's row.
- With #2035's branch at 72c91dd2d merged, both checkers refuse all 60 by REF-2
  (commit 286456e2d, run 51747674797).
- The second kind reads released memory. `run-box-below-range-after-pop-N`
  takes and releases a `Box` out of the window and then reads its content
  through the old reference. The active checker accepts it, and AddressSanitizer
  reports a heap-use-after-free in it. The compiler of 72c91dd2d refuses it by
  REF-2 (run 51749962886).
- A window operation on a window reached through `all` is refused by EFF-5
  before REF-2 is asked, also where the reference is read before the call: the
  callee's `last` and `len` of that one window are not told apart. That refuses a harmless
  program and accepts none.
- A whole element replaced beside a reference through `all` (#2035) and a range
  clause that reads an ended reference (#2016) were judged by those works and
  not again here.
- Three `-N` programs were accepted because the expectation was wrong:
  `map-entry-scan-N` writes a key set the entry does not follow,
  `row-range-outside-N` writes a range that excludes the element, and
  `proof-entry-N` names no reference.
- A program refused under another rule than REF-2 is still refused for the same
  event: OWN-1 where the owner is named directly, EFF-5 where the call compares
  the key set, REF-1 where a payload is written as a place.
- Other differences were mistakes in the templates (GRAM, FORM, EFF-1, SET-1,
  LIV-1, OP-5) and say nothing of REF-2.

## The library and the downstream programs

The compilers of main `d044fed1f` and of #2035's 72c91dd2d print the same for
each program below, so #2035 refuses nothing in them that main accepts.

| Program | Commit | What both say | Run |
|---|---|---|---|
| the standard library | `72c91dd2d` | accepted | 51749962886 |
| Firn, `firn/modules.wfg` and its entry | `4ae418e0d` | accepted | 51752642247 |
| Halo, 16 module graphs | `6be1efed8` | 15 accepted; `halo-coroutines/witnesses` refused by FN-9 and MOD-5 | 51749962886 |
| Snowghost, `renderer/modules.wfg` | `906f23487` | accepted | 51749962886 |

Two research graphs name directories that do not exist, so neither compiler
judged them: Firn's `hash-map-release` and Snowghost's `incremental/x12`.

## Why the checkers miss

The point where an event is applied and the check of a use are shared:
`compiler/src/semantic/check/references.rs` does both for both rule sets, and the
new checker only answers the separation questions left open. The relation of the
written place to the reference's path is written more than once:
`places/compare.rs` and `check/separations.rs` for the active checker,
`kernel/meeting.rs` for the new one. A fault there can be in one checker only.

| Kind | Defect | Missed by |
|---|---|---|
| the relation of the written place, or of the window, to the reference's path | #2035, the shrinking window above, and the map entries of observation O5904 | both, or the active checker alone |
| the event is applied later than the evaluation order says | #2044 | both |
| a read does not pass the validity check | #2016 | both |

## Lean

By reading `proof/Whitefoot/References.lean` (`evStep`, `accessRejection`,
`invalidates`) against the same pairs, the analysis accepts more than REF-2 in
one event: an update judges its later arguments before the take, which #2044
changes. Reads in invariants are #2028. Places through `segment` and `segAll`
have one depth in `levelsOf`, so the defect of #2035 is not repeated there. No
Lean program was run for this comparison.
