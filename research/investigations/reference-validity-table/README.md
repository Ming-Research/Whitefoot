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

## Results

- The only programs accepted where REF-2 refuses are an in-place update whose
  later argument selects a map entry by a key inside the taken target
  (`key-update-copy-by-alias-N`, `key-update-ref-by-alias-N`), the defect of
  #2044. Both checkers accept them. These two programs only hold the
  function and never call it, so their runs show nothing; #2044 ran callers of
  the same form, which read the taken bytes (runs 51741954455 and 51742469017).
- An element reached through a run of all segments (#2035) and a range clause
  that reads an ended reference (#2016) were judged by those works and not
  again here.
- Three `-N` programs were accepted because the expectation was wrong:
  `map-entry-scan-N` writes a key set the entry does not follow,
  `row-range-outside-N` writes a range that excludes the element, and
  `proof-entry-N` names no reference.
- A program refused under another rule than REF-2 is still refused for the same
  event: OWN-1 where the owner is named directly, EFF-5 where the call compares
  the key set, REF-1 where a payload is written as a place.
- Other differences were mistakes in the templates (GRAM, FORM, EFF-1, SET-1,
  LIV-1, OP-5) and say nothing of REF-2.

## Why both checkers miss together

They do not judge validity twice. `invalidate_references_with_separation` in
`compiler/src/semantic/check/references.rs` applies every event for both rule
sets, and the new checker only answers the separation questions it leaves. The
known defects are of three kinds, each at one point of that one analysis:

| Kind | Defect |
|---|---|
| the relation of the written place to the reference's path is wrong | #2035, and the map entries of observation O5904 |
| the event is applied later than the evaluation order says | #2044 |
| a read does not pass the validity check | #2016 |

## Lean

By reading `proof/Whitefoot/References.lean` (`evStep`, `accessRejection`,
`invalidates`) against the same pairs, the analysis accepts more than REF-2 in
one event: an update judges its later arguments before the take, which #2044
changes. Reads in invariants are #2028. Places through `segment` and `segAll`
have one depth in `levelsOf`, so the defect of #2035 is not repeated there. No
Lean program was run for this comparison.
