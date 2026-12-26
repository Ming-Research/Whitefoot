# `SiblingsKeepArguments` is false of an argument only a contract reads

`SiblingArguments.lean` shows it (#2095). It is a fixture over
`proof/Fixtures/ArgumentRuns.lean` of #2064 (commit `7ab67cee4`), which `main`
does not have yet, so nothing builds it here. #2095 moves it to
`proof/Fixtures/` on that base and deletes this directory.

`h(w)` overlaps `f(&w[3])` with the removal of the last of the four elements of
`w`. PAR-1 takes a call's accesses from the callee's row, and a contract adds
none to it. So where `f` reads its argument in its contract alone, the judgment
permits the overlap. The removal ends `w[3]` while `f`'s activation is in use,
and `SiblingsKeepArguments` asks that the path still select its element for
every parameter that the row **or the contract** names (`comparedCovers`).

Measured on 2026-12-25 by the check `proof` of #2064's commit with this file
added ([run 51913756865](https://github.com/Ming-Research/Whitefoot/actions/runs/51913756865)).
Every expectation of this file passed. The run itself failed, on one further
case that the file no longer has. Its judge lacked the row's answer that two
parameters are apart.

| How `f` reads its argument | PAR-1 permits the removal beside it | Premises of `ArgumentsStillSelect` that an execution fails |
| --- | --- | --- |
| in its row | no | `SiblingsKeepArguments` alone where `f` begins first; `AnswersHoldAt` and `PassedPathsStandAt` where the removal is first |
| in its contract alone | yes | the same two ways |
| not at all | yes | `AnswersHoldAt` and `PassedPathsStandAt` where the removal is first |

An append in place of the removal is permitted beside each of the three, and
every premise holds.

The last row also says that `AnswersHoldAt` and `PassedPathsStandAt` are false
of executions of a permitted program, whatever `SiblingsKeepArguments` says:
the state at the call's node keeps the fact `3 < w.len` that the sibling's
removal makes false.
