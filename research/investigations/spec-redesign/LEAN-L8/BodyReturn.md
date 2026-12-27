# Return of a call that runs a body

`ReturnsKeepStore` (#2179) gives the caller's store with the callee's
written places taken from the machine after the last row's own events.
It also gives the history and the callee's original reference bindings
at that machine.

`ReturnsGoOn` (#2187) gives the continuation's run and `WriteGives` for
the acts after the callee returns. `CalleesGuarantee` (#2189) supplies the
callee's postconditions, including the exit read sources (`ExitSources`).
`EntriesAndReturns` also takes the preservation of other roots' reads and
the agreement of the written and newly shown places (`writesAlike`,
`shownAlike`). See [1912](1912.md) and [the safety premises](../S5-PREMISES/2180.md).
