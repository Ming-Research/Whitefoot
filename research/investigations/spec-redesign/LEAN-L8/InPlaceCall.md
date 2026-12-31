# A call made in place

A row of an operation table runs in place. #1995 proves `rowExecuted` and
`rowAgrees` for the operands and result of that row. `RowCallsDescribed`
(#2384, open) supplies the rest of the continuation, including `WriteGives` for
the acts after the call. [Row evaluation](RowEvaluation.md) describes what
the same row gives before the call. See [1912](1912.md) and
[the safety premises](../S5-PREMISES/2180.md).
