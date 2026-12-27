# Row evaluation and writes

`ExpressionsTakeActs` relates the walks from a point on a symbolic edge to
the row. #2181 and #2182 cover expression and place walks, and #2154 covers
the walk of a call's arguments. #2161 gives `ReferencesSelect`, the reference
a walk selects. `WritesTakeActs` (#2010) covers a function's own writes and
their versions, with the form premises in [Row forms](RowForms.md).

For `WriteGives` at an ordinary row write, its row carries the stored value.
#2181, #2182, #2154 and #2025 relate these writes to the acts. For a call,
`ArgumentsGiven` concerns the arguments before the call. The
[body return](BodyReturn.md) and [in-place call](InPlaceCall.md) accounts
cover the later acts.
