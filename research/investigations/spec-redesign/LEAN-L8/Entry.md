# Entry of an activation

`EntriesAndReturns` takes `EntriesDescribed` for the first arrival.
[1912](1912.md) records the entry, return and shared premises, including
the dependencies on #2162 and #2178. #2165 proves `EntryArgumentsApart`
in `DescribeProof/EntryArguments.lean`. The entry arguments have the
types and separation of the
[L4 entry interface](../LEAN-L4/EntryInterface.md). The caller's state
establishes the written requirements and the entry frame supplies their reads.
