# References

What compiled code reads from storage to form a reference and to pass it on.

### decision an-address-is-loaded-only-where-something-uses-it
An unused parameter gets no storage pointer, and loads for a used reference occur at use or, where checked against concurrent writes, at Box traversal or loop splitting.
- rejected: an agent proposed deferring every Box load to each use of the reference; the overseer rejected it for the owner, because rebuilding addresses across branches and loops would take substantially more work while Lean has priority.
- rejected: an agent proposed counting a read of each `Box` on the path in the effect row; the overseer rejected it for the owner, because both specifications, both checkers, the proof model and the manual would change, and `Paged`, `Ring` and window lengths would need further rules.
- rejected: an agent proposed the same rule with an entry required even where the row names a place inside the `Box`; the overseer rejected it for the owner, because many existing functions would write more effects and some loops could lose parallelism, for no added safety.
- rejected: an agent proposed ending the references under a parameter the row does not name once another is written; the overseer rejected it for the owner, because loops and statement pairs would keep the gap and safe programs that only pass a reference on would be refused.
