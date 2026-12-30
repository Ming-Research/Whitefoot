# References

What compiled code reads from storage to form a reference and to pass it on.

### decision an-address-is-loaded-only-where-something-uses-it
Compiled code loads the pointers and lengths a reference is formed from only where something reads or writes through it, and passes a pointer to no storage for a reference its receiver never uses.
- rejected: an agent proposed counting a read of each `Box` on the path in the effect row; the overseer rejected it for the owner, because both specifications, both checkers, the proof model and the manual would change, and `Paged`, `Ring` and window lengths would need further rules.
- rejected: an agent proposed the same rule with an entry required even where the row names a place inside the `Box`; the overseer rejected it for the owner, because many existing functions would write more effects and some loops could lose parallelism, for no added safety.
- rejected: an agent proposed ending the references under a parameter the row does not name once another is written; the overseer rejected it for the owner, because loops and statement pairs would keep the gap and safe programs that only pass a reference on would be refused.
