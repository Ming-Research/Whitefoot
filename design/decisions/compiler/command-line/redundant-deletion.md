# Redundant deletion

The request that deletes redundant source [DIAG-3]: who reaches it, what it deletes and what it leaves for a person.

### decision redundant-deletion-is-library-code-until-the-switch
The request to delete redundant source is a library function only the compiler's tests reach until the switch, and it lists the statements its deletions leave unreachable without deleting them.
- rejected: an agent proposed adding it to today's compiler over the active checker's rejections, with one sentence added to the active specification; the owner rejected it, because the active specification stays unchanged, though downstream programs can try the request only at the switch.

### decision deletion-adds-no-source
The request only deletes; it lists for a person each decided test whose repair needs an added token, or whose kept block releases at its end a value whose release does work.
- replaced: writing the missing `else` around the statements after a kept `if` was on main; the overseer changed it for the owner, because a request that only deletes leaves every program's behavior unchanged and needs no exception in what counts as redundant.
- rejected: an agent proposed that the request also write a `release` where the kept block ended; the overseer rejected it for the owner, because the specification would have to say what it may add and why it still ends, and the place and order of each `release` would be new work.
- rejected: an agent proposed deleting the test and letting the release come later; the overseer rejected it for the owner, because a later release of a shared handle changes what a close after it receives, and only the program's writer would find out.
