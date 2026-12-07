# Redundant deletion

The request that deletes redundant source [DIAG-3]: who reaches it, what it deletes and what it leaves for a person.

### decision redundant-deletion-is-library-code-until-the-switch
The request to delete redundant source is a library function only the compiler's tests reach until the switch, and it lists the statements its deletions leave unreachable without deleting them.
- rejected: an agent proposed adding it to today's compiler over the active checker's rejections, with one sentence added to the active specification; the owner rejected it, keeping the active specification unchanged at the cost of trying the request on downstream programs only at the switch.
