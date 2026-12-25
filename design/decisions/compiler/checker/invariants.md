# Invariants

The new checker's loop header, local and type invariants beside the active checker, and what their rejections carry.

### decision invariant-rejections-carry-payloads
The new checker's REL-6 rejections of invariants carry payload and repair, pinned by the compiler's tests, and the draft front end prints them: header, local and type invariants alike.
- rejected: an agent proposed recording only the rule and place at an invariant's rejection, adding the payload, the repair and their checks at the switch; the owner rejected it, because the payloads are then ready at the switch and written as the fact sources' are.
