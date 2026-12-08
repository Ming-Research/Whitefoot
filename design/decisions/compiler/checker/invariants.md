# Invariants

The new checker's loop header, local and type invariants beside the active checker: what judges them before the fact sources reach the one derivation, and what their rejections carry.

### decision new-invariants-run-under-scripted-derivations
The new checker's invariant sources run only in the compiler's tests, under derivations the tests script, until the fact sources reach the one derivation.
- rejected: an agent proposed building the invariants only once the fact sources reach the one derivation, checking their verdicts against the targets in the same work; the owner rejected it, because the invariants would wait for that wiring and could not be built beside it.
- rejected: an agent proposed wiring the fact sources to the derivation in the same work as the invariants; the owner rejected it, because the work that wires them changes the same code, so the branch merged second would be redone, and a larger work is reviewed more slowly.

### decision invariant-rejections-carry-unprinted-payloads
An invariant's REL-6 rejection in the new checker carries its payload and repair, as the fact sources' rejections do, unprinted until the switch and pinned field by field by the compiler's tests.
- rejected: an agent proposed recording only the rule and place at an invariant's rejection, adding the payload, the repair and their checks at the switch; the owner rejected it, because the payloads are then ready at the switch and written as the fact sources' are.
