# State

The new checker's state: places to values over the IR's analysis phase.

### decision new-checker-facts-are-about-values
The new checker's state maps places to values over the IR's analysis phase and keeps facts on values, beside the active checker.
- rejected: the owner proposed keeping facts on place names and carrying them at each transfer of a value; the owner rejected it, because 7 of 27 fixed soundness defects were missed invalidations and 4 conflated two things (data: `research/investigations/specification-studies/checker-soundness.md`).
