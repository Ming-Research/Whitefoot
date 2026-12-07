# The language manual

What `docs/manual/` is, how it is arranged, what it states while the compiler still judges by the active specification, and the language it is written in.

### decision manual-follows-the-entry-shape
The manual has 15 chapters by what a writer does; each entry is one boundary with an accepted and a one-place rejected example, except chapter 15, which states what acceptance does not judge.
- rejected: an agent proposed table-style chapters, one row per form with snippets and one or two checked programs; the owner rejected it, because snippets are never compiled, so a stale one goes unnoticed and no change is forced to update the manual.
- rejected: an agent proposed chapters matching the specification's one to one, an entry per rejecting rule titled by its number; the owner rejected it, because it follows the checker's order, not what a writer does, and a rule governing many forms does not fit one entry.
- rejected: an agent proposed fenced pairs in chapter 15 too, for a pure loop and a musttail let-binding; the owner rejected it, because they repeat chapter 8's boundaries, need two edits at the switch, and the termination pair's rejected side teaches effects, not termination.

### decision manual-states-only-what-the-current-compiler-checks
Until the switch to the new specification, the manual states only forms its examples let the current compiler check; forms the two specifications judge differently wait for the switch.
- rejected: an agent proposed writing it all now, marking examples that only the new specification justifies as transitional; the owner rejected it, because it needs a mechanism used only until the switch, and those entries rest on the draft alone.
- rejected: an agent proposed writing the whole manual only after the switch; the owner rejected it, because there would be no manual before the switch and the writing guide is already deleted.

### decision manual-replaces-the-writing-guide
`docs/manual/` is the one document of what Whitefoot code may and may not be written, and the repository's guidance points to it.
- replaced: Pointing the guidance at the writing guide of Whitefoot-kit, written for agents alone, was on main; the owner changed it, because the manual is also read by the owner reviewing each change, and the gate checks its examples.

### decision manual-is-in-chinese
The manual's text is Chinese under ASCII file names, and the English check passes Han characters only in the text of its Markdown files.
- replaced: The English check rejecting Han characters in every tracked file outside the archive and the README translation was on main; the owner changed it, because the manual is written in Chinese for the owner who reviews each change.

### decision manual-reserved-word-table-follows-the-active-specification
The manual's reserved-word table lists every word the active specification reserves, and a gate test checks each word against the compiler and each class against the specification.
- rejected: an agent proposed leaving out `held`, which the redesigned specification no longer reserves, until the switch; the owner rejected it, because writers meet the current compiler, which refuses `held` as a name, and a table without it would let them try it.
