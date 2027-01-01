# The language manual

What `docs/manual/` is, how it is arranged, and the language it is written in.

### decision manual-follows-the-entry-shape
Each entry in the 15 task-based chapters shows one boundary by a one-edit acceptance and rejection pair or two accepted programs with different overlap permissions, except chapter 15 on limits of proof.
- rejected: an agent proposed table-style chapters, one row per form with snippets and one or two checked programs; the owner rejected it, because snippets are never compiled, so a stale one goes unnoticed and no change is forced to update the manual.
- rejected: an agent proposed chapters matching the specification's one to one, an entry per rejecting rule titled by its number; the owner rejected it, because it follows the checker's order, not what a writer does, and a rule governing many forms does not fit one entry.
- rejected: an agent proposed fenced pairs in chapter 15 too, for a pure loop and a musttail let-binding; the owner rejected it, because they repeat chapter 8's boundaries, need two edits at the switch, and the termination pair's rejected side teaches effects, not termination.

### decision manual-size-limits
The manual keeps complete comparisons within 224 KiB overall, 16 KiB per file and 20 lines per example.
- replaced: A 160 KiB total was on main; the overseer changed it for the owner, because the full manual with the remaining comparisons exceeded that limit.
- rejected: an agent proposed shortening older chapters and sharing accepted examples to fit 192 KiB; the overseer rejected it for the owner, because the comparisons would need checking again and readers might have to look across entries.

### decision manual-replaces-the-writing-guide
`docs/manual/` is the one document of what Whitefoot code may and may not be written, and the repository's guidance points to it.
- replaced: Pointing the guidance at the writing guide of Whitefoot-kit, written for agents alone, was on main; the owner changed it, because the manual is also read by the owner reviewing each change, and the gate checks its examples.

### decision manual-is-in-chinese
The manual's text is Chinese under ASCII file names, and the English check passes Han characters only in the text of its Markdown files.
- replaced: The English check rejecting Han characters in every tracked file outside the archive and the README translation was on main; the owner changed it, because the manual is written in Chinese for the owner who reviews each change.

### decision manual-reserved-word-table-follows-the-active-specification
The manual's reserved-word table lists every word the active specification reserves, and a gate test checks each word against the compiler and each class against the specification.
- rejected: an agent proposed leaving out `held`, which the redesigned specification no longer reserves, until the switch; the owner rejected it, because writers meet the current compiler, which refuses `held` as a name, and a table without it would let them try it.
