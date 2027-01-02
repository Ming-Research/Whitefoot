# Call-site check

How a call compares the effects its arguments supply, so that signatures and caller facts decide interference.

### decision call-compares-substituted-rows
A call substitutes actual paths into the callee's row and refuses a pair with a write unless the path judgment proves it disjoint.
- replaced: Comparing every pair of one call's entries was on main; the owner changed it, because one argument's two entries that overlap at every position can never be proved disjoint, so every call of the precise row was refused, forcing `writes(p)`.
- rejected: an agent proposed refusing at the declaration a row with two overlapping entries on one parameter, one a write; the owner rejected it, because the body would still declare `writes(p)` and its callers lose every fact about `p`, which the owner's performance-under-safety ruling refused.
- rejected: an agent proposed exempting every pair one argument supplies, pairs that depend on position values included; the owner rejected it, because a pair such as `reads(v[i]), writes(v[j])` is callable wherever the call proves its positions distinct, so the exemption removes no dead end.
- rejected: an agent proposed alias analysis of the callee's body; the owner rejected it, because signatures and caller facts then decide interference without reading the body.
- rejected: an agent proposed recovering unproved separation with a runtime check; the owner rejected it, because signatures and caller facts then decide interference without reading the body.

### decision callee-contract-reads-are-named
Each place the callee's contract reads below a reference parameter of the enclosing function is admitted only where that function's row or contract names a place at or above it.
- replaced: asking for the names only of a compared pair with a write under two reference parameters was on main; the overseer changed it for the owner, because a signature then states what it reads and a write in another statement no longer hides the read.
- replaced: admitting every such pair by its two roots was on main; the owner changed it, because a function without the callee's clause hid the read from its own callers, and the clause was then false of a run.
- rejected: an agent proposed letting a named window length name the capacity too; the overseer rejected it for the owner, because a signature states what it reads, with no special rule that a stated length counts as a stated capacity.
- rejected: an agent proposed changing only the draft and the Lean model until the switch; the owner rejected it, because the gap would stay open and the compiler would judge one call by two sets of rules.
- rejected: an agent proposed accepting such calls with an exception in the safety statement; the owner rejected it, because the exception is hard to read and its harmlessness needs a proof over two runs that Lean lacks.

### decision by-value-arguments-join-the-comparison
Call comparisons include argument offset and endpoint reads, by-value copy reads, whole-owner consumption for ordinary moves, and the take in decision update-target-is-marked-on-the-access.
- rejected: an agent proposed leaving by-value arguments out of the comparison, since nothing about them is in the row; the owner rejected it, because moving out of a place that a second argument also reaches is the same interference as two writes.
- replaced: Comparing offset reads only for by-value arguments was on main; the overseer changed it for the owner, because borrowing and copying should follow the same rule.
- rejected: an agent proposed limiting a field move's overlap to the field; the overseer rejected it for the owner, because the call would give the move an exception to consuming its whole owner.

### decision contract-reads-join-the-comparison
Each place the callee's contract reads through a reference parameter joins the comparison of a call other than an exchange, as a read by that argument, and stays erased proof syntax outside the row.
- rejected: an agent proposed dropping the assumption that reference parameters are separate roots and killing facts on every parameter that may overlap; the owner rejected it, because that weakens every helper with two reference parameters of one type, even when callers pass separate objects.

### decision argument-key-sets-join-the-comparison
Each key set a reference argument depends on joins the comparison of a call other than an exchange, as a read by that argument against every effect of the call, its own included.
- rejected: an agent proposed leaving calls unchanged and ending every reference parameter once a callee writes a type holding a key set; the overseer rejected it for the owner, because it refuses many correct programs and judges by type, where the caller sees the path.
- rejected: an agent proposed comparing key sets at an exchange too; the overseer rejected it for the owner, because an exchange has no body that uses the entries after its write, so a safe exchange would be refused and the draft would give another verdict.
