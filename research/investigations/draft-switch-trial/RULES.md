# From the previous specification to v1.0

Use the heading of the destination rule below to find each previous
judgment and the reason for retaining, combining or changing it. The
[retired parts](#retired) have no separate destination. Numbers in
parentheses are counted lines within the former rule, including where
one rule splits among several destinations. A dash denotes a new rule.
See also the [case changes and test replacements](SWITCH.md).

The comparison starts at [the previous core](https://github.com/Ming-Research/Whitefoot/blob/fe5419990900fd3f0c7498dfede9e2dac698befb/spec/kernel-spec.md)
and ends at the [v1.0 core](../../../spec/kernel-spec.md) and
[appendix](../../../spec/kernel-appendix.md). The study column identifies
the part of [the redesign](../spec-redesign/SKELETON.md) and the source
row in [the draft map](https://github.com/Ming-Research/Whitefoot/tree/fe5419990900fd3f0c7498dfede9e2dac698befb/spec/next/rules).
For example, S5 · 08:25 points to line 25 of 08.tsv, written by S5.
The descriptions retain the map's terminology, with the former active
specification on the left. Where the map supplied no description, the
table spells out the retained judgment. The ground for consolidating
repeated rules and replacing separate proof systems is #352, section 6.
Moving the same judgment, giving it its own rejection or retaining it
requires no new language choice. The selection grounds for the six lines
that changed between that draft and the switch follow here.

## Changes after the draft

| Rule | Previous behavior | Draft | v1.0 and selection ground |
| --- | --- | --- | --- |
| GRAM-8 | Named construction belonged here. GRAM-10 required a match binder distinct from the field. OWN-13 bound struct fields to fresh locals. | Combining the two lists extended that distinctness requirement to struct destructuring. | Use the same list syntax but keep the two binding roles. A struct may bind `exit: exit`. This preserves the previous language and 16 accepted cases, including `wait2-run-exit-from-entry`. The architect confirmed the correction for O7080 and O7165 in #480 message 23. |
| TYPE-6 | GRAM-10 rejected an arm binder equal to its paired field. A destructuring binder competed with live locals. | Inventory condition 2 rejected both equal spellings. | Condition 2 rejects only the arm case at the binder under TYPE-6. OWN-13 still requires fresh locals, so duplicate locals and shadowing remain illegal. The same correction as GRAM-8 keeps the inventory consistent with the binding scopes. See `match_binder_cannot_equal_its_paired_field_name`. |
| OP-12 | When the result condition failed, the ordinary assignment cited OWN-1 at the consuming argument. | The draft retained that sentence after the liveness judgment moved. | The call still fails the atomic update test. SET-1 judges the target after the right side. OWN-17 cites the later dead use or target place and names the dead binding. Complete reinitialization follows SET-1. A conflicting callee row still cites OP-12 at the call. The decisions `atomic-in-place-update` and `dead-binding-reinitialized-whole` in [affine replacement](../../../design/decisions/language/ownership/affine-replacement.md) already make this distinction. The correction removes a competing location for the same liveness failure. |
| REL-5 | MSR-3 rejected use of the entry former outside an admitted postcondition at the former. | Condition 2 required a referent with two versions but did not explicitly assign a body occurrence to that condition. | The former outside a relation fails REL-5 condition 2. MSR-3 supplies the versions. No ordinary statement acquires an entry read. This follows `exclusive-parameter-entry-exit` and `entry-storage-of-written-references`. See `rel5-neg-an-entry-former-in-a-body`. |
| PRE-2, exit_now | WAIT-2 described termination with the supplied status. | The interface doc still pointed at WAIT-2. | It points at PRE-2, which owns the host contract. The call still ends the execution without completing. Only the citation changed. |
| PRE-2, release_map_reserve | The map argument was a reference to a shared handle. SHARE-1 described the effect. | The map became an ordinary value under SHARE-1. The interface took a reference to the map directly but still pointed at SHARE-1 for the effect. | The doc points at PRE-2, which states the host effect and the returned decrease in heap bytes. The operation preserves entries. Only the citation changed from the draft. |

## Destinations

### SCOPE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SCOPE-1 | keep | S1 · 01:2 | Ordinary declarations still give all functions and values their judgments, regardless of linkage. |

### SCOPE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SCOPE-2 (1-4) | keep | S1 · 01:3 | Parsing and all applicable judgments still determine acceptance. |

### SCOPE-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SCOPE-3 | keep | S1 · 01:5 | the trusted base, with the target machine and a host meeting appendix B added; its conclusion becomes the safety statement SAFE-1 to SAFE-3 |
| EFF-2 (34-34) | merge | S1 · 09:16 | a definition the build supplies satisfies its declared boundary |

### SAFE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 01:13 | an accepted program reaches no state without meaning |

### SAFE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 01:14 | a fact the checker records at a point holds at every arrival there of an execution that overlaps no members |

### SAFE-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| CAP-1 (2-2) | merge | S1 · 01:7 | the race guarantee and its limit; the start's footprint restates WAIT-3 and is dropped |
| - | new | S1 · 01:15 | an accepted program has no data race |

### CAP-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| CAP-1 (1-1) | keep | S1 · 01:6 | its vocabulary list restates OWN-7, EFF-1, WAIT-1 and SHARE-3 and is dropped (#352 section 6) |
| CAP-1 (3-3) | keep | S1 · 01:8 | No further capability or overlap permission is implicit. |

### ERR-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| ERR-4 (1-4) | keep | S1 · 01:9 | line 3 restates SCOPE-3 and is dropped (#352 section 6) |

### EFF-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EFF-4 | keep | S1 · 01:11 | lines 2 and 3 restate SCOPE-2 and SCOPE-3 and are dropped (#352 section 6); line 1's naming of `exit_now` as the other ending is stated in PRE-2 (appendix B) |

### META-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| META-2 | keep | S1 · 01:12 | No surrounding context supplies a rule variant or default. |

### EXEC-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-5 (1-1) | merge | S1 · 02:13 | an aggregate value holds no reference |
| STOR-5 (5-6) | merge | S1 · 02:15 | line 6 restates REF-3 and is dropped |
| STOR-7 | merge | S1 · 02:16 | relocation by copying bytes follows from the value definition |
| - | new | S1 · 02:17 | the value definition |

### EXEC-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 02:18 | roots, the accesses each admits, places, the store, handles and the lifecycle of objects |
| SHARE-1 (5-5) | merge | S1 · 12:11 | a handle's end, the executing atomic statement counted as a handle (#348), the handle end order and the object's end of life are the machine's; the close's results, Some holding the state for the last close and None otherwise, stay with the closing operation's row in appendix A (PRE-1) |
| SHARE-1 (11-11) | merge | S1 · 12:13 | a frozen object's end of life at its last handle's end is the machine's |

### EXEC-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 02:19 | the access definition |

### EXEC-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 02:20 | the race definition and happens-before |

### WAIT-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WAIT-2 (1-2) | keep | S1 · 02:2 | contexts and overlapped members become the strands of the machine and their interleaving |
| WAIT-2 (4-4) | keep | S1 · 02:4 | the legal waits |
| WAIT-2 (8-8) | keep | S1 · 02:7 | progress, stated for contexts and bounded by the driver count; a begun statement's effect is also conditional on every block ending; a member's steps are its context's |
| WAIT-2 (11-11) | keep | S1 · 02:9 | Overlapped members still cannot wait for a host operation. |

### EXEC-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 02:21 | a step of a construct table row, and when a step is defined |

### EXEC-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S1 · 02:22 | release as a step |

### EXEC-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WAIT-2 (3-3) | merge | S1 · 02:3 | a host outcome is an input; the call's completion once the outcome is produced is HOST-2's resume event |
| WAIT-2 (5-5) | merge | S1 · 02:5 | the inputs, stated without names: the byte-sequence positions, map scan extents and key set byte reports become inputs stated by their declarations in appendix A (PRE-1), and the released reserve bytes, the driver count and the process identifier by theirs in appendix B (PRE-2) |
| WAIT-2 (7-7) | merge | S1 · 02:6 | where and whether strands execute at the same time is not observable |
| - | new | S1 · 02:23 | the inputs of an execution and its observable behavior |

### EXEC-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WAIT-2 (9-10) | merge | S1 · 02:8 | the execution that makes no progress, and the end of an execution; the context-end event itself is HOST-2's; line 10's naming of `exit_now` as that event is stated in PRE-2 (appendix B) |
| - | new | S1 · 02:24 | the four stops and the end of an execution |

### STOR-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-8 (1-6) | keep | S1 · 02:10 | the machine's one heap; an allocation's outcome is stated without naming its type |

### FORM-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-1 | keep | S2 · 03:2 | unknown bytes and unknown constructs; it receives DIAG-1's lines that cite it |

### FORM-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-2 (2-60) | keep | S2 · 03:4 | the per-production layout sentences become the layout table; line 5's formatting-request clause is stated in BUILD-1; it receives DIAG-1's gap location, which becomes the gap's bytes in every position where DIAG-1 gave a SourceNode or a SourceBytes location by the gap's position; no manifest case pins a location kind |
| DIAG-1 (121-129) | merge | S2 · 03:13 | the canonical-rendering gap; stage canonical rendering, at the bytes of the first differing gap, as FORM-2's Rejection line states |

### FORM-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-3 | keep | S2 · 03:5 | it receives GRAM-1's raw formation and terminal membership, as a token table, and DIAG-1's name-slot attribution; line 2 restates the IDENT exclusion and is dropped; a reserved name in a covered role (OP-7's reserved names, TYPE-6's inventory rank 1) is TYPE-6's inventory condition, not this rule's, as OP-7 states |
| DIAG-1 (38-51) | merge | S2 · 03:11 | the raw lexical scan's first-defect procedure, whole, with the rule each defect cites; segment judgment's step lexical formation, at the bytes, payload spelling; FORM-3 states it as raw lexical formation and FORM-1, FORM-4, FORM-5 and FORM-8 as their own defects |
| DIAG-1 (52-53) | merge | S2 · 03:12 | terminal membership and the rule a failed token cites; segment judgment's step terminal membership, at the bytes, as FORM-3 states it (main moved terminal membership from GRAM-1 to FORM-3) |
| GRAM-1 (2-21) | merge | S2 · 04:3 | raw lexical formation becomes FORM-3's token table; line 15's operator-suffix rejection stays GRAM-1's |
| GRAM-1 (27-32) | merge | S2 · 04:5 | raw shapes and terminal membership |

### FORM-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-4 | keep | S2 · 03:6 | Source comments remain forbidden outside quoted text. |

### FORM-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-5 | keep | S2 · 03:7 | the suffixes and examples become the literal table; line 9 (unit) becomes the literal table's `unit` row; line 14 (Bool) is a restatement, dropped; it receives DIAG-1's quoted-interior cites; the lookup of a generic numeric literal's suffix, which no rule's text states as its own, is TYPE-6's lookup condition, and the numeric bound of its T, which this rule's text cites, is FN-2's (06.tsv) |

### FORM-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-6 | keep | S2 · 03:8 | the meaning of a fixed atom is production-local, stated without naming one |

### FORM-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-7 | keep | S2 · 03:9 | the u8 ceiling is a cell of FORM-5's literal table |

### FORM-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FORM-2 (1-1) | merge | S2 · 03:3 | UTF-8 and the control bytes become FORM-8's judgment |
| - | new | S2 · 03:10 | source encoding: UTF-8 and no control byte outside a quoted candidate |

### GRAM-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-1 (1-1) | keep | S2 · 04:2 | the grammar is every wf-ebnf fence, chapter 10's included |
| GRAM-1 (22-26) | keep | S2 · 04:4 | quoted atoms and external terminals |
| GRAM-1 (33-39) | keep | S2 · 04:6 | line 36 restates the psuffix fence's SELECT_2 sets and is dropped; it receives DIAG-1's diagnostic machine |
| DIAG-1 (36-36) | merge | S2 · 04:37 | within one grammar decision, productions rank by first definition and arms keep source order: GRAM-1's text states it with a decision's stable identity |
| DIAG-1 (54-120) | merge | S2 · 04:38 | the grammar diagnostic machine with its five attribution rows, whole: GRAM-1's text states it; a failed derivation cites the rule that owns the production containing the stopping decision or the direct terminal mismatch, or the rule of the first attribution row that holds, and each such rule rejects at the bytes, the failure boundary, with payload the expected terminals unless its rule names a replacement, in segment judgment's segment derivation step or the complete derivation stage, as its own text states; GRAM-1's own rejection is only its operator-form token |

### GRAM-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-2 (1-23) | keep | S2 · 04:7 | lines 21-23 (contract_block, contract_define, requires_clause) are chapter 10's, which S7 splits; line 23's held_clause alternative leaves with HOLD-1 |
| GRAM-2 (25-49) | keep | S2 · 04:8 | lines 25-26 (ensures_clause, result_route) are chapter 10's, which S7 splits; line 49 is the rule's first sentence; it receives DIAG-1's segments and leftover row |
| GRAM-2 (51-51) | keep | S2 · 04:10 | restates GRAM-1's strong-LL(2) decision and is dropped |
| DIAG-1 (18-25) | merge | S2 · 04:34 | the diagnostic segments: GRAM-2's text states them, the declaration starts, the graph-record starts and the segments they bound |
| DIAG-1 (28-28) | merge | S2 · 04:35 | the start production each kind of segment derives: GRAM-2's first sentence states it, a source record's segments deriving program and a graph record's graph_segment, while a complete source keeps its ordinary start production (old DIAG-1 line 33) |
| DIAG-1 (32-32) | merge | S2 · 04:36 | the end of a segment acts as the source-end terminal within it, at DIAG-1's end-of-segment coordinate: GRAM-2's text states it |

### GRAM-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-3 | keep | S2 · 04:12 | line 8's prelude spelling of a run reference becomes a citation of TYPE-8 |

### GRAM-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-4 | keep | S2 · 04:13 | lines 22-25 and 28-31 (header_invariant, invariant_stmt, type_invariant, the affine productions) are chapter 10's, which S7 splits |
| INV-1 (34-35) | merge | S7 · 10:66 | the loop header list is chapter 4's grammar |

### GRAM-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-5 | keep | S2 · 04:14 | lines 19-21 and 26-30 (clause_expr, clause_op, the range clause productions) are chapter 10's, which S7 splits; line 34's referent step is the construct table's ^ row and its cell-content clause TYPE-12's (S3); line 35 is the borrow row, owned by REF-1 (S4) |

### GRAM-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-6 | keep | S2 · 04:15 | lines 4-7 become obligation cells of the conditional rows, owned by GRAM-6; lines 8-10 become rows; lines 11-13 (clause_expr) are chapter 10's, which S7 splits |

### GRAM-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-7 | keep | S2 · 04:16 | The statement and initializer nodes still share a conditional body spelling. |

### GIVE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GIVE-1 (1-4) | keep | S2 · 04:17 | A give still delivers to the enclosing value initializer. |
| GIVE-1 (7-13) | keep | S2 · 04:19 | the last-statement recursion reads the construct table's Control cells |

### GIVE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GIVE-1 (5-6) | merge | S2 · 04:18 | agreement of the deliveries' mode and type |
| - | new | S2 · 04:32 | the deliveries of one value initializer agree in mode and type |

### GRAM-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-8 | keep | S2 · 04:20 | Named operands remain. The rule also takes the arm syntax of GRAM-10 and GRAM-11. See the binder correction above. |
| GRAM-10 (1-2) | merge | S2 · 04:22 | named arm binders |
| GRAM-10 (4-6) | merge | S2 · 04:24 | named arm binders |
| GRAM-11 | merge | S2 · 04:27 | named call arguments |
| DIAG-1 (283-283) | merge | S2 · 04:39 | a table operation written with named fields: stage semantic, at the construct (the call), as GRAM-8's Rejection line states |

### GRAM-9

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-9 | keep | S2 · 04:21 | it receives DIAG-1's forbidden-start attribution |

### GRAM-12

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-12 (1-11) | keep | S2 · 04:28 | the scrutinee-class table becomes the rule's first sentence; the lookup of an IDENT header, whose admitted class this rule's text gives, is TYPE-6's lookup condition, as this rule's text says |
| GRAM-12 (14-17) | keep | S2 · 04:30 | Integer matches still compare decoded values and require distinct value arms. |

### GRAM-14

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-12 (12-13) | merge | S2 · 04:29 | the integer arm set |
| - | new | S2 · 04:33 | the arm set of an integer match |

### GRAM-13

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S2 · 04:31 | the construct table |
| DIAG-2 (55-55) | merge | S2 · 04:40 | the parts of the counted loop's checked representation: the counted loop row of the construct table states its label and binder, its endpoints in evaluation order, the two distinct immutable captures, the binder's initialization, the one pure header comparison with both header edges kept, cleanup then update on the body's normal exit and on a continue, the exits that perform no update, what the header and the normal successor each carry, and the label, binder and captures out of scope after the loop; that the checked program represents them is DIAG-2's (line 56, kept), and the derivation of each counted-range fact is STATE-2's (ENT-3.S11, 11.tsv) |
| FN-1 (20-30) | merge | S2 · 09:3 | counted loop execution: the Control cell of the counted loop row, which carries it and does not cite FN-1 back |
| FN-1 (34-34) | merge | S2 · 09:5 | the Control cells of the let, set, expression and invariant statement rows |
| FN-1 (36-50) | merge | S2 · 09:7 | each construct row's Control cell, which carries its edges and does not cite FN-1 back |
| EFF-2 (5-18) | merge | S2 · 09:14 | the Declared effect cells, which carry each construct's contribution and do not cite EFF-2 back |

### PROG-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROG-1 (1-2) | keep | S2 · 05:2 | A program still uses either a graph or a source bundle. |

### PROG-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROG-2 (1-1) | keep | S2 · 05:4 | A bundle still orders a nonempty sequence of records. |
| PROG-2 (8-8) | keep | S2 · 05:6 | A bundle still orders a nonempty sequence of records. |

### PROG-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROG-3 | keep | S2 · 05:8 | its sentence on Inputs is stated in PRE-2 (appendix B); line 3 restates PROG-4 and is dropped; line 4's result interpretation and teardown are stated in BUILD-1 |

### PROG-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-2 (50-50) | merge | S2 · 04:9 | the heap declaration's placement |
| GRAM-2 (52-52) | merge | S2 · 04:11 | what the heap declaration withdraws is PROG-5's |
| PROG-2 (9-9) | merge | S2 · 05:7 | the heap declaration's placement |
| MOD-9 (3-3) | merge | S2 · 05:26 | no heap declaration in a module program |
| - | new | S2 · 05:32 | the heap declaration's placement |

### PROG-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-8 (7-8) | merge | S2 · 02:11 | the types and operations a source bundle's heap declaration withdraws, and its rejection |
| - | new | S2 · 05:33 | what a source bundle's heap declaration withdraws |

### MOD-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-1 (1-5) | keep | S2 · 05:9 | The graph still selects the root and registers modules. |
| MOD-1 (7-7) | keep | S2 · 05:11 | The graph still selects the root and registers modules. |
| DIAG-1 (135-135) | merge | S2 · 05:40 | the order in which graph formation reads and judges graph records: MOD-1's text states it (each record after its own segment judgment, complete derivation and canonical rendering; its location forms and repeated names; the walk of bindings in written order, a newly reached package's graph record read and judged before the next binding; after the walk each graph's rows and entries in package order; then module records in MOD-2's order), the walk itself being MOD-11's package order; stage graph formation, the first failure in this order, a graph record's segment rejections reported together (DIAG-4) |

### MOD-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-2 (1-2) | keep | S2 · 05:12 | Module interfaces and implementation records still occupy the registered directory. |

### MOD-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-3 | keep | S2 · 05:14 | One inventory still covers a module. |

### MOD-12

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-4 (1-1) | merge | S2 · 05:15 | the alias header's position |
| - | new | S2 · 05:34 | the alias header's position |

### MOD-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-4 (2-5) | keep | S2 · 05:16 | An alias still binds a name in its own file. |

### MOD-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-5 (1-7) | keep | S2 · 05:17 | Qualified paths still require access to the named module and declaration. |

### MOD-13

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-5 (8-8) | merge | S2 · 05:18 | a qualified path that continues no call |
| - | new | S2 · 05:35 | a qualified path in a value position that continues no call |

### MOD-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-6 (1-2) | keep | S2 · 05:19 | Public declarations still belong in interfaces. |

### MOD-14

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-6 (3-3) | merge | S2 · 05:20 | a public interface names only what its clients can access |
| - | new | S2 · 05:36 | a public interface names only what its clients can access |

### MOD-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-7 (1-1) | keep | S2 · 05:21 | An interface function still declares its signature without a body. |
| MOD-7 (4-4) | keep | S2 · 05:23 | An interface function still declares its signature without a body. |

### MOD-15

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-7 (2-3) | merge | S2 · 05:22 | a definition repeats its declaration |
| - | new | S2 · 05:37 | a definition repeats its interface declaration; names are compared by what they resolve to, no binding or interface application in a type is expanded, and a range clause keeps its name (item 1307) |

### MOD-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-8 | keep | S2 · 05:24 | A module still checks against other modules' interfaces. |

### MOD-9

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-1 (6-6) | merge | S2 · 05:10 | an entry's fresh name and registered module |
| MOD-9 (1-2) | keep | S2 · 05:25 | line 1's unnamed entry is stated in BUILD-1 |

### MOD-17

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-8 (9-11) | merge | S2 · 02:12 | a no-heap entry's execution closure, and its rejection |
| - | new | S2 · 05:39 | a no-heap entry's execution closure uses no heap |

### MOD-10

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-10 | keep | S2 · 05:27 | line 7's snapshot clause retires with SNAP-1 to SNAP-3; the host modules are appendix B's |

### MOD-11

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-11 (1-5) | keep | S2 · 05:28 | Package names still resolve in the declaring graph. |
| MOD-11 (7-8) | keep | S2 · 05:30 | Package names still resolve in the declaring graph. |

### MOD-16

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MOD-11 (6-6) | merge | S2 · 05:29 | a dependency through a bound name |
| - | new | S2 · 05:38 | a dependency through a bound package name |

### TYPE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-1 | keep | S3 · 06:2 | the keyword list becomes a table keyed by the grammar's keywords that gives each primitive type's class and width in bits, which the integer, float and width phrases of other rules cite; line 2 cites the prelude for the truth-value type |

### TYPE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-2 | keep | S3 · 06:3 | lines 1 to 4 (the prelude's opaque structs, their domain and spelling, N in prose and their capabilities) restate PRE-1's records and TYPE-12's rows and are dropped; its listed conditions, stage semantic: the opaque construction and destructuring, a write through a readonly field or a measure (which OP-15 cites), and a nominal among its own proper owned parts other than below a pair (OP-9's existing recursive-type rejection, which no active rule stated; research/investigations/type-property-table/DESIGN.md section 16) |

### TYPE-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-3 | keep | S3 · 06:4 | a capability is read from the type's row (TYPE-12), not spelled |

### TYPE-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-4 | keep | S3 · 06:5 | the conversion spellings become the conversion rows of the operation table (OP-17) |

### TYPE-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-5 (2-4) | merge | S3 · 02:14 | where a reference kind may not stand, and its rejection, are judgments of type formation |
| TYPE-8 | keep | S3 · 06:9 | the prelude reference-kind name becomes the form whose Placement cell is none; it receives STOR-5 lines 2 to 4 (02.tsv); line 5's substituted generic instance is the type-argument position of its one condition |

### TYPE-12

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-1 | merge | S3 · 06:12 | storage class becomes the Storage column of the type property table; a const item's static storage is stated by CONST-2 |
| - | new | S3 · 06:26 | the type property table |
| OWN-1 (3-3) | merge | S4 · 07:3 | the capabilities of each type form become the copy and drop cells of the type property table (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| REF-4 (3-6) | merge | S4 · 07:15 | the origin table becomes the reference-origin column of the type property table (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| PROV-6 (2-2) | merge | S4 · 07:24 | lacking drop by declaration or by an owned part lacking it becomes the drop cell (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| PROV-6 (5-9) | merge | S4 · 07:26 | the ownership positions, the zero-extent array, written type arguments and the capability modifiers become the drop cells (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| PROV-6 (23-25) | merge | S4 · 07:29 | the type-ownership closure and whether a type's release does work become the drop and release cells (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| STOR-3 (12-23) | merge | S4 · 07:35 | each type form's release action becomes the release cell of the type property table (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |

### TYPE-9

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-9 | keep | S3 · 06:11 | the placement judgment and its rejection, reading the Placement column of the type property table; its descriptions of the shapes become rows |

### MSR-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MSR-1 | keep | S3 · 06:13 | the measures table becomes the Measures column of the type property table and the slot map sentence the meaning of injective; the refused borrow of a measure no field declares stays |

### TYPE-10

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-10 | keep | S3 · 06:10 | line 2 (the readonly measure fields, read as fields and changed by rows) restates MSR-1, OP-15 and TYPE-2 and is dropped; the window parts read WIN-2 and the page selector the Subscript cell |

### OP-9

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-9 | keep | S3 · 06:24 | the layout ceilings become a column of the type property table |

### OP-16

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-16 | keep | S3 · 06:25 | its list of types with `==` becomes a column of the type property table |

### TYPE-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-7 | keep | S3 · 06:8 | the value assignment to a reference variable, which SET-1 line 7 stated and cited to this rule, is its condition 4; the exclusivity of a reference used as a value is stated in the text of each rule it excludes, TYPE-5, OP-5, OP-7 and FN-1, as DIAG-4 requires, and not again here |

### TYPE-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-5 | keep | S3 · 06:6 | its type-name and place-base lookups are its own conditions 1 and 2: stage resolution, at the use, with TYPE-6's lookup payload; the match scrutinee that GRAM-12 cites is its condition 4; lines 16 to 18 (result bindings) restate FN-1 and REL-3, lines 19 to 21 (contract definitions) REL-1 and REL-3, and line 10 OP-7's written-argument rejection, and are dropped; condition 8 rejects a construction that writes a variant no source enum of the written name declares (item 1307); its fixed positions name a range's endpoint, whose type no active rule stated |

### SET-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SET-1 | keep | S3 · 06:15 | line 3 (a target name that resolves to nothing) is TYPE-5's place-base lookup, judged in the earlier resolution stage, and is dropped; line 7 (a value assigned to a reference variable) is TYPE-7's condition 4, which this rule's text cites; line 19 (an in-place update's read-out) restates OP-12 and is dropped; the old value's disposition is WIN-4's |

### TYPE-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-6 | keep | S3 · 06:7 | the domains and the scopes as two tables, competition, and DIAG-1's roles, inventory, lookup and carriers (DIAG-1 rows below); no table attributes a failed lookup or a collision to a rule: each is the rejection of the rule whose text states it as its own condition, and TYPE-6's otherwise; two fields of one struct, two payload fields of one variant or two variants of one enum with one spelling are a redeclaration, its condition 4, which the active text left to unnamed owner rules for fields. See the binder correction above. |
| DIAG-1 (139-149) | merge | S3 · 06:27 | role ownership, role classes and the role and subtoken ordinals |
| DIAG-1 (154-155) | merge | S3 · 06:28 | a role's coordinate; line 155 (the node an event names) is DIAG-1's declaration and use designators and is dropped |
| DIAG-1 (157-177) | merge | S3 · 06:29 | the inventory: its five conditions in order with their payloads, TYPE-6 conditions 1 to 5, a reserved name and a binder that is not fresh being TYPE-6's own; line 164's least key is DIAG-4's and the first condition at that event TYPE-6's; line 175's citation of INV-1 for an invariant name becomes TYPE-6's sentence that a collision another rule's text states is that rule's; stage inventory, at the declaration |
| DIAG-1 (179-183) | merge | S3 · 06:30 | the conflicts a struct's event reports and where conditions 3 to 5 are reported |
| DIAG-1 (185-186) | merge | S3 · 06:31 | a result reservation (result binders TYPE-6's, a route's field binders REL-5's) and the lexical-use events of the resolution stage |
| DIAG-1 (188-224) | merge | S3 · 06:33 | the class order, the candidates and lookup conditions 6 to 8 with their payloads; the table of lines 202 to 218, which named the rule a failed lookup cites for each role, becomes TYPE-6's sentence that a failed lookup is the rejection of the rule whose text states that role's lookup and TYPE-6's otherwise: TYPE-5, FN-3, CONST-1, CONST-2, OP-7, REL-5, PRF-1 (a certificate's multiplicity) and PRF-2 (a named step) state theirs, and the construction and route type names, labels, the generic numeric suffix (old FORM-5) and the integer arm header (GRAM-12) stay TYPE-6's; stage resolution, at the use |
| DIAG-1 (227-249) | merge | S3 · 06:34 | the dependent declarations, the deferred uses with the rules that judge them, the result reservations' scopes (REL-3's roots), the invariant-name records and an arm's foreign variant, TYPE-6 condition 10, stage semantic; the held-clause carrier leaves with HOLD-1 (retired by S7); line 248 (no fabricated whole-unit event) restates DIAG-1's locations and line 249 (missing or duplicate members, labels and bindings) FN-3's and GRAM-8's conditions, and both are dropped |
| INV-1 (37-37) | merge | S3 · 10:68 | invariant names in one header are distinct: the header's names are one scope of TYPE-6's redeclaration condition, since REL-5's text states distinct names only for a type's invariants |

### MSR-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| MSR-6 | keep | S3 · 06:14 | lines 2 and 3 (the endpoint, clause-operand and affine-atom admissions of ENT-2, MSR-5 and INV-1) become REL-2's constants and are dropped |

### CONST-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| CONST-1 | keep | S3 · 06:16 | its lookup is its condition 1: stage resolution, at the use, with TYPE-6's lookup payload; line 7's rejection, which cited DIAG-1, is its conditions 3 and 4, a negative const being a value outside the unsigned 64-bit range, which condition 4 judges at the argument that writes it, beside a const generic too; its condition 5, a const parameter declared with a type other than an integer type, is a rejection at the declaration, which no active rule stated; ENT-6's obligation becomes DER-1's; line 5's grammar-and-checker remark is dropped |

### CONST-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| CONST-2 | keep | S3 · 06:17 | its list of const-eligible types becomes the Placement column read over a type with its owned parts; an enum type is admitted; its text states the lookup of a cvalue IDENT as a condition of its own, in the resolution stage, at the use, with TYPE-6's lookup payload |

### FN-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-2 | keep | S3 · 06:18 | generics, and item 335's sentence: every relation a declaration carries, its type invariants included, is judged at each instance, and REL-5 says which declarations carry one; it receives OWN-1 line 4 and PROV-6 lines 34 to 41 (07.tsv) as what a bound requires and grants; its conditions, stage semantic: a written instantiation's argument count or kind, at the call or type; an argument its bound does not admit (old PROV-6 line 39), at the call or type; the numeric bound of a generic numeric literal's T, which FORM-5 cites (old DIAG-1 line 187, row below), at the literal; a user-generic call's argument rejection (old DIAG-1 278-282) is its condition 1; line 4's reference-kind type argument cannot be written under GRAM-3 and is dropped; condition 4 rejects additional written generic arguments on a nongeneric ordinary call at the callee, with the callee and the written list in order (item 1404) |
| DIAG-1 (187-187) | merge | S3 · 06:32 | the numeric bound that a generic numeric literal's type parameter needs is FN-2's condition 3, stage semantic, at the literal; its lookup stays TYPE-6's |
| OWN-1 (4-4) | merge | S4 · 07:4 | a type parameter's capabilities are its bound's (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |
| PROV-6 (34-41) | merge | S4 · 07:32 | a bound is a capability filter, with its instantiation refusal (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |

### FN-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-3 | keep | S3 · 06:19 | generics; its bound, group-use and function-argument lookups are its own condition 1: stage resolution, at the use, with TYPE-6's lookup payload; it receives DIAG-1's interface and binding table checks (rows below); condition 9 rejects additional written generic arguments on nongeneric functions, in-scope function parameters and bound members at the raw argument or binding entry, with the target and the written list in order (item 1404); condition 3 names a group introduction that names a binding (item 1307) |
| DIAG-1 (269-273) | merge | S3 · 06:35 | interface and binding table checks; stage semantic; Rejection: [FN-3] at the failed condition's site (the later member signature, the application or binding, the offending binding, or the whole binding declaration), payload condition, spelling, origins |
| DIAG-1 (275-277) | merge | S3 · 06:37 | unresolved names keep their resolution rejections; a failed group publishes no partial interface or binding vector |

### FN-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-4 | keep | S3 · 06:20 | generics; lines 8 to 12 (the contract refinement and frame discharge) restate REL-6's binding of a formal's contract and are dropped; line 7 (the held requirement) leaves with HOLD-1 (retired by S7) |
| DIAG-1 (274-274) | merge | S3 · 06:36 | a signature, effect-coverage or contract mismatch; stage semantic; Rejection: [FN-4] at the failed condition's site (the offending binding, or the raw function argument), payload condition, spelling, origins |

### FN-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-5 | keep | S3 · 06:21 | it receives DIAG-2 lines 57 and 58 (row below); the sentence on CALL-6's support restates CALL-6 and is dropped |
| DIAG-2 (57-58) | merge | S3 · 06:38 | function-kind instantiation keeps each written parameter's identity and has one direct target per bound call, with no group object or adapter; the formal-contract hypothesis checks a template's spelling and is never published |

### FN-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-6 | keep | S3 · 06:22 | its examples of closed terms become a fenced example; it states that a program has finitely many function and nominal type instances, with a fenced nominal it rejects for nesting at ever new instances, and that the walks comparing nominal types as instances (INV-2's carried invariants, TYPE-2's layout cycle) end because of it; its edge sentence says every written use that is an application, constructions, types in bodies and the signatures of introduced interface members included, since FN-12 counts them |

### FN-12

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S3 · 06:23 | a limit on the instances that one module's written applications multiply into: 16 argument lists at a declaration for each open application on the way, judged in each module's check and never at composition; it turns the nine-level doubling chain of fn2-pos-nine-levels-of-two-wrappers from accept to reject (research/investigations/generic-expansion/LIMIT.md) |

### OWN-15

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S4 · 07:43 | the owned parts of a value, read by ownership, partial consume and release, and by chapter 12's walks (research/investigations/spec-redesign/S4-HANDOFFS.md, #465) |

### OWN-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-7 | keep | S4 · 07:17 | the one overlap relation; different roots do not overlap, with each reference parameter's referent and each opened state a root of its own (#1705); transparent positions separate below an outer index pair (#216); the equal-or-disjoint judgment for the exchange (#217), which reads the kinds of the steps and no property of a subscript (#1766) |

### WIN-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WIN-1 | keep | S4 · 07:37 | a window is a type whose row gives len and cap; the per-shape slot formulas of its last line become the subscript cell of the type property table (research/investigations/spec-redesign/S4-HANDOFFS.md, #459) |

### WIN-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WIN-2 | keep | S4 · 07:38 | Window parts still have their own names in paths and effects. |

### OWN-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-1 (1-2) | keep | S4 · 07:2 | one owner; the class names read from the capabilities |
| OWN-1 (5-6) | keep | S4 · 07:5 | consumption ends the place and its owned parts; the rejection is by the root's kind alone, its liveness going to OWN-17; the sentence on where OWN-1 forms no candidate stays in OWN-1, as DIAG-4's precedence at one node reads it from the rule's own text |
| OWN-1 (9-9) | keep | S4 · 07:7 | A value still has one owner. See OWN-16 and OWN-17 for spelling and liveness. |
| OWN-1 (11-11) | keep | S4 · 07:9 | an exchange is not a consumption |

### OWN-16

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-1 (7-8) | merge | S4 · 07:6 | the spelling of a consumption |
| - | new | S4 · 07:44 | the spelling of a consumption, with its one rejection |

### OWN-17

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-1 (10-10) | merge | S4 · 07:8 | a consumption kills the whole binding |
| OWN-1 (12-12) | merge | S4 · 07:10 | revival by a reinitializing assignment |
| - | new | S4 · 07:45 | liveness of a binding, with the dead-use rejection |

### OWN-13

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-10 (3-3) | merge | S4 · 04:23 | the release of covered fields on arm entry, which OWN-13 states |
| OWN-13 | keep | S4 · 07:21 | also receives the struct destructuring of PROV-6 |
| PROV-6 (14-22) | merge | S4 · 07:28 | struct destructuring is the struct form of the own-place selection |

### OWN-11

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-11 | keep | S4 · 07:20 | Each iteration still has its own block bindings. |

### LIV-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| LIV-1 | keep | S4 · 07:22 | the sentence restating PROV-6's refusal is dropped |

### PROV-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROV-6 (1-1) | keep | S4 · 07:23 | A value lacking drop still needs consumption or whole destructuring. |
| PROV-6 (3-4) | keep | S4 · 07:25 | A value lacking drop still needs consumption or whole destructuring. |
| PROV-6 (10-13) | keep | S4 · 07:27 | the routes and the one rejection; the empty window is named by the window property |
| WIN-3 (8-9) | merge | S4 · 07:42 | the empty-window route, by the window property |

### PROV-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROV-6 (31-33) | merge | S4 · 07:31 | the partial consume, stated by one rule |
| - | new | S4 · 07:46 | the partial consume (#259 item 8; the owner's question partial-consume-owner) |

### WIN-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WIN-3 (1-4) | keep | S4 · 07:39 | the residual refusal, after a consumed field and under a final `..` of an arm or a destructuring, is PROV-7's, cited, not restated (the cases that moved are the PROV-7 and WIN-4 targets of tests/conformance/next/ledger/t4.jsonl and research/investigations/spec-redesign/T4-TARGETS.md) |

### WIN-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WIN-3 (5-6) | merge | S4 · 07:40 | assignment over a live owned place |
| - | new | S4 · 07:47 | assignment over a live owned place whose type lacks drop |

### STOR-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROV-6 (26-30) | merge | S4 · 07:30 | the one release walk over owned parts |
| STOR-3 (1-11) | keep | S4 · 07:34 | The compiler still derives releases and represents them explicitly. |
| STOR-3 (24-25) | keep | S4 · 07:36 | The compiler still derives releases and represents them explicitly. |
| WIN-3 (7-7) | merge | S4 · 07:41 | the release of a window's slots is the one release walk |

### REF-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| REF-1 | keep | S4 · 07:11 | held origin and protected cover leave with HOLD-1; the loop-header summary stays here and gives each root one static path shape or one cover, by one rule for entering and continuing locations and for the key sets a holder depends on, and a reference whose backedges contributed a location in a binding not live at the header is not valid there |

### REF-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| REF-2 | keep | S4 · 07:12 | Reference validity still has to hold for each use. |

### REF-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| REF-3 | keep | S4 · 07:13 | the sentence on where FN-1 forms no candidate is FN-1's own (chapter 9), as DIAG-4's precedence at one node reads it from the rule's own text |

### REF-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| REF-4 (1-2) | keep | S4 · 07:14 | admission by the reference-origin column |
| REF-4 (7-13) | keep | S4 · 07:16 | one rejection for a base with no range kind covers the Ring and Entries refusals |

### OWN-9

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-9 | keep | S4 · 07:19 | the parts that restate other rules are dropped (#352 section 6) |

### OWN-8

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OWN-8 | keep | S4 · 07:18 | The checker still rejects when it cannot establish conformance. |

### OP-17

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-1 (1-50) | merge | S5 · 08:2 | the signatures become rows of the operation table |
| OP-2 | merge | S5 · 08:4 | integer domains and values become rows of the operation table |
| OP-6 | merge | S5 · 08:5 | conversion domains and values become rows of the operation table |
| OP-8 | merge | S5 · 08:6 | edge semantics become rows of the operation table |
| ENT-3.S7 | merge | S5 · 08:7 | the operation facts become the result facts of the operation table's rows |
| ENT-5 (55-56) | merge | S5 · 08:8 | the checked rows' success payload facts become result facts of their rows |
| ENT-6 (13-13) | merge | S5 · 08:9 | exact sums, differences and constant-scaled products become exact result facts, and the power atom's image the power value |
| ENT-6 (16-19) | merge | S5 · 08:10 | the power atom becomes the value of the shift row at one and the amount, which the unsigned right shift divides by |
| MSR-4 (13-13) | merge | S5 · 08:11 | the quotient bound becomes a family of the unsigned division row's result facts |
| MSR-4 (16-16) | merge | S5 · 08:12 | the quotient bound becomes a family of the unsigned division row's result facts |
| MSR-4 (42-42) | merge | S5 · 08:13 | a domain over constant operands has its predicate's value |
| MSR-4 (46-50) | merge | S5 · 08:14 | the interval product becomes the multiplication row's corner-product domain over the operands' intervals |
| MSR-4 (61-61) | merge | S5 · 08:15 | a domain over constant operands has its predicate's value, a float constant denoting its exact value |
| MSR-4 (63-63) | merge | S5 · 08:16 | the integer-to-float row's sufficient interval |
| - | new | S5 · 08:29 | the operation table |
| PAR-2 (4-4) | merge | S5 · 12:4 | the scalar accumulator's operation list becomes the operation table's Accumulation identity column, filled by S9: +wrap 0, *wrap 1, iand all ones, ior 0, ixor 0, imin the type's greatest value, imax its least value, +sat 0 at unsigned types, band true, bor false, bxor false |
| PAR-2 (55-56) | merge | S5 · 12:6 | each admitted operation's identity becomes its row's Accumulation identity cell, and the rows it excludes (+, +defined, +checked, signed +sat, every float row) have none; the totality, the absent domain obligation, associativity and commutativity of those rows are stated by PAR-4 |

### OP-18

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S5 · 08:30 | the interval of a value |

### OP-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-1 (51-67) | merge | S5 · 08:3 | name resolution, the non-consuming read of a place operand and the reserved names |
| OP-7 | keep | S5 · 08:22 | the parts that restate other rules are dropped (#352 section 6); its text states the callee lookup (the role row of old OP-1), so a failed one is its rejection: stage resolution, at the use, payload spelling and TYPE-6's classes; its argument and operand rejections (old DIAG-1 278-282 and 284): stage semantic |
| DIAG-1 (278-282) | merge | S5 · 08:31 | argument and operand locations: a missing, wrong-kind, wrong-count or wrong-domain argument or a missing operand at the construct (the call or the infix), an extra or wrongly typed operand at a named part (the first offending operand atom); FN-2's for a user-generic call, OP-7's otherwise; stage semantic; OP-7's Rejection line states these locations, the first offending operand included |
| DIAG-1 (284-284) | merge | S5 · 08:32 | a result mismatch is located by the consuming construct, which OP-7 already states |

### OP-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-3 | keep | S5 · 08:17 | Rounded float arithmetic still requires strict mode. |

### OP-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-4 | keep | S5 · 08:18 | its list of subscriptable bases becomes a column of the type property table |

### OP-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-5 (1-4) | keep | S5 · 08:19 | a branch condition's type, with no conversion, and its rejection; a contract predicate in the same lines is a relation, which has no value mode or type [REL-2], and whose form, a truth-valued read standing only in a variant atom, is REL-5's |
| OP-5 (6-16) | keep | S5 · 08:21 | the type judgment adds no runtime check; one of the redundancy rules, judged by the basis of chapter 11 (DER-3); its decided-condition rejection has disposition redundant (DIAG-1) where its repair is the deletion DIAG-3 makes: the test and its dead branch, keeping the selected branch; it has disposition decided where no deletion alone leaves an admitted form that does what the program did, and its repair is a rewrite; a form is admitted with what the deletion leaves unreachable (FN-11) deleted too, and a name that would compete (TYPE-6) makes the test decided |

### OP-15

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-15 | keep | S5 · 08:28 | Reading a measure still counts as a field read. |

### OP-10

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-10 | keep | S5 · 08:23 | Window operations still act on the parts named by their rows. |

### OP-11

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-11 | keep | S5 · 08:24 | Exchange still interchanges the contents of two owned places of one type. |

### OP-12

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-12 | keep test, change citation | S5 · 08:25 | The atomic update test remains. The failed-result diagnostic changes as described above. |
| DIAG-1 (314-314) | merge | S5 · 08:33 | an atomic update whose callee row writes, moves out of or frees a prefix of its target: stage semantic, at the construct (the call), as OP-12's Rejection line states |

### OP-13

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-13 | keep | S5 · 08:26 | Construction still creates a fresh value with new storage. |

### OP-14

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-14 | keep | S5 · 08:27 | Consuming a window with free_empty still requires proof of emptiness. |

### FN-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-1 (1-18) | keep | S6 · 09:2 | the callable boundary and the return judgment |

### FN-11

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-1 (31-33) | renumber | S6 · 09:4 | the structural graph, the normal successor and block entry |
| FN-1 (35-35) | renumber | S6 · 09:6 | a call with a normal result edge proves no divergence |
| FN-1 (51-60) | renumber | S6 · 09:8 | no successor of the body exit, structural edges, reachability, no fall-through, audit |
| DIAG-1 (308-308) | merge | S6 · 09:27 | a structurally unreachable statement rejects before any invariant judgment; stage semantic, at the unreachable statement, as FN-11's Rejection line locates it; FN-11 states that it comes before any invariant judgment |

### FN-7

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-7 | keep | S6 · 09:9 | Program start still calls an ordinary entry function. |

### FN-10

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-10 | keep | S6 · 09:10 | A guaranteed self-tail transfer still returns control to the enclosing function's start. |

### WAIT-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WAIT-1 | keep | S6 · 09:11 | A waiting call still requires a waiting caller. |

### EFF-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EFF-1 | keep | S6 · 09:12 | its covered-entry rejection has disposition redundant (DIAG-1), and its repair states the deletion DIAG-3 makes: the covered entry |

### EFF-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EFF-2 (1-4) | keep | S6 · 09:13 | one of the three redundancy rules that chapter 11 judges by the one derivation |
| EFF-2 (19-33) | keep | S6 · 09:15 | attribution, projection and the two directions; its declared-but-unexhibited rejection has disposition redundant (DIAG-1), and its repair states the deletion DIAG-3 makes: the entry, in the definition and in the declaration that corresponds to it (MOD-7) |

### EFF-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EFF-3 | keep | S6 · 09:17 | Equal calls still require the rule's purity and identity conditions for reuse or reordering. |

### EFF-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EFF-5 (1-14) | keep | S6 · 09:18 | The caller still substitutes actual paths into the callee's row before comparing accesses. |

### ERR-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| ERR-1 | keep | S6 · 09:19 | Recoverable errors still travel as ordinary enum values. |

### ERR-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| ERR-2 (1-9) | keep | S6 · 09:20 | one general coverage rule over the values of the scrutinee's type |
| ERR-2 (12-12) | keep | S6 · 09:21 | the site list becomes part of ERR-2's payload |

### ERR-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| ERR-3 | keep | S6 · 09:22 | Propagation still forwards an owned failure to the enclosing result. |

### HOST-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PRE-2 (13-13) | merge | S6 · 09:24 | when a host call completes; the snapshot capture sentence leaves with SNAP-1 |
| - | new | S6 · 09:25 | host execution events: a call starts, the host produces, a context resumes, a context ends the execution, the host terminates it; HOST-1's ordering fact stays in chapter 12 |

### HOST-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PRE-2 (9-10) | merge | S6 · 09:23 | a host function, one a host module declares and gives no body, is an ordinary callable boundary, generic or not; that a host module's interface record is the text appendix B gives stays the form of appendix B itself |
| - | new | S6 · 09:26 | the host call model |

### REL-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-10 (7-7) | merge | S7 · 04:25 | the route production, which REL-1's fence writes with one or more field binders |
| FN-8 (3-3) | merge | S7 · 10:8 | the order of a block's items is the grammar; the held clause leaves with HOLD-1 |
| FN-8 (10-10) | merge | S7 · 10:11 | a definition is substituted into each later clause |
| FN-9 (1-1) | merge | S7 · 10:21 | each ensures clause states one relation or one range clause |
| RANGE-1 (1-1) | merge | S7 · 10:40 | what a range clause states |
| RANGE-1 (6-8) | merge | S7 · 10:43 | guards and conclusions are relations; the variant atom and value equality |
| INV-1 (5-5) | merge | S7 · 10:53 | every comparison spelling is admitted in an invariant |
| INV-1 (8-8) | merge | S7 · 10:56 | disequality and every combination are admitted in an invariant |
| - | new | S7 · 10:79 | the relation definition and the grammar of relations |

### REL-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| OP-5 (5-5) | merge | S7 · 08:20 | a contract predicate and an invariant relation are relations, which evaluate nothing and are erased; a certificate's erasure is PRF-1's, and OP-5 keeps a branch condition as executed control flow by citing GRAM-6 |
| FN-8 (5-9) | merge | S7 · 10:10 | the admitted forms become REL-2's values: total rows, mathematical +, - and *, partial rows only through their domain atom |
| FN-8 (11-12) | merge | S7 · 10:12 | a requirement is one relation whose sides are affine expressions over the mathematical integers |
| FN-9 (3-3) | merge | S7 · 10:23 | a relation adds no effect, operation or storage |
| FN-9 (12-15) | merge | S7 · 10:27 | the relation term and its side shapes give way to affine expressions over REL-2's values |
| FN-9 (17-17) | merge | S7 · 10:29 | what is no value of a relation follows from REL-2's positive list |
| MSR-5 | merge | S7 · 10:37 | a clause side is an affine expression over the mathematical integers; a measure is a read |
| RANGE-1 (10-13) | merge | S7 · 10:45 | range terms become REL-2's values and reads |
| RANGE-1 (17-17) | merge | S7 · 10:48 | +, - and * with a constant factor |
| INV-1 (10-10) | merge | S7 · 10:58 | an affine expression denotes a mathematical integer expression |
| INV-1 (15-19) | merge | S7 · 10:61 | the admitted factors become REL-2's values and reads |
| INV-1 (26-32) | merge | S7 · 10:64 | constants fold exactly, mixed widths are mathematical values, * needs a constant factor |
| INV-1 (84-85) | merge | S7 · 10:75 | a relation is erased before lowering |
| - | new | S7 · 10:80 | values and reads |

### REL-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-11 (5-12) | merge | S7 · 10:3 | the invariant read over a value, the sites that owe it and their order become the type invariant row of the place table; a variant field still carries only invariants with no bound variables |
| FN-8 (4-4) | merge | S7 · 10:9 | a definition's scope is the requirement row's roots and the earlier definitions |
| FN-9 (4-6) | merge | S7 · 10:24 | the result binders are roots of the postcondition row |
| FN-9 (11-11) | merge | S7 · 10:26 | what a result supplies is any read rooted at its binder |
| CALL-4 (1-7) | merge | S7 · 10:38 | the result vocabulary becomes the result binders as roots; a read below them may take any step |
| RANGE-1 (2-4) | merge | S7 · 10:41 | a range clause is admitted in every place, function formals included; its name's scope and its bound variables |
| RANGE-1 (15-16) | merge | S7 · 10:47 | result binders as roots, a by-value parameter at entry, and the generic instances |
| INV-1 (1-2) | merge | S7 · 10:51 | a header and a local invariant are two places of the place table |
| INV-1 (11-13) | merge | S7 · 10:59 | the roots of the loop header and local invariant rows |
| INV-1 (69-69) | merge | S7 · 10:71 | local proofs follow the joins at the next executable statement or block end in source order |
| - | new | S7 · 10:81 | the place table |
| RANGE-3 (1-1) | merge | S8 · 11:20 | the points where a relation's instance is owed |

### MSR-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-9 (16-16) | merge | S7 · 10:28 | a written reference parameter is read at its exit version, and entry(...) at its entry version |
| FN-9 (19-20) | merge | S7 · 10:30 | a parameter's version in a postcondition |
| RANGE-1 (9-9) | merge | S7 · 10:44 | unchanged compares a selection's exit and entry versions |
| MSR-3 (1-20) | keep | S7 · 10:77 | the denotation table becomes the two versions of a written referent and the entry former |
| MSR-3 (73-74) | keep | S7 · 10:78 | what the rule judges |

### REL-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| RANGE-1 (18-18) | merge | S7 · 10:49 | when a read is defined and what a conclusion depends on |
| INV-1 (21-23) | merge | S7 · 10:62 | a subscript's bound is owed in the state the place table names |
| INV-1 (25-25) | merge | S7 · 10:63 | a read whose subscripts are not defined states nothing |
| - | new | S7 · 10:82 | when a read is defined |

### REL-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| GRAM-10 (8-10) | merge | S7 · 04:26 | the route's admission and its rejection at a misspelled field, REL-5 condition 3 |
| TYPE-11 (1-4) | merge | S7 · 10:2 | the admission conditions of a type invariant become REL-5 condition 4; its relation is the one language and its roots REL-3's type invariant row |
| FN-8 (2-2) | merge | S7 · 10:7 | an empty or definition-only block is REL-5 condition 6 |
| FN-9 (7-10) | merge | S7 · 10:25 | route admission becomes REL-5 condition 3; a route may bind several fields of its variant |
| FN-9 (28-29) | merge | S7 · 10:33 | every postcondition is selected by some exit, REL-5 condition 7 |
| CALL-4 (8-10) | merge | S7 · 10:39 | a route's ordinal and the ambiguous route become REL-5 condition 3 |
| RANGE-1 (5-5) | merge | S7 · 10:42 | one or two bound variables and at least one conclusion, REL-5 condition 5 |
| RANGE-1 (19-19) | merge | S7 · 10:50 | an impossible conclusion is REL-5 condition 5 |
| INV-1 (14-14) | merge | S7 · 10:60 | condition 1 requires the operand at the proof point REL-3 gives it, after the joins at that point |
| INV-1 (33-33) | merge | S7 · 10:65 | formation over the structural ceiling rejects, REL-5 condition 1 |
| - | new | S7 · 10:83 | formation, with chapter 10's one formation rejection; its text states a type's distinct invariant names (inventory stage) and the lookup of an invariant read's root (resolution stage) as its own conditions; a header or local invariant name's collision, which its text does not state, is TYPE-6's (old INV-1, cited there): stage inventory, at the declaration, payload spelling, origins and TYPE-6's classes; a named certificate step's lookup is PRF-2's |
| DIAG-1 (131-133) | merge | S7 · 10:85 | contract presence, an empty or definition-only contract block: REL-5 condition 6, which REL-5 judges in the contract presence stage at the smallest node whose condition fails, the contract block |
| DIAG-1 (136-136) | merge | S7 · 10:86 | a route's admission (REL-5 condition 3) is judged in the resolution stage before the reads of its clause, as REL-5 states |
| DIAG-1 (291-299) | merge | S7 · 10:88 | result-datum admission, a route and its fields and binders (REL-5 condition 3): stage resolution, before the clause's own reads, at the smallest node whose condition fails, as REL-5 states; an unresolved route type stays TYPE-6's |
| DIAG-1 (300-300) | merge | S7 · 10:89 | an inadmissible clause form rejects at its smallest offending node (REL-5 conditions 1 and 2): stage semantic |

### REL-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-11 (13-13) | merge | S7 · 10:4 | the occurrence and the failure of a type invariant become REL-6's one rejection for an instance not derived |
| FN-8 (1-1) | merge | S7 · 10:6 | a contract on every function and formal; an actual owes its formal's contract; a supplied definition has no exits to check |
| FN-8 (19-21) | merge | S7 · 10:13 | a requirement's instance substitutes the arguments' values before the call's transfer |
| FN-8 (29-31) | merge | S7 · 10:14 | each requirement is derived on its own at the call; the first not derived in written order (REL-3's requirement row) is REL-6's rejection; no runtime fallback |
| FN-8 (36-36) | merge | S7 · 10:17 | recursion, forward calls and generic instances use the same rule |
| FN-8 (42-42) | merge | S7 · 10:20 | a call owes even a contradictory requirement |
| FN-9 (2-2) | merge | S7 · 10:22 | a body owes its postconditions at its exits; a supplied declaration has none |
| FN-9 (22-22) | merge | S7 · 10:31 | an obligation's occurrence is its place and clause, in REL-6's payload |
| FN-9 (23-25) | merge | S7 · 10:32 | which exits an unrouted and a routed postcondition are owed at |
| FN-9 (34-37) | merge | S7 · 10:34 | a postcondition is derived once at each selected exit; the first not derived, by clause in written order and then exit in source order (REL-3's postcondition row), is REL-6's rejection |
| INV-1 (3-4) | merge | S7 · 10:52 | a header invariant is owed at each input of the header |
| INV-1 (62-68) | merge | S7 · 10:70 | an invariant not derived at an input rejects there |
| INV-1 (70-72) | merge | S7 · 10:72 | a local target is owed at its point |
| INV-1 (86-86) | merge | S7 · 10:76 | an unproved invariant rejects under REL-6; a malformed one under REL-5 |
| - | new | S7 · 10:84 | instances owed, with chapter 10's one rejection for an instance not derived |
| DIAG-1 (285-290) | merge | S7 · 10:87 | a call requirement not derived: stage semantic, at the call, payload the instance, the requirement, the goal and its disposition, an argument's pre-transfer value having no source spelling and so described (DIAG-1); REL-6 states the site, the stage and the disposition |
| DIAG-1 (301-306) | merge | S7 · 10:90 | a postcondition not derived at a selected exit: stage semantic, at the exit REL-3's postcondition row names, the first by clause and then exit, payload the instance, the occurrence and route, the goal and its disposition, as REL-6 states; no exit selected is REL-5 condition 7 |
| DIAG-1 (307-307) | merge | S7 · 10:91 | invariant and certificate rejections are judged in the semantic stage, as REL-6 states for an invariant not derived |
| RANGE-3 (12-12) | merge | S8 · 11:23 | the rejection of an owed instance not derived |

### STATE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| FN-8 (37-40) | merge | S7 · 10:18 | a contradictory entry state makes an instance uninhabited: a meaning of the state |
| ENT-2 | merge | S8 · 11:3 | the ProofContext becomes the state; its parts (d) (e) (f) (h) to (k) and its identity rules follow from it (#352 section 6) |
| - | new | S8 · 11:25 | the state definition |

### STATE-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| RANGE-1 (14-14) | merge | S7 · 10:46 | a payload binder's referent in a goal is a value of the state |
| ENT-3.S5 | merge | S8 · 11:7 | a copy is the same value, one read of one version along one path; a conversion's equality is a result fact of its operation table row (OP-17) |
| - | new | S8 · 11:33 | versions: each root holds a version, a write gives its root a new version defined by cases and removes nothing (the owner's answer to #464 question write-versions); values equal without proof; absorbs #309 and #216 |

### STATE-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S8 · 11:34 | a reference parameter's referent is known at entry only on the paths its effect row and relations name (SKELETON.md, the C2 interface) |

### STATE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SCOPE-2 (5-7) | merge | S8 · 01:4 | restates the sources of facts: a runtime value enters the state only as a symbolic value, and only the listed sources give facts |
| FN-8 (32-34) | merge | S7 · 10:15 | requirements hold at the function's entry: a fact source of chapter 11 |
| INV-1 (73-77) | merge | S7 · 10:73 | a proved invariant's conclusion is a fact source, and a join keeps it as it keeps every fact about values |
| ENT-3 | merge | S8 · 11:4 | the fact state's sources become the sources of facts on values; each sub-id has its own row (#352 section 6) |
| ENT-3.S1 | merge | S8 · 11:5 | branch facts: the edge a branch takes publishes its condition |
| ENT-3.S4 | merge | S8 · 11:6 | requires facts at a function's entry |
| ENT-3.S6 | merge | S8 · 11:8 | length facts: measures of a value |
| ENT-3.S9 | merge | S8 · 11:9 | element ranges of a constant array |
| ENT-3.S11 | merge | S8 · 11:10 | structural facts of a counted range |
| ENT-3.S12 | merge | S8 · 11:11 | a callee's postcondition at its normal result |
| ENT-3.S13 | merge | S8 · 11:12 | call datums follow from the values a call reads and writes |
| ENT-3.S15 | merge | S8 · 11:13 | a variant refinement at a match arm |
| ENT-3.S16 | merge | S8 · 11:14 | a proved invariant's conclusion |
| ENT-3.S17 | merge | S8 · 11:15 | integer selection facts |
| - | new | S8 · 11:26 | the sources of facts: each publishes facts about values at one instruction or edge |
| DIAG-1 (313-313) | merge | S8 · 11:30 | no written invariant conclusion enters the state before its judgment succeeds, and no later invariant gives evidence to an earlier one |

### STATE-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S8 · 11:35 | joins: the owner's join rule of #450 (derivation-ceiling DESIGN.md, Version 2): bounds by state, transition, interval and arm forms, no split; absorbs #226; #787 leaves an input out by the basis (DER-3), takes arm forms from facts the fork lacks, reads another join's bound without following it and reads type ranges, and carries a state form by its margin (#783 carry-rule option 1, #787 equal-bound option 1, #787 kept-own-values option 1, #787 far-kept-form option 1); #1754 bounds the integers in an enum's payload under the variant that has it (#1654 payload-bounds-at-joins option 1), and those in a struct's fields and by values at the fork that no join made (#1754 bounds-scope option 1), and by each other (#1754 field-relations), and the measures in a payload and the integers in a `Box` in the same forms (#1754 lengths-and-boxes), the first 512 integers and measures of each joined value's type (#1754 parts-ceiling) |

### STATE-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| INV-1 (38-61) | merge | S7 · 10:69 | the header batch, its base and next-header induction are chapter 11's joins and loop headers |
| INV-1 (78-83) | merge | S7 · 10:74 | the counted loop's exhaustion: the binder's facts at the header and on the edge that leaves it |
| DIAG-1 (309-310) | merge | S8 · 11:29 | the order of one invariant's judgments: its name and formation (REL-5), then the base batch, each backedge batch and the exhaustion export at the loop header, an instance not derived being REL-6's rejection; stage semantic |
| DIAG-2 (24-24) | merge | S8 · 11:32 | when a proved header invariant enters the state: after its base batch |
| - | new | S8 · 11:36 | loop headers: by STATE-3's cases over each place written on a path to a next-header input, judged with no fact and any subscript value, a header version is a value of its own along a path that may be at or below such a place, composed from its parts along a path above one, and the read on entering the loop elsewhere; the counted binder; the header invariants' batch |

### DER-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| INV-1 (7-7) | merge | S7 · 10:55 | normalizing a comparison is the derivation's |
| ENT-1 | merge | S8 · 11:2 | the one derivation is the closed, deterministic, terminating system |
| ENT-4 | merge | S8 · 11:16 | the three conclusions stay, given by the one derivation; the difference closure leaves the specification as a shortcut |
| ENT-4.OT | merge | S8 · 11:17 | origin transport: two expressions with one origin are one value, which the one derivation reads |
| RANGE-3 (2-10) | renumber | S8 · 11:21 | the one derivation, renamed from the range derivation |

### DER-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| RANGE-3 (11-11) | merge | S8 · 11:22 | its bounds, among the ceilings |
| - | new | S8 · 11:27 | the two structural ceilings of a problem, 4096 atoms and 256 instances of one fact, and no ceiling N (#450, research/investigations/derivation-ceiling/DESIGN.md, Version 2); the outcome over a ceiling by the obligation's class |

### DER-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S8 · 11:37 | the redundancy basis: the state's facts and type ranges by the theory step alone, a combination by its members and a relation a fact with no condition states, which OP-5 and PRF-1 read (#450 redundancy-basis, #464 certificate-redundancy-basis, #1956 known-parts-of-a-combination option 1) |

### CALL-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| TYPE-11 (14-14) | merge | S7 · 10:5 | when a component's postconditions are available is publication, chapter 11 |
| FN-9 (38-50) | merge | S7 · 10:35 | component induction, the call's establishment and publication of postconditions are chapter 11's |
| CALL-6 | keep | S8 · 11:18 | The caller still receives a postcondition on normal continuation, after joining a bound spawn. |
| DIAG-2 (22-23) | merge | S8 · 11:31 | the induction hypotheses within one recursive component of the call graph, by induction on the order of returns |

### PRF-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| INV-1 (6-6) | merge | S7 · 10:54 | the comparison a certificate premise admits is chapter 11's |
| INV-1 (9-9) | merge | S7 · 10:57 | a certificate premise adds one inequality |
| INV-1 (36-36) | merge | S7 · 10:67 | a header invariant has no certificate of its own |
| PRF-1 | keep | S8 · 11:19 | three step forms, each derived in the entering state and then added to the target's problem; products fold by value (STATE-3); the sum S, DIRECT, a named earlier invariant and a decimal multiplicity leave; redundancy by the basis (DER-3), disposition redundant (DIAG-1), whose repair deletes the steps (DIAG-3); its text states the multiplicity lookup as its own condition: stage resolution, at the step |
| DIAG-1 (311-312) | merge | S8 · 11:28 | the certificate's rejection precedence; stage semantic; Rejection: [PRF-1] at the failed condition's site (the smallest source node), payload condition, goal, disposition, residual, with the conditions in the order of line 311 |

### PRF-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| RANGE-4 | renumber | S8 · 11:24 | range fact instances in a certificate |

### INV-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S8 · 11:38 | the finite set of invariants a type carries through its owned parts, a container's elements as a range fact (#147; #464 invariant-positions), and the limit on the paths one invariant is carried on, with its rejection (#1105, #1104) |

### PAR-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| ERR-4 (5-6) | merge | S9 · 01:10 | a permission is the implementation's over the accepted sequential program: its absence never rejects, and an overlapping lowering proves every premise before emission |
| PAR-1 | keep | S9 · 12:2 | the judgment for two members of one strand, by accesses and by accumulating pairs (PAR-4), the overlapped members becoming strands of their own (WAIT-2); the decision-cell-free boundary of SHARE-3 becomes a reach of the shared-access property one-word cell, and a type that holds a shared handle one with an owned part whose cell is shared handle |
| DIAG-1 (315-315) | merge | S9 · 12:21 | a failed permission selects sequential lowering or an explicit unsupported target lowering, never a source rejection, which PAR-1 states: an obligation not proved grants no permission and changes no verdict |

### PAR-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PAR-2 (1-3) | keep | S9 · 12:3 | permission by accesses and by values replaces its list of written forms: any two distinct iterations are PAR-1 members; the scalar accumulator becomes a cell that members accumulate (PAR-4) |
| PAR-2 (5-54) | keep | S9 · 12:5 | the indexed families, the affine element, range reference and certified element families and their written forms become the one pairwise obligation of PAR-1 over two iterations; the decision-cell-free boundary becomes PAR-1's reach of a one-word cell; the body's Goals, discharged with no fact another iteration establishes, become each iteration's obligations, derived with none; the condition on a place that holds a shared handle is PAR-1's |
| PAR-2 (57-67) | keep | S9 · 12:7 | the recombination argument becomes PAR-4's; the endpoints evaluated once, the unobservable schedule, the stop of one iteration and nested loops stay |

### PAR-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| RANGE-5 | renumber | S9 · 12:19 | an apart certificate makes PAR-1's pairwise access condition over any two distinct iterations required; one without steps is never redundant |

### PAR-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S9 · 12:20 | accumulation by values: the written value is the cell's previous value through a row with an accumulation identity, or one mark |

### HOST-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| HOST-1 | keep | S9 · 12:8 | the ordering of host effects; the host module text that cites it moves to appendix B and keeps citing it |

### WAIT-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| WAIT-3 | keep | S9 · 12:9 | a join is a wait (WAIT-2) that the end of an execution (EXEC-8) leaves uncompleted, which is no abort (EFF-4) |

### SHARE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SHARE-1 (1-4) | keep | S9 · 12:10 | shared objects: the read-only share and its authority stay; creation and share are EXEC-2's; map_new (line 3) makes an ordinary map that can be a field of the state, as in PRE-1; which prelude functions are the creations, the shares and the read-only share, and the map-making function, are stated in PRE-1 (appendix A) |
| SHARE-1 (6-10) | keep | S9 · 12:12 | linear states and frozen objects over one definition of a type's parts; the state is any value placed by TYPE-12; the frozen condition becomes a reach of the shared-access property |

### SHARE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SHARE-2 | keep | S9 · 12:17 | each target's binding is a whole state, and at most one target's state may change more than once (#111, PR 523, #1823); entry and key-set targets, two-handle aliasing and held requirements leave; the map entry and key-set reference forms become part of OP-4 and PRE-1, and the key-set length fact part of STATE-2, which S5, S11 and S8 split off; PRE-1's part, the entry a map's subscript selects and the entries a key set's reference names, is stated in appendix A |

### SHARE-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SHARE-3 | keep | S9 · 12:18 | decision cells are one-word cells that a block reads and claims at their own points, and no guard reaches one (SHARE-2); a cancellation's `fired` is a field of a shared object's state (appendix B) that settles once (TYPE-12), so a guard reads it beside another object's state at the statement's one point (SHARE-2) |

### DIAG-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| DIAG-1 (1-17) | keep | S10 · 13:2 | the location encodings, now with the designators a Rejection line names, and the payload fields every rule shares, a residual naming also what a join left unbounded past the first 512 (#1754 parts-ceiling) |
| DIAG-1 (130-130) | keep | S10 · 13:7 | the non-language failures |
| DIAG-1 (178-178) | keep | S10 · 13:12 | the forms of a source and of a prelude origin are the origins field; its last sentence restates TYPE-6's visibility of prelude declarations |
| DIAG-1 (184-184) | keep | S10 · 13:13 | an inventory rejection is at the declaration and carries no expected terminals: the declaration designator and the expected-terminals field |
| DIAG-1 (226-226) | keep | S10 · 13:15 | a resolution rejection is at the use and carries no expected terminals: the use designator and the expected-terminals field |
| DIAG-1 (253-258) | keep | S10 · 13:17 | a non-language failure establishes no source violation; the premise-node designator replaces the default location; only the early stages reject at the bytes |
| DIAG-1 (316-316) | keep | S10 · 13:19 | an unavailable judgment or inconsistent derivation is a non-language failure |
| DIAG-1 (323-324) | keep | S10 · 13:21 | the determinism of every rejection |

### DIAG-4

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| DIAG-1 (26-27) | merge | S10 · 13:3 | segment judgment's three named steps, each scanning a segment whole and gated on the earlier steps for that segment, the segment's rejection coming from the first step that rejects; graph formation judges each graph record it reads by stages 2 to 4 alone before its own judgments, and the segments of one graph record are reported together |
| DIAG-1 (29-31) | merge | S10 · 13:4 | segments judged independently and their rejections reported together, or a non-language failure alone |
| DIAG-1 (33-35) | merge | S10 · 13:5 | the complete derivation, the canonical rendering and the later stages each admitted by the success of the earlier; the start production the complete derivation keeps is GRAM-2's (see its row for line 28) |
| DIAG-1 (37-37) | merge | S10 · 13:6 | precedence at one node by first definition, now the new document's order: some rejections at one node cite another rule than today, which T8 records in the ledger and C12 compares |
| DIAG-1 (134-134) | merge | S10 · 13:8 | the stages from contract presence to interface correspondence by name; each rule states the stage that judges it: PROG-4 in declaration placement, MOD-12, MOD-6 and MOD-7 in module forms, MOD-3 and MOD-4 in inventory, MOD-5 in resolution, MOD-14 in signature closure and MOD-15 in interface correspondence, with REL-5's contract presence |
| DIAG-1 (137-138) | merge | S10 · 13:9 | no poison declaration or partial resolution; an earlier stage outranks a later one whatever the source positions |
| DIAG-1 (150-153) | merge | S10 · 13:10 | the event key and how it compares |
| DIAG-1 (156-156) | merge | S10 · 13:11 | what never takes part in selection |
| DIAG-1 (225-225) | merge | S10 · 13:14 | across use events the rejection at the least event key is reported, as across declaration events |
| DIAG-1 (250-252) | merge | S10 · 13:16 | the semantic stage after resolution and before the target stage; no guessed rejection of a parent |
| DIAG-1 (259-268) | merge | S10 · 13:18 | precedence at one node (see the row for line 37), the stable order at distinct nodes, failure-atomic publication |
| - | new | S10 · 13:31 | the order across rules: named stages, each rule stating its own stage, selection within a stage, precedence at one node, atomic publication |

### DIAG-5

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| DIAG-1 (317-322) | merge | S10 · 13:20 | the properties of a repair, unchanged |
| - | new | S10 · 13:32 | the properties every repair has |

### DIAG-3

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| - | new | S10 · 13:30 | the toolchain request that deletes every form whose rejection has disposition redundant (DIAG-1): OP-5's redundant tests, PRF-1's redundant certificates, EFF-1's covered and EFF-2's unexhibited effect row entries, whose rows say what each rule owes it; it lists OP-5's decided tests and leaves them, and lists each statement a deletion leaves unreachable (FN-11) |

### BUILD-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROG-1 (3-3) | merge | S2 · 05:3 | what build and link supply; its clause on implementation language and linkage restates SCOPE-1 and is cited |
| PROG-2 (2-7) | merge | S2 · 05:5 | records, logical paths, their failures, order and identity |
| MOD-2 (3-3) | merge | S2 · 05:13 | input-envelope failures of module directories |
| MOD-11 (9-9) | merge | S2 · 05:31 | input-envelope failures of package locations |
| - | new | S2 · 13:29 | the input envelope and what the build supplies and selects |

### DIAG-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| PROV-6 (42-42) | merge | S4 · 07:33 | what the checked program retains |
| FN-8 (35-35) | merge | S7 · 10:16 | a requirement adds no prologue, and its proved facts may reach the backend |
| FN-8 (41-41) | merge | S7 · 10:19 | an uninhabited instance lowers to an unreachable stub |
| FN-9 (60-61) | merge | S7 · 10:36 | proofs extend the one derivation record and add no runtime operation |
| DIAG-2 (1-21) | keep | S10 · 13:22 | the checked program is the analysis phase of the one IR with its proof record; the terminal-root identity, a carried invariant's among them, and one obligation for each postcondition whatever exits it has; no runtime check; what may reach the backend |
| DIAG-2 (25-30) | keep | S10 · 13:23 | one walk, no second route, no masked re-run |
| DIAG-2 (56-56) | keep | S10 · 13:24 | each operation the checked program represents, a derived one included, is a checked operation with its facts, not a source desugaring or an optimizer reconstruction |
| DIAG-2 (59-64) | keep | S10 · 13:25 | the checked program is private; no runtime proof-failure report |

### STOR-6

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| STOR-6 (1-13) | keep | S10 · 13:26 | the target-stage layout calculation and its stop, with no type named |
| STOR-6 (14-18) | keep | S10 · 13:27 | in words that read the Storage column (TYPE-12) and name no type: the target qualification of each allocation a construction or growth makes, the elements against their language ceilings (OP-9) and the padded descriptor against the runtime-allocation maximum, a descriptor with a runtime count of words counted by its fixed words; the lowered allocation size, computed with checked arithmetic and compared with that maximum before any allocator call, a size over it being heap exhaustion (STOR-8), which chapter 8's OP-13 leaves out as its allocation is total; the further checks and sizes of storage that keeps its elements in pages; and the successful-allocation invariant, per allocation |
| STOR-6 (19-28) | keep | S10 · 13:28 | allocator byte counts, the address-computation obligation and its discharge, frames |

### PRE-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SHARE-1 (12-21) | merge | S11 · 12:14 | the map and its function semantics, the positions and scan extents stated as inputs (EXEC-7) |
| SHARE-1 (23-28) | merge | S11 · 12:16 | a map's entries and the key set's function semantics; the key set byte reports stated as an input (EXEC-7) |
| PRE-1 | keep | S11 · A:2 | its two sentences on the definition the build supplies, which must satisfy the declared boundary under one callable ABI, become a citation of SCOPE-3, whose second line states what a definition the build supplies implements; the discharge of its requirement templates and the absence of a body to verify cite REL-6 (from FN-8 lines 29-31 and FN-9 line 2), and the instantiation of its postconditions, range postconditions included, cites CALL-6 (from FN-9 lines 38-50 and the retired RANGE-2). map_new replaces shared_map_new in the records and preorder and returns the map itself. aliases, projections and arguments keep the selecting sets and their invalidations, including release and scope exit |

### PRE-2

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| SHARE-1 (22-22) | merge | S11 · 12:15 | the sentence on `release_map_reserve`, stated in std::process |
| PRE-2 (1-7) | keep | S11 · B:2 | the graph rows of the six host modules; line 9's row is in 09.tsv, but its first sentence, that a host module has no implementation record and its interface record is exactly the text appendix B gives, is appendix B's own form |
| PRE-2 (11-12) | keep | S11 · B:3 | host handles and opaque structs with fields go to TYPE-12's opaque-struct row (S3) |
| PRE-2 (14-24) | keep | S11 · B:4 | rewritten as host calls of HOST-2 in the parts of std::time, std::io and std::process, but for the paragraph on the cancellation handles: std::time gives the eight functions on them bodies, which are what they mean, and a call of one is no host call (HOST-3) |
| PRE-2 (25-31) | keep | S11 · B:5 | the table of self-changing host handles becomes each module's Changes by itself cells of TYPE-12; its guard sentence goes to TYPE-12 (S3) |
| PRE-2 (32-542) | keep | S11 · B:6 | each paragraph moves to the part of the module whose declarations it states, rewritten as host calls of HOST-2; the records stay as they are but for the differences README.md lists, `cancel_fire`'s row `reads(source)` among them, and the eight cancellation functions std::time's record declares have bodies there and are no host functions |

### EX-1

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| EX-1 | keep | S11 · C:2 | The example still supplies a complete canonical program. |

### Retired

| Previous rule and part | Change | Study | Behavior and grounds |
| --- | --- | --- | --- |
| CALL-1 | retire | S8 · retired:2 | follows from the state (#352 section 6) |
| CALL-2 | retire | S8 · retired:3 | follows from the state (#352 section 6) |
| CALL-3 | retire | S8 · retired:4 | follows from the state (#352 section 6) |
| CALL-5 | retire | S8 · retired:5 | follows from the state (#352 section 6) |
| MSR-2 | retire | S8 · retired:6 | follows from the state (#352 section 6) |
| ENT-5 (1-54) | retire | S8 · retired:7 | support, kills and transport follow from the state (#352 section 6) |
| ENT-5 (57-164) | retire | S8 · retired:8 | support, kills and transport follow from the state (#352 section 6) |
| ENT-6 (1-12) | retire | S8 · retired:9 | AUTO leaves the specification as a compiler shortcut that may not change a verdict |
| ENT-6 (14-15) | retire | S8 · retired:10 | AUTO leaves the specification as a compiler shortcut that may not change a verdict |
| ENT-6 (20-78) | retire | S8 · retired:11 | AUTO leaves the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (1-12) | retire | S8 · retired:12 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (14-15) | retire | S8 · retired:13 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (17-41) | retire | S8 · retired:14 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (43-45) | retire | S8 · retired:15 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (51-60) | retire | S8 · retired:16 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (62-62) | retire | S8 · retired:17 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| MSR-4 (64-73) | retire | S8 · retired:18 | its seven steps leave the specification as a compiler shortcut that may not change a verdict |
| RANGE-2 | retire | S8 · retired:19 | no function takes part or not, and no shape of obligation is handed over |
| HOLD-1 | retire | S7 · retired:20 | held contracts leave the core (the owner's answer held-contracts in #352) |
| SNAP-1 | retire | S11 · retired:21 | snapshot export leaves the core and the appendix; its form as an ordinary host function is research item R1 (the owner's words in #352) |
| SNAP-2 | retire | S11 · retired:22 | snapshot export leaves the core and the appendix; its form as an ordinary host function is research item R1 (the owner's words in #352) |
| SNAP-3 | retire | S11 · retired:23 | snapshot export leaves the core and the appendix; its form as an ordinary host function is research item R1 (the owner's words in #352) |
| DIAG-2 (31-54) | retire | S8 · retired:24 | the derivation-record kinds of the old checker (OperationFact, RequirementAffineImage, the Postcondition and ResultTransport records, the delivery join); the one derivation and its proof record (DER-1) replace them, delivery leaves with ENT-5, and their atomic commit is DIAG-2's general atomicity |
| GRAM-2 (24-24) | retire | S2 · retired:25 | held_clause leaves with HOLD-1 (held-contracts in #352) |
| GIVE-1 (14-22) | retire | S2 · retired:26 | the carrier part retires; the move it describes is a change of the state table |
| ERR-2 (10-11) | retire | S6 · retired:27 | restates GRAM-6 and GRAM-12: a match on a Boolean is refused there, and a conditional is the one spelling of a Boolean choice |
| EFF-5 (15-15) | retire | S6 · retired:28 | restates FN-1: a caller, a recursive one included, reads only the callee's boundary |
| WAIT-2 (6-6) | retire | S1 · retired:29 | the snapshot inputs leave with snapshot export (the owner's words in #352) |
| FN-8 (13-18) | retire | S8 · retired:30 | the goal's identity, origin equivalence and the exact L0 projection give way to relations over values (STATE-1) and the one derivation; no projection remains |
| FN-8 (22-28) | retire | S8 · retired:31 | an argument's goal identity follows from values (STATE-1) |
| FN-9 (18-18) | retire | S8 · retired:32 | the L0 relation template gives way to the relation as written |
| FN-9 (21-21) | retire | S8 · retired:33 | the template's identity follows from values (STATE-1) |
| FN-9 (26-27) | retire | S8 · retired:34 | a returned value, a computed one or a call's, is a value (STATE-1) |
| FN-9 (30-33) | retire | S8 · retired:35 | entry data and entry-image stability follow from values (STATE-1) |
| FN-9 (51-59) | retire | S8 · retired:36 | destinations, receiver routes and the scratch batch follow from values: a postcondition is a fact on the call's result wherever it goes (STATE-1) |
| CALL-4 (11-14) | retire | S8 · retired:37 | destinations and placements follow from values (STATE-1) |
| INV-1 (20-20) | retire | S8 · retired:38 | support and image lifetime follow from values (STATE-1) |
| INV-1 (24-24) | retire | S8 · retired:39 | optional transport instances follow from values (STATE-1) |
| MSR-3 (21-72) | retire | S8 · retired:40 | call, entry and placement datums and the placement table follow from values (STATE-1) |
| FN-1 (19-19) | retire | S7 · retired:41 | a postcondition asks no stricter result or return shape: it reads any read rooted at a result binder (REL-3), and a returned value is a value (STATE-1) |
| PRE-2 (8-8) | retire | S11 · retired:42 | the graph row of pkg::snapshot: snapshot export leaves the core and the appendix (the owner's words in #352) |
| PRE-2 (543-602) | retire | S11 · retired:43 | the std::snapshot record: snapshot export leaves the core and the appendix; its form as an ordinary host function is research item R1 (the owner's words in #352) |
