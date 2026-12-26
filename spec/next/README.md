# The redesigned specification, in draft

This directory drafts the redesigned kernel specification beside the active one,
`spec/kernel-spec.md` followed by `spec/kernel-appendix.md`, which stays empty
until the switch. It has no authority: the compiler, the conformance cases and
the Lean model `proof/WhitefootProof/` follow the active specification until
one merge, the switch, moves `kernel-spec.md` and `kernel-appendix.md` from
here to `spec/` over the two files there, writes the ledger's overlay into the
manifest, and deletes the rest of this directory and of
`tests/conformance/next/`. The same merge
names `spec/kernel-appendix.md` beside `spec/kernel-spec.md` in the scope of
group T of `docs/review-checklist.md`, so a change to the appendix alone is
reviewed as one to the core is. A change here needs no `spec/log.md` entry;
the switch's entry records every rule's change, read from the rule map and the
ledger below. The plan behind this layout, the checker's blocks and the Lean
partition are in `research/investigations/spec-redesign/SKELETON.md`. The Lean
model of this draft, `proof/Whitefoot/`, follows it, and `proof.yml` checks that
model on every change here.

`make static` runs `.github/check-spec-next.py` on this directory and on the
ledger. This file defines the formats that check holds.

## Files and who edits them

| Path | Holds | Edited by |
| --- | --- | --- |
| `kernel-spec.md` | the core: title `# Kernel Specification` and chapters 1 to 13 | each chapter by its S item |
| `kernel-appendix.md` | title `# Kernel Specification Appendices` and appendices A, B and C | S11 |
| `rules/01.tsv` to `rules/13.tsv`, `rules/A.tsv`, `rules/B.tsv`, `rules/C.tsv` | the rule map rows of one chapter or appendix | that chapter's S item |
| `rules/retired.tsv` | the rule map rows of retired rules | the S item each row names |
| `tests/conformance/next/ledger/t1.jsonl` to `t8.jsonl` | the verdict ledger of one T item | that T item |
| `tests/conformance/next/ready/*.jsonl` | the ready lines, one file per ledger file: the cases whose target the draft front end does not reach yet | the work that adds or answers the case |
| `tests/conformance/next/cases/` | sources of cases new to the redesigned language | the T items |
| `tests/conformance/next/annotations.jsonl` | the coverage annotations written for the draft | the work that gives a rule its evidence |
| `proof/Whitefoot/coverage.txt` | one entry for each rule of the two files and for each of the two table blocks below | the S item that adds the rule or the table's first row, then the L item that models it |

The headings of both files are fixed: the check requires exactly the chapter
and appendix headings, in order, that the skeleton set. A chapter or appendix
may add `###` headings of its own.

## Rule blocks

A rule's block is cut as the Lean coverage check cuts it (`parseSpec` in
`proof/Coverage.lean`), in the active specification and in the draft alike. A
block starts at a line that opens a bracketed rule id, a sub-id such as
`[ENT-3.S7]` or `[ENT-4.OT]` included, and runs to the next such line or the
next heading outside a code fence. Its counted lines leave out blank lines and
the fence lines themselves; the lines inside a fence are counted. The line that
opens the block is line 1. The active specification has 152 rules and 13
sub-ids, each with its own block.

## The Lean model's coverage list

Every block of the two files has exactly one entry in
`proof/Whitefoot/coverage.txt`, which `lake exe coverage` checks on every
change here (`proof.yml`). The blocks are the rules, cut as above, and two
blocks of table rows: `TABLE.construct`, the data rows of the table under
`### Construct table`, and `TABLE.operation`, those of the table under
`### Operation table`. A data row belongs to its table's block and to no rule's,
and a table's header and separator rows belong to no block.

A line under a heading before its first rule belongs to no rule, so it forms a
lead block, `LEAD.<slug>`, the slug being the heading's text in lowercase with
each run of characters other than letters and digits one hyphen:
`LEAD.b-host-module-interfaces` holds appendix B's row of the type property
table. A lead block leaves out the sentence that opens a chapter or an
appendix by saying what it owns, and a table's header and separator rows. Two
headings whose slugs are equal would make two blocks of one name, which the
check refuses, so a heading with lines before its first rule has a title no
other such heading has.

A change that adds a rule, or a lead block, adds `rule ID` in the same change,
and every counted line of the block, a table's data rows included, is marked
in the model or listed outside with its reason: a line or a row added to a
block needs its mark or its listing in the same change. The check refuses a
block left out as a whole or put off. The list's own header gives the entries'
forms and the grounds a line may be outside on.

## The fixed rule form

A rule's first sentence names its subject and states its condition as a total,
positive rule. The last counted line of its block is its one rejection:

```
[FAM-N] Subject, with the condition as a positive, total sentence.
...body...
Rejection: [FAM-N] at <location>, payload <fields>.
```

or, for a rule that rejects nothing, `Rejection: none.` A rule owns at most one
rejection, so the line names the rule's own id. Its location and payload use
the designators and fields that DIAG-1 defines, and a rule that rejects states
in its text the stage that judges it (DIAG-4). Outside the three tables and
the grammar, a rule's text names no construct, type or host declaration.

The check holds that naming condition for constructs and types. Its
vocabulary is read from the tables: each backticked span of a construct row's
first cell after its form key is a construct, and each backticked span in the
first column of the type property table is a type. A backticked span equal to
one of them in a rule block of `kernel-spec.md` is an error, except inside a
code fence and in the rows of a table whose first header cell is `Construct`,
`Access`, `Type form` or `Operation` or begins with `Production`, or of the type
property table's table of values (below), whose meanings name the types a value
selects; the grammar counts such a production- or token-keyed table as its own
data.
Within chapter 6, condition 5 of the type property table (below) also holds
it for a type's name written inside a longer span or in plain prose.

## The construct table

Every construct form the grammar derives has a row of the construct table
[GRAM-13], and the check holds it. A row's form key is the first backticked
span of its first cell. The forms are read from the `wf-ebnf` fences of
`kernel-spec.md`:

- For each of `stmt`, `let_stmt`, `atom`, `psuffix` and `call`, the first `|`
  group of its right-hand side in written order, at any depth, is walked. Each
  alternative gives the nonterminal it is, or that nonterminal's own forms
  when it is one of those five; else, when it holds a nested group that is not
  optional and whose alternatives are each one nonterminal, those
  nonterminals; else the key `production: <the alternative's text>`, its
  whitespace collapsed to single spaces. When that first group is optional,
  the production itself is a form too.
- `infix_tail`, `truth_apply` and `proof_use` are forms whole.

Each form has a row whose key is that form, and each row's key is a form. A
form with several rows, which a condition such as the callee's resolution
tells apart, says in each row, after `where`, what selects it. A `|` inside a
key is written `\|` in the table.

## The type property table

TYPE-12 in chapter 6 holds the type property table and its table of values.
The property table's header is fixed:

```
| Type form | Parts | Copy | Drop | `==` | Placement | Storage | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Settles once | Shared access (shared handle; one-word cell; host handle) | Layout ceiling | Reference origin |
```

A row's Type form cell either names type forms, each in backticks with its
arguments, such as `` `Array<T, N>` ``, or names a class of types in words with
nothing in backticks, such as "an enum". A named row may name several forms
whose other cells are the same, and `Array<T, N>` and `Array<T>` are two forms.
Appendix B holds, before its rule `[PRE-2]`, a second table with the same
header, whose one row names the fieldless opaque structs of the host modules.
A Changes by itself or Settles once cell `by host table` is read from the module
tables that the section "Appendix B" below describes, which are the one
statement of each host opaque struct's `yes` or `no`.

The table of values, with the header `Column | Value | Meaning`, is in
TYPE-12's block: one row per value of a column, its `Column` a header cell of
the property table, its `Value` in backticks, and its `Meaning` the one
statement of what the value means. In a value, `N` stands for a decimal number.
Each other cell of either property table is one value of its column, or several
joined by `; `. The check reads the values from that table and holds none of
its own.

The check holds:

1. Chapter 6 has a table whose header starts with `Type form`, and every such
   table in chapter 6 or appendix B has the header above.
2. TYPE-12's block holds the table of values; each of its `Column` cells is a
   header cell of the property table, each `Value` is in backticks, and every
   column but Type form has a value. Every row of either property table has one
   cell per column, and each cell is made of values the table of values gives
   its column.
3. No type form, as written with its arguments, is in two rows of the two
   tables.
4. Each opaque struct declared in a code fence under appendix A, and each
   opaque struct with no fields declared in a code fence under appendix B, is
   named by a row: some form in a Type form cell has its name, its last path
   segment for a form such as `std::time::Clock`. A class row names none.
5. No rule block of chapter 6 writes, outside a table line or a code fence, a
   name of two or more letters starting with a capital that a form in a Type
   form cell holds, or writes in inline code the name of a form that starts
   with a small letter, such as `u64` or `unit`; such a name outside inline
   code, as in "a unit literal", is a word.

## Appendix B

Appendix B is one rule, `[PRE-2]`, with no heading of its own inside it, so
its one `Rejection:` line ends it. Its first fence holds the host modules' rows
of the standard library's graph. For each module of those rows, in their
order, it has:

- the marker line ``std::<m>`, the record `<m>/module.wfm`:``;
- the record's fence, equal byte for byte to `lib/std/<m>/module.wfm`, but for
  the order of an effect row's entries, which the active specification's text
  of the same records does not follow; the switch writes the draft's order in
  `lib/std`;
- where the module has functions with a body, one more fence that holds the
  bodies, each under the header its record declares without `public` and the
  `doc` entry; such a function is no host function;
- the module's host calls, each stated as the outcomes the host may produce and
  the histories of chapter 9's host execution events the module permits;
- a table headed `| Opaque struct | Changes by itself | Settles once |` with one
  row for each opaque struct the record declares, such as
  `` | `Name` | yes | no | ``, whose cells are that type's `yes` or `no` in the
  type property table's columns of the same names.

The check holds:

- Every graph row is a row of `lib/std/modules.wfg`, and the markers name the
  graph rows' modules, in their order.
- Each record's fence equals its `lib/std` record but for that order, so the
  compiler's own check of the library's records judges the appendix's text.
  Three more lines differ until the switch: a map is an ordinary value in the draft,
  so `release_map_reserve` takes `&ConcurrentHashMap<V>` there and
  `&Shared<ConcurrentHashMap<V>>` in `lib/std`; `CancelState` is `nocopy`
  there, so that a program makes no state of its own from one; and
  `cancel_fire` declares `reads(source)` there, the row its body exhibits, and
  `writes(source)` in `lib/std`. The script holds these three differences in
  `DRAFT_RECORD_LINES`, and the compiler forms the
  draft's records, every difference included, under the draft's rules
  (`compiler/src/library.rs`).
- Each body's header is that of a function the module's record declares, which
  has one body. The Lean model keeps a text of `std::time`'s bodies, which
  `lake exe syntax` in `proof/` compares with the appendix's; it does not run
  them yet (#1896).
- Each opaque struct of a record has exactly one row in its module's table,
  every row names one, and each of its two cells is `yes` or `no`.
- Outside the three tables and the grammar, `kernel-spec.md` names no struct,
  enum or function the records declare. The rows of the tables that the
  construct and type check above exempts, and a grammar fence (one whose info
  string begins `wf-ebnf`), are not read; a prose line or another table's row
  is read inside its backticks, and every other fence is read whole.

### What the switch changes for appendix B

- `release_map_reserve` in `lib/std/process/module.wfm` takes the draft's
  parameter, `CancelState` in `lib/std/time/module.wfm` becomes `nocopy`,
  `cancel_fire` there declares `reads(source)`, and
  `DRAFT_RECORD_LINES` in the script goes.
- The doc strings of `exit_now` and `release_map_reserve` in
  `lib/std/process/module.wfm` cite WAIT-2 and SHARE-1, whose sentences on them
  appendix B now states. The switch changes them to cite PRE-2, in
  `lib/std/process/module.wfm` and in appendix B together, so the two stay
  equal.
- The compiler's tests that read PRE-2 from the active specification,
  `the_host_modules_are_the_specification_text` and
  `the_self_changing_host_handles_are_the_specification_table` in
  `compiler/src/library.rs`, read the six markers and the per-module tables in
  place of the seven records and the table of self-changing host handles.

## What the switch changes for FN-12

FN-12 is new to the redesigned language: the compiler judges it under the
draft's rules alone, and the active specification has no such limit. The switch

- drops the compiler's condition on the draft's rules at that judgment;
- adds an entry to `docs/manual/03-types.md` with one accepted and one rejected
  example of at most 20 lines each, such as a function of six and of seven type
  parameters that calls itself once for each parameter, with that parameter
  replaced by `u8`;
- names FN-12 in the switch's `spec/log.md` entry, as a program the active rules
  accept can be rejected by it.

## The rule map

Each `rules/*.tsv` file has the header `old	part	disposition	new	item	note`,
tab separated, and one row per destination of a block of the active
specification:

| `disposition` | `old` | `part` | `new` | Reserves `new` |
| --- | --- | --- | --- | --- |
| `keep` | an active rule id or sub-id | `all` or `FIRST-LAST` | the same id | yes |
| `renumber` | an active rule id or sub-id | `all` or `FIRST-LAST` | its new id | yes |
| `merge` | an active rule id or sub-id | `all` or `FIRST-LAST` | the id of the rule that receives it | no |
| `retire` | an active rule id or sub-id | `all` or `FIRST-LAST` | `-` | no |
| `new` | `-` | `-` | the new id | yes |

`part` is `all` for a block with one destination. A block with several
destinations has one row for each, its `part` the range of counted lines, from
`FIRST` to `LAST`, that goes there. `item` is the S item that writes the row's
rule, `S1` to `S11`. `note` says what the row's text becomes. A list that
becomes cells of a table, such as a column of the type property table, leaves
its row whole: the rule keeps its judgment and its rejection and reads the
cells. A row is split into part rows only where a part's judgment moves to
another rule, by the S item that writes the receiving rule.

The check holds:

- Every block of the active specification, each sub-id's included, is covered
  by its rows: one `all` row, or part rows that together cover each of its
  counted lines exactly once and none past its end. Every `old` is an id of the
  active specification.
- `retire` rows are in `retired.tsv` and only there.
- An id is reserved by the rows of one source only: the `keep` or `renumber`
  rows of one old id, which its part rows may share, or one `new` row. A
  reserved id is no other row's `old`, so an id never changes its meaning.
- A `merge` row's `new` is an id some `keep`, `renumber` or `new` row reserves.
- Every rule defined in the two files is reserved, by a row of the file of the
  chapter or appendix that defines it.

Before the switch a bracketed reference resolves when its id is defined in the
two files or reserved in the map, so a chapter can cite a rule another chapter
has not yet written. At the switch the existing strict check of
`spec/kernel-spec.md` takes over.

### A case's rules

A manifest case's cited ids map through the rows of each cited id itself, so a
case that cites `ENT-3.S7` maps by `ENT-3.S7`'s rows, not by `ENT-3`'s. An id's
destinations are the distinct `new` values of its rows that do not retire, a
`keep` row's being the id itself:

- an id with one destination maps to it;
- an id whose rows all retire is dropped;
- an id with several destinations is ambiguous, and so is an id part of whose
  block retires while its one destination is another id, since the case may
  exercise the part that is gone; an id that retires in part and keeps itself
  maps to itself. A case that cites an ambiguous id needs a ledger entry or a
  ready line whose `rules` names the new ids the case exercises. It is never
  spread over every destination, so a case does not count as covering a part of
  a rule it does not exercise.

## The verdict ledger

The ledger records, in the redesigned language, each case whose verdict or
cited rules change, one JSON object per line:

```
{"id": ID, "target": EXPECT, "rules": [RULE...]?, "obligations": [PAIR...]?, "class": CLASS, "why": TEXT}
{"id": ID, "removed": true, "replaced_by": [ID...], "obligations": [PAIR...]?, "class": CLASS, "why": TEXT}
```

- `id` is a case of `tests/conformance/manifest.jsonl`, or, for class
  `new-case`, a case whose source is in `tests/conformance/next/cases/`. A case
  has at most one entry in all the ledger files.
- An entry has exactly one of `target` and `removed`. `target` is an EXPECT of
  the manifest's own grammar (`tests/conformance/runner.py`), the `diagnostics`
  form included, and a rejection cites a rule whose Rejection line is not
  `none`. `removed: true` deletes the case at the switch, and
  `replaced_by` lists the `new-case` entries that take its place.
- `rules`, with a `target` only, replaces the case's mapped list. An entry for
  a case that cites an ambiguous id must give it.
- `obligations` pairs an obligation of the old checker with one of the new, for
  the side-by-side comparison of SKELETON.md: `{"old": KEY, "new": KEY, "why":
  TEXT}`, where one of `old` and `new`, not both, may be `null`. A pair whose
  role is `PAR-1`, `PAR-2` or `PAR-3` is a permission or a separation
  certificate both checkers judge: its two ends are one KEY, neither `null`,
  and its `why` says how the two conclusions differ and by which rule.
- `class` is one of:

| `class` | The case's change |
| --- | --- |
| `renumbered` | only its cited rule ids change |
| `transfer-keeps-facts` | a value moved, copied or passed no longer loses its facts |
| `relation-shape-widened` | a relation shape the old rules refused is admitted |
| `derivation-stronger` | the one derivation proves what the old steps did not |
| `property-cell` | a cell of the type property table decides it |
| `now-redundant` | a test or certificate is now provable, so redundant |
| `over-ceiling` | a problem is over a ceiling of the one derivation |
| `tightened` | the language admits less, such as one shared object per atomic statement |
| `capability-retired` | a capability leaves the language, such as snapshot export |
| `run-behavior` | what the program does when run changes |
| `new-case` | a case new to the redesigned language |

- `why` says why the target is what the redesigned rules give.

An obligation's KEY is DIAG-2's terminal-root identity, each component stated
once and all five required:

```
{"module": TEXT, "fn": TEXT, "node": TEXT, "role": TEXT, "n": INT}
```

| Field | Holds |
| --- | --- |
| `module` | the module source of the function |
| `fn` | the function instance |
| `node` | the operation's or the call's NodePath, the postcondition block, the parameter or result in the function's signature for an invariant carried at its exits, the forming construct or the atomic statement for one owed there, or for a permission the pair's first statement or the counted loop |
| `role` | the operation's rule family; `requires:<callee>:<requirement NodePath>`; `ensures`; or a carried invariant's position and path, `carried-requires:<callee>:<parameter>:<path>`, `carried-ensures:parameter:<parameter>:<path>`, `carried-ensures:result:<result>:<path>`, `carried-formation:<path>` or `carried-atomic:<target>:<path>`, through the rule map |
| `n` | the conjunct, the relation ordinal, a carried invariant's declaration ordinal, or 0 for a written call requirement, numbered by the source's structure |

A carried invariant's `<path>` is `-` where the type at the position declares
it, and otherwise its steps joined by `/`: `f0` for the first field or a box's
content, `v1.0` for the first payload field of the variant whose tag is 1, and
`i` for an index step. An answer at an exit names the return or propagation
beside the KEY, never in it.

A removed entry with an empty `replaced_by` is legal exactly when its class is
`capability-retired` and the case cites at least one id whose rows all retire:
a case of a retired capability also cites the kept rules it exercises, such as
PRE-2 or SHARE-2. Any other removed entry needs a nonempty `replaced_by`, so a
case that is still a valid check of a kept rule is not deleted.

### The ready lines

The ledger holds an entry only where the draft front end reaches its target. A
target it does not reach yet is a ready line in
`tests/conformance/next/ready/`: a line of the ledger's form with one more
field, `waits`, a nonempty text naming the capability or the item the target
waits for. The switch moves the lines into the ledger's form.

The check holds:

- A case has at most one ready line, and the line is judged as an entry is. Its
  `replaced_by` may name a `new-case` line of the ledger or of the ready lines;
  an entry's may name one of the ledger only.
- Every manifest case whose mapped verdict does not stand by itself has an entry
  or a ready line: a case that cites an ambiguous id, that rejects by a rule
  whose Rejection line is `none`, or whose overlay fails the runner's
  validation. So does every source in `tests/conformance/next/cases/`.
- A case with both has two different targets. Its entry gives the verdict
  reached today, and its `obligations` pairs the obligation the two differ in,
  unless the entry rejects by a rule whose text names no semantic stage: such a
  rejection comes before any obligation exists, and the ready line's `why`
  states the difference.

The ledger test also judges each ready line with a target, and fails while the
draft's rules reach one: such a line moves into the ledger, which then holds its
target. Where the target is reached for another reason than the rule it is
about, the entry's `why` says so. A line counts as reached only where the cited
id is the target's own or maps to that one id.

### The cases without a line

A manifest case with neither an entry nor a ready line keeps its verdict. The
ledger test judges it with the entries: its target is the manifest's `expect`,
its position included, with the rejecting rule's one destination. So a draft
rule that moves the verdict of such a case fails the test until a line states
the new one.

### Entries met through the rule map

The draft front end cites active ids where active code still judges, so the
ledger test takes a rejection as at its target when the cited id maps to the
target's id. It lists and counts these entries, each with the cited id and how
many destinations that id has: the draft's own rule has not answered them yet.
The count fails nothing before the switch, which needs it to be zero. An id the
two specifications share cannot be told apart by this report.

### The overlay

No entry restates today's verdict: the manifest holds it. Laid over the
manifest the ledger gives the complete verdict table of the redesigned
language, and the switch writes it into the manifest and its annotations into
`tests/conformance/annotations.jsonl`:

- A case's line is its ready line when it has one, since that gives the verdict
  of the draft's text, and otherwise its entry.
- A case's `rules` is its line's `rules` when it has them, and otherwise its
  mapped list, with repeats removed and the first order kept. A case's `expect`
  is its line's `target`, or else the manifest's.
- A removed case leaves the manifest, and its replacements enter it.
- A coverage annotation keeps its `rule` where that id is a destination of the
  rule, and otherwise takes the rule's one destination. One whose rule has
  several destinations and no own id among them is an error until
  `tests/conformance/next/annotations.jsonl` annotates one of them. An
  annotation of a retired rule is dropped.
- `tests/conformance/next/annotations.jsonl` holds the annotations written for
  the draft, in the runner's form. A line there replaces the mapped one of the
  same rule or adds one.

`.github/check-spec-next.py --overlay FILE` writes this table, one JSON line
per case, and the Lean model reads it through `proof/Overlay.lean` alone.
`--annotations FILE` writes the annotations, one JSON line per rule, which the
table leaves out because Lean reads each of its lines as a case.

The check also counts and names the draft's rules that neither a case nor an
annotation covers. The count fails nothing before the switch, whose ordinary
validation needs it to be zero.

The check validates each line's overlaid case with the runner's own
`expectation_errors`, over the ids defined in the two files or reserved in the
map, and prints how many manifest cases have only a ready line where they need
an entry. At the switch the written-back manifest and annotations go through the
runner's ordinary validation against the then active specification, which needs
each of those lines to be reached.

The self-test of `.github/check-spec-next.py` holds one fixture for each row:

| Case | Cites | Entry | Overlay or error |
| --- | --- | --- | --- |
| unchanged | a kept rule | none | its manifest verdict, the rule as cited |
| renumbered | a merged and a kept rule | a target naming the receiver | the receiver and the kept rule |
| ambiguous split, chosen | a rule split between two destinations | a target with `rules` | exactly the chosen ids |
| ambiguous split, not chosen | the same | none | error: needs a ledger entry or a ready line |
| retired in part, merged in part | an id whose one destination is another id | a target without `rules` | error: the entry must give `rules` |
| retired in part, kept in part | an id whose one destination is itself | a target without `rules` | the id itself |
| silent rule | a rule whose Rejection line is `none` | a rejection by it, in either form, or none for a case that maps to one | error naming the rule or the case |
| sub-id | a sub-id | none | the sub-id's own destination |
| real replacement | a kept rule | removed, `replaced_by` a `new-case` entry | the case leaves, the new case enters |
| legal empty replacement | a retired and a kept rule | removed, empty `replaced_by`, `capability-retired` | the case leaves |
| wrong deletion | only kept rules | removed, empty `replaced_by` | error: needs a cited rule that retires whole |
| wrong class | a retired rule | removed, empty `replaced_by`, `tightened` | error: needs class `capability-retired` |
| waits | the ambiguous split | a ready line alone | its target, and counted as waiting |
| malformed ready line | any | a ready line without `waits` | error naming the fields |
| new source | none | none for a source of `next/cases/` | error: no line names it |
| entry and ready line, one target | any | both | error: delete the ready line |
| entry and ready line, no pair | any | an entry that accepts, or rejects in the semantic stage, beside a ready line | error: must pair the obligation |
| entry and ready line, lexical or grammar | any | an entry whose rule names no semantic stage, without a pair | the ready line's target |
| wrong obligation pair | any | a pair with both ends `null`, or a key without a field | error naming the pair or the field |

It also holds one fixture for each outcome of an annotation: kept, split with
its own id, split without it (settled by a line of the draft, and an error
otherwise), merged, replaced, added, retired, and a rule that nothing covers.
