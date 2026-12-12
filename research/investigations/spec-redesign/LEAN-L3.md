# Chapter 6 proof boundaries

Part L3 of the draft model has two consumers of type walks. The property
table computes a property of an instance. The declaration check also has
to identify the fields of a particular cycle. The two need different
information. This investigation asks what information each proof needs,
including the premise part L4 takes from the table.

## Comparison

Use the same fields, substitutions and rows in `proof/Whitefoot/` on both
sides. Compare the declaration summaries in `Summaries.lean` and the walk
in `Declarations.lean` with collecting distinct instantiated types, following
the indicated step relation until no type is new. In the probe a collection
that stops with work left gives no answer. Only a closed collection can
supply a bound to the path walk. The sample limit tests the probe itself.
A decision procedure needs a termination proof, including what it does on
a program with an invalid instantiation cycle.

Reject a representation if two inputs it identifies require different
answers. Reject a walk if it loses a field on the returning path, misses a
cycle below the starting type, reports a cycle under a fixed layout pair,
or fails to return the pair of a finite expansion. The following predictions
come from the draft in `spec/next/kernel-spec.md`.

* TYPE-2 condition 4 and OP-9 require a return through every field in
  `cycleInventory` in `proof/Fixtures/TypesTesting.lean`. The last declaration
  stores its parameter. Each preceding declaration stores two nested
  applications of the next. If the last takes one step to the parameter,
  each preceding one takes one plus twice the following count. Starting
  at D5 takes 63 steps to the parameter, plus Root's first field. In the
  acyclic `chainDecls`, D1 takes 1023 steps to the byte, whose pair is (1,1).
* A declaration storing its own instance at a closed argument is legal
  under FN-6. TYPE-2 still rejects a field of that instance whose layout
  requires itself. An enclosing type need never occur on the cycle.
* CONST-1 and TYPE-12 require the release of a field of constant capacity
  `n - 1` with a boxed element to do no work at 1 and work at 2. The
  zero flags of the two arguments coincide. The trial compares the same
  element and declaration at both arguments.
* FN-6 requires a closed type argument to be free of const parameters
  even inside operations and nested type arguments. A literal at the
  same position is closed. A caller's unchanged parameter is separately
  admitted at its own position.

## Domains to distinguish

Test the statements in `Chapter6Statements.lean` on the records they
quantify over. A run is a referent with no layout (TYPE-8). Two declarations
of one name need not give the same modifier, and two header parameters
of one spelling need not have the same type (TYPE-6). A bound on an
unapplied type can ask for a summary absent from the inventory (FN-2).
These are tests of statement domains. They do not assert that the source
checker accepts such records.

For FN-6 compare the written edges with the successors part L13 actually
visits. Include a raw view with a supplied call and no statement, and the
ordinary written growing call with a selector that always returns no
diagnostic. A growing finite prefix tests the edge correspondence only.
Infinitude needs a proof for all iterations. Check MOD-8 separately by
keeping the caller's scope view fixed while changing a foreign body.

For TYPE-12 and REF-4 use lengths [2,0,3] and [1,1,3]. They have the same
segment count and element total, and different first two extents. A
descriptor with only the counts cannot recover the extents. A representation
must give the first list an empty middle extent, three segments, five
elements in `all`, and no fourth segment. OP-13 fixes these answers.
