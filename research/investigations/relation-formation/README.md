# One relation formation for the five sites

The draft specification's [REL-1](../../../spec/next/kernel-spec.md#10-relations-and-contracts)
states one relation language for `requires`, `ensures`, type invariants, loop
header and local `invariant`s, and range clauses. The active checker forms a
relation at each site by its own shape list (FN-8, FN-9, TYPE-11, INV-1,
RANGE-1, MSR-5). Item #472 builds one formation,
`compiler/src/semantic/kernel/relation`, that every site calls with an
environment of names, versions and results only, and compares it with the
active checker's formation. The active checker stays the acceptance path; the
new formation decides no verdict.

## Question

Does one formation, given only each site's environment, form every relation
the active checker forms, and form each relation alike under every site's
environment wherever that environment binds its names?

A relation the active checker forms and the new formation refuses answers no.
A relation formed differently under two sites' environments over the same
scope, other than in the versions its reads take, answers no as well: it is a
site keeping a shape list of its own.

## Method

While a compiler test records, each site of the active checker
(`compiler/src/semantic/check/relation_shadow.rs`) forms the relation it is
about to form a second time through `kernel::relation::form`, under its own
environment and under the other four sites' environments over the same scope,
and records both formations' outcomes. Nothing runs outside the compiler's
own tests.

The test
`driver::tests::relation_formation::every_relation_the_active_checker_forms_the_new_formation_forms`
checks every conformance case that writes `requires`, `ensures` or
`invariant`, at every instance the active checker reaches, and fails when

- the active checker forms a relation that the new formation refuses or stops
  at, other than the two compiler limits it names (below); or
- a relation forms otherwise under another site's environment, up to the
  versions of its reads, other than a refusal for a name or version that
  environment does not bind.

The site tests in the same file form one relation at each of the five sites,
shapes one site refuses today at the others, operation results, domain atoms
and value equality.

## Result on 2026-12-06

At commit `8635dddca`, the test passed
([run 47663591880](https://github.com/Ming-Research/Whitefoot/actions/runs/47663591880)).
341,492 relations were formed by both formations, no relation formed
otherwise under another site's environment, and exactly the three expected
limits stopped.

The lists below come from side commit `98cd8b322`, which is `8635dddca` with
one final assertion that prints them
([run 47663588487](https://github.com/Ming-Research/Whitefoot/actions/runs/47663588487)).
Each line gives the case, the site, the active checker's outcome (a rule id
for a refusal), the new formation's outcome, and the relation.

### Active checker refused, new formation formed: 30

```
ent5-neg-grow-page-reference-supported-fact.wf	LocalInvariant	old Refused("REF-2")	new formed	invariant stale: page^.len == 1_u64;
ent5-neg-grow-reference-supported-fact.wf	LocalInvariant	old Refused("REF-2")	new formed	invariant stale: selected^.len == 1_u64;
fn8-neg-element-offset-in-clause-place.wf	Requires	old Refused("FN-8")	new formed	k < table^[idx^[0_u64]].len
fn8-neg-writable-field-below-subscript-requirement	Requires	old Refused("FN-8")	new formed	entries^[i].head <= n
fn9-neg-affine-composite-unit-coefficient.wf	Ensures	old Refused("FN-9")	new formed	after <= base +(1_u64 + 0_u64) * limit
fn9-neg-affine-parameter-coefficient.wf	Ensures	old Refused("FN-9")	new formed	after <= base + 2_u64 * limit
fn9-neg-affine-two-parameter-terms.wf	Ensures	old Refused("FN-9")	new formed	after <= base + limit + spare
fn9-neg-readonly-field-below-subscript-relation	Ensures	old Refused("FN-9")	new formed	result <= entries^[i].width
fn9-neg-scaled-result-field-relation.wf	Ensures	old Refused("FN-9")	new formed	result.stride == 4_u64 * result.width
inv1-neg-an-affine-factor-is-not-a-measure-former.wf	HeaderInvariant	old Refused("INV-1")	new formed	invariant bounded: seen <= imin(limit, limit)
inv1-neg-box-content-field-factor.wf	LocalInvariant	old Refused("INV-1")	new formed	invariant bounded: 0_u32 <= made.inner.count;
inv1-neg-head-field-factor.wf	LocalInvariant	old Refused("INV-1")	new formed	invariant bounded: limits[1_u64].head <= 255_u8;
inv1-neg-len-field-factor.wf	HeaderInvariant	old Refused("INV-1")	new formed	invariant bounded: 0_u64 <= limits.len
mod5-neg-private-field-in-contract	Requires	old Refused("MOD-5")	new formed	pair.right > 0_u8
mod6-neg-private-field-in-public-contract	Requires	old Refused("MOD-6")	new formed	counter^.limit > counter^.count
range1-neg-payload-binder-written-clause.wf	HeaderInvariant range clause	old Refused("RANGE-1")	new formed	forall below(k in 0_u64..1_u64): jump_to^ < n
range1-neg-postcondition-consumed-parameter.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall same(k in 0_u64..result.inner.len): result.inner[k] == cells.inner[k]
range1-neg-three-binders.wf	Requires range clause	old Refused("RANGE-1")	new formed	forall all(a in 0_u64..cells^.len, b in 0_u64..cells^.len, c in 0_u64..cells^.len): cells^[a] + cells^[b] >= cells^[c]
range1-neg-unchanged-entry-rooted.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall preserved(k in 0_u64..cell^.len): entry(cell)^[k] unchanged
range1-neg-unchanged-guard.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall preserved(k in 0_u64..cell^.len) when cell^[k] unchanged: cell^[k] == 0_u64
range1-neg-unchanged-measure.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall preserved(k in 0_u64..cell^.len): cell^.len unchanged
range1-neg-unchanged-readonly-parameter.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall preserved(k in 0_u64..cell^.len): cell^[k] unchanged
range1-neg-unchanged-whole-window.wf	Ensures range clause	old Refused("RANGE-1")	new formed	forall preserved(k in 0_u64..cell^.len): cell^ unchanged
range1-neg-vacuous-guard-variant.wf	Requires range clause	old Refused("RANGE-1")	new formed	forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is Jump: code^.inner[j].Branch.t < code^.inner.len
range1-neg-vacuous-not-guard-variant.wf	Requires range clause	old Refused("RANGE-1")	new formed	forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is not Jump: code^.inner[j].Jump.t < code^.inner.len
range1-neg-vacuous-two-variants.wf	Requires range clause	old Refused("RANGE-1")	new formed	forall order(j in 0_u64..code^.inner.len): code^.inner[j].Jump.t < code^.inner[j].Branch.t
range2-neg-bool-guard-undefined-payload.wf	Requires range clause	old Refused("RANGE-1")	new formed	forall observed(k in 0_u64..nodes^.len) when nodes^[k].Open.live is True: nodes^[k].Closed.slot == 0_u64
type11-neg-no-binder-datum.wf	TypeInvariant	old Refused("TYPE-11")	new formed	invariant trivial(pair): 1_u64 <= 2_u64;
type11-neg-not-a-comparison.wf	TypeInvariant	old Refused("TYPE-11")	new formed	invariant sums(pair): pair.first +defined pair.second;
type11-neg-two-datums-on-a-side.wf	TypeInvariant	old Refused("TYPE-11")	new formed	invariant bounded(pair): pair.first + pair.second <= 10_u64;
```

### Both refused: 27

The new formation's reason is `NonAffine` (a product of two non-constant
factors, or a value no affine expression denotes), `Unbound` (a name, an entry
version or a result the environment does not bind) or `NoSiteAdmits` (a form
no site writes today, the same in every environment).

```
call4-neg-type-parameter-step.wf	Ensures	old Refused("FN-9")	new NoSiteAdmits	result.item.count == 0_u64
fn8-neg-requires-non-bool-check.wf	Requires	old Refused("OP-5")	new NonAffine	x
fn9-neg-range-routed-whole-result.wf	Ensures range clause	old Refused("FN-9")	new Unbound	forall up(k in 0_u64..result.inner.len): cells.inner[k] == k
op5-neg-unused-formal-formation-3.wf	Requires	old Refused("OP-5")	new NonAffine	value
range1-neg-call-in-term.wf	Requires range clause	old Refused("RANGE-1")	new NonAffine	forall small(k in 0_u64..cells^.len): cells^[k] < twice(value: k)
range1-neg-define-nonlinear-postcondition-index.wf	Ensures range clause	old Refused("RANGE-1")	new NonAffine	forall small(k in 0_u64..1_u64): source^[next] <= 7_u64
range1-neg-define-nonlinear-requirement-index.wf	Requires range clause	old Refused("RANGE-1")	new NonAffine	forall small(k in 0_u64..1_u64): source^[next] <= 7_u64
range1-neg-equality-bool-disequality.wf	Requires range clause	old Refused("RANGE-1")	new NoSiteAdmits	forall observed(k in 0_u64..rows^.len): rows^[k].first != rows^[k].second
range1-neg-equality-float-struct.wf	Requires range clause	old Refused("RANGE-1")	new NoSiteAdmits	forall same(k in 0_u64..xs^.len): xs^[k] == v
range1-neg-index-below-element.wf	Requires range clause	old Refused("RANGE-1")	new NoSiteAdmits	forall observed(k in 0_u64..rows^.len): rows^[k][0_u64] == 0_u64
range1-neg-noninteger-field.wf	Requires range clause	old Refused("RANGE-1")	new NoSiteAdmits	forall observed(k in 0_u64..rows^.len): rows^[k].flag == rows^[k].flag
range1-neg-unchanged-loop-invariant.wf	HeaderInvariant range clause	old Refused("RANGE-1")	new Unbound	forall preserved(k in 0_u64..cell^.len): cell^[k] unchanged
range1-neg-unchanged-requirement.wf	Requires range clause	old Refused("RANGE-1")	new Unbound	forall preserved(k in 0_u64..cell^.len): cell^[k] unchanged
range1-neg-unchanged-result-rooted.wf	Ensures range clause	old Refused("RANGE-1")	new Unbound	forall preserved(k in 0_u64..1_u64): result[k] unchanged
range1-neg-unchanged-type-invariant.wf	TypeInvariant range clause	old Refused("RANGE-1")	new Unbound	invariant(h): forall preserved(k in 0_u64..h^.cells.len): h^.cells[k] unchanged;
range1-neg-variant-integer-operand.wf	Requires range clause	old Refused("RANGE-1")	new NoSiteAdmits	forall ends(j in 0_u64..values^.len): values^[j] is Stop
range1-neg-variant-undeclared.wf	Requires range clause	old Refused("RANGE-1")	new Unbound	forall ends(j in 0_u64..steps^.len): steps^[j] is Halt
type11-neg-clause-judged-as-requirement.wf	TypeInvariant	old Refused("FN-8")	new NoSiteAdmits	invariant i(p): p.flag == True();
type5-neg-absent-array-measure-in-factor.wf	LocalInvariant	old Refused("TYPE-5")	new NoSiteAdmits	invariant same: values.cap == values.cap;
type5-neg-absent-runtime-array-measure-in-factor.wf	LocalInvariant	old Refused("TYPE-5")	new NoSiteAdmits	invariant same: values^.inner.head == values^.inner.head;
type7-neg-atomic-entries-implicit-header-measure.wf	HeaderInvariant	old Refused("TYPE-7")	new NoSiteAdmits	invariant nonnegative: 0_u64 <= es.len
type7-neg-range-referent-contract-indexed-field.wf	Requires	old Refused("TYPE-7")	new NoSiteAdmits	r^.field[0_u64] == 0_u64
type7-neg-range-referent-contract.wf	Requires	old Refused("TYPE-7")	new NoSiteAdmits	r^ == 0_u32
type7-neg-range-referent-invariant.wf	LocalInvariant	old Refused("TYPE-7")	new NoSiteAdmits	invariant same: r^ == 0_u64;
type7-neg-range-referent-range-borrow.wf	Requires range clause	old Refused("TYPE-7")	new NonAffine	forall same(k in 0_u64..r^.len): &r^ == 0_u64
type7-neg-range-referent-range-clause.wf	Requires range clause	old Refused("TYPE-7")	new NoSiteAdmits	forall same(k in 0_u64..r^.len): r^ == 0_u64
type7-neg-range-referent-range-move.wf	Requires range clause	old Refused("TYPE-7")	new NoSiteAdmits	forall same(k in 0_u64..r^.len): move r^ == 0_u64
```

### New formation stopped at a compiler limit where the active checker refused: 0

### Active checker formed, new formation stopped at a compiler limit: 3

These are the three stops the test expected at that commit by case, spelling
and limit; one more or one fewer fails it. Since #1653 removed the `i128`
limit, the first forms its relation and the test expects the other two.
The third and the second form too since a range clause's conclusion of more
parts than a problem holds atoms is cut to one more than that, and an
instance of it is judged over the ceiling [DER-2]: the comparison over every
conformance case at 2148876e0 (run 51883175084) lists neither, and one case
that stops at a limit, `range1-pos-aggregate-symbolic-array`, whose symbolic
instance compares arrays of a length only its caller fixes and which the
active checker does not form either.

```
ent4-pos-offset-mathematical-minimum.wf	Requires	old Formed	new unsupported BeyondI128	x != offset_limit_low * offset_limit_high + offset_limit_low * offset_limit_high + offset_limit_low + offset_limit_low
range3-neg-aggregate-atom-ceiling.wf	Requires range clause	old Formed	new unsupported EqualityParts	forall same(k in 0_u64..targets^.len): targets^[k] == value
range3-pos-vacuous-aggregate-expansion.wf	Requires range clause	old Formed	new unsupported EqualityParts	forall same(k in 0_u64..0_u64): targets^[k] == value
```

No limit is left since item 1955: an array of more than 512 parts, or of a
length its instance does not fix, is one part of an equality, an equality of
more parts than a problem holds atoms is over the ceiling where it is read, a
product by a const generic is one value for its factors, and a range
conclusion states that two values with payloads differ
(`../formal-contracts/README.md`).

The first folds to `x + 2^127 != 0`, whose constant lies outside `i128`. The
other two compare values of
`Array<u32, 1000000000>` and of `Array<u8, 4097>`, which expand into more than
4,096 parts; the second is accepted today because its range is empty.

## Shapes added by item 483

The lists above hold only relations a conformance case wrote, so a shape the active checker forms and no case wrote was
missing from "Active checker formed, new formation refused or stopped" (#472's gap). Item 483 wrote a case for each
such shape; the table is read from the site tests and notes 6 and 7, and the comparison test has not been run over
these cases, so a line is a reading and not a measured line.

| Case (in `tests/conformance/next/cases/`) | Site | Active checker | New formation | List |
| --- | --- | --- | --- | --- |
| `rel1-pos-requirement-bool-disequality`, `rel1-pos-requirement-enum-disequality`, `rel1-pos-requirement-struct-disequality`, `rel1-neg-requirement-bool-disequality-unproved` | Requires | formed (site test `a_non_integer_disequality_the_active_checker_forms_is_formed`) | formed | formed by both: in no list |
| `rel1-pos-postcondition-bool-disequality`, and the `==` of `fn9-neg-aggregate-field-result-selector` and `fn9-neg-enum-field-without-data` | Ensures | refused at FN-9 (a Bool field is no datum) | formed (note 7) | refused now, formed: the list of 30 gains these three |
| `rel1-pos-loop-invariant-bool-disequality` | HeaderInvariant | not known: INV-1 admits affine atoms only | formed | not run |
| `rel1-pos-range-clause-bool-disequality` | Requires range clause | refused at RANGE-1 | `NoSiteAdmits` (note 6) | both refused, as `range1-neg-equality-bool-disequality`; REL-1 admits the shape, so the case is a ready line that waits for the formation |

No row of "Active checker formed, new formation stopped at a compiler limit" is added: the four shapes the active
checker forms and the new formation refuses are the three of that list and the range clause of note 6, which the
active checker refuses too.

## Rejections under the draft's rules (item 479)

Item 479 gives every refusal of the formation a rule, a condition and a
reason, and prints it under the draft's rules (the owner's answer to
`rel5-under-draft-rules`, option 1). The active rules are untouched: under
them the formation still runs only while a test records.

### What each refusal is

Each of the 34 `Failure::refused` sites of `compiler/src/semantic/kernel/relation/form.rs`
returns one of thirteen reasons (`Refusal`), and every reason cites [REL-5]
with the condition below, read against `spec/next/kernel-spec.md`. The three
reasons of 2026-12-06 split: `NonAffine` is `Product`, `Unbound` is
`UnboundRoot` or `NoTwoVersions`, and each `NoSiteAdmits` site was read
again and became the reason of the condition the draft fails, or a formed
relation, or a limit, or the one form an earlier rule rejects (below).

The last column, `Refusal::earlier_rules`, names the rules the draft defines
before REL-5 whose own rejected conditions take some form of the reason;
TYPE-7, TYPE-5, REF-4 and OP-4 were read for each. Where it names none, no
rule before REL-5 rejects the form outside a relation: an ordinary
expression may multiply two variables, any value may be compared, a variant
test, an entry version and an equality type are relation forms alone
[REL-2, MSR-3, OP-16, which state no rejection], and the last three reasons
are REL-5's own conditions.

| Reason | Sites | REL-5 condition | The form | Rules before REL-5 that reject it |
| --- | --- | --- | --- | --- |
| `Product` | 1 | 1 | a product of two factors neither of which is a constant expression, a const generic counting as a constant [REL-2] | none |
| `NotAValue` | 7 | 1 | a call, a constructor, a borrow, a `move`, a literal of no number type, a truth value as an operand, or a row whose domain does not hold for every operand (note 9) | TYPE-5 condition 4 (an expression of another type than its position fixes); TYPE-7 condition 2 (a borrow or use of a complete run) |
| `NotAnInteger` | 2 | 1 | a non-integer operand of `+`, `-`, `*`, a range endpoint or an ordering | TYPE-5 condition 4 |
| `NotARelation` | 1 | 1 | a clause whose value states no atom | none: the draft's OP-5 judges branch conditions, and REL-2 states no rejection |
| `BareTruth` | 1 | 1 | a truth value written alone as a relation, under the draft's rules only: it states no atom, and `is` states one [REL-1]. The refusal prints the reason `BareTruth` and no repair until the switch; its draft pair pins that absence, with an accepted program that is a control and no repair | none |
| `NoSuchStep` | 8 | 1 | a step the selected value does not have, a range step among them | TYPE-5 condition 3 (a field or measure its base's type lacks); TYPE-7 condition 3 (a referent step after no reference); REF-4 (a range step over a base with no range kind); OP-4 (a subscript of a base whose cell admits none) |
| `UnboundRoot` | 1 | 1 | a root the place's REL-3 row does not admit | TYPE-5 condition 2 (a place base whose lookup fails, which admits a result binder only where REL-3 does) |
| `NoTwoVersions` | 6 | 2 | an entry former or `unchanged` over a read with one version [MSR-3]; an entry former is refused at the former itself | none |
| `NotAVariant` | 1 | 2 | a variant atom whose operand has no variants or does not declare V | none |
| `NotAnEqualityType` | 3 | 2 | a value equality whose sides are not of one equality type [OP-16], as the draft's type property table gives it: `Box<T>`, a runtime-capacity `Array<T>` and a float are none, nor is a type whose declaration removes a capability or that owns one of these | none |
| `BinderUnread` | 1 | 4 | a type invariant whose written relation reads no place below its binder, a read multiplied by zero included (new) | none |
| `ManyBinders` | 1 | 5 | a range clause of more than two bound variables (new) | none |
| `ConflictingVariants` | 1 | 5 | a conclusion requiring two variants at one key, or one its guards exclude (new) | none |

A reference not followed by `^`, or a run or a window's pages read whole,
was once a reason too, `Unselected`. TYPE-7's conditions 1 and 2 reject
every such form at the complete place, the node the formation refused, so
the formation now stops there with `FormationFailure::Preceded` naming
TYPE-7 and prints nothing of its own; its pair and repair are gone.

`UnboundRoot` and `NoTwoVersions` share the two version lookups of a place,
counted under `NoTwoVersions` above. The three conditions marked new refuse
only relations the active checker refuses too, so
`every_relation_the_active_checker_forms_the_new_formation_forms` loses none.
A generic function's relation is formed at its symbolic instance, a value
of a type parameter taken as an integer, and again at each concrete
instance, where a form its use does not admit makes that instance inactive,
owed nowhere and holding nowhere (`spec/next/kernel-spec.md`, REL-3's
bullet on generic functions). The draft's rules therefore print a refusal
only at a nongeneric function or at a template's symbolic instance, where no
type parameter has an argument other than a type parameter, read from the
function's template, and the formation takes every value of a type
parameter as an integer. Two earlier readings failed the ledger test:
printing at every instance stopped the prelude's `array_filled`, whose
`result[k] == value` over `T: copy` is no equality at the template
(fast run 47923278304), and printing only at concrete instances refused
`value <= value` at `probe::<Bool>` in the three
`share2-pos-binding-named-only-in-inactive-*-one-object` cases (fast runs
47925865369 and 47930431663). A type invariant of a type with type
parameters is still judged at every instance, where REL-3 makes a refused
concrete instance inactive too; the formation does not tell its
instances apart, and no program reaches it: a generic struct with an invariant
is refused at TYPE-11 before its invariants are formed
(`collect_type_invariants`). Where a concrete instance is judged
before its template's symbolic instance and the active checker refuses it
there, the unit stops at the active rule before the draft's rules reach
the symbolic instance: `probe::<Bool>` over a three-binder clause stops at
RANGE-1 (fast run 47931881463), whose rule map rows include REL-5.

An equality over an array whose length is a symbolic const stopped at the
limit `EqualityParts` until item 1955: OP-16 makes such an array of an
equality element an equality type, but no finite list gives its parts
(`range1-pos-aggregate-symbolic-array`, `fill::<Row<n>>`). It is now one part,
its two values read whole [REL-1].

Whether a value equality's type is an equality type is read from the
draft's type property table (`Resolver::equality`), and only where the table
cannot read a part, a type parameter's or a symbolic constant's, do the
type's parts decide at that instance. The formation first decided it from
the parts alone, so it expanded a `Box<u32>` through its content and a
`nocopy` struct through its fields, and the draft printed the active OP-1
there, not REL-5; the test
`draft_rules_refuse_a_value_equality_of_a_type_that_has_no_equality` holds
both to REL-5 condition 2.
A type that holds itself through a `Box` was the case the limit
`EqualityParts` stopped at when the expansion met the type again; it is
now no equality type and fails condition 2 (site test
`a_type_that_holds_itself_through_a_box_has_no_value_equality`).

A product whose constant factor is a const generic the instance does not
fix, `n * x` at a generic function's symbolic instance, is a product
REL-2 admits [MSR-6], but no integer coefficient of an affine sum states
`n`. It stops at the limit `SymbolicFactor`, so the active outcome stands,
and at an instance that fixes `n` it forms scaled by that value (site test
`a_product_with_a_const_generic_factor_forms_or_stops_at_a_limit`). It was
refused as `Product` and printed REL-5 condition 1; the test
`draft_rules_admit_a_product_with_a_const_generic_factor` fails on any
REL-5 for `n * x` or `n * n`.

A disequality of two non-integer values in a range clause forms where the
values have no payload part, as the complement of their equality, and stops
at the limit `RangePayloadDisequality` where they have one (note 6).

Left to other stages, which the active checker judges today and the rule map
maps: condition 1's field accessibility [MOD-5], the lookup of an
invariant's root name, condition 3 (a route), condition 4's opaque type,
field visibility and distinct names, condition 6 (a contract block holds a
clause) and condition 7 (a postcondition no exit selects).

### One node, two rules

DIAG-4 makes rejections established at one node one rejection, citing the
established rule the draft defines first. Under the draft's rules a refused
relation therefore yields to the active checker's rejection where that
rejection is at the refused node or a node containing it, and the rule map
gives its rule to one of the reason's earlier rules, a rule the draft
defines before REL-5 whose `Rejection:` line is not `none`
(`relation_shadow.rs`, `DraftStop::yields_to`). `compiler/build.rs` reads
the draft's rule order, each rule's `Rejection:` line and the map's
destinations from `spec/next/`, and `spec::draft` answers from them. A map
destination alone does not precede REL-5: OP-5 maps to OP-5 and REL-2, the
draft's OP-5 judges branch conditions, and REL-2 rejects nothing, so a
requirement that states no atom cites REL-5.

`driver::draft_rules::tests::draft_rules_cite_an_earlier_rule_at_the_same_node`
holds the nine cases of "Both refused" that the active checker rejects by
TYPE-7 or TYPE-5:

| Case | Under the draft's rules |
| --- | --- |
| `type7-neg-range-referent-contract`, `-contract-indexed-field`, `-invariant`, `-range-clause` | TYPE-7 at the active checker's node |
| `type7-neg-atomic-entries-implicit-header-measure` | OP-1 at `shared_map_new`, which the draft's prelude does not have (`spec-redesign/T4-TARGETS.md`, C10); respelled with `map_new` and `shared_new`, its entries held by `let es = &t^[keys];`, TYPE-7 at `es.len`, where the active checker rejects the case |
| `type5-neg-absent-array-measure-in-factor`, `type5-neg-absent-runtime-array-measure-in-factor` | TYPE-5 at the active checker's node |
| `type7-neg-range-referent-range-borrow`, `-range-move` | REL-5 condition 1 (`NotAValue`) at `&r^` and `move r^`, which hold TYPE-7's `r^` inside them: two nodes, so two rejections, and the order of rejections at distinct nodes is the implementation's [DIAG-4] |

`fn8-neg-requires-non-bool-check` and `op5-neg-unused-formal-formation-3`
still cite REL-5 there. On the code before the change
(side commit `bd5d2431e`, fast run 47957191557) the test failed at
`type7-neg-range-referent-contract`, printed as REL-5 `Unselected` at `r^`;
on `0084d8981` (fast run 47957196056) it failed at `-range-move`, which the
first version of the test held to TYPE-7, printed as REL-5 `NotAValue` at
`move r^`; on `58dde8f54` (fast run 47958794919) it failed at
`type7-neg-atomic-entries-implicit-header-measure`, OP-1 at `shared_map_new`.
On side commit `321414d41` (fast run 47958788061), the tests on the code
before the change, the six cases now held to TYPE-7 or TYPE-5 at the active
checker's node printed REL-5 at `r^`, `.field`, `.cap` and `.head`.
`spec::draft::tests::each_earlier_rule_of_a_refusal_rejects_before_rel_5`
failed on side commit `3a29a8473`, where `NotAValue` also named OP-16
(fast run 47954665610).

A range step in a read is `NoSuchStep`; where the base's type has no range
kind, REF-4 rejects the same `psuffix`, and the draft's rules cite REF-4
where the active checker rejects that node by REF-4. No case or test writes
such a step inside a relation, so that line is a reading, not a run.

### The ledger's targets

Before this item 36 ledger targets cited a rule whose `Rejection:` line is
`none`: REL-1 (13), REL-3 (4) and DER-1 (16) in `t8.jsonl`, DER-1 (2) in
`t7.jsonl` and MSR-3 (3) in `t1.jsonl`. Each now cites the rule the draft
gives:

| Cases | Target | Where the line is |
| --- | --- | --- |
| `range1-neg-unchanged-loop-invariant`, `-requirement`, `-type-invariant`, `-result-rooted`, `-readonly-parameter` | REL-5, condition 2 | ledger |
| `msr3-neg-entry-bare-type-invariant`, `-ordinary-type-invariant`, `-range-type-invariant` | REL-5, condition 2, at the entry former | `tests/conformance/next/ready/t1.jsonl`: the active checker's MSR-3 judgment of a type invariant stops the unit before the formation forms it |
| `range1-neg-variant-integer-operand`, `range1-neg-variant-undeclared` | REL-5, condition 2 | ledger |
| `range2-neg-bool-guard-undefined-payload` | REL-5, condition 5 | ledger |
| `ent3-neg-integer-earlier-arm-equality`, `ent3-neg-integer-value-fact-in-else`, `range3-neg-integer-selection-after-write`, `range3-neg-variant-wrong-variant` | REL-6 (the active checker cites INV-1, whose rows include REL-6) | ledger |
| the 14 `range3-neg-*` of DER-1 and the two `share1-neg-frozen-range-*` | REL-6, but accept for `range3-neg-unchanged-copied-window`, whose copy gives each element its content back [MSR-3] | ledger since item 1664, but for `range3-neg-helper-length-only` and `share1-neg-frozen-range-type-invariant`, which owe a type invariant with a range clause (item 1103): `tests/conformance/next/ready/t8.jsonl` and `t7.jsonl` |
| `range1-neg-unchanged-guard`, `-ordinary-relation`, `-whole-window` | REL-6 | `tests/conformance/next/ready/t8.jsonl`: REL-5 forms them, the instance is not derived, and the active checker's RANGE-1 still stops them |
| `range1-neg-unchanged-entry-rooted`, `-measure` | accept | `tests/conformance/next/ready/t8.jsonl`: REL-5 forms them and the instance is derived |

Printing REL-5 under the draft's rules met one more target whose rule judges
no requirement: `op5-neg-unused-formal-formation-3` (`t5.jsonl`) writes
`requires value;` over a `u64`, which states no atom, and targeted OP-5,
which judges branch conditions; it now targets REL-5, condition 1.
Forming a generic function's relation at its symbolic instance met another:
`call4-neg-type-parameter-step` (`t1.jsonl`) writes `result.item.count`
where `item` is a value of `T`, taken as an integer there, so REL-5
condition 1 rejects the step `.count`; it targeted REL-6, which judges an
instance that is formed (fast run 47931881463), and now targets REL-5.

The matcher compares a target by the rule map, whose RANGE-1 and FN-9 rows
include REL-5, so a REL-5 target is met by the active checker's RANGE-1 or
FN-9 as well. Each of the ten lines this item targets at REL-5 therefore has
a row of
`driver::draft_rules::tests::draft_rules_reject_a_relation_not_formed_with_its_condition`
that asserts the active rule, then REL-5 itself under the draft's rules
with the place, the condition and the reason its `why` names: the eight
RANGE-1 lines of the table above, `call4-neg-type-parameter-step` (FN-9;
postcondition, condition 1, `NoSuchStep`) and
`op5-neg-unused-formal-formation-3` (OP-5, whose rows do not include REL-5;
requirement, condition 1, `NotARelation`).

## What the comparison does not reach

- The active checker stops at a case's first rejection, so a relation after
  it is never formed and never compared. `fn8-neg-requires-partial-op` is in
  no list for this reason: its `define halved = x / 2_u64` is refused before
  any requirement is formed.
- Only relations the active checker reaches at its sites are compared. A form
  no conformance case writes is covered only by the site tests.
- The comparison is of formation. Whether a formed relation is proved, and
  the verdicts of the change ledger, wait for the first new checker item that
  gives a verdict (the owner's answer to `c5-side-by-side`).

## Checks seen failing

| Commit | Change | Run | Outcome |
| --- | --- | --- | --- |
| `1f73455ac` | struct field reads refused | [47650804003](https://github.com/Ming-Research/Whitefoot/actions/runs/47650804003) | the corpus test failed with relations the active checker forms listed as lost |
| `9f497e7a2` | the type invariant environment refuses element reads, a shape list of one site | [47654253976](https://github.com/Ming-Research/Whitefoot/actions/runs/47654253976) | failed with 498 relations formed otherwise under another site's environment |
| `57543abf9` | the expected stops swap the `ent4` case for one that does not stop | [47657185343](https://github.com/Ming-Research/Whitefoot/actions/runs/47657185343) | failed listing the `ent4` stop as unexpected and the swapped entry as no longer stopping |
| `4b711f185` | the branch before operation results and limit kinds | [47654257022](https://github.com/Ming-Research/Whitefoot/actions/runs/47654257022) | failed with 14 relations lost: 11 operation goals, one beyond `i128`, two aggregate expansions |

None of these commits but `4b711f185` is on the branch.

## Notes for chapter 10 (S7) and the derivation (C3)

Each note is an observation of what the formation does; whether the language
keeps it is the chapter's decision.

1. REL-1 rejects only a relation its grammar does not derive [GRAM-1]; REL-5
   states the rejection of a derived one, and each reason of the formation cites it with its condition (section "Rejections
   under the draft's rules").
2. Every comparison is built by one constructor that merges terms, divides by
   the coefficients' greatest common divisor (rounding a bound toward the
   stronger integer bound) and orients `==` and `!=`, so `a == b` and
   `b == a` are one atom. Decision `requires-proved-at-call` records that
   matching goals by an algebraic normal form was refused.
3. `d^.len == entry(d)^.len + entry(s)^.len` forms under the `ensures`
   environment (site test
   `shapes_one_site_refuses_form_where_their_names_bind`); FN-9 refuses it
   today, and decision `window-transfer-length-facts` refused two entry
   measures on one side.
4. Struct field reads form in header and local invariants
   (`inv1-neg-box-content-field-factor`, `inv1-neg-head-field-factor`);
   decision `result-field-postconditions` refused struct field atoms in loop
   invariants.
5. Element reads with affine offsets form in every plain relation, an offset
   that is itself an element read included
   (`fn8-neg-element-offset-in-clause-place`), and so do writable fields
   below a subscript (`fn8-neg-writable-field-below-subscript-requirement`).
   Decision `readonly-subscripted-terms` refused both every subscripted
   integer place and any offset.
6. In a plain relation a disequality of two non-integer values forms as the
   complement of the whole value equality, one relation however many parts
   the equality has (OP-16 makes `!=` the exact Boolean complement of `==`).
   A requirement forms it today, an enum's, a Bool's and a struct's alike
   (site test `a_non_integer_disequality_the_active_checker_forms_is_formed`),
   so every site forms it. In a range clause's guard or conclusion it is
   formed where the values have no payload part, a Bool's included, which
   RANGE-1 refuses today (`range1-neg-equality-bool-disequality`, site test
   `a_range_disequality_of_two_bools_is_formed`). Where they have one it
   stops at the limit `RangePayloadDisequality`: each conclusion holds where
   its own reads are defined, so the payload reads under a negated equality
   would narrow where it is claimed, and over `Option<u32>` it would not hold
   where one side is `None` and the other `Some` (site test
   `a_range_disequality_of_payload_values_stops_at_a_limit`). [REL-1] admits
   the form, so it is no rejection.
7. A plain relation forms `==` of two non-integer values as the conjunction of
   their parts, each payload part required only where both sides hold its
   variant. No conformance relation depends on it. A Bool formed as a
   relation, such as a `define` of a comparison, has no tag to read, so its
   equality with a Bool value holds where both hold or neither does: `define
   lt = x < y; requires lt == flag;` forms so, and the active checker forms it
   too (site test `a_bool_equality_with_a_relation_is_their_equivalence`).
8. A pure, total operation applied in a relation is a term of its own, keyed
   by the row's spelling, the types its selection fixed and its operands, so
   `inot(0_u8)` and `inot(0_u64)` are two terms and a Bool result holds where
   its tag is `True`'s. REL-1 speaks of affine integer expressions without
   saying what their terms are; it needs to say that they range over reads
   and such applications. `seen <= imin(limit, limit)`
   (`inv1-neg-an-affine-factor-is-not-a-measure-former`) forms this way. C2
   maps both kinds of term to values.
9. Partial and impure rows, such as `/`, `%`, the exact `iabs`, `ineg` and
   shifts, and a narrowing bare `cvt`, are `NotAValue` (REL-5 condition 1). The judgment is
   the active checker's own FN-8 admission, `Checker::clause_admits_row`.
   A range binder takes its endpoints' integer type, so a pure, total row
   over it selects its row there: `d^[k] == iand(k, 1_u64)` forms over the
   `iand` term at `u64` (site test `a_range_binder_has_its_endpoints_type`),
   where RANGE-1 refuses any call in a range term today. No conformance case
   writes one; `range1-neg-call-in-term` calls a function, which is no
   relation term.
10. A final coefficient or constant is held exactly at any size:
    `ent4-pos-offset-mathematical-minimum` folds to `x + 2^127 != 0`.
11. A value equality of more than 4,096 parts could stay one unexpanded
    conclusion that C3 expands per instance under RANGE-3's ceiling; REL-1
    would then need a value-equality form. A third bound variable per array
    is not an option under decision `range-fact-two-binders`.
12. Further rules the active checker applies at formation leave the new
    formation's result unchanged, as the first list shows: three bound
    variables (decision `range-fact-two-binders`), `unchanged` in a guard, on
    a measure, on a whole window, on a read-only or entry-rooted place, the
    vacuous variant conclusions of decisions `conclusions-own-definedness`
    and `impossible-conclusion-error`, a consumed parameter's storage
    (decision `own-parameters-at-entry-value`), private fields (MOD-5,
    MOD-6) and REF-2's reference support. Each is a judgment over a formed
    relation; chapter 10 or the later judgments state where it lives.
