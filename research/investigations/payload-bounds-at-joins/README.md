# Payload bounds at joins (item 1754)

At a join, the draft records bounds of integers, truth values and measures
[STATE-4], and none of an integer an enum's payload holds. The owner chose
(#1654, `payload-bounds-at-joins` option 1) to record a payload's bound too,
under the condition that the value holds the variant, after a prototype shows
what it accepts and what it costs. This record holds the question, the arms and
the criterion, written before the first run. [RESULTS.md](RESULTS.md) holds
the numbers.

## Question

Which programs does such a bound let the new checker prove, which wrong ones
does it still refuse, and how much more work do the joins and the derivation
do?

## The rule the prototype follows

For a joined value `v` of an enum type, a variant `V` of it, and an integer `p`
that V's payload holds directly or through struct fields, the join records
`v is V => v.V.p <= c` and `v is V => -v.V.p <= c'`.

- An input that cannot hold V is left out for V's integers: one built as
  another variant, or one its arm knows to be another.
- An input's supremum is STATE-4's, over that input's facts and what they hold
  of its value where it is V: a routed postcondition, a checked row's `Ok`, a
  bound an earlier join recorded.
- Only the interval forms are taken, and a bound its type gives is not
  recorded.

## Arms

| Arm | Payload integers bounded |
| --- | --- |
| Off | none, main's code |
| Named | those that a fact of a remaining input names in the value it passes, and those of an input that is a construction or an operation |
| All | every one |

One build holds the three arms, and each function is judged under each in one
process, so counts are compared on one state of the code and seconds on one
host.

## Criterion, written before the runs

The direction holds if all of these hold for an arm:

1. The five programs of [cause H](../new-checker-fact-sources/README.md) that
   main's code refuses under the draft's rules are accepted.
2. Every `neg-*` program in [probes](probes) is refused, the whole ledger walk
   passes, and no obligation the active checker refutes is proved.
3. No answer on Firn, Halo or Snowghost goes from proved to not proved.
4. On every chain of the derivation's probes, and on the new chains of joined
   enums, the probes, theory-step calls and literals grow at most five-fold
   per doubling.
5. On each of the three programs, the literals handed to the theory step grow
   at most 10%, and the derivation's seconds at most 5%, over Off.

What the runs also report and no line decides: branch conditions and written
certificates that become redundant, and the probes named `struct-*`,
`relative-*` and `in-struct-field`, which ask how near other forms are.

## The second runs: two wider arms

Written after the first runs and before the second. The first runs left two
kinds of program that the active checker accepts and the draft's rules refuse
in every arm: the integers of a joined struct (`struct-*`), and a payload
bounded by another value (`relative-two-joined-inputs`). Two arms ask what
closing them costs, each adding to the one before:

| Arm | Also bounded |
| --- | --- |
| Fields | each integer that the joined value holds through struct fields, with no condition, and the payload integers of an enum it holds so |
| Forms | for each bounded place that is no truth value, a form for each comparison that a remaining input states between the value it passes, with the coefficient 1 or -1, and values that exist at the fork, the joined value in place of the passed one |

The criterion is the one above. A `struct-*` program and
`relative-two-joined-inputs` are expected accepted in the arm that adds them.

## The third runs: relative forms of parts alone

Written after the second and third prototypes' runs and before the fourth's.
Forms fails criterion 4: the literals of the chains over plain integers grow
up to 13.4 times per doubling. The plain integers it bounds are not needed:
the active checker also refuses the program that needs them
(`relative-integers-two-joined-inputs`). Two narrower arms ask whether the
relative forms of the parts alone, the integers of payloads and of struct
fields, stay within the criterion:

| Arm | Forms' relative forms, taken only |
| --- | --- |
| Parts | for the places Fields adds to the bounded bindings |
| Fixed | for those places, and from comparisons whose other values are no joined values |

Two more chains are read at 8, 16 and 32 joins: `q-enum-relative`, an enum
whose payload stays below a parameter, and `q-ladder`, a struct whose field
each join may replace by a greater one, so that each joined field is related
to every older one. The criterion is the one above, and
`relative-two-joined-inputs` is expected accepted in both.

## The fifth and sixth runs: two parts of one value

Fixed takes no relation between two parts of one joined value, such as
`result.low <= result.high`. Two arms ask about it. Pairs was run before this
section was written; the criterion above was not changed for it. The section
was written before Early's run.

| Arm | What it adds or changes |
| --- | --- |
| Pairs | Fixed, and for each comparison that names two or more parts of one binding's passed value, the form with the joined value in place of each of them; a payload's part only beside parts of the same payload or parts outside any payload |
| Early | Pairs, forming no place for a struct's integer where some remaining input passes a value that none of its facts names and only its type bounds |

The probes `pair-*`, `neg-pair-*` and `joined-count-two-joins` belong to these
runs. Pairs is expected to accept each `pair-*` probe. Early is expected to
give every answer Pairs gives and to form fewer places, and it is kept if the
derivation's seconds on Firn come under the criterion's 5% with it.

## The seventh run: lengths and `Box` contents

Written before the run. No arm so far bounds a length below a joined value's
field, payload or `Box`, nor an integer in a `Box`'s content. The active
checker carries facts about them [CALL-6], and STATE-4 already bounds each
measure some input reads of a joined value, along any path, where the checker
bounds only a binding's own.

| Arm | What it changes |
| --- | --- |
| Paths | Pairs, whose parts are the integers and measures that some remaining input's facts name below the value it passes, or that its constructions build, along struct fields, `Box` contents and at most one payload; none is formed where an input passes a value only its type bounds and no input relates the part to another value; a measure outside a payload keeps STATE-4's state and transition forms |

The probes `measure-*`, `box-*`, `neg-measure-*`, `neg-box-*`,
`pair-one-value-in-two-fields` and `*pair-payload-beside-field-*` belong to
this run. The criterion is the one above. Paths is expected to give every
answer Early gives and to accept each of these probes that the active checker
accepts.

## The eighth run: what Paths got wrong

Written before the run. The seventh run's Paths formed parts of a joined
reference, which is no value with parts, and failed three ledger entries and
four tests. It also went over the 5% on Halo and Snowghost. The eighth run
corrects the first, reads each input's facts without walking the joins below
them, and splits the second:

| Arm | What it changes |
| --- | --- |
| Paths | as above, with the two corrections |
| Flat | Paths, a measure below a joined value taking no state and no transition form |

Flat is not STATE-4 as written, which gives those forms to every measure some
input reads. It asks how much of the cost they are. The criterion stands.

## The ninth run: joined references left out

Written before the run. In the eighth run Paths and Flat still failed one
ledger entry, one `draft_rules` test and one corpus test, each over a reference
that branches rebind. Such a reference reaches the join as a value passed along
its edges with its referent's type, so the prototype took it for a struct. The
ninth run forms parts only of passed values that are no references, on main at
`eb6a50484`. Its first trial took every passed value for a reference, formed no
part in any arm and answers nothing; the tenth repeats it with that corrected,
on main at `e0ff08a2d`. The three failures are expected to go; if one stays,
this is not their cause. One arm separates what STATE-4 already states from what would be
new:

| Arm | What it changes |
| --- | --- |
| Measured | Paths, without the measures in a payload and without the integers in a `Box`'s content |

`measure-not-shrunk-by-branches` is the shape of Firn's `record_effects`,
whose contract Paths proves and Flat does not: a length that no branch makes
smaller. Measured and Paths are expected to accept it, and Flat and Off to refuse it. The criterion
stands.

## The eleventh run: a binding's own length, and the narrow scope

Written before the run, on main at `bf05fe0e1`. Two things no run showed.

Paths gives a length below a joined value the forms relative to another value
and to other parts, and gives the length of a joined container itself, `s.len`,
neither. A rule that does not tell the two apart would. And no run had the
lengths without the forms and struct fields that came with them, which is what
stays if the owner keeps to the scope chosen in #1654.

| Arm | What it changes |
| --- | --- |
| Own | Paths, a binding's own measures taking the relative forms and the forms over two parts too |
| Narrow | the payload's integers, by constants, and the measures outside a payload with the forms STATE-4 gives them; no struct field's integer, no `Box` integer, no payload's measure, no relative form |

The probes `own-measure-*` and `neg-own-measure-*` and six chains belong to this
run. In `q-own` each join takes the container before or a new one no longer than
a parameter; in `q-own-ladder` the new one is no longer than the one before; in
`q-own-steps` each branch may make one container longer, with a goal after each.
`q-box`, `q-box-ladder` and `q-box-steps` are the same with the container in a
`Box`, for the lengths Paths bounds.

The criterion stands. Own is taken if it keeps to it wherever Paths does,
relative to Paths: no chain over five-fold, literals at most 10% and seconds at
most 5% over Paths on each program, and no answer that goes from proved to open
or condition that becomes redundant. Otherwise the relative forms stay with the
lengths below a joined value, and the probe is listed among what gets no bound
if the active checker accepts it. For Narrow the question is which of Firn's
nine obligations it proves.

## The twelfth run: a container an arm delivers

Written before the run. The eleventh refused
`own-measure-below-parameter-two-joins` in Own too, and its chains did not
build, since both branches have to consume the container. The container in the
probe is what a value `if` delivers, which no binding holds yet at the join, and
the prototype took parts only of values of a declared type. So neither main nor
any arm bounds the length of a delivered container, which STATE-4 states. This
run forms that place in Narrow, Paths and Own, by constants in the first two and
with the relative forms as well in Own, and repeats the eleventh's questions and
criterion. `own-measure-below-constant-two-joins` is expected accepted in all
three and refused in Off, and `neg-own-measure-one-wider` refused in all.
