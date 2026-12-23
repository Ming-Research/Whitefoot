# Part L11 of the Lean model: the invariants a type carries

Item 499 (L11) models the section "Invariants" of chapter 11 of
`spec/next/kernel-spec.md`: INV-2, 7 counted lines, in two files of the
library `Whitefoot` (`proof/Whitefoot/Carried.lean` and
`CarriedStatements.lean`), with probes in `proof/Fixtures/Invariants.lean`.
This note records how the part meets the other parts, the readings it makes
where the text leaves a choice, and what its checks cover. It serves item
513, which proves the part's statements, and the parts that read the carried
set. Item 1105 adds the [limit on carried
invariants](#the-limit-on-carried-invariants). It is a design record; it is deleted with `spec/next/` at the switch
(C13).

## How the part meets the other parts

Part L7 declared the carried set as two fields of its interface
`RelSetting`, `Carried` and `carries`, which `invariantPositions`
(`Contract.lean`) reads for REL-3's type invariant row. L11 fills both:
`CarryInputs.setting` is L7's setting with `Carried := Lifted` and
`carries := carried`, so the list REL-3's row reads is INV-2's list by
construction, and every L11 statement is about a setting built that way.

What INV-2 reads beyond `RelSetting` is `CarryInputs`:

| Field | What it is | Rule | Part that fills it |
| --- | --- | --- | --- |
| `steps` | the owned-part steps of a type, in declaration order | OWN-15, TYPE-12's Parts cell | L3: `stepsOf`, over L3's `Decl.fields`, `Decl.variants` and `rowOf … .parts`; `StepsOfAreOwnedParts` states that their types are `ownedStepTys`'s |
| `declares` | the invariants a type declares, formed at its instance | REL-3, FN-2 | no merged part: L3's `Decl` has no invariant list; it is filled where a declaration's `type_invariant` items (L7's `TypeInvariant` tree, from L2's parse) are attached to L3's `Decl` and substituted at the instance by `Ty.subst` |
| `instances` | the program's type instances | FN-6 | L3 (FN-6 is pending there) |
| `present` | the subscripts whose slot holds a part of a value; `SlotsPresent` states what it lists | TYPE-12's slot map and measures | L3, L4 |

L7 keeps `Ty` abstract, so L11 reads types through L7's setting even though
L3 is merged; in a setting built from L3, `sameTy` is `Ty.beq` and a nominal
type is `Ty.named d targs cargs`.

### Hand-offs

- **Parts L8, L9, L10 and L12.** `invariantPositions` hands out
  `(name, σ.Carried, kind)`; for a setting built by `CarryInputs.setting`,
  a `σ.Carried` is a `Lifted`, whose meaning over the root `name` is
  `Lifted.holds σ f (.name name) c`, and whose instance at one tuple of its
  subscripts' values is `Lifted.holdsAt`. STATE-2's entry row (L8) and
  PRF-2's type lookup (L10, "named with that part as the first value", the
  read `Lifted.partTerm` at the tuple) read these, and so does REL-3's row at
  each edge leaving a block that holds a shared object's state, the site it
  names by SHARE-2. Part L12's `Sharing.lean` judges that block and reads no
  invariant, so that site is formed with REL-3's other sites.
- **Part L9.** DER-1's first step takes an invariant carried to a part as a
  `Schema` of `Problem.lean`: its bound variables are the path's subscripts
  and the declared clause's own, and its reads are those of
  `Lifted.stated` over the part. Neither part maps a `Lifted` to a
  `Schema`; that map belongs with the map from L8's state to an L9
  `Problem`, which `LEAN-L9.md` reports for items of their own.
- **Item 762.** A run monitor at REL-3's type sites calls `decideWalk`,
  which is linear in the value.

## Readings the model makes

- **Repeats by instance.** A path stops before a part whose type is already
  on it, compared by `sameTy`, so by type instance; the owner chose this in
  item 499 (`nominal-repeat`), and FN-6 states it. Every type is compared,
  not only nominal ones: a type that is not nominal has no owned steps, so
  it never extends a path.
- **Subscripts over every integer.** A lifted invariant's bound variable
  for a subscript ranges over every integer, under the condition that the
  read of the part is defined. A value outside the subscript's type selects
  no slot, so this states the same as INV-2's "over the values of that
  subscript's type".
- **The instance.** At the empty path a carried invariant is the declared
  invariant itself, with no definedness condition added. On a longer path
  it holds wherever the read of the part is undefined, which is where a
  payload selection on the path meets another variant or a subscript
  selects no slot, and elsewhere it is the declared invariant with its
  binder replaced by the read of the part. A range invariant whose range
  reads its own store's measure is therefore not falsified by a `None` or by
  a subscript past the length.
- **Order.** Paths of one length are ordered by their steps' places among
  their types' steps, compared from the first step; the paths are built a
  length at a time, which gives that order with no sort.
- **No third subscript.** A path takes no third subscript: no invariant is
  lifted to it or below it, so the model does not build it.
- **The walk.** `walkHolds` takes the instance at the tuples whose
  subscripts `present` lists for the value each subscript selects in, and,
  where the subscript selects in a range reference's referent (part L4's
  `Cursor.through`, which holds no value), at each offset of the referent
  (`subscriptsAt`) [REF-4]. An offset whose element the store does not hold
  is visited too, and the instance holds there as it does wherever the read
  of the part is undefined. `LiftMeansParts` states that the walk agrees
  with `Lifted.holds` where `present` lists exactly the slots that hold a
  part.

## A correction to the walk

As item 499 wrote it, the walk followed a subscript only into a cursor that
holds a value. Part L4 later gave a subscript a second place to select in,
the referent of a range reference, so the walk visited no element of a
range referent and `LiftMeansParts` was false: in the setting of
`proof/Fixtures/InvariantCounterexamples.lean`, a root holding a range
reference to one element whose type declares `never(e): 1 < 0`, the walk
held while the instance at subscript 0 was false. REL-3's type invariant
row owes the invariants a parameter's referent's type carries, so a monitor
calling the walk at such a site would have missed the element. Item 513
corrected `tuplesAlong` to take a range referent's offsets and kept the
instance as that fixture, whose checks fail on the first walk and pass on the
corrected one. No rule of the draft changed: INV-2 does not define the walk.

## The proofs

Item 513 proves INV-2's five statements in `proof/Whitefoot/CarriedProofs.lean`;
each uses only Lean's three standard axioms and no other part's open
statement, only the definitions of parts L3, L4 and L7 and L7's proved read
lemmas (`RelReads.lean`, `RelProofs.lean`).

- **The carried set.** Level `d` of `reachLevels` holds exactly the paths of
  length `d` that `PathReaches` lets a type reach with at most two
  subscripts, in the order of their steps' places; so `carried` holds
  exactly INV-2's invariants on paths no longer than the program's
  instances, in the carried set's order (`CarriedOrdered`), and a path on
  which no type repeats is no longer than that, so the bound cuts no path
  (`CarriedEnumerates`). `StepsOfAreOwnedParts` follows the Parts cell's
  arms.
- **The names.** `proof/Whitefoot/CarriedNames.lean` states what the proofs
  read of `subscriptNames`: as many names as asked, distinct, none a name
  the carrying term reads; the names of a longer path begin with a shorter
  one's and continue as the names of the part's own invariants below it
  (`subscriptNames_extend`), since the read of the part reads exactly the
  term's names and the shorter path's.
- **The frames.** `proof/Whitefoot/RelFrames.lean` (namespace
  `Kernel.Frames`, part L7's side) states that a read, a term's type and
  its value look bound variables up only at the names the term holds, each a
  name it reads, so frames agreeing on those names give one read, one type
  and one value.
  Parts L8 and L10, which bind a carried invariant's subscripts in a frame,
  can use them.
- **`LiftMeansParts`.** Each tuple the walk visits has one value per
  subscript; at a tuple where the read of the part is defined, each
  subscript selects a slot holding a part or an offset of a range referent,
  which the walk visits, because the reads it makes in the frame of the
  earlier subscripts are the whole tuple's reads, the later names being
  fresh. At any other tuple the instance holds as it stands.
- **`StoredPartKeepsCarried`.** A path is fixed by its steps' places, so an
  invariant carried on a path extending the stored part's path is the
  invariant the part's type carries, lifted from below the part, and its
  instance at a tuple extending the part's tuple is literally that
  invariant's instance over the read of the part.

## The limit on carried invariants

`proof/Whitefoot/CarriedLimit.lean` limits each declared invariant a type
carries to 16 nonempty paths for each distinct step on a way to it, and gives
a procedure that decides this. The draft has no such rule yet, so nothing in
the model reads the limit and `coverage.txt` lists no line for it;
[LIMIT.md](../carried-invariants/LIMIT.md) records the choice and lists the
statements. The rule reads only `carried`, `CarryInputs.steps` and
reachability. The proofs are in the files `CarriedLimit*.lean` that
`CarriedLimitProofs.lean` joins, and the probes in
`proof/Fixtures/CarriedLimit.lean`.

The statements take `sameTy` to be equality (`SameTypes`), which holds of
part L3's types, and the instances to be a finite list closed under steps
(`Closed`), as `CarriedEnumerates` does. They do not wait for the open
`PartTypesFinite`.

Observation 5118 said that the model stops a path at every repeated type and
INV-2 only at a repeated nominal one. The two are one rule:
`RepeatedPartsAreNominal` proves that a step stopped in part L3's types
always leads to a nominal type.

## A gap the draft leaves

REL-1 says a range clause holds for every tuple of integers, and L7's bound
variables and slot map take integers. TYPE-12's `key` subscript, which
`ConcurrentHashMap<V>` has with Parts `entries owned`, takes a byte-run
reference `&[u8]` or a key-set place, which is not an integer, while INV-2
gives a lifted invariant a bound variable over that subscript's type. The
draft does not say what such a bound variable is. The model takes an
entries step as an integer subscript, so `SlotsPresent` cannot be filled for
a map until the draft says.

## What the checks on the conformance fragment cover

None of the 214 cases in `proof/fragment-cases.txt` declares a struct
invariant, so a check of the runs against the carried set would check
nothing. The probes in `proof/Fixtures/Invariants.lean` stand in: they fix
the carried set's content and order on declarations transcribed from
conformance cases, the instance at single tuples, the walk, and the steps
`stepsOf` gives for L3's types.
