# Part L11 of the Lean model: the invariants a type carries

Item 499 (L11) models the section "Invariants" of chapter 11 of
`spec/next/kernel-spec.md`: INV-2, 7 counted lines, in two files of the
library `Whitefoot` (`proof/Whitefoot/Carried.lean` and
`CarriedStatements.lean`), with probes in `proof/Fixtures/Invariants.lean`.
This note records how the part meets the other parts, the readings it makes
where the text leaves a choice, and what its checks cover. It serves item
513, which proves the part's statements, and the parts that read the carried
set. It is a design record; it is deleted with `spec/next/` at the switch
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
  subscripts `present` lists for the value each subscript selects in;
  `LiftMeansParts` states that it agrees with `Lifted.holds` where
  `present` lists exactly the slots that hold a part.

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
