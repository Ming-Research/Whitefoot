# Seven gaps of the draft, and how each was closed

Item 1781 closed seven places where the draft (`spec/next/`) cited the wrong
rule, left a case without a rule, or stated what no program could do. This
record keeps what was found and what each choice changes for a later reader of
the draft; the rules themselves are in the draft. It is deleted with
`spec/next/` at the switch.

## What was run

Two exploratory runs asked what the compiler answers before the work, under
the active rules and under the draft's: run 51209658569 for a type that
contains itself and for a type two graph rows away, run 51210085507 for a
copy of a runtime-capacity array. The two rule sets gave one answer for every
source of both. They are a description of the compiler of that day and decide
no rule.

## The seven

| Gap | Before | Now |
| --- | --- | --- |
| A type among its own owned parts | TYPE-2 rejected it with a reason that holds only for a nonempty array, and the compiler stopped as unsupported | TYPE-2's reason covers an array of capacity zero, whose element's size and alignment are read too [TYPE-12]; under the draft's rules the compiler rejects it at the field TYPE-2 names, and a `Box` breaks the cycle |
| The order in which a map's values are released | STOR-3 left the values of a keyed collection out of its walk, and the Lean model fixed the order of the keys | PRE-1 makes the order an input of the execution, for a release and for `map_clear`; STOR-3's walk and EXEC-7 name it, and the model takes it from its inputs |
| Resource exhaustion in one strand | EXEC-8 did not say what the other strands do | every strand that has not completed meets it with that step, and no strand steps after it |
| "May wait" | WAIT-3, PAR-1 and SHARE-2 used it and no rule defined it; an atomic statement outside a waiting function had no rejection | WAIT-1 defines a waiting step once, and admits a waiting call and an atomic statement only in a waiting function |
| A copy of a runtime-capacity array | TYPE-12 gave `Array<T>` its element's copy, and TYPE-9 left no place to put one | `Array<T>` has no copy; OWN-16 refuses each whole copy at the value read |
| Six citations | FN-1 states a function's boundary, and six sentences cited it for control flow: OWN-11, LIV-1 and OP-5 for the structural normal-control graph; LIV-1, STOR-3 and STATE-5 for the edges that leave a scope, the hidden counted update and the edges that continue a loop | the first three cite FN-11 and the last three GRAM-13 |
| What a module's verdict reads | MOD-8 named only the interfaces a module may name | the interfaces its row reaches, directly or through other rows, as the compiler already read them |

## For the manual's rewrite (item 742)

- A boxed runtime-capacity array is copied element by element: build a new box
  with `box_array_filled` and write each element into it. `let c = b.inner;`,
  `let c = cell^;`, `set b.inner = c.inner;` and `set b^ = c^;` over
  `Array<T>` are refused.
- `Array<T>` does not satisfy a `copy` bound, even for a parameter reached only
  through a reference, whatever its element. `Array<T, N>` does when its
  element does.
- A struct or an enum that holds itself other than through a `Box` is refused,
  one whose only such field is an array of capacity zero included. The active
  rules accept that one.
