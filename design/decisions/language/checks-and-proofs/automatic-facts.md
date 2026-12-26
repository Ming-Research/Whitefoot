# Automatic facts

What the state knows of values without a written proof: the facts operations, branches, copies and joins give, and how a write leaves them.

### decision measure-binding-is-copy-equality
A binding whose right-hand side reads a measure gets the ordinary equality every copy of a tracked value gets, and no rule of its own.
- replaced: a separate fact rule for binding a measure was on main; the owner changed it, because a measure is a read of a readonly field like any other term the copy rule relates, so a second rule would be a second source for one fact.

### decision one-operation-fact-table
An operation row gives its result value exactly, with the result facts one table states and an interval read from what the state's facts bound its operands by [OP-17, OP-18].
- replaced: operation rows added one proof pattern at a time was on main; the owner changed it, because they forced proof-only masks, guards and checked conversions at all 21 natural integer idioms of the sweep (data: `research/investigations/automatic-operation-facts/DESIGN.md`).
- rejected: an agent proposed intervals read from operand types and literals alone; the owner rejected it, because a bounded operation feeding another loses its bound, which 7 of the 21 sweep idioms need (data: `research/investigations/automatic-operation-facts/DESIGN.md`).
- rejected: an agent proposed closed intervals without relations to the operands; the owner rejected it, because five sweep idioms bound a result by another term, such as a clamp to a runtime length (data: `research/investigations/automatic-operation-facts/DESIGN.md`).
- rejected: an agent proposed the difference interval of every result against every operand; the owner rejected it, because no idiom needs a relation beyond order and offset, and each further relation adds closure work.
- rejected: an agent proposed exact affine images for wrap forms that cannot wrap, saturating forms that cannot saturate and shifts that lose no bits; the owner rejected it, because the exact row already states that identity, and only it says that no overflow occurs.
- rejected: an agent proposed letting an operand's interval read facts about every element; the overseer rejected it for the owner, because every interval takes longer to compute and the rule grows, while an `invariant` for each factor is accepted.

### decision range-endpoints-through-contracts
A range endpoint reaches the caller only through the callee's ordinary requires and ensures, for Whitefoot bodies and linked definitions alike, by the same contract formation and result routes.
- replaced: a system-range automatic fact was on main; the owner changed it, because a family named by operation would be a second proof producer unrelated to the written callable boundary.

### decision runtime-divisor-quotient-facts
An unsigned exact division gives for any divisor that quotient times divisor is at most the dividend, and `q <= j` wherever the dividend is below `j + 1` divisors.
- replaced: quotient facts only for written literal divisors was on main; the owner changed it, because runtime block decomposition needs these consequences of its own arithmetic, and finite value-image matching checks them without nonlinear search.
- rejected: an agent proposed requiring callers to supply an already-proved partition, or runtime tests for relations that must hold; the owner rejected it, because these are elementary consequences of the actual arithmetic that a fixed match can check.
- rejected: an agent proposed product terms with a certificate step that cancels a factor proved positive; the owner rejected it, because the extra generality has no current user, and the minimal quotient witness would still need an extra written step.
- rejected: an agent proposed capturing every division and shift form; the owner rejected it, because truncation breaks `d * q <= a` for a negative dividend, a wrapping shift masks its amount, and no current program needs these forms.

### decision one-power-atom-per-amount
An unsigned `ishr` by an amount is the quotient by the value of `ishl` at one and that amount, so every shift by one amount divides by one value.
- rejected: an agent proposed a fresh value for each shift; the owner rejected it, because a writer's mask `ishl(1, s) - 1` must name the very divisor the shift divides by, or a bound `remainder <= mask` cannot bound the quotient.

### decision measure-observation-keeps-image
A read of a measure is the measure's value at that version, and its copies are that same value.
- rejected: an agent proposed a separate equality proof for every copied measure; the owner rejected it, because a merge's two length reads must still denote the two lengths its contract constrains, and fresh unrelated atoms lose that identity before the checker can use it.

### decision per-variant-field-evidence
What is known of a value under one variant of its enum stays known of it through binding, copying, moving, replacement and value delivery, and reaches the arm that binds the variant's fields.
- replaced: success-payload evidence only for Result and Option was on main; the owner changed it, because Halo's array-slot and node-slot bounds must reach their own match binders through a named lookup result, and the enum type-invariant boundary needs the same facts.
- replaced: evidence only over integer payloads was on main; the owner changed it, because the struct-payload probes show the same loss of facts when a payload is named or forwarded.
- rejected: an agent proposed extending only a direct call inside `propagate`; the owner rejected it, because naming, copying, value delivery and return forwarding would still lose the verified relation and need separate source forms.
- rejected: an agent proposed an implicit success route for an arbitrary enum; the owner rejected it, because a program-declared enum has no distinguished success or failure variant, so written clauses name their variant and field.

### decision return-reads-computed-value
An exit reads the value its return evaluates, a call's result included, so `return f(x: x);` proves what `let y = f(x: x); return y;` proves.
- replaced: reading a return's result datum only from a place, a construction's field operand, a literal or a forwarded payload was on main; the owner changed it, because returning `value + 1_u64` was refused although `let r = value + 1_u64; return r;` proved it.
- rejected: an agent proposed admitting only a returned expression with an affine image; the owner rejected it, because a remainder, a minimum or a mask carries its bound only through the operation-fact rows, so `return value % 10_u64;` would still prove less than its `let` form.
- replaced: a returned call giving no datum a postcondition could read was on main; the owner changed it, because a call's result is a value like any other, so naming it first must not prove more.

### decision weakest-bound-outcome-joins
A join records bounds of fixed forms, each the weakest its remaining inputs share, and no fact of one input alone but those under the condition that it was taken [STATE-4].
- rejected: an agent proposed exact-template intersection, or identical written bounds required at a conditional-value join; the owner rejected it, because a bound of a fixed form already keeps the weakest common one without a new inference family.
- rejected: an agent proposed branch-history enumeration, or a work budget that selects acceptance; the owner rejected it, because the finite rules keep common weaker consequences without correlating independent guards or equating different iterations.

### decision type-ranges-give-joins-no-form
The range of a value's type gives a join no candidate bound, so the join keeps the tighter bound its arms prove.
- replaced: the Lean model taking a type's range as a fact of the fork was on main; the overseer changed it for the owner, because the join then kept `x <= 255` and lost the tighter `x <= 7` its arms proved.

### decision value-arm-expression-equality
Each arm of an integer match starts from the state after the scrutinee and adds that the scrutinee's value equals the arm's, whatever expression gave the value.
- rejected: an agent proposed a fact rule only for tracked bindings; the owner rejected it, because a match on a computed value must give what an equality guard gives, and naming the computation would become a prerequisite for its proof.

### decision else-arm-exclusion-set
The remaining arm of an integer match adds one exclusion fact, the scrutinee's value outside the sorted set of the arms' values.
- rejected: an agent proposed the accumulated state of an equality-test chain; the owner rejected it, because a long dispatch would hold one disequality or earlier-arm prefix per value, so its facts grow with the square of the arms.
- rejected: an agent proposed using only the complement's interval hull, or no facts for the complement; the owner rejected it, because a long dispatch needs the exact complement.

### decision exclusion-fact-lifetime
An exclusion fact is about the scrutinee's value, holds after a join only where the input that has it was taken, and is never expanded into its members.
- rejected: an agent proposed unioning exclusion facts from different branches, or expanding the set; the owner rejected it, because a canonical existing fact needs no new set-inference search.

### decision growth-keeps-filled-facts
Growing a boxed Slots or Paged window keeps what is known of its length and filled elements, while its capacity changes, references into it end and the whole-cell write row stays.
- replaced: discarding unchanged element facts at growth was on main; the owner changed it, because growth changes where the storage is without changing the length or the filled elements.
- rejected: an agent proposed per-element equality postconditions for growth; the owner rejected it, because element types that cannot be compared and enum payload fields still need their facts kept.
- rejected: an agent proposed an effect row for growth that writes only the capacity; the owner rejected it, because parallel element reads could then overlap the relocation that frees their block.
- rejected: an agent proposed proving filled-element facts again in a loop after growth; the owner rejected it, because it hides the language gap and adds writer work for values that did not change.

### decision unchanged-places-survive-row-calls
A step changes the places it writes, except those whose value an operation table row's cells give as unchanged, and a loop header keeps every other place as straight-line code does.
- rejected: an agent proposed a loop header rule for growth alone; the overseer rejected it for the owner, because it is a special case for two functions and leaves the same gap at a ring's front rows.

### decision table-calls-give-their-rows-values
A table row's call gives its written places and result what its cells give, an exchange gives each place the other's old value, and the rest is unknown unless a construction gives it.
- replaced: giving every place a table call writes, and its result, an unknown value, in the draft, was on main; the overseer changed it for the owner, because programs whose moved value keeps its known facts would be refused, against the draft's expected verdicts.
- rejected: an agent proposed naming only whole moved values: an exchange's two, a placed argument and a taken element; the overseer rejected it for the owner, because shifted and appended elements would stay unknown and the rule would read as special cases for a few operations.

### decision a-type-with-no-variant-gives-no-range-fact
An enum may declare no variant, and a value of such a type gives no range fact, so an equality of two such values proves nothing.
- rejected: an agent proposed refusing the declaration, so that every enum has a variant; the overseer rejected it for the owner, because both grammars, the compiler, the Lean model and the manual would change, and `Result<u64, Never>` could not be written.
- rejected: an agent proposed an empty range that proves everything where such a value is held; the overseer rejected it for the owner, because the Lean model would have to prove that no such value can be made, and the active compiler's verdict differs.

### decision facts-are-about-values
A fact is about values: a write gives its root a new version, whose reads are the older one's off the written place, and it removes no fact.
- replaced: facts about named places, which writes, calls and joins killed by the places they overlap and which copies and exchanges carried by rules of their own, were on main; the owner changed it, because what was proved of a value was lost when it moved to another name, as after a `swap`.
