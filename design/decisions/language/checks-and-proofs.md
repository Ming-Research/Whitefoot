# Checks and proofs

How a Whitefoot program proves each partial operation's domain before it is accepted: the automatic facts, written certificates, contracts, type invariants and range facts.

### decision fixed-families-no-solver
One fixed derivation that always runs to completion derives every obligation, and a harder proof is a finite written certificate that the checker checks as written, with no SMT solver.
- rejected: an agent proposed SMT-backed acceptance; the owner rejected it, because acceptance must not depend on solver state, time, machine speed or a work budget.
- rejected: an agent proposed limiting the certificate language to what the automatic derivation can already prove; the owner rejected it, because a certificate that can only restate an automatic proof adds no proof.

### decision cases-are-tried-two-deep
Open items' cases are tried in trials nested at most two deep; a refuted case is dropped and the last one left is added.
- replaced: splitting every open item into all its cases until each branch closed was on main; the overseer changed it for the owner, because each undecided `Bool` about doubled the branches, exponential work (data: `research/investigations/bounded-case-trials/README.md`).
- rejected: an agent proposed trials one level deep; the overseer rejected it for the owner, because more existing programs would be refused, and not even `bxor(f, g)` and `bxor(g, f)` could be proved equal.
- rejected: an agent proposed trying every combination of cases while a problem has at most a fixed number of open items; the overseer rejected it for the owner, because measured problems have up to 55, and one unrelated fact more could refuse an accepted program.

### decision every-conditional-fact-is-tried
Every conclusion of an instance that takes part and has an undecided premise is an open item under decision cases-are-tried-two-deep, a function result's `when` clause as well as a range fact's.
- rejected: an agent proposed trying only range facts' instances, less checking work; the overseer rejected it for the owner, because the rule would need a case of its own for them and a call provable in both ways would first need an `if`.

### decision an-exclusive-or-gives-its-parity
Every `bxor`, computed or in a contract, and every computed `==` or `!=` of `Bool`s gives one integer equality: an even number of `True`s among its sides and the exclusive or.
- rejected: an agent proposed leaving `bxor` to trials like `band` and `bor`, one rule and proof step fewer; the overseer rejected it for the owner, because each further `Bool` could need one more level, so programs would be refused (data: `research/investigations/bounded-case-trials/README.md`).

### decision domains-only-from-proof
A partial operation is admitted only where the specification's fixed proof system proves its domain from types, declarations, control-flow edges, verified contracts and checked invariants.
- rejected: an agent proposed writer assertions or runtime traps as a source of a domain; the owner rejected it, because an unproved domain cannot authorize a partial operation.

### decision redundant-certificate-rejected
A nonempty written certificate is rejected when the basis, one theory step over the state's facts with no case tried, already decides its target [PRF-1, DER-3].
- replaced: tolerating an unused written certificate as advice, not an error, was on main; the owner changed it, because where automatic proof ends and written proof begins must follow from the language rules, so the writer's choice is tied to the language version, not to compiler behavior.
- rejected: an agent proposed accepting unneeded steps where a loop has no reads or writes to compare; the overseer rejected it for the owner, because the rule would gain an exception, and the unneeded steps of most of the cases in question had nothing to do with it.
- replaced: judging redundancy by everything automatic derivation proves was on main; the owner changed it, because a derivation made stronger would then make further certificates redundant, and accepted source would be refused.

### decision generic-certificate-judged-once
Whether a certificate is redundant and whether it repeats a step are judged once, of the function as written, and not at a concrete instance.
- rejected: an agent proposed judging them at each concrete instance; the owner rejected it, because a step the written function needs would then be refused when a caller chose another type.

### decision inactive-steps-state-nothing
A certificate step that is inactive at a concrete instance states nothing there and is no failure.
- rejected: an agent proposed rejecting such a step; the overseer rejected it for the owner, because the error would appear at the caller, and the function's author has no way to write steps for each type.

### decision structural-proof-ceilings
A certificate holds at most 4096 steps, a ceiling the specification fixes on the source.
- rejected: an agent proposed a time or work budget, or no structural ceiling; the owner rejected it, because the specification must fix these ceilings on the source, apart from any machine's capacity, even though the number itself is arbitrary.

### decision each-relation-has-a-node-ceiling
A relation has at most 4096 expression nodes with its definitions written out, and each range end, guard and conclusion of a range clause is counted on its own.
- rejected: an agent proposed no ceiling on a relation's size; the overseer rejected it for the owner, because a few dozen definitions that each double the last would make checking exponential, which decision checking-work-never-grows-exponentially excludes.

### decision bounded-range-facts
Requirements, postconditions, loop header invariants and struct type invariants may state bounded range facts over element reads, which the one derivation proves as it proves every obligation.
- rejected: an agent proposed quantified invariants that the affine judgment instantiates at each element read and re-establishes at each write; the owner rejected it, because every element write would owe each such fact again, and the fact domain has no element-read terms to carry it.
- rejected: an agent proposed keeping no quantified storage facts and copying level-ordered results back into document order; the owner rejected it, because the copy costs a pass over every element on every style pass, and the renderer needs the document-order write it avoids.
- rejected: an agent proposed a ghost model of the whole document as a forest, proved through library contracts; the owner rejected it, because the parallel passes never need its acyclicity proof, and it adds ghost types, induction and witnesses where range facts add bounded clauses.
- rejected: an agent proposed quantifiers decided by search; the owner rejected it, because binding each fact to the storage version it was stated over lets a fixed derivation establish it again after a write.

### decision relations-read-any-subscripted-place
A relation reads a place below any subscript, whose offset may be any value a relation admits, and the subscript's bound is owed where the clause is.
- rejected: an agent proposed admitting only the prelude's measures below a subscript; the owner rejected it, because a writer's readonly field changes by exactly the events that change a measure, and an arena tree could otherwise state no relation about one element's field.
- rejected: an agent proposed a let-bound copy of the field instead of a term; the owner rejected it, because a copy is cut off from the storage it was read from, so a requirement cannot relate an element's field to another storage.
- replaced: admitting a subscripted place only at a readonly integer field or a measure, below tracked or constant offsets, was on main; the owner changed it, because a fact is about a value of one version, so a write of another element neither ends it nor changes which element it names.

### decision one-proved-separation
Index and range separation is proved by the one derivation and written proof steps, an unproved pair stays overlapping, and a counted loop's `apart` certificate separates iterations.
- rejected: an agent proposed a separate alias solver, or separation that depends on the checker; the owner rejected it, because access and parallel permission must use the same proved distinctness.
- rejected: an agent proposed separating two places by several subscripts taken together; the overseer rejected it for the owner, because the pairs of paths to compare multiply with nested branches, 30,720 at 7 levels (data: `research/investigations/shared-reference-targets/README.md`).

### decision result-field-postconditions
An ensures clause may name any place reached from a result, or from a routed variant field, through field steps and Box contents; the caller reads it at its destination.
- replaced: naming only the bare result or its measures in an ensures clause was on main; the owner changed it, because a constructor must state its result's measures, and an identifier validated inside a returned struct made every caller repeat the callee's check.
- rejected: an agent proposed a new projected-datum family or hidden identity fields; the owner rejected it, because a field changes only by events that already change what is known of it, so no new rule is needed.
- rejected: an agent proposed integer-tuple results in place of a struct result; the owner rejected it, because an unrouted clause must hold on the error exit too, and the caller's rebuilt struct drops the facts again.
- rejected: an agent proposed admitting result fields without carrying them through placements; the owner rejected it, because a body that builds its result by construction could not prove the clause, and the caller's first rebinding of the struct would drop the fact.
- rejected: an agent proposed carrying every integer field at every placement; the owner rejected it, because carrying only fields whose source place is already a term proves the same facts at less cost.
- rejected: an agent proposed getters with postconditions; the owner rejected it, because a getter's ensures constrains its call's result, not the field at later reads, and calls stay out of contract expressions.

### decision routed-variant-field-postconditions
A routed postcondition binds one or more declared fields of one variant of an own enum result, after generic substitution.
- replaced: writing routes only through Result's `Ok` and Option's `Some` was on main; the owner changed it, because Halo's array-slot and node-slot indices need bounds against different tables, and type invariants already carry per-field conditional relations.
- replaced: a route binding only one field was on main; the owner changed it, because the redesign removes restrictions and no statement form, and a `when` that binds only one field is one of those restrictions.

### decision widening-conversion-terms
Every integer in a relation is its mathematical value, whatever its width, so a widening `cvt` is a value of a relation as any total row's result is.
- rejected: an agent proposed storing every identifier as `u64`, or a family of conversion terms; the owner rejected it, because relations are over mathematical values, and a `u32` identifier otherwise has no way to relate to a `u64` length.

### decision contracts-name-accessible-paths
Contracts, invariants and proof premises name only accessible paths; getters stay runtime calls, calls stay out of contract expressions, and privacy adds no implicit type invariant.
- rejected: an agent proposed observe modifiers and finite use views, with generated getter equations and a termination checker; the owner rejected it, because published fields give contracts and proofs direct names for the state they need, with no logical function kind.
- rejected: an agent proposed treating a private representation as a proved invariant; the owner rejected it, because a callable's own contract and its types' declared invariants are the only facts that cross a call.
- rejected: an agent proposed checker-only private terms with no spelling in annotations; the owner rejected it, because an external wrapper, loop invariant or certificate must be able to state the condition it requires.
- rejected: an agent proposed annotation-only access to private fields; the owner rejected it, because contracts would then depend on fields the interface does not publish.
- rejected: an agent proposed general mathematical functions as a prerequisite for modules; the owner rejected it, because direct structural contracts cover the chosen witnesses.
- rejected: an agent proposed replacing operations with one setter per private field; the owner rejected it, because separate setters set up no relation between fields and no checked invariant protocol.

### decision struct-type-invariants
A struct may declare invariants over its own fields, owed at each construction and hand-off of a value that has them and assumed at each function entry; only its declaring module writes its fields.
- replaced: refusing type invariants on structs was on main; the owner changed it, because a relation such as a cursor below its window's length otherwise has to be restated on every function that takes the value.
- rejected: an agent proposed an invariant owed at every construction and field write; the owner rejected it, because a relation between two fields cannot hold while they are written one at a time, and no code but the writing body can see the value between the writes.
- rejected: an agent proposed type invariants that relate a value to another value, such as an arena node's index into another table; the owner rejected it, because a type cannot name the other value, so such relations stay contracts.

### decision explicit-invariant-binder
A type invariant is `invariant name(binder):` and any relation, after its struct's fields, judged as a requirement of a function whose only parameter is it, a value read with no `^`.
- rejected: an agent proposed an implicit `self` or `this` binder; the owner rejected it, because no other construct has a receiver, so `self` would be a reserved word that names a value in this one clause.
- rejected: an agent proposed bare field names in the relation; the owner rejected it, because a field name alone is a place in no other clause, so judging the relation would need a second name-resolution rule.
- replaced: reading a range invariant's binder as a reference, written `r^.cells[k]`, was on main; the overseer changed it for the owner, because one spelling for both kinds of invariant needs no exception in the specification.

### decision a-type-carries-the-invariants-of-its-parts
A type carries its parts' invariants through fields, payloads, Box contents and elements, until a nominal type repeats or a third bound variable is needed, each held only under its variants.
- rejected: an agent proposed a written contract form saying that every exit of a function is `Err`, alone; the owner rejected it, because every producer of a valid struct would hand-write the invariant, and every function taking a Result or Option of it would restate it.
- rejected: an agent proposed both the generated routes and a written every-exit-is-`Err` form; the owner rejected it, because a generated route that no exit selects already holds vacuously, so the written form would be a second spelling of one fact.
- rejected: an agent proposed establishing an enum parameter's routed invariant at body entry as an ordinary fact; the owner rejected it, because an invariant no value satisfies would make the entry state contradictory for another variant, and every proof in the body would pass unchecked.
- replaced: carrying an invariant only from an own enum's variant field, and refusing every other position, was on main; the owner changed it, because a value stored in a field or a container lost what its type promises, and its writer restated it.
- rejected: an agent proposed stopping a path where a declaration repeats, whatever its type arguments; the owner rejected it, because the inner value of `Option<Option<Span>>` would then carry no invariant, and its writer would restate it in `requires`.

### decision invariants-at-substituted-types
A type invariant's function-boundary positions are judged on each parameter's and result's type after generic substitution, so a position written `T` at T = Span takes Span's invariants.
- rejected: an agent proposed judging a direct position by its written type; the owner rejected it, because a wrapper such as `fn wrap<T>(item: T) -> Option<T>` at an invariant struct would owe the invariant at its exit with nothing at its entry.
- rejected: an agent proposed covering a bare type-parameter parameter while judging a bare result by its written type; the owner rejected it, because a result written `Span` would promise the invariant and one written `T` at T = Span would promise nothing.

### decision supplied-callables-promise-no-invariants
A supplied callable requires its parameters' type invariants and promises none of its results, but `swap` requires none and `shared_close` gives those of the state it hands back.
- rejected: an agent proposed trusting a supplied definition with generated postconditions as with its written ones; the owner rejected it, because no body proves such a promise, and `take_back` or `remove_at` would hand out a stored element that no write checked.
- replaced: requiring them of `swap` too, as of every supplied callable, was on main; the overseer changed it for the owner, because a safe program that repairs a value after exchanging it would be refused, though each later hand-off still owes the proof.

### decision proof-only-data-is-ordinary
Data that only proofs read is ordinary data with no declaration of its own, and removing its run-time cost is left to the compiler.
- rejected: an agent proposed proof declarations on parameters, bindings and fields, erased in lowering; the owner rejected it, because every name gains a second kind to keep apart, for a saving below 1% of Snowghost's style stage (data: `research/investigations/proof-only-data/DESIGN.md`).
- rejected: an agent proposed proof-only parameters alone; the owner rejected it, because they keep the split for parameters while the data is still computed and stored.
- rejected: an agent proposed a logical model of ghost types, sequences, logical functions and lemmas; the owner rejected it, because the witnesses need only ordinary storage, while the model adds a second language of logical types and functions.

### decision carried-invariants-are-limited-by-their-ways
A type may carry each declared invariant on at most 16 nonempty paths per distinct step on a way to it, in the compiler and the Lean model.
- rejected: an agent proposed the factor 4; the overseer rejected it for the owner, because it also refuses 20 fields of a type with 20 like parts, though it could later be raised without breaking a program (data: `research/investigations/carried-invariants/LIMIT.md`).
- rejected: an agent proposed a fixed 256 paths for each invariant; the overseer rejected it for the owner, because it refuses a wide struct whose paths grow only with its written fields (data: `research/investigations/carried-invariants/LIMIT.md`).
- rejected: an agent proposed no limit and proving like paths in groups; the overseer rejected it for the owner, because no grouping is known that keeps each verdict, error place and proof record, and groups split after writes can still double.

### decision map-entries-carry-no-invariant
A map's entries carry no type invariant, a key being no integer offset, so a value read from a map is checked before it is relied on.
- rejected: an agent proposed carrying each entry's invariant with a bound variable over keys; the owner rejected it, because each edge leaving an atomic block would owe it for all entries, clearing a map would need a new postcondition, and checkers would reason on key equality.

### decision range-references-carry-element-invariants
The run a `&[T]` or a `&Run<T>` names carries its elements' type invariants: a call owes them, the callee may use them, and an exit owes them again once the run is written.
- replaced: a range reference carrying nothing was on main; the owner changed it, because a caller could not hand its container on after a callee wrote part of it, and a generic function could not state the clause it needed.

### decision constructions-hold-what-they-are-given
The result of a construction holds what it was given: a box's or frozen object's content, each converted element at its index, and the value at every index of filled storage.
- rejected: an agent proposed covering only the box and the two conversions; the overseer rejected it for the owner, because two safe functions, one filling an array and one creating a frozen object, would still be refused.

### decision certificates-have-three-step-forms
A certificate step is a comparison in parentheses, a named instance at written values, or a comparison multiplied by a named unsigned value.
- replaced: a list of step forms with decimal multiplicities, bare names and multiplied names too was on main; the owner changed it, because one derivation already takes constant multiples and every fact of the state, so those forms prove nothing a comparison step does not.

### decision a-step-names-a-type-invariant-by-its-value
A named step may state a type's invariant as `use NAME(value, ...)`, its name found among the invariants of the first value's type.
- rejected: an agent proposed writing the invariant's relation out as a comparison step; the owner rejected it, because a range invariant's instance is what the step needs, and the type already names it.
