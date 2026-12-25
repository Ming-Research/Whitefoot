# Modules and types

The proofs about modules, names, types, generic instances, layouts and the operation table (parts L2, L3, L5 and L13 of the model).

### decision l5-statements-reading-prelude-enums-speak-of-a-programs-inventory
Part L5's statements that read prelude enums' values, `AccumulationIdentityBool`, `AccumulationIdentityLaws` and `ResultsInResultType`, speak of a program's inventory (`Inventory.of`), as L3's do.
- rejected: an agent proposed keeping every inventory with a premise that it declares `Bool` as the prelude does; the owner rejected it, because it needs a new definition that every proof reading the two statements carries, for a generality no program uses.
- rejected: an agent proposed keeping `ResultsInResultType` over every inventory with a premise that it holds the prelude's declarations; the owner rejected it, because no other statement of the model takes a premise of that form.
- rejected: an agent proposed rows that give a `Bool` or a `Result` admitting their operand types only at an inventory that declares it; the owner rejected it, because it changes the model's selection of rows, while the specification's prelude is always there.

### decision l5-window-facts-speak-of-admitted-applications-and-layouts-that-read-back
Part L5's `WindowRowFactsSound` speaks of an application its row's Operand types cell admits, under any layout that gives a head exactly to a ring and reads back each window it stores.
- rejected: an agent proposed adding only the premise that the row admits the application, and stating it of the machine's layout alone; the owner rejected it, because the rows and the statements about them take any layout, and the machine's layout's round trip has to be proved either way.

### decision lean-source-typing-requires-source-records
`ModulesPass` needs raw verdicts, recorded interfaces, unfilled typing, own-file qualified uses, full token streams, parts and name classes by kind, const names not foreign keys, IDENT module paths.
- rejected: an agent proposed proving the syntax projection before stating the module result on its output; the architect rejected it for the owner, because every typing proof that reads the result would wait for the projection across chapters.
- rejected: an agent proposed computing const slots by declaration kind instead; the architect rejected it for the owner, because it changes chapter 6's own definitions, every merged proof that reads const slots would need rechecking, and the grammar fact would be hidden in a computation.
- rejected: an agent proposed the record parts premise for functions only; the architect rejected it for the owner, because the same gap would stay in structs, interfaces and the other forms, whose fields and members the value type and const source proofs read.
- rejected: an agent proposed deriving the exclusion from the argument-kind check, with no name-class premise; the architect rejected it for the owner, because the premise is a cheap local exclusion on programs the grammar admits, while the derivation costs about 500 more lines.

### decision lean-source-format-composes-from-items
The Lean source format proof composes item readers' local obligations over derived files separately from the readers and their integration with execution and conformance.
- rejected: an agent proposed leaving the conversion to the full conformance work and proving its format afterwards; the architect rejected it for the owner, because a missing field found during the proof could force changes to the conversion and the chapters already using it.
- rejected: an agent proposed implementing the shared representation, all readers and the proof together; the architect rejected it for the owner, because every part would wait for the slowest proof and one review would span several chapters.

### decision lean-type-checks-erase-typing-results
Chapter 6 erases derived calls, types and access uses before judging each module, while chapter 5 checks access on the typed records.
- rejected: an agent proposed proving each lookup, typing operation and check independent of the added results; the architect rejected it for the owner, because avoiding a pass over the records would require maintaining those proofs through every change to the readers.

### decision lean-fn6-reports-share-argument-children
Only the Lean model's FN-6 report prints the changed argument as a table with one row per distinct subterm and an ordered reference for each child position.
- rejected: an agent proposed changing the default printing of every generic argument in Lean; the architect rejected it for the owner, because unrelated diagnostics and debugging output would change too.

### decision lean-fn6-keeps-supplying-occurrences
The Lean model's FN-6 graph keeps both the enclosing use and the supplying type or call on each dependency, with distinct sites for equal types written in different places.
- rejected: an agent proposed looking up supplying types only when reporting an error; the architect rejected it for the owner, because the graph would lose separate occurrences and reporting would have to recover them and prove the correspondence again.

### decision lean-prelude-classes-follow-the-declarations
L3 checks advertised prelude types against fixed declarations and Run, gives advertised values no class, and admits extra classes only for constructors and built-in bounds, variants of fixed enums.
- rejected: an agent proposed requiring evidence that the toolchain's prelude classes agree with the language declarations; the architect rejected it for the owner, because each user of the module theorem would carry that premise through to the safety proof.

### decision lean-declaration-text-preserves-identity
Lean collects each module once, recognizes host types by their full standard library identity and keeps package, module and name boundaries in the text used to read back declarations.
- rejected: an agent proposed reading structured identities directly and dropping text uniqueness; the architect rejected it for the owner, because that changes shared interfaces and proofs and leaves other readers of declaration text to distinguish declarations separately.

### decision l3-scope-uses-original-module-reports
L3's module verdict proof supplies the scope proof with the original program's TYPE-9 placement reports.
- rejected: an agent proposed proving the transfer of placement reports in the scope work; the architect rejected it for the owner, because that would repeat the module selection proof.

### decision l3-scope-takes-raw-exchange-operand-types
L3's argument expansion proof supplies the scope proof with the types of raw exchange operands from the written callback paths and the module verdicts.
- rejected: an agent proposed proving in the scope work that raw exchange arguments correspond to their expanded arguments; the architect rejected it for the owner, because that correspondence belongs to the argument expansion proofs and would add an estimated 600 to 1200 lines here.

### decision const-application-expansions-take-non-nominal-heads-as-a-statement
L3's const application proof takes expansion of the items on a non-nominal type head as a shared statement, proved with the expansion of written arguments.
- rejected: an agent proposed a separate item for non-nominal heads; the architect rejected it for the owner, because both items would have to relate chapter 6's executable expansion to the model's expansion judgment.
- rejected: an agent proposed proving this case in the const application proof; the architect rejected it for the owner, because that would roughly double the proof and duplicate work on written arguments and reports.

### decision l3-root-fields-take-traced-consts
L3's proof that layout descendants of a concrete root stay concrete uses the shared statement `ConstsTraced` to locate the sources of const arguments in written field types.
- rejected: an agent proposed proving the sources of field consts in the field proof itself; the architect rejected it for the owner, because it would duplicate the work on nested applications, forwarded interfaces and bindings in the proof of `ConstsTraced`.
- rejected: an agent proposed a separate open statement for field consts; the architect rejected it for the owner, because it would state the same fact twice and the field proof would have to switch to `ConstsTraced` later.

### decision lean-entry-walks-report-unfinished
The Lean model passes fuel separately to entry walks, and both `check` and `composes` return `unfinished` without a verdict when a required walk does not finish.
- rejected: an agent proposed well-founded walks under a structural bound from chapter 6, proved never to cut a walk after module checks pass; the architect rejected it for the owner, because chapter 6 would also state a rank bound and each of three walks would need a bound and a termination proof.

### decision lean-release-search-uses-finite-owned-parts
L3 decides release work on substituted types and guarantees termination for applied types in regular inventories, with no termination promise for unchecked recursive growth.
- rejected: an agent proposed computing a structural bound that also ends the search on invalid declarations; the architect rejected it for the owner, because the callers need only the finite closure of owned parts and computing a bound would need a further proof.

### decision entry-walk-completion-uses-typed-interfaces
For L3's parts and entry walks, only the sufficient-fuel proof needs operations to preserve complete, in-scope types and prelude signatures to elaborate to such types in their own scope.
- rejected: an agent proposed proving completion for arbitrary external type results; the architect rejected it for the owner, because missing arguments and unbound parameters would require a separate finiteness and readback proof.

### decision const-argument-sources-take-local-premises
L3 proves const reports even for incomplete records, traces sources under complete expansion and local group and binding conditions, and verifies receivers when head lookups agree.
- rejected: an agent proposed requiring complete expansion, valid groups, acyclic binding paths and lookup agreement throughout the program for every guarantee; the architect rejected it for the owner, because a missing argument elsewhere would block even the lookup failure guarantee.

### decision const-application-sources-are-proved-separately
L3 gives the instance and written evaluation proofs one statement about open and closed const applications, composed from statements about expansion, source positions and receiving declarations.
- rejected: an agent proposed adding these facts to the binding and application proof; the architect rejected it for the owner, because that proof would also have to establish lookup agreement and the kind of each receiving parameter.
- rejected: an agent proposed proving the declaration facts together with the instance checks; the architect rejected it for the owner, because those proofs can proceed in parallel through one shared statement.
- rejected: an agent proposed delivering the model corrections and all three proofs together; the architect rejected it for the owner, because other proofs would wait for the corrections and one review would cover all the proofs.
- replaced: a statement about symbolic const applications only was on main; the architect changed it for the owner, because the written evaluation of closed arguments needs the same facts at their applications, which the proofs read without closedness.
- rejected: an agent proposed a separate statement for closed arguments; the architect rejected it for the owner, because a new item would prove the same three facts again for another kind of argument.

### decision lean-unresolved-constructors-keep-their-children
L3 reads a complete constant construction whose head or arguments fail as an unevaluable value with its field names and children.
- rejected: an agent proposed recording failed constructions and their dependencies separately; the architect rejected it for the owner, because the module check would have to join those records and prove that they correspond to every nested occurrence.

### decision l3-layout-search-accounts-for-excluded-fields
For a reachable layout cycle L3 requires a report or, only outside `Regular`, an excluded reachable field with a potentially growing argument and a dependency path back to its owner.
- rejected: an agent proposed requiring completeness only for well-formed source records with valid generic recursion; the architect rejected it for the owner, because a missed cycle on incomplete records would need no explanation and every consumer would first have to establish source formation.

### decision l3-layout-reports-keep-the-whole-cycle
L3 checks the draft's full ordered layout cycle even when its length grows exponentially, leaving structural limits on expansion and the cost proof to the work on generics.
- rejected: an agent proposed waiting for structural limits before correcting the layout model; the architect rejected it for the owner, because that would delay the fixes for missed cycles and wrong sites and the proofs will still apply to programs within those limits.

### decision l3-module-checks-share-a-restricted-input
L3's module checks share an input that limits record reads to the module and reachable interfaces, and a separate proof recovers the original program's reports on success.
- rejected: an agent proposed passing the whole program to each check and proving its independence from other modules' bodies separately; the architect rejected it for the owner, because every new or changed read would need that proof even for malformed inputs.

### decision l3-lookups-place-the-found-module
L3's lookup proof shows that a covered lookup in a retained scope finds a declaration only of the target module or a request, and the typing proof reads it from `Lookups`.
- rejected: an agent proposed proving in the typing work that the requests cover the dependency closure and the bundle's selection; the architect rejected it for the owner, because it would repeat the lookup proof's reasoning, an estimated 600 to 1,000 lines.

### decision l3-restricted-lookups-state-their-targets
L3's restricted-input lookup statement also states that retained lookups reach retained declarations and that group paths resolve alike, which the lookup proof proves.
- rejected: an agent proposed proving them in the expansion proof; the architect rejected it for the owner, because the facts are then derived once and the expansion proof need not wait for the lookup proof.

### decision l3-argument-kinds-and-scope-take-complete-records
L3's function argument kinds and all argument scope conclusions take the program's complete records, from which they read that no binding declares a generic.
- replaced: a local premise that only the bindings an argument's tokens select declare no generic was on main; the architect changed it for the owner, because it missed a binding entered through another entry's member name and kept a description of entry paths beside the expansion rules.
- rejected: an agent proposed keeping the local premise and adding the member-name route; the architect rejected it for the owner, because a later route of the expansion could be missed again and relating expansion nodes to written tokens would add several hundred lines.
- rejected: an agent proposed relating expanded function nodes to written tokens without the record shape; the architect rejected it for the owner, because it adds several hundred to over a thousand lines with no known counterexample and may fail on some malformed record.

### decision l3-argument-kinds-take-construction-headers-as-a-statement
L3 proves, from TYPE-5's rejection of an undeclared variant and the listed interface records, that every construction a passing declaration makes names an identity with a header.
- rejected: an agent proposed rejecting such a callee in the model's argument checks with a rule and condition of its own; the architect rejected it for the owner, because the model would decide language behavior without the specification, and the construction report proof would grow.
- rejected: an agent proposed a local premise that the constructed type has a header, supplied by four merged consumers; the architect rejected it for the owner, because four merged proofs would change and the scope type proof could not supply it before the draft gives the rule.
- replaced: Taking this fact as an open statement was on main; the owner changed it, because the draft now rejects a construction whose type declares no such variant, as the compiler does, and the statement can be proved.

### decision lean-types-and-keys-hold-function-arguments
The Lean model's nominal types hold type, const and function arguments in three lists, and type equality, substitution and instance keys compare all three.
- replaced: types without function arguments, with L3's key and nominal checks ignoring those in nominal arguments, was on main; the architect changed it for the owner, because the model accepted a table built with one hash function where another's was required, which the specification refuses.
- rejected: an agent proposed one list of all three kinds in written order; the architect rejected it for the owner, because every definition and proof that takes a type or const argument by position would be rewritten, the operator and property table proofs among them, with no gain for checking.

### decision lean-instance-identity-assumes-nominal-argument-order
L3's key stores a nominal argument's types, consts and functions separately, so its identity law assumes matching kind order inside nominal arguments of the same declaration and retained length.
- rejected: an agent proposed storing the kind order in the key; the architect rejected it for the owner, because distinguishing orders FN-2 already refuses would change the type representation and its readers and require their proofs to be checked again.

### decision lean-reachable-instance-keys-agree-across-views
Every L3 view assigns each reachable instance the model's concrete key, so the same full request can be traced to the same closure row in every view.
- rejected: an agent proposed tracing requests only in the view used to recover the closure rows; the architect rejected it for the owner, because another view could assign the request to another row and the report proof would lose its guarantee about the requester.

### decision lean-model-forms-the-standard-librarys-graph
The Lean model's bound unit forms the standard library's graph, as it forms every package's, once a program selects a module of it, after the program's own graph.
- rejected: an agent proposed keeping the model and taking ordered standard library rows as a premise of the statements and of `Regular`; the architect rejected it for the owner, because the safety theorem would assume a fact of the toolchain's library and the model would disagree with MOD-10.

### decision the-lean-model-proves-call-target-selection
The Lean model selects a bundle's standard library modules by resolving its written paths in their roles and proves `CallTargetsSelected` for L3.
- replaced: taking `CallTargetsSelected` as a premise of `InstancesFinite` was on main; the architect changed it for the owner, because the safety theorem needs a proof that selection covers written uses and the types of constants they read.
- rejected: an agent proposed correcting bundle selection while splitting the instance finiteness proof; the architect rejected it for the owner, because moving typing helpers into the modules part and changing its model and fixtures would delay the split.

### decision l3-table-source-facts-are-stated-apart
L3's facts about the sources of module tables are a statement of their own, apart from the expansion statement.
- rejected: an agent proposed stating the field parameter bound and elaboration provenance as new clauses of the expansion statement; the architect rejected it for the owner, because it adds those obligations to the expansion part's proof while that part is in progress.
