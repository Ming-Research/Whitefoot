# Kernel Specification

## 1. Scope, trusted base and safety statement

This chapter owns the trusted base, the scope of the language this document defines, and the safety statement: three theorems that follow from the rules of the other chapters taken together, and that reject nothing of their own.

## 2. Execution model

This chapter owns the machine the rest of the document judges programs against: values and their equality, storage identity, handles and the objects they name, places and the store; what one step does for each row of the construct table; release; strands and their interleaving; the inputs of an execution and its external history; the four ways the machine stops, which are stuck, a legal wait, resource exhaustion and the end of the execution, and its progress; and the five definitions of root, place, access, strand and race. The machine holds concrete values only, and no fact or proof.

[EXEC-1] A value is the result of one evaluation, and it never changes. Two values are equal exactly when their contents are equal. An aggregate value is a tree that holds no reference. One row of the operation table applied to equal operand values gives equal result values.
Rejection: none.

[EXEC-2] A place is a root and a path. A root is one of four kinds: a binding of one activation, the state of a shared object, a frozen value or a `const`, or a one-word cell. A root's storage identity is not a value: a binding has new storage in each activation of its function, an allocation is new storage each time it runs, and a shared object is a new object each time it is created. A handle is a value that names one shared object; a creation gives an object distinct from every object that exists, and a share gives a further handle to the object its argument names. The store maps each place to the value it holds. The value of a reference variable is a path [REF-1], and in one execution a reference selects one target.
Rejection: none.

[EXEC-3] An access is a read, a write or a consumption of one place, and consuming a place ends the value it and every place under it held. Two accesses overlap when their places overlap [OWN-7].
Rejection: none.

## 3. Lexical structure and canonical form

This chapter owns the lexical structure of source text and the one spelling of each construct.

## 4. Grammar and the construct table

This chapter owns the grammar, whose productions of relations belong to chapter 10, and the construct table: one row for each kind of statement and expression, stating what the construct reads, the value it computes or the identity it creates, its accesses and what each contributes to the declared effect, to the interference of a call's arguments and to the footprint of parallel overlap, where control goes and the obligations it owes.

### Construct table

| Construct | Operands read | Value computed or identity created | Accesses (one or more; each a read, write or consumption with its place) | Declared effect | Call interference | Parallel footprint | Control | Obligations | Owning rule |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |

## 5. Modules, packages and programs

This chapter owns the module graph, packages, and the entry of a program.

## 6. Types and type properties

This chapter owns types, the type property table, name resolution, generics and constants.

[TYPE-12] Every type form has one row of the type property table, and a rule names a type only through a property in that row.

| Type form | Copy | Drop | `==` | Placement | Subscript (slot map injective; contiguous) | Measures | Release does work | Changes by itself | Layout ceiling | Reference origin |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |

Rejection: none.

## 7. Places, ownership and references

This chapter owns the one overlap relation on places [OWN-7], liveness, the derivation of releases, and the validity of references.

## 8. Operations

This chapter owns the operation table, the interval of a value, the domain predicate of each row of the table, and the window operations, each defined as a transformation of the store.

### Operation table

| Operation | Operand types | Result type | Domain (proved in the state before the step) | Result value | Result facts (published once the domain is proved) | Domain predicate |
| --- | --- | --- | --- | --- | --- | --- |

## 9. Functions, calls and effects

This chapter owns the callable boundary, effect rows, `propagate`, recursion and tail calls, and host execution events: a context starts a host call, the host produces its outcome, the context resumes with that outcome, a context ends the execution, or the host terminates it. Each event names its source, its context, the outstanding call it concerns and its change of state.

## 10. Relations and contracts

This chapter owns the one relation language and the five places it is written: `requires`, `ensures`, type invariants, loop and local `invariant`s, and range clauses; the domain atom; and, for each read in a relation, its binding environment, its domain, the version it reads, at entry or at exit, and who proves that domain.

[REL-1] A relation is a Boolean combination of atoms. An atom is a comparison between two affine integer expressions, or a domain atom: the domain predicate of one row of the operation table, the row's selected type arguments in order, the identities of its operand values in order, and a polarity. A range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.
Rejection: none.

## 11. Proof

This chapter owns the state and its meaning, a valuation for each arrival at a point; the entry content of a reference parameter's referent, which is known only on the paths its effect row and contracts read; facts and the conditions under which they hold; the sources of facts; joins and loop headers; the one derivation, its structural ceilings, and a required obligation over a ceiling, which rejects naming that ceiling; certificates; invariants; and the redundancy rules.

[STATE-1] The state at a program point maps places to symbolic values and holds facts about those values, each with the condition, over the branches taken, under which it holds; along one path facts are only added. For each concrete arrival at the point there is a valuation of the symbolic values consistent with that arrival's activation, the current iteration of each enclosing loop and the edges its activation took, under which every place holds the content the state gives and every fact whose condition holds is true. Two distinct symbols show neither that their values differ nor that the objects they name are distinct, and the state holds no fact about object identity.
Rejection: none.

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a `use` certificate and checked by the same derivation.
Rejection: none.

## 12. Concurrency and overlap permission

This chapter owns strands; shared objects, of which a map may be a field; atomic statements, each of which touches one shared object; the order of host effects; and the permission to overlap, judged by accesses and by values, where an author's `apart` over a ceiling is a certificate that fails and rejects, and a permission the implementation tries over a ceiling is only not granted.

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record, and the target-stage obligations of storage layout, discharged once a target is selected [STOR-6].

[DIAG-1] A source-language rejection is one numbered rule, one location and one payload, and the bound unit [PROG-2] and the options of the invocation alone select it.
A location is one value of this closed sum:

1. `SourceBytes`, holding a `SourceCoordinate`, locates a defect that has no offending canonical-tree node or that belongs only to a source boundary;
2. `SourceNode`, holding a `NodePath` and a `SourceCoordinate`, locates a defect at one source-backed canonical-tree node;
3. `BundleRoot`, holding a `NodePath` and a `BundleRootExtent`, locates a whole-unit defect that has no offending source declaration; its `NodePath` is the empty root path, and it carries no source-local byte interval.

A `SourceCoordinate` is the ordinal of one source of the bound unit and a half-open byte interval contained in that source.
The end of a source or of a diagnostic segment [GRAM-2] is the zero-width interval at its source-local ending offset.
A `NodePath` is the sequence of zero-based child ordinals from the root of the finalized compilation unit, and the root's path is empty.
Every source-backed node has one checked source-local extent, and the `SourceCoordinate` of a `SourceNode` lies within the extent of its node: the path names the offending or owning node, and the coordinate names its offending subinterval or boundary.
A `BundleRootExtent` is the ordered sequence of byte extents of the unit [PROG-2], not one span across sources.
A location never fabricates a node or a node path, and a rejection at a nested place also renders the offending segment of its path.
A rule's Rejection line names its location by one of these designators:

| Designator | Location |
| --- | --- |
| the bytes | `SourceBytes` at the interval that the rule's condition selects |
| the construct | `SourceNode` at the node of the judged construct, with the complete extent of that node |
| a named part | `SourceNode` at a child of the judged construct that the grammar or the construct table names, with the complete extent of that child |
| the declaration | `SourceNode` at the node that owns the declaring role [TYPE-6], with the token interval of that role |
| the use | `SourceNode` at the node that owns the using role [TYPE-6], with the token interval of that role |
| a premise node | `SourceNode` at one node that supplied an immediate premise of the failed judgment, with its complete extent; which such node is implementation-defined |
| the failed condition's site | the location that the rule's body gives for its listed condition that failed |
| the bundle root | `BundleRoot` |

A rule may define a further designator in its body, as a value of the closed sum.
The bytes designate only rejections of the stages up to and including canonical rendering [DIAG-4].
A payload is a sequence of fields, and these fields have one meaning in every rule:

| Field | Holds |
| --- | --- |
| instance | the concrete instance of the function or callee whose judgment failed |
| goal | the instantiated relation that was to be derived [REL-1] |
| disposition | exactly one of: unproved, when neither the goal nor its negation is derived; refuted, when its negation is derived; over a ceiling, naming the ceiling of the derivation that the problem exceeds [DER-1]; redundant, when the rejected form adds no fact the program does not already establish, deleting it leaves what the program does unchanged, and the rule's repair deletes it and adds no source |
| residual | what remains of the goal after the derivation |
| origins | the ordered sources of the rejection that the rule names, each a node with its coordinate and role ordinals [TYPE-6] or a prelude declaration with its ordinal [PRE-1] |
| spelling | a datum as the writer writes it, or, for a datum with no source spelling, a description of it in words |
| expected terminals | the ordered set of terminals expected at a failure of the derivation stages [GRAM-1] |
| deciding facts | the facts that decide a refuted or redundant judgment |
| condition | the ordinal of the rule's listed condition that failed |

A rule may define a further field in its body, built from spellings, origins, ordinals and classes of its own.
A rule whose rejection has several conditions lists them in its body in a fixed order, each with its site and its fields; its one Rejection line names the failed condition's site and the field condition, and its list fixes which condition is reported when several fail at one site.
One compiler executable judging the same bound unit with the same options and sufficient resources reports the same rejections, and no time, work budget, resource availability, allocation identity, unordered iteration or scheduling selects a rejection or a verdict.
Byte identity of rejections across implementations is required only where this specification fixes both their selection and their encoding.
An input-envelope failure, resource failure, target-layout failure [STOR-6], compiler-invariant failure, unsupported compiler capability, unavailable semantic judgment, inconsistent internal derivation, backend failure or external-tool failure is a non-language failure: it cites no rule, carries no expected terminals, establishes no source violation, and is never replaced by a guessed source rejection.
Rejection: none.

[DIAG-4] Source is judged in a fixed sequence of named stages, each complete over the unit before the next begins, and a stage runs only when every earlier stage has succeeded.
The stages, in order, are:

1. graph formation, for a program of several modules;
2. lexical formation, terminal membership and segment derivation, in that order within each diagnostic segment [GRAM-2];
3. complete derivation of each source;
4. canonical rendering [FORM-2] of the ordered sources;
5. contract presence;
6. declaration placement;
7. module forms;
8. inventory;
9. resolution;
10. signature closure;
11. interface correspondence;
12. semantic;
13. target, which begins after the checked program is published [DIAG-2] and whose failures are non-language failures [DIAG-1].

Each rule that rejects states in its text the stage that judges it, and a rule with conditions in several stages states the stage of each.
Every segment passes stage 2 by itself, and each segment whose judgment rejects contributes one rejection; once every segment is judged, their rejections are reported together, ordered by source ordinal and then byte offset, and a non-language failure while judging a segment is the only reported stop.
Every other stage reports one rejection, and a rejection of an earlier stage outranks every rejection of a later one, whatever their source positions.
Within a segment in stage 2, and within stages 3 to 7, 10 and 11, the reported rejection is the first in source order, by source ordinal and then byte offset, of the site that its Rejection line names.
Within stages 8 and 9 it is the rejection at the least event key, where an event key is a source ordinal, a byte start, a byte end, a `NodePath`, a role ordinal and a subtoken ordinal: the numbers compare ascending, a `NodePath` compares lexicographically by child ordinal with a proper prefix first, and the two ordinals are compared only when the paths are equal.
Traversal order, allocation identity, map order, logical path and inferred type never take part in this selection, and a stage publishes no partial result, so there is no poison declaration and no partial resolution.
A rejection cites a rule whose rejection premise has been established, and a premise of a child or of a referenced declaration that has not obtained its judgment is never replaced by a guessed rejection of its parent.
Rejections established at once whose immediate offending premise is the same use of the same canonical node are one rejection, which cites the established rule that this specification defines first and is located as that rule states; a rule whose text says it forms no rejection in that situation is not established there.
Within the semantic stage the order among rejections at distinct nodes is implementation-defined: one compiler executable judging the same bound unit with the same options and sufficient resources follows one stable traversal and reports the same first rejection, and no allocation identity, unordered iteration, worker scheduling or backend traversal selects it.
Different conforming implementations may report different first rejections at distinct nodes; neither this freedom nor the precedence at one node changes which programs are accepted or the checked program.
Success is atomic: private scratch judgments may be made in any deterministic order, and no checked program, lowering input, optimization fact, partially accepted declaration or other semantic authority is published unless every judgment of stages 1 to 12 succeeds.
The target stage adds no source rejection, rule citation or semantic authority, and its failures, like backend, linker, runtime-environment and external-tool failures, are outside this order.
Rejection: none.

[DIAG-5] A rejection carries a repair where its rule states that it does, and any other rejection may carry one.
A repair names one or more alternative source changes, each saying what to add, remove or replace and where, selected by the rejected construct, its position and, for a goal, its disposition [DIAG-1].
Carried out as it directs, each alternative lets the rejected judgment succeed at that construct in a state that is not contradictory [STATE-1]; an alternative that does so only when the program meets a condition the checker has neither established nor refuted states that condition.
No alternative writes text that a rule rejects where it is written, or at any use of it, independently of the rest of the program.
A refuted goal's repair therefore changes what reaches the construct, such as its operands, arguments or returned value or the statements and requirements that fix them, or changes the operation or clause that poses the goal, because establishing a refuted goal where the facts that refute it remain makes that point contradictory.
The words of a repair are not specified.
Rejection: none.

[DIAG-3] The toolchain has one request that deletes redundant source: over the sources or the module graph that a check takes, it deletes what the repair of each rejection whose disposition is redundant [DIAG-1] deletes, and it runs only when it is requested, never as part of checking or compiling.
When judging the input establishes a rejection whose disposition is not redundant before any deletion, the request writes nothing and reports that rejection.
Otherwise the request judges the whole unit, collects every rejection whose disposition is redundant, and carries out the repair of each.
It then judges the result again and repeats until no rejection whose disposition is redundant remains; each round deletes source and adds none, so the request ends.
It writes each changed source in place as its canonical rendering [FORM-2].
When a later round establishes a rejection whose disposition is not redundant, the request writes the rounds already done and reports that rejection.
Rejection: none.

[DIAG-2] Successful checking produces one checked program bound to the exact canonical unit: the analysis phase of the program's one IR together with its proof record, which is the only input that may grant lowering authority.
The checked program represents every source operation and every operation the compiler derives for execution, each with the places it reads, writes or consumes and, for a reference, its recorded path and target set [REF-1].
Its proof record holds, for every obligation, its terminal-root identity and the derivation that discharges it [DER-1].
A terminal-root identity is the owning function instance together with the operation's `NodePath`, rule family and conjunct; the call's `NodePath`, callee and requirement `NodePath`; or the postcondition's `NodePath` and relation ordinal; display symbols are never identity.
The proof record also holds each permission to overlap that a derivation granted [PAR-1], whose absence grants nothing and changes no verdict, and one target-domain obligation at each runtime-sized allocation and element-address operation [STOR-6].
No accepted operation carries an implicit runtime check or an elimination disposition: every obligation is discharged at its owning node before lowering or the source is rejected.
A relation of a contract [REL-1] has no executable form: it is represented only by its derivations and is erased before lowering.
Target lowering discharges each target-domain obligation from the selected target and the checked layout, allocation and bounds facts before emitting the governed operation, and never replaces a missing proof with a runtime guard [STOR-6].
Compilation with and without optimization facts keeps every source judgment, erases the same proof-only syntax before lowering and discharges the target-domain obligations identically; an optimizer fact discharges no target-domain obligation.
Every fact the checker has discharged may be supplied to the backend, as target attributes, instruction flags, metadata or assumptions, such as the disjointness of one call's places [EFF-5], the independence of permitted parallel work [PAR-1], a reference's validity and extent [REF-2], a discharged bound [OP-4] and a discharged integer domain [OP-17], the last licensing a no-wrap flag.
A supplied fact adds no runtime branch, lock, dependency or scheduling edge, its absence changes no verdict and no emitted behavior, only a fact the checker discharged may be supplied, never one a writer states, and a supply authorizes no second lowering path and no other acceptance.
The proof state is failure-atomic: no fact, summary, partial discharge, checked function or lowering input leaves semantic scratch until every premise of its judgment has succeeded, a requirement enters a callee only after the caller has discharged that call's complete instantiated requirements, runtime argument values establish nothing, and any failure discards the whole prospective checked program and every unpublished derivation root.
The proof state and its diagnostic derivations come from one source-semantic walk.
Every accepted fact has one constructor that this specification enumerates and the direct parents that constructor uses, and no runtime value, compiler-generated record, optimizer result or written conclusion supplies another route into the state.
Every parent precedes its child, every retained node is reachable from a required root, and finalization performs one reachability traversal and one remapping of identities.
An implementation chooses its private layout, but it creates no other acceptance-bearing route, omits no source fact to reconstruct it after publication, re-runs no function under a mask and consults no second checker.
A callee's summary is referenced by its concrete instance and postcondition occurrence, and a caller never imports a callee's local node identity.
The checked program is private compiler state: its layout, allocation strategy, dense identities, grouping and internal order where this specification fixes none are implementation-defined.
A diagnostic or debug projection only explains: it establishes no source fact, grants no lowering authority, and is never reloaded or checked as a second acceptance step.
The language defines no runtime proof-failure report that a writer can reach, because every obligation a writer sees is discharged before lowering or rejects the source.
An implementation may report unavailable resources, failures of the trusted base or compiler failures on channels of its own, and none of them is a source-language outcome or may be mistaken for a successful judgment.
Rejection: none.

[STOR-6] Concrete target layout is an obligation of the target stage [DIAG-4], after complete source acceptance and monomorphization.
It neither supplies nor replaces a source judgment of type formation, ownership, recursion or monomorphization, and an unavailable earlier judgment remains an unsupported compiler capability [DIAG-1].
The selected target is the exact backend target and ABI that the compiler executable and the options of its invocation fix; it is not a source declaration, a source fact or a part of the unit's identity [PROG-2].
A target-independent checked program and IR may precede this obligation, and the compiler selects the exact target and ABI before it emits any form whose object layout, allocator ABI or address arithmetic depends on one.
For every concrete representation and compiler-generated target object that ordinary materialization without optimization facts contains after monomorphization, the compiler computes size, alignment, field and payload offsets, element stride and padding under the target's ABI with checked mathematical arithmetic, statics, complete stack frames with their slots and temporaries, and call and return objects included.
An omission that ordinary lowering without optimization facts makes creates nothing to check, and neither optimizer facts nor dead-code elimination with them shrinks this set or changes its success.
Each result is checked against the allocation, ABI and address-index domain in which its object or value is used.
A required result that is not representable stops target compilation before it emits target-dependent output that contains it, and the compiler never wraps, truncates, underallocates, reduces alignment, changes the storage class [TYPE-12], emits an unrepresentable materialization in the expectation that an optimizer will erase it, or forms target addresses from it.
For a runtime-sized allocation the descriptor and element layout are checked statically as above, and the type property table states the further checks of each runtime-capacity form [TYPE-12].
Every byte count an allocator receives has one exact value-preserving target representation, and the allocator receives exactly that value.
Every emitted address computation is proved valid for every runtime value that reaches it: each runtime index and each scaled byte offset it uses has an exact value-preserving representation in the target's address-index domain, and scaling and offset addition do not wrap.
A bounds judgment [OP-4] together with an established complete-object-layout or successful-allocation invariant may discharge these obligations, and a backend's implicit narrowing does not.
When target qualification cannot establish one of these facts, target compilation stops before emitting the governed allocation or address operation.
Each such stop is a target-layout failure [DIAG-1], not a source rejection, a bounds failure, a runtime proof outcome or a resource-availability failure; it cites no rule, and no runtime guard takes its place.
The representability judgment covers complete generated frames but predicts no available stack capacity, which depends on call depth, recursion, the caller and the environment, so the language defines no numeric frame ceiling per array, per object or per function.
A tool or a selected target may stop compilation at a frame-capacity or resource limit of its own as a non-language failure [DIAG-1], which does not replace the representability judgment.
Exhaustion during execution is inside the trusted base [SCOPE-3]: it adds no source effect or proof fact and authorizes no hidden promotion to the heap.
Rejection: none.
