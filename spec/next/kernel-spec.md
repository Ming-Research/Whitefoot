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

[REL-1] A relation is a Boolean combination of atoms. An atom is a comparison between two affine integer expressions; a domain atom: the domain predicate of one row of the operation table, the row's selected type arguments in order, the identities of its operand values in order, and a polarity; a variant atom, which compares the variant a value holds with one named variant; a value equality between two values of one type that has `==` and is not an integer; or an `unchanged` atom, which compares two versions of one place. A range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.

```wf-ebnf REL-1
contract_block   := "contract" "{" contract_define* requires_clause* ensures_clause* "}"
contract_define  := "define" IDENT "=" relation ";"
requires_clause  := "requires" (relation | range_clause) ";"
ensures_clause   := "ensures" ("when" result_route ":")? (relation | range_clause) ";"
result_route     := (IDENT "is")? TYPEID "(" fieldbind ("," fieldbind)* ")"
type_invariant   := "invariant" (IDENT "(" IDENT ")" ":" relation | "(" IDENT ")" ":" range_clause) ";"
header_invariant := "invariant" (IDENT ":" relation | range_clause)
invariant_stmt   := "invariant" IDENT ":" relation (";" | "{" proof_use+ "}")
relation         := truth_call
                  | affine_expr (clause_op affine_expr | "is" "not"? TYPEID | "unchanged")?
truth_call       := truth_row "(" relation ("," relation)? ")"
truth_row        := "band" | "bor" | "bxor" | "bnot"
clause_op        := "==" | "!=" | "<" | "<=" | ">" | ">="
                  | "+defined" | "-defined" | "*defined" | "/defined" | "%defined"
range_clause     := "forall" IDENT "(" range_binder ("," range_binder)* ")"
                    ("when" relation ("," relation)*)? ":" relation ("," relation)*
range_binder     := IDENT "in" affine_expr ".." affine_expr
affine_expr      := affine_term (affine_add_op affine_term)*
affine_term      := affine_factor ("*" affine_factor)?
affine_factor    := atom | call | "(" affine_expr ")"
affine_add_op    := "+" | "-"
```

The productions above are this chapter's; `atom`, `call`, `place`, `fieldbind`, `proof_use` and the terminals belong to chapter 4's grammar, which names the four `truth_row` spellings as terminals of their own and admits none of them as the callee of a `call`, so a relation that begins with a truth row is a `truth_call`.
A comparison compares the mathematical values of its two sides. A domain atom is written as one infix `defined` row between two values, or as a value that is one domain query row [OP-17] applied to values; a domain atom written in a relation has positive polarity, and `bnot` of it has negative polarity.
A variant atom `e is V` compares the variant tag of the value e, whose type has variants, with V's number in the declaration order of those variants, and `e is not V` holds where they differ. `==` between two values of a type whose TYPE-12 row has `==` and which is not an integer compares their corresponding integer parts and variant tags, each part through a payload of variant V compared where both values hold V, and `!=` is its negation. `P unchanged` is the comparison of versions [MSR-3] states.
A truth row [OP-17] applied to relations combines them: `band`, `bor` and `bxor` take two relations and `bnot` one, and a combination nests to any depth.
A definition names the relation or the value its right-hand side states; its name stands for that right-hand side, substituted before formation, in each later definition and clause of its block.
A range clause `forall NAME(x in a..b, ...) when g1, ...: c1, ...` holds when, for every tuple of integers each within its half-open range, each conclusion c holds wherever every guard g holds and the reads that conclusion depends on are defined [REL-4].
Rejection: none.

[REL-2] A value in a relation is a constant, a read, or the result of an operation table row whose domain holds for every operand of its operand types, applied to values; an affine expression combines values with `+` and `-`, and with `*` where at least one of its two factors is a constant expression.
- A constant is a typed integer literal, a named const [CONST-2] or an integer const generic [MSR-6]. A constant expression is an affine expression whose values are all constants; it folds to one mathematical integer, exactly, with no bound on its size.
- Every integer value is its mathematical value, whatever its width and signedness, and the two sides of a comparison need not have one type. A row that converts between integer types is a row like any other.
- A row whose domain does not hold for every operand [OP-17] enters a relation only through its domain atom; its result is no value of a relation.
- `+`, `-` and `*` in a relation denote the mathematical operations and are no row of the operation table, so they owe no domain. `+` and `-` associate from left to right, and parentheses group.
- A read is a root followed by steps: a field selection, a payload selection `.V.f` naming a variant V and one of its fields, a referent selection `^`, a subscript by a value, and, as the last step, a measure that the selected value's TYPE-12 row has. Each field selection is accessible where the relation is written [MOD-5]. The roots each place admits are REL-3's.
- A read whose value is a truth value is a relation only as the operand of a variant atom.
- A relation is formed over at most 4096 expression nodes once its definitions are substituted.
- A relation evaluates nothing: it reads and writes no storage, moves and borrows nothing, adds no effect, and is erased before lowering, with no operation, branch or instruction of its own.
Rejection: none.

[REL-3] Each place a relation is written in has one row of the place table, which gives the roots its reads begin at, the version each root is read at, the state that proves each read's domain outside a range clause, what an instance substitutes for the roots, and the points where an instance is owed.

| Place | Roots | Version read | Domain of a read proved in | An instance substitutes | Owed at |
| --- | --- | --- | --- | --- | --- |
| requirement | the parameters, named consts, const generics, the block's definitions | entry [MSR-3] | the function's entry state after its earlier requirements | the arguments' values before the call | each call of the function, in the caller's state before the call's transfer, each requirement on its own, in written order |
| postcondition | the roots of a requirement, each result binder, and a route's field binders in place of its routed result binder | a parameter by [MSR-3]; a result binder at the exit | the selected exit's state; a read at the entry version in the function's entry state | at an exit, the body's values there; at a call, the arguments' values before the call, the result and the written referents after it | each exit of the body its route selects [REL-6]; each clause in written order, and for each clause its selected exits in source order |
| type invariant | its binder, a value of the type that declares it | the value the site gives | the state of a function whose one parameter is the binder, after the declaring type's earlier invariants | the value at the site | each formation of a value of the declaring type; as a requirement after the written requirements, each parameter of that type or a reference to it; as a postcondition after the written postconditions, each result of that type and the exit version of each written reference to it; for an own parameter or result whose type has variants, each invariant with no bound variables over each variant field of that type, where the value holds that variant, after those above; and each edge leaving a block that holds a value of that type as a shared object's state [SHARE-2]; at a function's boundary in parameter or result order, then variant and field order, then the type's declaration order |
| loop header invariant | the bindings live before the loop and a counted loop's binder | the header's current values | each input of the header: its entry and each next-header input | the input's values | the header's base input and each next-header input, all of its invariants as one batch [STATE-2]; the inputs in source order and the invariants in written order |
| local invariant | the bindings live where it is written | the current values | the entering state | the current values | its point |

- A definition reads the roots of the requirement row and the earlier definitions of its block.
- A range clause's bound variables join the roots of the place it is written in; each is in scope in the ranges after its own, in the guards and in the conclusions. Its name is a fact's name: a requirement's or a postcondition's in the function's signature scope, a loop header invariant's in the header's scope, and a type invariant's among its declaring type's invariant names.
- A type invariant's positions are those of the function instance after substitution [FN-2], so a position written as a type parameter bound to the declaring type is one of that type. A function whose definition the build supplies [SCOPE-3] owes its parameters' type invariants as requirements and gains none as postconditions.
- In a generic function a relation is formed at its symbolic instance, a value whose type is a type parameter taken as an integer, and again at each concrete instance, where `==` over a type that is not an integer is REL-1's value equality. A concrete instance in which such a value's type is one its use does not admit is inactive: it is owed nowhere and holds nowhere.
Rejection: none.

[MSR-3] A relation reads a parameter at its version at the function's entry, and a postcondition reads the referent of a reference parameter whose declared row writes it at two versions: a read through the parameter at its version at the selected exit, and a read under the entry former `entry(p ...)` at its version at entry.
- The entry former's IDENT is a reference parameter whose row writes it, and the former appears only in a postcondition. The steps inside the former apply before those after it, so `entry(buf^.len)` and `entry(buf)^.len` are one read; the former is no runtime value or copy.
- A parameter passed by value is read as the value its caller passed, the places below it included.
- `P unchanged` compares the version P selects at the exit with the version the same selection held at entry, each subscript read as written; it needs no `==` in the type's TYPE-12 row and admits any selected type.
- The entry and exit versions are distinct values even where their contents are equal.
- A declaration whose definition the build supplies [SCOPE-3] reads its parameters with the same spelling and the same versions.
Rejection: none.

[REL-4] A read is defined where each of its subscripts selects an existing slot of the subscripted value [TYPE-12], each payload selection selects the variant its value holds, and each referent selection follows a valid reference [REF-2].
- Outside a range clause, and in a range clause's ranges, each read's definedness is owed in the state REL-3's row names for the read's place, before the relation's own instance [REL-6].
- Inside a range clause, the guards' and conclusions' reads owe nothing. The reads a conclusion depends on are the reads its clause's ranges and guards form and the reads it forms itself; an instance of the clause states each conclusion where every read it depends on is defined, so two conclusions that read payloads of different variants each hold where their own variant is held. The reads of `P unchanged` include its entry selection.
Rejection: none.

[REL-5] A relation written at a place is formed exactly when every condition below holds:
1. each form is one REL-1 and REL-2 admit, each read begins at a root the place's REL-3 row admits, and each field selection is accessible [MOD-5];
2. a variant atom's operand is a read whose type has variants and V is one of them, a value equality's two sides have one type whose TYPE-12 row has `==`, and the entry former and `unchanged` read a referent with two versions [MSR-3];
3. a route names one result of the function whose type after substitution has variants, one variant V of that type and distinct declared fields of V, each bound to a fresh name; it may leave out the result's binder exactly when one result has that type;
4. a type invariant's declaring type declares no generic parameters, is not opaque, and has each field private or public and readonly [MOD-6]; its invariant names are distinct, and its relation reads its binder;
5. a range clause has one or two bound variables and at least one conclusion, and no conclusion requires two variants at one key or a variant its guards exclude: a conclusion requires the variant of each payload selection in its own reads and its guards' reads and of each guard `e is V`, and excludes the variant of each guard `e is not V`, keyed by the read up to the value with variants, two keys being one exactly where they are written identically after formation;
6. a contract block holds at least one requirement or postcondition;
7. at an instance whose entry state is not contradictory [STATE-1], each written postcondition and each unrouted type invariant postcondition is selected by at least one exit of the body.
Rejection: [REL-5] at the smallest node whose condition fails, payload the place, the condition it fails and the form.

[REL-6] At each point where a place's REL-3 row owes a relation, its instance, with the row's substitution made, is an obligation derived in the state at that point [DER-1], and so is the definedness of each read REL-4 owes there.
- A requirement derived at a call adds no fact for a later requirement; a call owes every requirement of its callee, a contradictory one included, and nothing reaches the callee's transfer before all of them are derived.
- An unrouted postcondition is owed at every exit the caller continues from, error exits included. A routed postcondition is owed at each exit whose returned value may hold its variant, in the state where it holds that variant, and at no exit whose returned value holds another variant; a route whose variant is the error variant is owed at each error exit.
- A function formal's contract binds each actual bound to it [FN-4]: each of the actual's requirements is derived from the formal's requirements, and each of the formal's postconditions from the actual's postconditions or, for a postcondition that an integer read ends equal to its entry value, from the actual's row writing nothing that overlaps that read [OWN-7].
- An invariant's instance is derived by chapter 11, a written certificate included [PRF-1].
- A function whose definition the build supplies has no exit that owes its postconditions [SCOPE-3]. Recursion, forward calls and every concrete generic instance owe and receive relations by this same rule, and where a derived instance holds as a fact is [STATE-2]'s.
Where instances owed at one site are not derived, the rejection names the first in the order the place's REL-3 row gives, requirements before postconditions; among sites, the order of chapter 13 selects one [DIAG-1].
Rejection: [REL-6] at the site the place's REL-3 row names, payload the place, the relation's clause, the instance and its first atom not derived.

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
