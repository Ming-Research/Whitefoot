# Kernel Specification

## 1. Scope, trusted base and safety statement

This chapter owns the trusted base, the scope of the language this document defines, and the safety statement: three theorems that follow from the rules of the other chapters taken together, and that reject nothing of their own.

## 2. Execution model

This chapter owns the machine the rest of the document judges programs against: values, places and the store; what one step does for each row of the construct table; release; strands and their interleaving; the inputs of an execution; and the five definitions of root, place, access, strand and race. A running atomic statement holds a handle on the shared object it updates.

[EXEC-1] A value is the result of one evaluation, and it never changes. An aggregate value is a tree that holds no reference. The same pure operation applied to the same operand values gives the same value.
Rejection: none.

[EXEC-2] A place is a root and a path. A root is one of four kinds: a binding of one call, the state of a shared object, a frozen value or a `const`, or a one-word cell. The store maps each place to the value it holds, and the value of a reference variable is a path [REF-1].
Rejection: none.

[EXEC-3] An access is a read or a write of one place, and consuming a place is a write of it and of every place under it. Two accesses overlap when their places overlap [OWN-7].
Rejection: none.

## 3. Lexical structure and canonical form

This chapter owns the lexical structure of source text and the one spelling of each construct.

## 4. Grammar and the construct table

This chapter owns the grammar, unchanged from the active grammar, and the construct table: one row for each kind of statement and expression, stating what the construct reads, the value it computes, its accesses, where control goes and the obligations it owes.

### Construct table

| Construct | Operands read | Value computed | Accesses (read, write, consume, each with its place) | Control | Obligations | Owning rule |
| --- | --- | --- | --- | --- | --- | --- |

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

This chapter owns the operation table, the interval of a value, and the window operations, each defined as a transformation of the store.

### Operation table

| Operation | Operand types | Result type | Domain obligation | Result value | Facts between the result and the operands |
| --- | --- | --- | --- | --- | --- |

## 9. Functions, calls and effects

This chapter owns the callable boundary, effect rows, `propagate`, recursion and tail calls, and the host call model.

## 10. Relations and contracts

This chapter owns the one relation language and the five places it is written: `requires`, `ensures`, type invariants, loop and local `invariant`s, and range clauses.

[REL-1] A relation is a Boolean combination of comparisons between two affine integer expressions, and a range clause adds one bounded `forall` outside such a combination. Every place that states a relation uses this one language.
Rejection: none.

## 11. Proof

This chapter owns the state and its entry content, where the content of a reference parameter's referent is known only on the paths its effect row and contracts read; the sources of facts; joins and loop headers; the one derivation and its three ceilings; certificates; invariants; and the redundancy rules.

[STATE-1] The state at a program point maps places to symbolic values and holds a set of facts about those values, and along one path facts are only added.
Rejection: none.

[DER-1] An obligation is a relation that must be derived at one program point, and one derivation, fixed and terminating, derives every obligation. A harder proof is written as the steps of a `use` certificate and checked by the same derivation.
Rejection: none.

## 12. Concurrency and overlap permission

This chapter owns strands, shared objects, atomic statements, each of which touches one shared object, the order of host effects, and the permission to overlap, judged by accesses and by values.

## 13. Rejections, diagnostics and checked compilation

This chapter owns the common model of a rejection, the order across rules, the command that deletes redundant source mechanically, and the authority of lowering, which comes from the analysis phase of the program's one IR together with its proof record.
