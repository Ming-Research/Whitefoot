# Modular compilation with incremental verification and optimization

This is the architecture behind the modular decisions in the live
[language](../../../design/language.md) and [compiler](../../../design/compiler.md)
design trees, not implemented language behavior. Its
requirements are independent module compilation, incremental work from source
checking through optimized object generation, ordinary final linking, and
runtime optimization that is not
artificially limited by source module boundaries. The active specification
remains authoritative until it is amended. The inspected baseline is
`0f22b026b062c36ef2f8ce9c725ee4307e1fda64` (kernel v0.69).

This investigation owns the architecture, its alternatives, external evidence,
and selection criteria. Keep it as the grounds for those decisions and the
eventual specification amendment; revise it in place when evidence changes the
proposal.
Remove it only after its grounds are superseded or preserved elsewhere and it
contains no unique useful evidence.

The proposed dependency authority is one project-root graph file containing
ordered module declarations and their exact direct dependencies. Directory
paths still determine names and implementation ownership, but no longer
determine dependency direction. Earlier-only references certify acyclicity;
changing the declared graph does not itself rename modules. The complete
proposed grammar is qualified separately from its semantic implementation.

The [complete source specimen](demo/README.md) makes this direction concrete:
five modules form a fixed-capacity job queue, a function-kind batch consumer,
an allocation-free entry and a heap-using tool. It includes every interface
and body, the root graph, a reading order, expected behavior and predicted
edit effects. The selected declaration, visibility and contract rules are in
[LANGUAGE.md](LANGUAGE.md); the active specification v0.70 carries the
complete grammar [GRAM-2, GRAM-3, GRAM-5, CONST-2] and the module rules it now
states [MOD-1 to MOD-9], and the grammar generator checks that grammar
strong-LL(2) at every compiler build.

## Purpose

Modules serve two goals. Whitefoot must compile large projects, which cannot
live in one source bundle or repeat all checking after every edit; they need
separately checked modules, incremental rebuilds and parallel compilation.
And Whitefoot is written by AI agents in a planned division of labor: an
architect agent owns the module interfaces (`.wfm`) and the module graph, and
many implementer agents write the module bodies (`.wf`) concurrently. A
requirement touching ten modules is designed once as interface edits and then
implemented by ten agents in parallel; when an implementer finds the interface
insufficient, the architect edits it again. Modules are not selected here for
information hiding, version management or distribution.

These goals set three properties the design must keep:

1. **Interfaces first, bodies in parallel.** Checking a module's bodies waits
   only for the interfaces of its dependencies, never for their bodies, so a
   cold build forms interfaces in dependency order and then checks every body
   of every module in parallel.
2. **Separate responsibilities.** A module's source verdict depends only on its
   own files and its dependencies' interfaces. An edit to one module's `.wf`
   changes no other module's verdict, and a failure caused by a module's body
   is reported against that module.
3. **Explicit interface changes.** An interface edit reaches exactly the
   implementations and callers it affects, and the toolchain can list them.

## Required outcome

1. A module's unchanged bodies do not need to be parsed, resolved, type-checked,
   ownership-checked, or proved again merely because another module changed.
2. Reuse is conditional on every semantic dependency remaining valid. Cached
   and clean checking have the same acceptance and rejection judgments. No
   timeout, cache miss, scheduling choice, or optimization result is evidence.
3. Public contracts are verified against implementations. An interface file,
   object file, fingerprint, or writer assertion is not proof of that relation.
4. Generics retain concrete specialization, source checking, and direct calls.
   Module boundaries introduce no dictionaries, boxing, or dynamic dispatch.
5. Inlining, specialization, constant propagation, layout optimization, and
   proof-derived optimizer facts remain available across module boundaries.
6. The architecture tracks semantic dependencies separately from dependencies
   introduced by optimization. An optimized caller can need new machine code
   without needing a new source proof.
7. Final native linking may run in full. Reuse unchanged objects and runtime
   construction, preserve ordinary link optimizations, and include final link
   time in end-to-end measurements. An incremental native linker is not required.

The performance objective is the best runtime implementation supported by
measured evidence for the target workloads, with practical incremental builds.
It is not a claim that a compiler can decide the globally fastest equivalent
program. Reusing stale inlined code, permanently disabling cross-module
optimization, and making every edited build a whole-program proof run all fail
the objective rather than providing alternative completion levels.

## Existing boundaries

- [PROG-1/2](../../../spec/kernel-spec.md#11-programs-closed-world) currently
  form one ordered source bundle, without modules or separate compilation.
- [FN-1/2/6/9](../../../spec/kernel-spec.md#8-functions-generics-contracts)
  already separate callable contracts from implementations, require symbolic
  template and concrete-instance checking, constrain instantiation cycles, and
  publish postconditions only after a recursive component has been checked.
- [DIAG-2](../../../spec/kernel-spec.md#12-diagnostics-and-checked-compilation-toolchain-floor)
  binds lowering authority and proof identities to one private checked program.
- [TYPE-6](../../../spec/kernel-spec.md#4-types) uses whole-unit declaration
  identities and visibility. Stable module-qualified identities will need to
  replace source-bundle ordinals as persistent semantic identity.
- The [driver](../../../compiler/src/driver.rs),
  [semantic checker](../../../compiler/src/semantic/check.rs), and
  [LLVM emitter](../../../compiler/src/backend/emitter.rs) currently build one
  checked inventory and one LLVM module. This design changes those boundaries;
  splitting LLVM output alone does not meet the required outcome.
- [GrowVector](../../../lib/std/collections/vector/grow-vector.wf) states its contracts and
  effects over its storage field. As a module it publishes that field as
  `public readonly`, so clients can state the same conditions.
- [TYPE-2](../../../spec/kernel-spec.md#4-types) forbids writing a readonly
  field anywhere, including in the declaring program's own operations, and
  [CALL-4](../../../spec/kernel-spec.md#8-functions-generics-contracts) admits
  a result's measures only on the bare result or its `Box` content. Both are
  revised in [LANGUAGE.md](LANGUAGE.md).

## Architectural direction

Use explicit source modules and one persistent dependency graph whose queries
own parsing, exported declarations, checking, proof publication, instantiated
bodies, target layout, optimization planning and code generation, followed by
an ordinary final link over the selected objects.
The cold build evaluates the same queries as an incremental build. There is
one checker and one lowering path.

Each checked callable publishes its semantic boundary separately from its
implementation evidence. Consumers depend on the semantic value they read;
final composition also requires the currently selected implementation's valid
evidence. Changes to evidence alone must not cause transitive source reproof
when the consumer's propositions and their availability are unchanged.

Persist small module and function summaries. Load a body only for a dirty
checking query, a concrete generic instantiation that needs it, or an optimizer
that imports it. Source module identity, verification recursion groups, and
LLVM code-generation partitions serve different purposes and are not forced
to coincide.

## Source modules and their interfaces

### Selection criteria and alternatives

The handwritten module interface must itself expose the complete public
source contract. A client reads this module's `.wfm` and any explicitly
referenced dependency interfaces, without looking through its implementation
files or requiring a generated interface to discover missing declarations.
Self-containment is relative to explicitly named external interfaces, not
duplication of every dependency's API into one file. External references are
fully qualified or use aliases declared in that same interface file; dependency
permission comes only from the root graph file, not a second import list.
Compiler inputs for layout, specialization and optimization are a separate
concern.

This requirement selects full public declarations over the earlier thin
export-list candidate. Checked repetition of a function declaration is an
acceptable cost of an independently readable contract; minimizing repeated
text does not meet the requirement by itself. Ordinary function-body and
implementation-only helper edits need not change the interface file. A public
struct's private representation does live in that file under the single-definition
choice below; changing it can edit `.wfm` without publishing a field. Module size
still does not select incremental checking or LLVM partition size.

Retain a declaration-only `.wfm` so that public-contract reading and review
remain separate from executable body edits. Putting public function
bodies there would remove header duplication but mix those changes in the same
file. The file split follows the workflow in [Purpose](#purpose): the architect
agent edits `.wfm` files and the graph, and implementer agents edit `.wf` files.
Agent assignments remain workflow conventions, not compiler-visible identities
or language-enforced editing permissions; the compiler supports them through
module verdicts that depend only on interfaces (see
[the workflow section](#architect-and-implementer-workflow)).

| Candidate | Benefit | Cost and disposition |
|---|---|---|
| Per-source module/import headers and `pub` declarations | Definition and visibility appear together | Refused: the public contract is spread across implementation files |
| Thin export list plus generated complete interface | Each signature and contract is written once | Superseded: the handwritten file alone does not satisfy public-interface self-containment |
| Complete public declarations in one `.wfm`, with checked ordinary implementations | A caller or agent can read and hold the written contract fixed independently of implementation | Selected; the compiler must enforce declaration correspondence and the implementation must prove the declared obligations |
| Complete public function definitions in `.wfm`, private definitions in `.wf` | One written signature and contract per function, with centralized publication | Not selected: implementation edits would enter the public-contract file; fine-grained incrementality does not itself require either placement |
| Complete interface with body-only implementation bindings | Avoids repeated function headers | Not selected: ordinary complete definitions remain locally readable and avoid a second body-binding form; repeated declarations are mechanically checked |
| Definitions that refine their declarations (FN-4 style) | An implementation may keep a weaker requirement, stronger guarantee or narrower row | Not selected: callers read only the declaration and gain nothing, and an interface edit must reach its implementation explicitly |
| Canonical module directory with direct implementation-file membership | Filesystem and module ownership have one spelling | Selected under the path-based namespace requirement; snapshot and track the directory inventory, while complete .wfm declarations still exclusively control publication |
| Recursive directory collection or automatic export | Few written entries | Refused: recursively collecting a child implementation confuses ownership, and adding a private definition must not publish it |

OCaml's checked interface/implementation pair [E11] supports this mechanism;
it does not establish WF's proof composition. Clang module maps [E8], Java
module declarations [E9] and Haskell export lists [E10] remain useful
comparators, but their existence does not make a name list a complete WF API.
No collaboration or performance trial has been run. Before such a trial,
hold APIs, algorithms and proof obligations fixed and record interface-reading
errors, declaration-mismatch diagnostics, concurrent edits and coordination.
These observations may improve tooling or layout; they do not override the
selected requirement that the handwritten public contract stand on its own.

### One complete public interface file

Each source module has exactly one `module.wfm` inside its owning directory.
The directory's root-relative path owns the module name; the interface owns
complete public declarations and any file-local
aliases needed to read their external references. Top-level declarations and
struct fields default to module-private. Only `.wfm` permits the `public`
modifier, on declarations and struct fields at their publication sites;
`.wf` cannot publish anything independently. There is no `private` modifier,
separate export list or implementation-side publication switch. An alias is
still only a file-local abbreviation and cannot carry `public`.
Public function declarations
include generic parameters and bounds, parameter/result labels and kinds,
types, capabilities, effects, complete `requires`/`ensures` clauses, and an
optional `doc` entry that is the architect's description for callers and the
implementer. No executable function body belongs in `.wfm`.
Its declaration and written contract are here and its checked body is in
`.wf`, without repeating `public`. Every public source-defined struct has its
one complete definition here, including unmarked private fields; its field
schema is a data declaration, not an executable body.
Public constants and interface/binding groups include their public definitions.
Private supporting types and constants needed by those definitions also live
here, without `public`. Closed enum cases, private payloads and complete group/binding publication
follow the selected rules in LANGUAGE.md.
No interface fragment, textual include, wildcard export or forwarding
alias can fill in an omitted part from an implementation file. Alias headers
are local name bindings rather than public declaration items; placing one in
`.wfm` does not publish a second name for its target.

The sole project-root graph file fixes the primary source root by its own
directory and names each module's direct dependencies. External package
binding is outside this selected implementation. The filesystem rule below determines
module paths and direct implementation membership within that source snapshot;
there is no separately editable module-name or member-file map. Neither
`.wfm` nor `.wf` repeats a dependency-permission list. Adding an implementation
dependency therefore need not rewrite the public interface.

One direct-dependency set applies to both the public interface and private
implementation. An edge permits reference to the target's public declarations
and fields, in executable code and annotations alike; it does not re-export
them or grant private access. Whether an edge is used by
a public signature, an implementation, both, or neither is determined from
checked references, not a second writer-maintained `api`/`impl` classification.
A dependency used only in implementation remains absent from the handwritten
public API. The graph cannot inject declarations, rename qualified source
references or change their meaning through per-module aliases. Each canonical
root has one selected identity. Version acquisition and package solving remain
outside the language.

Proposed contents of `counters/module.wfm`, not yet accepted by the compiler. The path
already declares the module, so no second written module name is needed:

```text
public fn advance(value: u64) -> next: u64 pure contract {
  requires value < 18446744073709551615_u64;
  ensures next == value + 1_u64;
} doc "Returns the successor of a counter that has not reached the u64 maximum.";
```

An ordinary implementation in one selected `.wf` repeats that function's
declaration without the publication modifier and supplies its body. Other
selected files may define private helpers without mentioning them in `.wfm`.
There are no per-file module,
import, export or namespace declarations.

Interface formation can check names, types and contract well-formedness
without implementation bodies. That does not prove an implementation exists
or satisfies the interface. Lowering and accepted composition still require
current checked implementations and the existing recursive summary rules.
An interface file is neither a theorem assumption nor an object-code promise.

### Checked interface and implementation correspondence

Resolve `.wfm` declarations first, including private type support, then collect
the complete local implementation inventory. A function definition matching
a callable declared in `.wfm`, whether public or private, binds to the
interface's stable identity; it does not introduce a second function or
overload. Exactly one selected definition must implement each required declared
callable, subject to the existing compiler-owned native binding rules. Missing,
duplicate and mismatched implementations reject at the related declarations.
An unlisted ordinary function is private even when another source file uses it.

Require equality of the normalized declaration: generic arity/kinds and bounds,
named-call labels, parameter kinds, result and parameter types, capabilities,
effect row and contract clauses. Normalization follows the specified
deterministic rules; it may identify permitted bound-variable renamings while
retaining every caller-visible name. It is not arbitrary logical equivalence or
a solver for whether one contract refines another. Documentation is not
compared. The body is checked against this same declaration. A stronger local
fact does not silently enlarge the public postcondition; a different public
contract requires an explicit interface edit. Internal calls to a public
function use the matched contract and normal summary availability, not a second
private strengthening.

Exact equality is chosen over refinement for three reasons. An interface edit
is a change the implementer must see, so it must fail the implementation until
the implementation is updated in the same written form. Refinement would admit
only a weaker requirement, a stronger guarantee or a narrower effect row in the
definition, none of which a caller can use, because callers read only the
declaration; signatures, generics and types could not differ anyway. And
repeating a checked header costs a writer little. The effect row is the one
place where exactness asks the interface to follow the implementation; an
interface keeps that cost low by declaring a covering path such as
`writes(queue.storage)`, which EFF-2 treats as exhibited by any write below it.

Type, constant and group definitions in `.wfm`, including private support, are
directly available to the owning implementation inventory. A struct is defined
once, never redeclared or extended in `.wf`; its complete field list and
capability modifier determine the ordinary component capability obligations.
Generic capability derivation and imported summaries still need qualification,
but there is no split source representation to match. Function correspondence
remains necessary. The existing `opaque` modifier is not repurposed, since it
already restricts construction even in its declaring scope.

### One module namespace and declaration formation

All implementation files form one module namespace and one local declaration
inventory. A helper defined in one file can be used by another, including
mutual function recursion, without an interface entry, import or export.
File boundaries are locations for authorship and diagnostics, not privacy,
shared-declaration visibility or source linking boundaries. File-local alias
headers provide the separate abbreviation scope described below. The public
interface selects which of these identities external modules may use; it does
not mediate internal references.

Each module's own implementation has a flat local inventory. Directory paths
organize modules into qualified namespaces as specified below; a child
directory's `module.wfm` introduces another module, not another file in the
parent's private scope.
No separate `namespace` block is introduced. Internal code sees its own
module-private declarations, and local spelling collisions still need ordinary
diagnostics. Splitting a file inside the same module does not grant privacy.

Local uses resolve against the full inventory; dependency uses have an
explicit root-qualified path such as `pkg::counters::advance`, possibly
abbreviated by a file-local alias. Module roots, aliases and local names have
unambiguous ownership. There is no wildcard import, implicit
transitive import, overload search or cross-module namespace extension.
Selected source/dependency identity, canonical module path and local declaration
identity determine a nominal, not its printed path without the selected root.
Implementation filenames do not determine declaration identities. Re-exports
and export renaming remain unselected; a stable facade over independently changing
modules is the concrete consumer that would reopen that choice.

Collect all module declaration names before resolving definitions. Functions,
nominals, constants and interface/binding groups are visible independently of
file/item order. This changes TYPE-6's lexical visibility of non-function top-level
declarations and CONST-2's earlier-declaration requirement. Name availability
does not establish a valid value, type or proof: constant dependencies and
group expansion remain acyclic, and finite instantiation and finite layout
retain their actual rules, including admitted recursion through indirection.
Parameters, fields, generic binders, contract definitions and local bindings
keep their owner-local/lexical scope. Existing reserved-name, collision and
no-shadowing rules remain; new globals can invalidate lookup or scope checks.

Qualification must reach types, constructors, callees, function arguments,
binding groups, constants, match variants, projections, destructuring and
postcondition routes together. Fixed operation-table names and numeric bounds
do not gain dependency lookup. Existing `::` generic-call syntax is factored
with qualified names in the candidate strong-LL(2) grammar. The existing
generator checks those productions; source-role and semantic implementation
still require the integration cases below.

The root graph has one architecture and may declare multiple named entries.
Each entry is an executable target that pairs an entry function with its
environment requirements, including an optional no-heap requirement. Neither a
reusable module interface nor the whole architecture graph owns that
requirement. The target-selection and checked heap-closure rules below separate
source correctness from whether one particular executable requires the heap.

### File-local name aliases

Introduce one header form, illustrated here before ordinary declarations:

```text
alias vec = pkg::containers::vector;
alias Vector = pkg::containers::vector::Vector;
alias append = pkg::containers::vector::append;
```

The file can then use `vec::append`, `Vector` or `append` in the roles their
targets already admit. These are name bindings, not dependency declarations,
new nominal types, function wrappers, generic specializations or textual
macros. Alias resolution retains the original declaration identities and source
locations; it does not rewrite the parsed tree into another source program.
All generic arguments, named call arguments and ordinary proof obligations
remain those of the target.

Aliases occur only in a file's initial header, before all ordinary items, and
are visible throughout the remainder of that file. They do not enter the
module's shared declaration inventory. Different implementation files may use
the same alias spelling for different targets; their actual functions/types
still belong to the shared module inventory. There is no block-local alias,
module-wide alias side file or implicit inheritance from `.wfm` into `.wf`.
An interface must declare its own abbreviations, rather than obtain them from
implementation files. This keeps reading and concurrent editing local.

Every alias target is a complete root-qualified path beginning with the fixed
`pkg` qualifier; external dependency-name binding is deferred.
Resolution binds that root in the source's owning-package context before forming
the canonical identity. It names a module or a source declaration spelling,
with no file-local alias on the
right-hand side, relative-parent search, wildcard, grouped import, supplied
generic argument or arbitrary type expression. There are no alias chains or
cycles to resolve. A module/function/constant alias uses IDENT; a nominal,
constructor or interface/binding-group alias uses TYPEID. Primitive types,
operation-table rows, built-in numeric bounds, locals, fields, labels and proof
invariant names are not alias targets.

A declaration alias preserves the target path's entries in the ordinary
grammar-selected name domains. A struct spelling therefore retains both its
nominal and constructor entries; an enum type alias does not automatically
bind its variants. If one legal canonical spelling has distinct entries in
different domains, the alias preserves that distinction rather than resolving
by expected type. Owner-dependent member labels are unchanged: aliases do not
rename fields, named arguments, payload-field variant labels or result labels.
Wrong-class uses receive the ordinary domain error. Duplicate alias names
reject, and every occupied domain obeys the existing collision/no-shadowing
rules. The `pkg` qualifier cannot be rebound, and module aliases cannot
rebind the reserved `pkg` root. They
occupy the file's IDENT binding space but have no value or callable use.

Targets are checked even when an alias is unused. A foreign target requires
the owning module's direct edge and public visibility; a local target uses
the current module's ordinary visibility. In `.wfm`, local targets must be
declared in that same interface. Each use of a module alias still checks the
canonical final owning module: naming a parent grants no child-module edge.
Removing a dependency while an alias still names it is a source error, just
as retaining an ordinary qualified use would be. Aliases never repair a
missing graph edge, expose a private declaration or re-export the target.

Interface and implementation declarations may choose different aliases or
full paths. Correspondence compares resolved identities and normalized
contracts, not the abbreviation spelling. Alias renaming alone creates no
new nominal identity, generic instance, ABI name or runtime work. A changed
target can change meaning and must invalidate its actual lookup consumers.
Moving a definition between files preserves identity but must preserve or
rewrite its aliases to keep the same resolved body.

Rust `use ... as ...` supplies a useful name-binding comparator [E12]. WF's
candidate deliberately has file scope, one header form, no glob/group imports
and no public re-export. The spelling `alias` avoids overloading WF's existing
`use` proof-step keyword; the two contexts could be parsed separately, so this
is a clarity choice, not a claim of unavoidable ambiguity. The complete
qualified-name candidate passed the existing grammar-generator qualification;
lexer/parser integration and executable semantic checks remain to implement.

### Fixed current-package qualifier

There is one active `modules.wfg` for a build. Its directory is the primary
source root, without a declaration such as `root app = ".";` and without a
choice between application, library or project-name prefixes. Use the fixed
qualifier `pkg::` for the current source package. A package here is a selected
source root and its dependency identity; it is not a module, executable
target or LLVM compilation unit. Both a library and an executable's sources
use the same spelling. The abbreviation names the package role without
adopting Rust's term for its compilation unit. Merely having a source root
does not create a module node or grant any dependency edge.

In the active graph and every selected `.wfm`/`.wf`, `pkg::` denotes that one
package root. No nearer graph search, external root binding, version selection
or imported graph is part of the selected grammar or implementation.
The compiler-owned prelude is not an ordinary source package called `std`.
The owner has since selected a standard library: the host declarations leave
the prelude for modules of a toolchain package that the fixed `std` qualifier
names, beside `pkg` ([library-modules](../library-modules/DESIGN.md)).

Other external libraries and library-to-library composition remain deferred. A
future design should give dependencies explicit identities/names and preserve
each library's internal owning-package qualifier under consumer renaming. That
is a future compatibility aim, not a selected binding syntax, mandatory current
resolver or permission to add another active dependency authority. Reopen it
only when external composition beyond the standard library is selected by the
owner.

The directory of the unique graph already answers where the primary root
starts. A freely chosen local prefix therefore added a naming decision without
solving that problem. A fixed current-package qualifier [E13] instead distinguishes
own-source references from named dependencies and lets library-internal names
survive selection under a caller's dependency name. It is not needed for the
DAG proof. Own-package root-qualified paths use this one form rather than a
second implicit-root spelling; ordinary local names and file-local aliases
remain available.

### Filesystem namespace paths and module ownership

Within a selected root, `vector/module.wfm` declares `pkg::vector`, and
`vector/other/module.wfm` declares `pkg::vector::other` in that root's source
context. The directory path alone supplies the name; `module.wfm` is a fixed
interface filename, not a namespace component. There is no independent
module-name declaration or directory-to-namespace remapping. Distinct selected
dependency instances retain distinct nominal identities even when their
relative directory paths are equal.

```text
vector/
  module.wfm
  core.wf
  growth.wf
  other/
    module.wfm
    core.wf
```

The direct `.wf` records beside `vector/module.wfm` implement `pkg::vector`.
The direct `.wf` records beside `vector/other/module.wfm` implement
`pkg::vector::other`. Neither the
child interface nor its implementation is part of the parent implementation.
Do not recursively collect `**/*.wf`. A selected implementation record must
have `module.wfm` in its immediate owning directory; an unmatched
record cannot silently inherit some distant ancestor's ownership. A directory
prefix such as `a/b/` may organize `a/b/c/module.wfm` without either
`a/module.wfm` or `a/b/module.wfm`:
such prefixes name locations, not implicit modules or dependency graph nodes.
A source root may itself contain `module.wfm`; only an explicit graph row for
that root module registers it. The qualifier alone does not do so.

Only the in-directory fixed filename is an interface form. Do not search for
the old sibling `vector.wfm` or the repeated-name `vector/vector.wfm` as an
alternative. Keeping the interface beside its bodies makes a module's own
files one review/work location; a fixed basename avoids another name to update
when its directory is renamed. It costs filename-only navigation: diagnostics,
links and review surfaces need the relative path to distinguish interfaces.
Moving a directory also moves its child modules; an agent's ownership of the
parent module is its interface and direct implementation files, not recursive
ownership of the entire subtree. Rust's two filename forms [E14] are a useful
comparison, not a compatibility requirement for WF.

This replaces explicit member-file lists for the selected layout. Input
formation captures a closed source snapshot and inventories direct entries
deterministically; changes to membership are tracked inputs. Directory entry
order, working directory and an ambient search path cannot choose meaning.
Adding a private file changes the implementation inventory but cannot add a
public declaration, since `.wfm` remains the complete publication authority.
The earlier objection to discovery coupled with automatic publication does
not justify maintaining a second ownership map under this requirement.

Filesystem path uniqueness is only part of naming correctness. The compiler
still rejects duplicate declarations across a module's implementation files,
ambiguous canonical source paths and duplicate physical ownership. Reserve a
child namespace component against a top-level declaration with the same name
in its parent module: `vector/other/module.wfm` can coexist on disk with an
exported function called `other` in `vector/module.wfm`, but that conflicting namespace is not
accepted when both modules are registered in the architecture graph. The
namespace inventory records its module rows and namespace prefixes independently
of which build target is selected; modules absent from that graph do not enter
the inventory merely because their files exist. The inventory does not infer access privileges from a component's
existence. Canonical path/case/alias rules must yield the same names on
supported hosts, with ambiguity diagnosed rather than resolved by filesystem
iteration order. Their
complete acceptance spelling remains part of grammar/input qualification.

Moving a function between direct files of the same module preserves semantic
identity. Moving or renaming a module path changes its qualified identity and
requires affected imports and uses to change. Moving the complete checkout
preserves root-relative source spellings but can miss this version-private
cache because its input namespace includes the canonical graph location.
Path-derived naming deliberately trades free module
relocation for one inspectable relationship between source layout and names.

### One root file for the explicit module graph

The required property remains stronger than discovering a cycle among source
imports: the declared architecture must certify source-module acyclicity
through simple consistency and per-edge checks. The dependency graph is now
independent of the namespace tree. Keep canonical path-derived names, but
declare all source-module edges in one file at the project root.

Use `modules.wfg` as the project-root filename. Its grammar is the active
specification's `graph_file` [GRAM-2]. The graph has an implicit primary root and one
ordered declaration for each module in the selected graph. Each declaration lists exact direct dependencies, all of which
must have been declared earlier. The following is illustrative notation,
not accepted build grammar:

```text
pkg::shared::memory: [];
pkg::vector::other: [pkg::shared::memory];
pkg::vector: [pkg::shared::memory, pkg::vector::other];
pkg::kernel: [pkg::shared::memory];
pkg::tools::image: [pkg::shared::memory, pkg::vector];

entry kernel = pkg::kernel::start {
  no_heap;
}
entry image_tool = pkg::tools::image::run;
```

The selected schema is one or more module rows followed by zero or more named
entries, with the complete formation rules in LANGUAGE.md. No source-root
binding is written. An entry names one function and optionally `no_heap;`; it
cannot change module edges. Entry names are build labels, not source aliases.
The graph reuses the existing `entry` and `no_heap` atoms, so it reserves no
new word.
The graph directory and normalized paths determine one unambiguous module
inventory independently of host enumeration or invocation directory.

All rows belong to one architecture graph, including disconnected modules.
Its canonical identities, namespace inventory, exact permissions and order
certificate do not vary by target. Checking a library graph needs no target
or entry. Building a deliverable executable selects exactly one named entry;
its function is a public ordinary function in a registered module. Ordinary generic
and runtime argument binding and result interpretation still belong to the
build invocation under FN-7/PROG-3, with the ordinary startup obligations and
no new entry-signature restriction. The entry is not a source-file alias.
PRE-1 remains the compiler-owned implicit inventory under its existing rules;
it is not a hidden writer-selectable source module.

Each row supplies two distinct pieces of information: its listed edges are
the declared graph, and its position certifies those edges' direction.
Merely appearing earlier does not grant another module access. A bare ordered
list without adjacency would not expose which dependencies the program
actually declares.

For this candidate, the graph file is the sole source of module-dependency
permission. Source files contain qualified references or file-local aliases,
not additional imports that create or repeat graph edges. There are no
wildcard edges, automatic transitive imports, per-directory dependency files,
includes, conditional edge expressions or dependency-generating scripts in this graph
format. The build selects one target from the graph, or checks selected modules
without constructing an executable; neither action rewrites the architecture.
The build cannot add hidden source edges through another channel. These
restrictions concern the source graph, not the compiler's separate
semantic/optimization queries.

### Build targets and the no-heap boundary

One graph serves the kernel and the heap-using image tool in the example.
Separate graph files per executable would duplicate architecture and could
make individually acyclic permissions cyclic in their union. Separate
independent projects may have separate graphs; several outputs of this project
do not require that split. A named entry in the same file makes the
function/requirement pairing inspectable without creating another dependency
authority. Its syntax is the active specification's `graph_file` [GRAM-2]; its rules are [MOD-1] and [MOD-9].
A build may also run any function of a registered module as an unnamed entry
under FN-7, so an implementer's test entry needs no graph or interface edit.

Distinguish three sets. The architecture graph contains every registered
module and is always validated structurally. A target's source composition
contains its entry module and the transitive closure of declared direct
dependencies, including dependencies used only by implementation. Every
definition in those modules receives the ordinary required source judgments,
including unused nongeneric functions and symbolic generic schemas. A
check-only invocation selects module roots and their dependency closure;
checking all registered modules includes disconnected components as well.
Finally, the target's execution closure follows concrete callable instances
from its bound entry and startup, with function-kind actuals, ordinary call
edges, compiler-derived releases and required native/runtime implementations.
Source correctness is not reduced to that last set.

The no-heap requirement is checked against that conservative execution closure
and its required value/layout descriptions before optimization. It withdraws
the heap capability: heap-bearing values and allocating operations cannot be
introduced by an entry argument, private representation, callee, concrete
generic binding, release path or required native/runtime implementation.
The physical descriptions behind an abstract public type participate in this
check. Inlining, LLVM dead-code elimination or a guessed runtime branch cannot
select whether the requirement passes. The finite closure and summary rules
must be specified, deterministic and complete for their admitted family;
selected compiler-owned native/runtime supplies must account for their heap
requirements under the existing SCOPE-3 trust boundary. A writer's `pure`
annotation or an absent body does not establish those requirements. A failure
is reported at the function whose body or layout introduces the heap
requirement, with the call path from the entry, so the task goes to the module
that owns that source rather than to the entry's module.

This intentionally revises STOR-8's compilation-unit-wide spelling ban into
a target requirement over checked composition; it is not merely relocating
the old declaration. A heap-using helper outside the selected execution
closure does not by its presence reject a heap-free entry, even if the two
share a source module. The helper still receives every ordinary safety and
formation check. A syntactic call in the selected conservative closure cannot
be excused because a later optimizer might remove it. Implicit availability
of an allocating prelude declaration is not a call either.
Object and runtime selection must also avoid requiring heap infrastructure
solely for unselected helpers. Merely checking source reachability and then
linking an indivisible object that requires an allocator is not sufficient
for the kernel consumer; qualify emission/section selection and runtime supply
alongside the semantic check.

Heap capability is a compiler-computed, dependency-tracked summary, not a
target-dependent meaning for an ordinary function. A reusable module has one
interface and one set of checked source facts. A heap-enabled tool can reuse
heap-free code; selecting its target does not grant heap access to the kernel
target. Changing only a target requirement rechecks composition against current
summaries instead of redoing every source proof. Reuse still requires the same
relevant specification, compiler, machine and layout inputs; removing an entry
label from a key does not erase an actual target-dependent domain fact.
LANGUAGE.md fixes startup, layout, native-supply and release coverage;
implementing and qualifying it remains work. No implemented no-heap verifier
for this target model is claimed.

### Local validation and the DAG argument

Validate the graph against the selected canonical source snapshot:

1. The implicit primary root and each registered module path are unambiguous.
   Every selected module has one canonical identity and exactly one graph
   declaration, resolving to its directory's `module.wfm`;
   canonical aliases cannot create distinct positions for one module.
2. Each dependency list names exact modules without duplicates. Every listed
   dependency must already have a valid declaration in this same graph. Self,
   forward and unknown references reject at the row and offending edge.
3. Every external source reference, after file-local alias resolution, must
   obey its name role and the explicitly listed direct dependency. Top-level
   references and field selections require public declarations and fields, in
   executable code and annotations alike. Both interface and implementation
   references obey these rules. A missing
   edge rejects even if the target row
   occurs earlier or is transitively reachable.
4. The selected program is closed over declared dependencies and all selected
   definitions receive ordinary checking, including unused definitions.
   Every selected module participates in this same certificate; path or
   native-binding spelling supplies no bypass.

Only insert a module into the earlier-declaration lookup after validating its
row. If `position(M)` denotes its declaration position, every edge `A -> B`
then has `position(B) < position(A)`. A directed cycle would strictly decrease
positions and return to its starting position, which is impossible. Any closed
subset of this declared graph inherits acyclicity.

Every finite DAG has a dependency-first declaration order: a nonempty DAG has
a module with no outgoing dependency edge among the remaining modules; declare
one such module and repeat. This is a representability argument, not an order
inference step performed by the compiler. Fixed directory grouping therefore
adds no further restriction to which acyclic module graphs can be written.

The compiler need not infer a topological order, search for a module cycle,
or discover the graph by inspecting implementation bodies. It still parses
the declarations and checks every explicit edge. With a canonical-name lookup,
this is one pass over module/edge records plus name-resolution cost; no
measured speedup is claimed. Actual consumed semantic dependencies and
concrete generic/callback FN-6/FN-9 graphs still need their own analysis.
The source-module DAG is not the function, proof or optimizer graph.

Declaration position is a certificate, not module identity, a promise that
the module's body is correct, or a mandate for serial compilation. Independent
modules may compile in parallel. An earlier declaration grants neither
unlisted access nor unchecked implementation evidence.

### Paths, parents, children and sharing

A module may directly depend on any explicitly listed earlier module,
regardless of directory distance. Thus `a/b/c -> d/e/f` requires an earlier
`d/e/f` row and an edge in `a/b/c`'s row; no directory move or intermediate
forwarding is needed. A parent may depend on a child, or a child on a parent,
when that target is earlier and explicitly listed. The file cannot permit both
directions simultaneously. Ancestry alone grants no dependency or private
access; prefixes without `.wfm` are still namespaces rather than modules.

The former ordered-subtree counterexample becomes directly expressible:

```text
pkg::a::a2: [];
pkg::b::b1: [];
pkg::b::b2: [pkg::a::a2];
pkg::a::a1: [pkg::b::b1];
```

Both `a/a1 -> b/b1` and `b/b2 -> a/a2` are legal with unchanged paths. No
complete subtree has to come before another. Shared providers can have many
incoming edges without relocation into a special `shared` namespace. Moving
a provider into such a directory is an organization choice, not an acyclicity
repair.

A new edge to a later module requires a compatible reordering within the
graph file. If no order works, the requested graph is cyclic and the desired
dependencies or module boundaries must change. Lower shared contracts,
explicit generic policies, client adapters or a combined module remain
possible API-specific responses; changing the file alone cannot resolve
a genuine cycle or find the correct business abstraction. A cyclic graph
cannot become legal through ordering, aliases or native linkage.

Parents and children retain ordinary interface privacy. Java's package
hierarchy [E9] is evidence only for separating names from private access, not
for this proposed DAG certificate. A separately compiled module private to a
parent subtree remains an unselected visibility capability with its own
reopening consumer.

### Dependency edits, source stability and collaboration

All direct-dependency declarations and their order live in this one root
file. Changing the declared graph does not require moving source directories,
renaming modules, editing distributed ranks or synchronizing a second import
list. The statement concerns dependency metadata: adding a new call, changing
a public type or replacing an API can still require the corresponding source,
interface and proof edits. Removing an edge with remaining source uses must
reject those uses rather than silently admitting an undeclared dependency.

One file is not a constant-size diff. Existing edges may require multiple rows
to move. In the selected workflow the architect alone edits the graph, so
implementers never contend for it. Keep one explicit row per module, no
hand-written numeric ranks, and preserve unrelated ordering rather than
globally sorting the file after each edit. Textual merges still require
ordinary graph validation. These choices reduce avoidable churn; their effect
on collaboration has not been measured.

A source-path rename still changes its canonical identity and affected source
references. The graph cannot act as a namespace alias or prevent that ordinary
cost. In contrast, an order-only edit preserves identities, public declarations
and source references. Incremental queries must separate graph formation,
per-module adjacency, edge-order validity and semantic consumers: a whole-file
hash or changed numeric position must not invalidate all body proofs.

The graph file makes dependency declarations inspectable in one place. A
reader of a `.wfm` still sees its complete public signatures, contracts and
external references, including every file-local alias, without implementation
browsing. The owning-package context and explicitly selected dependency
interfaces resolve those references; the graph supplies the root selections
and permissions, not missing declaration text or implementation-only names.

### Alternatives and selection grounds

| Candidate | Useful property | Cost and disposition |
|---|---|---|
| Filesystem descendants only, or whole ordered subtrees | Tree relationships certify acyclicity | Superseded: acyclic cross-branch edits can force path/namespace changes across consumers |
| Numeric ranks in individual module files | Local strict-decrease check, independent of directory grouping | Not selected: order repair can spread edits across module files and separates adjacency from its order certificate |
| One central order plus dependency lists in source files | Names stay stable and order is explicit | Not selected: a graph change still has multiple writer-maintained locations |
| One root ordered adjacency file | Explicit edges and a locally checked order in one place; paths remain independent | Selected proposal: no distributed ranks or repeated import lists; shared-file editing and row movement remain costs to qualify |
| One root unordered adjacency file plus cycle detection | Explicit graph without ordering edits | Viable under a weaker requirement, but not selected while the architecture must provide a checked order rather than infer one |
| Bare central order granting every earlier module | Very short configuration | Not selected: expresses possible directions but hides the intended direct dependency graph |

The [earlier ordered-tree argument and exploratory enumeration](https://github.com/mbbill/Whitefoot/blob/17a5fbbf01397975801d957aa590b9c1173e556e/research/investigations/modular-compilation/DESIGN.md#why-local-checks-guarantee-a-dag)
remain evidence only for that superseded predicate, not this file format,
a future resolver, collaboration costs or performance. The new candidate
rests on the strict declaration-position argument above and needs its own
grammar/resolver and edit-locality qualification.

### Published vocabulary and representation

A public declaration must be understandable from its `.wfm`, explicit
dependency interfaces and ordinary language/prelude rules. Callable types,
generic bounds, public fields, named contract constants, and every field that a
public contract, effect row or function-kind formal selects must be accessible
to the module's clients. One visibility rule serves executable code and
annotations: a private field is invisible outside its module in both.
[LANGUAGE.md](LANGUAGE.md#visibility) defines the boundary and its negative
cases.

A field that callers' contracts must name is therefore published, normally as
`public readonly`: every module with an edge may read it, in code and in
annotations, and only the declaring module writes it. The queue publishes its
ring this way, and callers read `deref(queue).storage.len` directly, so neither
a getter nor a separate specification name is needed. Publication exposes the
field's whole type and every member reachable through it. A change to it is an
interface change that reaches callers' code and proofs, which is the intended
property: the interface states what its contracts depend on. Private fields
remain for representation that no other module's contract needs.

Every nominal that a caller must name belongs in `.wfm`, even when its fields
are private. Type publication and field publication are separate choices:

| Record form | Definition location | Implementation and caller access |
|---|---|---|
| Module-private implementation struct | One complete definition in `.wf`, without a visibility modifier | Available to the module's shared private inventory; cannot supply missing type information to `.wfm` |
| Private supporting struct needed by an interface field | One complete unmarked definition in `.wfm` | Available throughout the owning module; invisible to other modules and never the type of a public field |
| Public struct with private fields | One complete `public struct` definition in `.wfm`, with fields marked `public` or `public readonly` where other modules need them | The owning module uses all fields; other modules access only published fields, in code and annotations alike |
| Fully public data record | One complete `public struct` definition in `.wfm`, with every field marked `public` | Ordinary field operations and construction remain subject to existing rules |

The type itself being public is enough to require its full source definition
in `.wfm`, even if every field is private. A public name-only declaration with
a separate `.wf` representation is not selected: capabilities, residual-release
obligations and by-value layout then come from one readable definition. Every
field and its order occur once. Existing fieldless native and prelude opaque
types retain their own rules, not a new source construction route.

Default-private makes adding representation detail and expanding the public
API distinct edits; default-public with `private` would publish an unmarked
addition. The costs are more markers on public data and a `.wfm` that also
carries private representation, so a private representation edit is an
interface-file edit even when no other module can observe it. In the selected
workflow the architect owns that file; an implementer that needs a new private
field asks for it like any other interface change.

Universal getter/setter mediation is not selected. A setter for each private
field does not by itself preserve a multi-field invariant; operations such as
append or reserve can preserve it as one checked change. Under REF-3 a getter
cannot return a reference, so an all-accessors policy would need different
consuming/callback APIs. Published readonly fields give read access without
getters, and precise effects keep independence between published substates.
No type-invariant assumption follows from privacy.

Field publication is a compatibility and incremental-dependency choice.
Changing a published field can affect callers' code, proofs and ABI consumers.
Changing a private field can change the owning module's proofs, the type's
derived capabilities and residual-release eligibility, and layout, release and
code generation. Capability and release changes are visible to callers' source
checks and are rechecked through those consumers; layout changes reach only
codegen consumers. Do not key every client by the whole `.wfm` digest.

Self-containment concerns the source API, not all compiler information.
Compiler-owned artifacts retain checked implementation evidence, generic
bodies and private layout/release descriptions for specialization, by-value
representation and optimization. A client author need not read those bodies.
Source privacy creates no mandatory boxing, dynamic dispatch, runtime checks
or destructor escape. Composition validates the actual identities and inputs.

### Field access and structural operations

Direct public fields have the existing field semantics for copy reads,
references, writes and in-place operations, with ordinary ownership, effects
and `readonly` restrictions. Expose independent caller data, such as a
buffer's caller-controlled tag, as plain `public`. Expose state that the
module's operations maintain and that callers' contracts mention as
`public readonly`.

`readonly` becomes module-relative. TYPE-2 forbids writing a readonly field
anywhere, so a source type whose operations update a published member in place
could never be written by those operations. Under the revision only the
declaring module writes it: outside that module a path through the field is
never a `set` target or a written-reference argument, and construction cannot
supply it. The prelude declares the storage-shape measures readonly and stays
their only writer, so existing measure behavior is unchanged. This is the
purpose the readonly decision already states, a member every holder may read
that only the type's own operations change. Because a private field is already
unreachable from other modules, `readonly` requires `public`.

Construction outside the declaring module requires every field to be public
and not readonly; otherwise it goes through the module's ordinary functions,
never aggregate construction with guessed or defaulted fields. Inside the
defining module the complete definition permits normal construction. This
does not repurpose TYPE-2 `opaque`, whose constructor restriction also applies
in the defining scope.

Under OWN-1/WIN-3, a field move consumes its whole owner, releases the other
affine parts and rejects if a remaining linear part cannot be consumed.
Because every field and its type support are declared in `.wfm`, those
remainder obligations are readable from the interface. Permit direct
public-field moves and consuming destructuring when ordinary residual-release
checks pass. An external consume can bind only accessible fields; every
unbound part, private or public, must satisfy the existing release rules. A
final `..` covers omitted private fields without granting access or waiving
their consumption obligations. A private linear remainder rejects; a public
consuming function can handle it inside the module. Whole-value moves,
permitted release, ordinary updates and swaps keep their existing rules. A
copy field is read bare, not moved, and all existing borrow, effect, opacity
and capability-modifier checks still apply.

A minimal witness owns a public affine queue and a private `u64` tag. Moving
the queue consumes the containing owner and can discard the tag; replacing
that tag with a private linear resource makes the same extraction reject.
A reference into the consumed owner becomes invalid; using it later rejects
under REF-2. Destructuring an opaque operand still rejects under TYPE-2.
Validate these distinctions, the construction rules and the corresponding
incremental invalidation before claiming compiler support.

### Public capabilities

Modules do not add a second handwritten copy/drop contract. Reuse
TYPE-2/OWN-1/PROV-6 derivation from owned components and declaration
modifiers, and export checked derived facts rather than repeat a capability
pair in source. This extends existing rules to the proposed boundary; no new
capability family or module-dependent ownership class is proposed.

Private fields participate exactly like public fields. A struct containing
only integers remains copy and drop even with every field private. `nocopy`
removes copy when that is the intended restriction; `nodrop` removes both
copy and drop. These modifiers restrict the same type inside and outside its
module. Neither privacy nor a public factory creates an ownership capability,
and copying a value is distinct from invoking its field constructor.

For an otherwise unmodified `Holder<T>` owning just one field of type `T`,
the concrete instance has the capabilities of `T`, irrespective of that field's
visibility. A parameter contributes through components actually owned, not
merely because it appears in the nominal's argument list. A written `T: copy`
or `T: drop` is an admission requirement and supplies facts during symbolic body
checking; an absent bound supplies neither. A concrete copy instance does not
retroactively license copying in an unbounded generic body. A bound on `T`
also cannot make a container copy if another owned component prevents it.

`nodrop` requires explicit consumption; it does not require a particular named
finalization function. Legal structural consumption remains a route under
PROV-6, including when the enclosing nominal is nodrop but the omitted fields
are droppable. A genuinely linear private remainder instead prevents external
structural disposal. Any stronger protocol restricting consumption to one
operation would be a separate design question, not an inferred benefit of
privacy or nodrop. Existing compiler-derived release runs no user destructor.

The expected benefit is one authority for capabilities and no manual formula
to keep synchronized. The cost is that a private field can change a public
type's derived capabilities or residual-release conditions, requiring public
surface reporting and precise invalidation. Compare concrete and generic
instances across a dependency before choosing any additional capability
annotation; a derived API display can improve readability without becoming a
second source definition.

### Public interface and generated compiler projections

The handwritten interface is the public contract's authority. Resolved
interface data, checked implementations and the selected build inputs
generate distinct projections:

| Projection | Content | Readers |
|---|---|---|
| Name surface | Public declaration identities, kinds, signatures and published fields | External lookup and access checks |
| Semantic boundary | Parameter kinds/types, capabilities, effects, normalized contracts, constants and bounds | Source checking and proofs |
| Verification evidence | Matched interface, checked implementation, obligations, derivations and proof dependencies | Composition and audit |
| Generic template | Resolved implementation body, symbolic check and explicit parameters | Concrete instantiation |
| Physical description | Target layout, ABI, release shape and target obligations | Lowering and code generation |
| Optimization description | Checked IR, call edges, justified facts and cost/profile summaries | Planning and body import |

An internal inventory additionally contains private definitions and their
contracts. Public and internal views reference the same declaration identities
rather than serializing an interface and reading it back to call a local helper.
One compiler-private artifact may contain these lazily loaded sections; these
are not six public formats or a promise of cache compatibility across versions.

A generated interface renderer/comparison remains useful for resolved dependency
identities, normalized contracts and ABI differences. It supplements the
complete handwritten API rather than supplying its missing clauses. Compare
the same metadata that incremental checking consumes; use conservative
structural comparison, not a semantic equivalence oracle or checked-in API
lockfile. Changing only an implementation header to strengthen a requirement
fails correspondence instead of silently changing the exported API.

Explicit publication also gives review a useful signal. Compare resolved
public surfaces between the reviewed base and head: added/removed declarations,
effective visibility, published fields and their types, generic bounds, callable
labels/kinds/types, effects, normalized contracts, and public constant meanings.
Include changes to resolved dependency identities and derived capability or
permitted-operation facts even when no line containing `public` changes. A
keyword-only diff can draw attention to edits but cannot establish API
stability: changing a public field's type, a contract on following lines, or a
referenced constant can leave the modifier untouched.

Report representation/layout/release changes separately when they preserve
the usable source API, since they still affect backend consumers. A private
field edit that changes derived capabilities or extraction rights belongs in
the semantic report. Qualification needs witnesses for both cases, plus alias
renaming with unchanged identity and alias retargeting with changed identity.
The same comparison is the architect's impact input below. Defer CI wiring
until the module frontend supplies the checked metadata. This is a review aid,
not a new language acceptance or repository approval rule, and this design
does not add a CI script or a checked-in API snapshot.

### Architect and implementer workflow

The workflow in [Purpose](#purpose) needs four toolchain outputs, all derived
from the queries that incremental checking already maintains:

| Output | Reads | Produces |
|---|---|---|
| Interface check | The graph and every `.wfm`, no `.wf` | Graph, alias, visibility, closure and contract-formation diagnostics: the architect's check before handing out work |
| Module check | One module's `.wfm` and `.wf` files and its dependencies' interfaces | That module's source verdict, listing declared but undefined functions as pending; an implementer is done when the verdict is clean with nothing pending |
| Impact report | An interface or graph revision against the current checked state | Declarations whose definitions no longer correspond (implementation tasks) and bodies in other modules whose checks now fail (caller tasks), grouped by module |
| Composition check | All selected modules, instances and targets | Program acceptance, with template-instance and target-requirement failures reported against the module that owns the failing source |

A module check never reads another module's `.wf` (see
[LANGUAGE.md](LANGUAGE.md#module-verdicts-and-proof-availability)). The one
rule that would otherwise make a verdict depend on a dependency's body is
recursive-component formation through function-kind actuals; LANGUAGE.md makes
that formation conservative, so component membership follows from interfaces.
A dependency whose implementation is absent, incomplete or failing therefore
does not block its clients' implementers, and an implementer's `.wf` edit
changes no other module's verdict. Concrete template instances and target
requirements are the composition judgments that read bodies; their failures
name the owning template or allocating function and the requesting site, so
the task reaches the module whose source must change.

An interface edit fails its implementation until the definition repeats it,
and fails exactly those callers whose consumed claims changed. The impact
report computes that set before implementers start, instead of leaving each
implementer to discover it in a build. It is the dispatch input: one
implementation task per module with failing definitions and one caller task
per module with failing bodies. An implementer can run any function of its
module as an unnamed entry [FN-7] for its own tests; graph entries remain for
deliverable executables.

Within one module, the files form one namespace. Cache interface declarations,
implementation declarations, correspondence, body checks and lookup results
separately. Adding a private file checks its definitions and affected
lookup/scope consumers, not all module bodies. Reordering the canonical source
inventory changes no semantic identity. Moving a definition between files in
the same module preserves its declaration identity. Proof reuse additionally
requires the same resolved body, including its new file's alias bindings;
source maps and debug-information consumers may still change. Track used
aliases, missing-name results and collision checks, not one whole-file
alias-table hash in every body key. An added unused alias can still change a
collision/no-shadowing result and must not bypass that check. Never key every
body or object by the entire `.wfm` or build-file digest.

Validate each external reference against the source module's normalized
direct-dependency row and the graph's earlier-target checks. Inserting or
moving an unrelated row may change declaration positions without changing
edge validity or identity. Revalidate affected graph checks; unchanged
semantic claims retain their ordinary reuse conditions. Do not put a row
position or whole graph-file digest into every body-check key. Listed edges
are the declared dependencies, while consumed semantic and optimizer inputs
remain separately tracked. File order does not force serial compilation of
modules that do not actually depend on one another.

No collaboration trial has been run. Before claiming the workflow's benefit,
record for a real multi-module change: the interface edits, the pending and
failing sets reported to each implementer, the implementer tasks that needed
another interface change, and any module verdict that changed without an edit
to that module or to its dependencies' interfaces, which would be a defect.

## Compilation units and file boundaries

One source module is one logical compilation unit: it has one public interface,
one private declaration inventory, and a checked composition of all selected
definitions. Several implementation files are inputs to that unit. No file
needs its own exported header, object identity, source import or native link
step just to call a helper in another file.

This does not choose the units of compiler computation:

| Boundary | Selected responsibility |
|---|---|
| Source file | Storage, editing, parsing, local alias bindings and source coordinates |
| WF module | Public API, shared internal namespace, privacy and implementation ownership |
| Checking query / proof component | Reuse of declarations, correspondence, body judgments and recursive proof publication |
| LLVM optimization region | Bodies that need joint optimization under the chosen policy |
| Cached backend unit / native object | Machine-code reuse and final native-link input |

Merging the parsed declarations into one inventory is name resolution, not
linking separate source files. The compiler can cache a helper's checked body
while resolving all files against that inventory. Repeated declarations in the
public interface and definition are compared once per affected identity;
private helpers never need public interface entries. This is compatible with
fine-grained parsing, checking, proof and lowered-IR reuse.

An indivisible LLVM module per WF module is a different, viable backend choice.
It gives LLVM direct visibility of all local bodies and usually produces one
native object without internal backend partition references. Unchanged modules
can reuse that result; a changed module can still reuse WF frontend queries.
With the ordinary LLVM pipeline, however, changed bitcode generally causes
that backend unit's optimization and object generation to run again. Retaining
parsed ASTs or unoptimized function IR does not make those LLVM stages
incremental. One object per module also does not remove final cross-module
linking or the need for cross-module optimization.

The selected endpoint therefore makes the WF module a logical unit without
requiring one permanent LLVM module or object. Compiler-owned backend units
may contain functions from several source files, and an optimization region
may cross WF modules. No source filename determines that partition. Native
references between different backend objects are resolved by the permitted
final link; this proposal does not pretend those references disappear. They
require no writer-facing file interfaces or stable file ABI, and do not by
themselves require a dynamic call or runtime indirection. Inlining availability,
code layout and construction costs still depend on the actual optimization
plan and must be measured.

This distinction is supported by the separation of source organization and
codegen partitioning in E2, and summary/import/backend stages in E3. Neither
source proves the selected WF policy fastest. A single LLVM unit remains a
comparison and may be a measured joint region where useful; fixing every WF
module to that indivisible unit is not selected, since it limits backend reuse
without being necessary for the requested internal source semantics. If the
requirement becomes literally no inter-object references inside a WF module,
state the resulting whole-unit LLVM rebuild cost explicitly, or demonstrate
a different incremental LLVM backend; do not claim both from a cache flag.

## Persistent computation and identity

### Query boundaries

Use deterministic dependency-recording queries with explicit input values.
These families name responsibilities, not a proposed public Rust API:

| Query | Relevant inputs | Reusable output |
|---|---|---|
| Source formation | Interface/source bytes, selected canonical roots, direct directory inventory, grammar/spec identity | Tokens, canonical trees, source maps |
| Module surface / lookup | Owning-package identity, path components, public/private inventories and published fields, relevant file aliases, direct dependency paths and spelling | Stable resolved declaration or diagnostic |
| Graph formation / edge validation | Root graph bytes, canonical module inventory, exact adjacency rows and earlier-target relations | Resolved roots, stable per-module dependency sets, entry declarations and valid order certificate, or located graph diagnostic |
| Module verdict | One module's source queries and its dependencies' interface queries | The module's source verdict and pending declarations; never reads another module's bodies |
| Interface impact | Previous and current interface/graph query values and their recorded consumers | Failing definitions and failing consumer bodies, grouped by module |
| Target composition / heap requirement | Selected entry, its function binding, declared module closure, concrete call/layout/release/native summaries and target requirement | Checked source composition, current execution closure and satisfied environment requirement, or a diagnostic attributed to the introducing function |
| Module dependency permission | Canonical source/target identities and membership in the source's normalized adjacency row | Allowed direct dependency or missing-edge diagnostic |
| Interface correspondence | Resolved public declaration and selected implementation declaration | Matching identity and checked normalized declaration, or diagnostic |
| Contract / type shape | Resolved declaration, arguments, capabilities and projections | Normalized semantic boundary |
| Template check | Symbolic body, bounds, callee boundaries and summary availability | Symbolic checked body |
| Concrete body check | Body, complete substitution and semantic query results | Typed body, ownership/effects and obligations |
| Proof component | Current component membership, obligations and predecessor summaries | Verified clauses and derivations |
| Allocation / call summary | Current local seeds and call edges | Specified fixed-point summaries |
| Layout / lower | Checked body, machine target, relevant layouts and release descriptions | Target-qualified IR |
| Optimization plan | Summaries, visibility, prevailing definitions, profiles and policy | Imports and per-partition decisions |
| LLVM backend | Own/imported IR, decisions, toolchain and machine-target settings | Optimized object and remarks |
| Final link action | Selected objects, runtime, linker/options and entry | Executable; ordinary full link when inputs change |

Module is the source/distribution boundary; a function or concrete instance is
the ordinary body-check boundary; the members of a recursive component that one
module's check verifies form an atomic proof publication boundary. Query granularity is not forced to
whole modules. An
edited file can be reparsed while unchanged item values stop downstream
invalidation. Token-level editor parsing is not necessary to avoid checking
untouched files and bodies.

Graph parsing projects roots, per-module edges and individual entry records
separately. The selected package input namespace is a tracked input: identical
text such as `pkg::vector::Vector` in two separate checkouts must not select one
cache identity. External library bindings are outside this implementation.
Source checking produces reusable declarations, proofs and heap
requirements; target checking reads those results and the selected entry's
ordinary argument binding. A target name or no-heap flag is not a blanket
body-proof key. Changing an entry changes its selected composition and closure;
changing a requirement revalidates the affected target against current
summaries. An edit to a private representation or a previously heap-free
callee can invalidate that result even when the target's text is unchanged.

Re-evaluate affected queries and compare their result values before invalidating
consumers. A changed body with the same verified callable boundary does not
change ordinary call-site checking inputs. Track negative lookup results,
export-set queries and candidate eligibility too: a previously absent name or
unprofitable inline candidate can become relevant. Do not place the hash of
every imported module's entire source in every consumer key.

Separate stable identity from revision. Declaration identity uses selected
module identity, declaration domain and name, never an alias spelling;
item-local node identities plus the current source map recover diagnostic
locations. Concrete instances add the complete normalized type, const and
function argument vector. Dense FunctionId/NominalId
values and whole-program NodePaths can remain in-memory indices, never
persistent identity. Adding an unrelated declaration must not rename all later
functions or LLVM symbols.

Documentation/location edits update canonical formation and source maps.
Reusing proofs requires unchanged semantic syntax and current remapping of
every retained location. Cached errors must not point to old byte offsets.
Failures may be cached only with complete dependencies and valid remapping.
Select diagnostics using a deterministic stage/module/item order, respecting
DIAG-1's stage and within-node rules. Worker completion order never selects the
reported violation. Source-map changes invalidate diagnostic rendering even
when they do not invalidate a semantic result.

The [composition staging](#composition-staging) orders which of these queries
persist first.

### Cache authority and publication

A cache stores ordinary checker results, not independently asserted facts.
Schema/compiler identity, specification identity, selected dependencies and
actual query inputs must match. Target-dependent results also bind layout,
ABI, CPU features, LLVM/runtime versions and relevant options. Profiles bind
their content and mapping. Scope these inputs to consumers: changing an
optimization policy does not invalidate every source proof.

Digests locate candidate records; they are not proofs. Acceptance-bearing
identity checks retain canonical inputs and resolve digest collisions by
equality, so different contracts cannot become identical through a collision.
Records originate inside the compiler's trusted build domain. Externally
supplied WF artifacts without that provenance need source checking before
adoption; arbitrary `.o` or claimed `.checked` files are not verification
evidence. This does not add an untrusted proof-exchange protocol or expand
SCOPE-3 to trust arbitrary imported WF implementations.

Keep semantic values separate from implementation witnesses. A caller proof
refers to `(callee instance, clause identity, normalized relation)` and its
permitted availability, not a callee's local derivation node. The current build
maps that claim to the selected implementation's successful receipt. If the
implementation is rechecked and proves exactly that boundary, reuse the caller
derivation while binding the new witness. Changed meaning or availability
rechecks the consumer. Rebinding requires equality and dependency validation;
it cannot manufacture a different proposition.

The assembled program receipt identifies selected modules, interfaces,
instances and their checked components. All included bodies required by the
language must be checked, including unused nongeneric definitions and symbolic
generic templates throughout the selected module composition. Checking source
correctness only for entry-reachable bodies would weaken present acceptance;
the separate target heap requirement does not grant that exemption. Required
concrete instances are checked separately. No final
program or executable is published with a selected obligation pending or failed.

Atomic valid cache entries survive an unrelated failed build. A failed
prospective program has no lowering authority but does not erase unrelated
module work. Staged object production can run once its own proof dependencies
are valid; final publication waits for complete composition. An incompatible,
missing or incomplete cache entry causes recomputation, not source rejection.
Interrupted writes are not published.

Finalize and prune each local derivation fragment once when its producer
succeeds. Imported claims are explicit edges. Composition updates receipt
references and dependency validity without loading, replaying or remapping all
unchanged proof nodes. Source audit can materialize those nodes on demand with
current locations. DIAG-2's current whole-program reachability/remap operation
becomes local fragment finalization plus checked composition; retaining the
full traversal after every edit would defeat proof-level incrementality.

DIAG-2's single-program ownership/discard language therefore needs amendment:
fact constructors remain unchanged while evidence is retained in components
and assembled through validated references. There is no second solver or
proof-replay acceptance path.

### Composition staging

The first implementation makes two of the [query boundaries](#query-boundaries)
persistent and reruns each changed composition whole:

- A module verdict is recorded under the module's own records, the graph facts
  its check reads (the normalized dependency rows of its closure, which decide
  dependency permission; every command validates the graph's earlier-target
  order before any reuse) and a read set: a digest of each declaration of
  another interface the check reached, by module, role and spelling, with
  `doc` strings left out. A reworded `doc` entry rechecks only the edited
  module; a changed declaration no other module's check read rechecks the
  edited module and the compositions that contain it.
- A function's proof analysis is keyed by the canonical text of what it reads:
  its checked rendering, each callee's written boundary and the postconditions
  published to it, and the definitions of the types, constants and contract
  queries it names, all spelled by stable identities. An unchanged key takes
  the recorded conclusions.
- An entry's composition check is accepted under its closure's
  implementation records exactly and its interface records by their text
  with every `doc` string emptied (a map of declaration digests by name lost
  a repeated declaration and an alias edit in a record without
  declarations), and a build keeps the entry's emitted module under the
  exact bytes of every record of the closure. When the key it reads changes,
  a check forms, resolves, type-checks, instantiates and summarizes the whole
  closure again, and a build also lowers it; each unchanged analysis comes
  from its receipt, and only the link fragments whose text changed are
  compiled. These whole-closure keys decide whether a composition reruns as a
  whole, never whether a module verdict, a proof analysis or an object is
  reused, which read sets, receipts and fragment text decide. A build
  therefore reruns the composition after an interface `doc` edit that a check
  skips. Keying the emitted module as the check keys its acceptance needs the
  key to cover everything lowering reads of an interface record; in a probe on
  the specimen, reordering the queue interface's declarations and rewording a
  `doc` entry left the emitted module byte-identical, but no rule establishes
  that yet.

[Measured](../../experiments/modular-build-cost/RESULTS.md#building-one-entry)
on a 32-module chain of 16-function modules, a one-body edit build takes 590
to 620 ms. The composition's formation, resolution and type checking take
about 350 ms of it (54, 99 and 198 ms) and lowering about 3 ms, and that part
grows with the closure, about 11 ms per such module. No current experiment's
edit builds are limited by it: the largest test program, the 1363-line wfgrep source bundle,
rebuilt in 0.37 to 0.42 s after each of three one-body edits (gate-profile
`whitefootc` at `6ce90ec5` building `tests/programs/wfgrep.wf` with `--cache`
and `--fragments function` after a warm build, each edit changing one
`return` literal in `io_class`; one analysis recorded and 52 reused, one
object compiled each time).

The later stage splits the composition into persistent queries when edit-build
measurements, taken as the build-cost experiment takes them, show the
composition's rerun to limit a current experiment. The condition reopens this
engineering work; no time figure decides anything in the compiler, whose
verdicts and reuse depend on content keys alone:

1. Module build units: a module check also retains the module's checked
   bodies, layouts, heap and call facts and lowered fragments under the module
   verdict's key, and a composition reuses the units of unchanged modules.
2. Instance units: an instance-only check mode checks a concrete instance in
   its template module's context from the template and its concrete
   arguments, without the rest of the closure's bodies, under the build-wide
   instance identity.
3. Fact-based entry checks: the no-heap closure and the cross-module FN-9
   components are computed from the recorded heap and call facts.

The owner's ruling of 2026-09-25 (`archive/design-log.md`) moved the first step ahead
of that condition: module build units follow the owned representation, since
the standard library on modules needs a library module checked once and reused
by every program that names it. Instance units and fact-based entry checks
still wait for the measurement or a consumer.

The obstacle is structural, not a missing cache family: the checked program is
one whole-closure structure, so a composition has no module-level checked
result to reuse. It also borrowed its source text and named declarations only
by dense index until the
[compiler-architecture investigation](../compiler-architecture/DESIGN.md#p3-identity-and-ownership)'s
P3.2 and P3.3 made the syntax and the checked program owned and gave every
declaration a stable key. Each step is measured against the stage it
replaces.

### Disposition of the import implementation

The owner closed the import experiment and selected a reduced PR containing
the independent runtime SHA optimization, its controls, corrected design
grounds and research evidence. The retained-body/lowering import adapters,
typed codecs, discovery hooks, work counters and dedicated tests are removed
from the active compiler. Their complete corrected implementation remains in
the [historical prototype](https://github.com/mbbill/Whitefoot/tree/e1db29f19addf1274d794560fd067c376b77558d); current source again uses main's ordinary
composition checking and lowering, alongside its existing module verdicts,
proof receipts and object cache.

The implementation and screen sections below, through the shared-callable
ownership screen, document that prototype and the alternatives tested against
it. Their imperatives describe those experiments, not outstanding work for
this PR. The [measured limits](../../experiments/modular-build-cost/RESULTS.md#disposition-of-the-module-product-prototype)
select neither import adoption nor a replacement module-owned body inventory.
The broader incremental architecture remains an objective; reopen its
consumer boundary only for a newly requested experiment. Preserve full
current-input and current composition judgments in any such experiment.

### Module build unit implementation and qualification

The next implementation retains the products of a module check for entry
compositions. The existing driver keeps only its verdict, declaration read
set and function proof receipts; `ModuleCheck::run` discards the checked
program, and `build_module_entry` checks the complete selected closure again.
Owned syntax and declaration keys now exist, and checked identities survive
the symbolic and ordinary views inside one check. They do not yet identify a
retained body in another check's inventory.

The selected delivery is module build units containing checked bodies,
nominal/layout information, heap and call facts, and reusable lowered
fragments. The existing module-verdict dependency boundary remains the
source-check boundary. A composition must still judge concrete instances,
cross-module recursive components and its entry requirements against current
implementations. Reusing an unchanged module identity alone grants none of
those judgments. Instance-only checking and fact-based entry admission remain
separate, unselected steps.

Before choosing a retained representation, trace every identity and judgment
that crosses this boundary. Compare importing owned checked products into the
composition with retaining module-local inventories behind a composition
view. The comparison must account for generic discovery, interface/definition
identity, source locations, opaque representations, current callee claims and
proof availability, and the existing single semantic path. Record material
representation or reuse choices in the Draft branch's live design tree;
owner approval at handoff governs adoption under the current AGENTS.md.

Qualification criteria, recorded before candidate measurements:

- A second entry and an entry-body edit reuse unchanged library module
  products in a fresh invocation. Count actual source body formation and
  lowering, independently of cache-hit labels; a repeated whole-closure body walk
  or a cache containing only verdicts does not meet this criterion.
- Cached and fresh builds agree on acceptance, diagnostics and executable
  behavior. Cover body edits with unchanged headers, changes in published and
  private fields, hidden layout and heap use, changed summary availability,
  callback recursion, generic instances, graph/alias changes and failed
  builds. Missing or incompatible products recompute through the ordinary
  path. Exercise each reuse/invalidating check with a deliberate defect that
  makes it fail.
- Use the existing queue specimen, GrowVector, wfgrep, SHA-256, a generic-heavy
  consumer and controlled dependency scaling. Compare the same sources and
  edits with the merged compiler and candidate, separating compiler build
  time from invocation time and source validation, formation/checking,
  lowering, native construction and linking. Report peak memory separately.
  Record clean, warm, changed-entry and second-entry runs; use seven paired,
  alternating runs for a claimed timing difference. Select additional cache
  granularity only when saved work exceeds loading/rebinding work on a real
  consumer, with unchanged runtime quality. A null comparison must establish
  that the host can distinguish the claimed difference.
- Keep the formal regression coverage in compiler/program/conformance test
  ownership and run the canonical gate. Research drivers are measurement
  callers, never gate dependencies. The build-cost driver now propagates
  compiler failures and compares runtime exit results; its discriminating
  controls are recorded with the build-cost measurements.

This section is maintained with this implementation and its findings. The
existing build-cost experiment owns reproducible workloads and measurements;
no parallel implementation plan or result ledger is introduced.

#### Retained product import

The implementation candidate imports retained module products into the
composition's existing inventories. Each product has a local identity table;
declarations and occurrences are rebound through the keys resolution mints,
and nominal/callable instances through their declaration, arguments and formal
boundary. Dense ordinals never leave that table as cross-check identities.
The import restores required instances in discovery order, including those a
body originally requested through operand-directed calls. Source locations
are read from the current resolved occurrence, not an old file ordinal.

Keep structural body formation separate from its later judgments. A retained
structural body carries the products and dependencies of its completed walk;
it does not grant entailment, summary publication, parallel permission or entry
admission. The existing composition computes the current call components,
heap closure and permission, and reuses a proof analysis only through the
existing complete-input receipt key. Module checks still precede composition
and keep MOD-8's interface-only dependency boundary. Lowered products have
their additional target, physical representation, call-selection and permission
inputs; a source module verdict alone never authorizes their reuse.

This keeps every checked handle relative to one current composition inventory;
missing products take the ordinary computation path. The alternative, sharing
module-owned inventories through their consumers, keeps each handle relative
to its owning module and makes lookups resolve that owner as well as its local
ordinal. That may remove reconstruction while adding lookup and view-selection
cost; neither effect is measured for this alternative. Importing costs
translation and retained storage, and the qualification above must show that
avoided body/translation work justifies it. The candidate does not claim that parsing/resolving the current
composition or global judgment scheduling becomes incremental in this step.

The product encoding is compiler-private and follows the concrete Rust data
types, with exhaustive construction and matching so a changed field or variant
requires its encoding to be updated. It must preserve the checked tree and
query-local proof inventories without parsing diagnostic `Debug` output.
Missing, truncated or incompatible products take the ordinary computation path.
This encoding serves retained compiler results only; no artifact ABI or
independent proof replay is introduced. The typed field/variant declarations
live beside their owning semantic types in `products` child modules, so the
large checked-model and entailment owners do not also absorb the encoding
lists. These files serve module-product retention and leave with that
representation if it is replaced; they are not a second model or generated
syntax inventory. The driver owns source dependency keys and storage, while
the checker owns product formation, identity import and current judgments.

The queue checkpoint in the [build-cost results](../../experiments/modular-build-cost/RESULTS.md#structural-import-checkpoint)
shows why discovery is part of a module product: importing only bodies that
leave the existing inventory unchanged still repeats queue and callback walks.
The remaining adapter must retain the discovered instances, activations and
request origins together, and validate a retained FN-4 query against the complete
current formal and actual claims. Use the resolver's existing MOD-7 header
normalizer for those claim inputs, including generic binders and contract
`define` expansion. A second header parser would duplicate the very
interface/implementation equality the compiler already judges; raw header
spelling would lose reuse across equivalent aliases. This adds an immutable
consumer of that normalizer, not a new language equality or source judgment.
Ordinary composition entailment and proof availability remain current.

For discovery import, retain ordinary formation recipes alongside each local
identity and replay only missing instances through the existing type and
signature producers. A miss that needs formation stages a clone of the type
metadata and a separate analysis scratch, validates all retained inputs, then
publishes the types and recorded discovery effects together. It never clones
the composed proof inventory. Existing-identity imports need no staging copy.
This reuses formation judgments and preserves failure atomicity instead of
adding a second set of inventory constructors or attempting rollback of
partially mutated checker state. The remaining type-metadata copying and
formation cost is an explicit qualification cost; if it dominates real
consumers, replace the staging representation with an append-only transaction
before claiming the build-cost target. The product child module owns these
recipes; remove it when the retained representation no longer needs them.

Record a body's formation and diagnostic-source requests, including requests
that find an existing instance. Inventory growth alone loses those contributions
when another entry has a different discovery order. Reapply the requests to
the current inventories and retain the selectors of the requested functions.
When formation against a current implementation exposes private metadata or
analysis absent from the retained product, discard the staged import and run
the ordinary walk. This keeps an interface-produced product from silently
dropping work that its producer could not have seen.

Lowering retains one source function's completed typed CFG together with its
synthesized helpers and structured loop-actualization notes. The input records
the checked runtime body, current physical type/reclamation graphs, selected
callee symbols and result representations, target layout and the permission
facts that lowering reads. Proof derivation arenas do not enter that key.
Import rebinds global IR type, constant and call identities; function-local
values and blocks keep their ordinals. Helpers reserve their new contiguous
slots before decoding, and publication occurs only after the whole fragment
decodes. Global work weights, scalar-offer pruning, target qualification and
LLVM emission continue over the current assembled program. This boundary
reuses the existing typed IR instead of treating printed LLVM as a source of
lowering ownership, and structured notes preserve current source paths without
rewriting finished diagnostic text. The `ir/products` schema and lowering
product adapter serve this fragment store and leave with it if replaced.

The first real-consumer cost probe found that the source-key constructor
requested a dependency's declaration digests once per reached declaration.
The existing reading cache already avoids repeated parsing, but those requests
still repeat hashing and cloning. Memoize those digests once per resolved
checking view, using the existing producer and unchanged key bytes. Do not
attribute the observed GrowVector loss to parsing from that call count. Also
keep lowering checkpoints proportional to new helper reservations:
a reservation journal avoids copying all earlier functions' helper counters
at each source function. These are local work reductions under the retained
representation, not new cache authority or a different invalidation boundary.

Stage observations of the first complete candidate show that body import and
record processing cost more than the saved walks on every selected workload.
Before making a performance claim, remove duplicated work within the selected
boundary: store a module's body records in one container under its complete
source inputs, validating those inputs once rather than repeating their bytes
and checksum work in every function record. Function keys still distinguish
their structural identity, selector universe and signature; malformed containers
miss as a whole. Publish completed structural products at the end of the
checking invocation, including completed bodies preceding a later failure.
This changes storage grouping, not the authority of a retained body or the
module-verdict dependency boundary. Compare with the preceding candidate as
well as the merged baseline; keep the previous work counters and equality
checks as falsifiers. Share immutable source-identity/header tables between
staged imports and use bulk copying for byte payloads under the same typed
encoding. These remove repeated construction and byte-at-a-time framing, not
formation judgments or input validation. Reopen the representation if the
paired real-consumer measurements still show retention costing more than the
work it replaces.

The grouped candidate's single diagnostic pass preserves the same outputs and
work counters and reduces the previous overhead, but remains slower than the
baseline. The next local comparison memoizes normalized header tokens per
source function node and the physical reverse-identity catalogue per lowering
context; both are immutable for their consumer lifetime. It also writes
canonical byte slices directly instead of allocating an intermediate vector.
These changes keep the same encoded key bytes and current-input guards. Use
the preceding grouped binary as their ablation; do not infer a final gain from
the work counters or from the earlier single-pass costs.

The current container reader validates the grouped field framing once, retains
the source bytes and an index of key/payload ranges, and copies a payload only
when a body import requests it. Newly produced bodies remain in a small update
map and are folded into the complete container only at atomic publication.
This removes eager payload copies without changing malformed-container misses,
per-function structural keys, or the module-level invalidation boundary. The
seven-pair indexed-container qualification preserves runtime/LLVM equality and
zero unchanged-library walks, but remains slower than the merged baseline and
therefore does not satisfy the cost condition for adopting the amendment.

#### Current-main audit and cost attribution

The owner requested a fresh audit before continuing optimization and set an
approximately 5% entry-edit overhead as an acceptable target for HashMap and
GrowVector. Earlier qualification remains evidence for its original compiler
pair only. After integrating current main, validate the merged implementation
and migrate the queue specimen to the current reference-access spelling before
using it. Keep source fixtures identical between compared compilers.

First measure the unmodified merged implementation against its main parent,
using independently built, uninstrumented executables. Record the compiler
hashes and reject stage-instrumented binaries in that timing pair. Then use
separate instrumented copies to divide source-input assembly and lowering into
dependency discovery, source-identity construction, product key construction,
cache addressing/read/checksum, and payload import. Nested timers are subsets,
not additional work. Broad stage differences alone do not attribute a loss to
an individual helper.

Choose a local optimization only after its measured component can explain the
loss; compare the same sources before and after the change. The falsifiers are
unchanged cached/fresh verdicts and LLVM, successful native results, and zero
unchanged-library body/lowering walks. Removing product coverage or weakening
an input guard does not meet the target. Final claims require seven alternating
pairs, a same-binary null comparison and compiler-only memory observations.
Keep build time outside invocation timing. If those observations reject the
local approach, reassess the representation with the owner instead of claiming
that avoided walks alone justify its cost.

The current-main stage probe identifies record validation and retained-record
loading as material costs; source-identity setup is small by comparison.
Assess the existing canonical writer before changing storage authority: it
repeats a complete structural identity spelling at every reference position.
Try interning equal spellings within each canonical record, numbering them by
first occurrence and retaining the ordered literal segments and references.
The expected benefit is fewer repeated name constructions and fewer key/payload
bytes to store and checksum. The cost is a small per-record lookup table.
This changes only the private encoding under the compiler identity; existing
module invalidation, complete-input equality and product consumers remain.
Require invariance under dense renumbering and distinguish changed names,
reference positions and literal bytes. Retain the change only if the paired
consumer run reduces cost while preserving the existing falsifiers; use the
uninstrumented pre-change binary as the ablation.

That trial reduced retained bytes but did not reduce either container's build
time in the paired diagnostic comparison, so it is rejected and its encoding
change is removed. The next probe isolated the existing SHA-256 compression
loop with the same algorithm, safe Rust and published test vectors. Its
hypothesis was that a fixed eight-round unrolling could remove loop and
state-shuffle overhead without changing key material, checksums, cache
authority or dependencies. The native kernel probe was only a screen;
selection required a same-source whole-compiler comparison, including the
main compiler with the same hash optimization to distinguish a general
compiler gain from reduced module-product overhead.

The unrolled scalar kernel gave only a small improvement. This selected a
comparison with the safe runtime API of the maintained RustCrypto `sha2`
implementation, which can use the host's SHA instructions. The trial preserves
SHA-256 bytes, published-vector results, complete record validation and the
compiler crate's `forbid(unsafe_code)`. It keeps the constant-evaluation
implementation for the specification/build identity and provisions the locked
dependency set explicitly before offline checks. The native compiler
comparison records a gain, including a main control with the same optimization.
The owner approved the reviewed runtime hashing decision and the diagnostic
dependency-ground correction; they are now recorded in the live compiler tree.
The module-import proposal remains pending under the owner's decision to keep
this PR in Draft while its separate import-cost condition is unmet.

With matching runtime hashing on main, the three-pair container comparison
still measures 9.3% and 13.3% entry-edit overhead. The next trial removes
repeated canonical-name and callable-input construction within one invocation.
Keep these memos inside their existing semantic and lowering product owners;
no new cache family, codec, shared interface or acceptance path is needed.
Lowering reads an immutable checked program, so its semantic identity names
can be retained for that product adapter's lifetime. Checking can change a
function's allocation effect, so reuse of its complete canonical input must
first compare the complete current signature's encoded bytes. Normalized
headers are immutable within the resolved source view. A speculative import
gets an empty memo, so failed formation cannot publish entries for rolled-back
identities. Other identity kinds retain their ordinary current-input check.
Compare the trial with the saved runtime-hash binary and the equally optimized
main control. Select it only for a measurable consumer gain with unchanged
fresh/cached results, library work counts and complete input equality; include
memory in final qualification. A cache keyed by the dense function ordinal
alone is rejected because activation and heap closure can change its effects.

The paired memo trial did not improve either container: medians were 1.8% and
0.6% slower than the runtime-hash-only candidate. Both memos were removed.
The next attribution splits retained-body import into record decoding, identity
mapping, complete-input validation and typed payload import. Select any further
change from that observed cost, retain the same cache guards, and compare it
against the saved runtime-hash-only candidate before final qualification.

Aggregated stage observations put HashMap identity mapping at 8.4 ms, callable
input construction at 9.3 ms, and staging clone/retirement at 5.2 ms. The last
number does not justify changing the checker's ownership model to solve this
loss. The next trial compared hash lookup tables for private identity rebinding
with the existing ordered maps. It preserved the ordered vectors and sets that
select discovery, serialization and diagnostic order; only point-lookup
catalogues and the reader's old-to-current identity map changed. Their iteration
had no ordering consumer: the reader map was only searched or queried for
membership. This kept the same product owner, identities, private format and
equality guards. The criterion required identical LLVM across fresh processes
with independently seeded maps and the existing cached/fresh and library-work
controls, with native pairs beating the saved runtime-hash-only candidate.

The lookup trial passed the 97 driver/cache tests and all native output and
library-work controls, but did not show a meaningful consumer gain: GrowVector
was 1.0% slower and HashMap 0.3% faster in three alternating pairs. The maps
were restored. Final qualification therefore measures the runtime-hash change,
with the matched main control to expose module-product overhead and the
unchanged main compiler to report the PR's actual effect on the two container
workloads. Keep those two questions distinct in the owner handoff.

The [final seven-pair qualification](../../experiments/modular-build-cost/RESULTS.md#final-current-main-qualification)
preserves paired LLVM/native results and entry-edit library reuse across all
seven workloads. Against equally optimized main, GrowVector's native edit
build is 4.6% slower and HashMap's is 14.7% slower; compiler-only costs are
12.2% and 16.6% higher. HashMap's compiler peak memory rises from 48.33 to
62.48 MiB and its native cache from 6.20 to 15.96 MiB. The complete PR is
faster than unchanged main on both containers, but the general hashing gain
does not discharge the import amendment's cost condition. The small local
trials above did not remove that remaining loss. The owner retained the Draft
and the unapproved import decision with this cost finding unresolved; do not
replace its criterion with a count of avoided walks or with the unrelated
hashing gain.
Any further representation trial must identify the import work it removes,
preserve complete current-input validation and rollback, and use the matched
main comparison and independent output/work controls again.

#### Import repetition investigation

The owner directed continued investigation after the cost review. Retain the
approximately 5% edit-build target against equally optimized main; that
direction does not approve a live-tree change or waive current-input checks.
The next observation counts retained input bytes and repeated exact encodings
within one checking view, separating imports that already have every identity
from imports that form missing instances in a staged context. This tests
whether the remaining import cost is dominated by repeated work that can be
shared, rather than the necessary current-program checks. Counting uses a
separate instrumented compiler and is not invocation timing evidence.

Before choosing a representation, require that the counted repetitions explain
a material share of the measured import work. An optimization must retain
complete input equality, declaration/instance identity, successful publication
and failed-import rollback; repeated bytes alone do not establish safe reuse
across mutable signatures or separate checking views. Compare any selected
trial with the saved uninstrumented hash-only candidate, then equally optimized
main. Reject it if it fails current/fresh outputs, library-work coverage or the
paired consumer cost criterion. The existing experiment driver owns these
temporary observations and retires them with the retained-product comparison.

The count probe found repeated exact encodings in 77% of GrowVector's checked
input records and 87% of HashMap's, covering 51% and 64% of their encoded input
bytes. Most validations already have every needed identity; staged formation
accounts for 26% and 12% of those records. Revisit the prior callable memo only
with a different guard: compare the complete typed signature or nominal value
by derived equality before encoding anything. The earlier trial serialized the
current signature on every lookup, retaining a substantial part of the work
it aimed to save. Source headers and identity names remain fixed within the
checking view; full typed equality includes mutable allocation effects and
nominal fields. A fresh staged context keeps independent memos so failed
formation cannot leave encodings attached to discarded identities. Keep the
private product format, per-record input comparison and current judgments.
Select this bounded adapter change only if its native causal comparison gains
time with unchanged outputs and library work; a repeated record count alone
is not sufficient evidence.

That typed-equality trial passed the driver/cache suite and output/work
controls, but its three-pair native screen improved GrowVector only 1.9% and
HashMap 0.7%. It did not explain enough of the remaining cost to select the
extra memo state, so it was removed. Use native stack sampling of the saved
uninstrumented compiler next: per-identity timers add observer work to very
short helpers, and repeated encoded bytes do not establish their share of
uninstrumented execution. Sampling selects a cost hypothesis; only a subsequent
same-source uninstrumented comparison may establish an optimization gain.

Native samples still reach both product identity/record handling and lowering
key construction. The common writer eagerly inserts every identity into an
ordered set while also recording every identity occurrence for canonical
encoding. Canonical-only consumers never read the set. Compare deriving the
ordered unique inventory from those recorded occurrences only when a consumer
requests it. This removes redundant index maintenance, keeps one reference
inventory as the source of both views, and changes no record bytes, dependency
closure or reader semantics. The cost is a later set construction for the few
consumers that do need unique references. Require a HashMap native gain above
2% in the diagnostic pair without a GrowVector regression, then the ordinary
seven-pair qualification; otherwise remove the trial. Existing identity
renumbering and cached/fresh controls must still pass.

The deferred-index trial passed the driver/cache and semantic product tests,
but the native pair was 2.3% slower on GrowVector and 2.1% slower on HashMap.
It failed the recorded criterion and was removed. Neither repeated-input
memoization nor local collection substitutions have justified more machinery
in the current product adapters.

Before another representation change, separate the two retained-product
features with scratch-only ablations: omit the structural-body adapter, omit
the lowering adapter, and omit both while preserving the proof-receipt cache.
Compare each single omission with the unchanged candidate, and the double
omission with equally hash-optimized main, in three alternating pairs for
both containers. Measure compiler-only and native construction separately.
Require equal LLVM and native results. These controls deliberately repeat
library work and cannot qualify an implementation or relax the zero-unchanged-
library-work requirement. If either adapter accounts for at least two thirds
of HashMap's excess compiler cost, investigate that adapter first; otherwise
retain the joint-cost hypothesis. The double omission tests whether these
features actually explain the regression rather than merely appearing in a
profile. Build time and attribution controls are excluded from qualification
timings.

The [three-pair omissions](../../experiments/modular-build-cost/RESULTS.md#feature-omission-controls)
remove 25.0 ms of HashMap compiler time for body products and 13.5 ms for
lowering products. Omitting both puts this branch within 1.0% of equally
optimized main. The pair controls differ slightly, so these are not additive
stage timings; neither observation establishes the two-thirds dominance
criterion. Keep both adapters in scope. Their joint cost explains the excess
better than additional proof analysis or native object construction: the full
candidate and matched main reuse the same proof analyses and native objects
on the measured entry edits.

The next local representation trial compares a body's current typed input
bytes with retained bytes through the identity mapping already required for
payload import. Retain reference positions and kinds beside the raw input;
compare every literal byte and map every old reference to its current identity.
Require identical reference positions and kinds before this comparison. Names
still establish the mapping, all transitive inputs still join the retained
closure, and every current input is reconstructed and checked. This replaces
expanded structural names at every input reference, without a cross-body memo
or a new validity lifetime. It fits the existing private product writer and
body adapter; keys used outside an import continue to use canonical names.
The uncertainty is whether rebinding an interface identity to its definition
preserves existing hits; a conservative miss is correct but fails the selected
reuse requirement. Compare the saved candidate in three alternating native
pairs, requiring more than 2% HashMap improvement without a GrowVector loss and
unchanged library work, then qualify any retained change with seven pairs and
the same-image control. Unit controls must separate renumbering from changed
literal bytes, reference kinds, positions, targets and incomplete mappings.

That diagnostic trial passed its selection screen: 2.3% lower native entry-edit
time for GrowVector and 2.4% for HashMap, with unchanged library reuse. This is
not the final cost qualification. The remaining body and lowering readers both
translate dense ordinals through a search tree at every reference. Compare a
separate dense slot vector for each identity kind, keeping absence explicit
and the mapping local to one imported product. This differs from the rejected
hash-map trial by removing key search entirely. Its cost is space up to each
kind's largest retained ordinal, rather than only its populated references.
Keep this inside the existing identity-map owner; no cross-import state or
new cache authority is needed. Compare against the saved relocated-input
candidate, requiring more than 2% HashMap native improvement without a
GrowVector loss, unchanged reuse and results, and no more than 5% compiler-RSS
growth on either container before the final seven-pair qualification.

The dense mapping failed that screen: GrowVector's native median increased
4.8%, HashMap improved only 1.6%, and compiler-only time did not establish a
gain. It was removed. A final local candidate caches decoding and resolution
of source identity names, which are immutable for one resolved view and can
therefore be shared with its speculative forks. The existing reverse catalogue
covers semantic instances but repeatedly decodes source names. Keep the new
catalogue beside that view's source identities, require matching identity
kinds, and preserve all current-input comparisons. Unlike callable-input memos,
this cache cannot outlive or bypass a mutable semantic input. Apply the same
native-gain, reuse and compiler-memory screen against the relocated-input
candidate; otherwise remove it and qualify only the surviving representation.

The source-name memo also failed: GrowVector's native median increased 2.7%,
HashMap improved only 0.3%, and both compiler-only medians increased 0.2%.
It was removed. Extend the relocated-input candidate alone to seven alternating
pairs against its unchanged-source control, itself and equally optimized main,
for both containers in native and compiler-only modes. A three-pair gain that
does not survive this control does not justify retaining the new encoding.

The extended comparison completed all output/reuse controls, but the native
GrowVector median increased 1.6% against the unchanged candidate. HashMap's
native gain of 5.5% did not reproduce in compiler-only time (+0.5%); matched
main still beat the trial by 15.3% native and 16.9% compiler-only. The null
controls and complete medians are in the
[trial result](../../experiments/modular-build-cost/RESULTS.md#relocated-input-and-lookup-trials).
Remove the input-encoding trial too. No new compiler change survives this
continuation, and the existing qualification and unresolved cost condition
remain in force.

The next representation question is how much work can be shared by a module
or instance import before reconstructing its individual functions. The current
per-function adapters add cost after main has already reused the expensive
proof analyses; eliminating a body walk does not eliminate its identities,
input comparisons, reconstruction or lowered-product lookup. The feature
omissions establish that joint cost, while the local trials do not establish
a profitable finer mechanism. A bounded next experiment would compare one
shared identity/input catalogue and grouped lowering reads with the current
adapters on these same two containers. The grouped lowering-read screen below
rejects the storage-only part; the subsequent catalogue screens test sharing
current encodings and stored identity records separately.
It must retain complete per-consumer
input equality, speculative rollback, current composition judgments and zero
unchanged-library walks, and measure cold builds, edited builds, memory and
cache history as well as the approximately 5% target. Sharing validity across
mutable signatures or using a whole-module match to waive a consumed input
would not qualify. This is an unmeasured alternative for reassessing the
pending import representation, not an adopted tree revision or an assertion
that batching will meet the target.

A separate opportunity is the lowered-function key's inclusion of proof
statements and loop invariants that the builder erases. Keep its possible
runtime-input projection in the maintained TODO: its consumer must still see
proof-derived allocation bounds, body disposition and permissions. The
structural product is retained before call requirements and allocation bounds
are installed, so reusing its identity alone as the final lowering key would
skip current inputs. No such shortcut is selected by this investigation.

### Grouped lowering-read screen

Before changing the semantic import representation, isolate storage grouping
for lowered products. Keep the complete per-function semantic, physical,
permission and target key and the existing typed payload reader. Store one
checksummed container per compiler/module, with one latest record per emitted
function/overlap slot; compare its complete inner key before reuse. An edited
slot replaces its prior version, so repeated edits of the same function do not
make every later import read its whole history. A missing, incompatible or
damaged container remains an ordinary miss. Do not combine this trial with
canonical-input memos or a new body import representation.

Reuse the driver's existing indexed product container for both body and
lowering storage, keeping source dependency construction in `CheckProducts`
and publication in the lowering adapter's lifetime. This tests whether fewer
file reads and record validations justify holding a module's lowered bytes
in memory. The costs are broader read granularity, a complete-container write
when one slot changes, and loss of an older version of that slot. None changes
reuse authority or source acceptance. Treat this as an unselected research
candidate; a retained storage-policy change needs a live tree revision and owner approval.

Screen three alternating native and compiler-only pairs against the saved
qualified candidate on GrowVector and HashMap. Require identical outputs,
zero unchanged-library walks, more than 2% lower HashMap compiler-only
entry-edit time with the paired direction agreeing in at least two rounds,
no greater than 2% entry-edit loss for GrowVector in either mode, and no
greater than 5% compiler RSS growth on either workload. Report cold and warm
costs separately. If it passes, extend to seven pairs with a same-image
control and equally optimized main, and exercise repeated edits/reversions,
different entries, corrupted records and complete-key changes before
selecting it. Otherwise remove the trial code and retain its measurement.

The screen completed 98 driver/cache tests and 96 comparison samples with
identical paired results and unchanged library reuse. HashMap's compiler-only
entry-edit median increased 0.6%, with a gain in only one of three rounds;
its native median increased 1.6%. GrowVector improved 0.7% compiler-only and
7.3% native, but cannot compensate for the failed HashMap criterion. Compiler
RSS medians grew less than 5%, but individual cold pairs rose 12.1% for
GrowVector and 7.0% for HashMap. The
[complete result](../../experiments/modular-build-cost/RESULTS.md#grouped-lowering-read-trial)
reports cold, warm and second-entry costs too. Remove the grouped storage
candidate and its dedicated test. Fewer cache files with unchanged full keys
did not establish the required gain; the catalogue screens below examine a
different representation question. No new compiler change
or design selection survives this screen.

### Versioned current-input catalogue screen

The next bounded trial shares complete canonical callable and nominal inputs
within one checking view. Unlike the rejected typed-equality memo, a lookup
must not clone or deeply compare the current signature to establish that its
encoding is current. Inspection identifies mutable allocation effects when a
function enters a view or its heap closure is formed, and nominal fields when
a declared head is completed. Consequently an identity-only memo is invalid.

Keep a private revision token beside each callable/nominal inventory entry.
The inventory owner exposes read-only slices, append, and mutable access to
one entry; mutable access replaces that entry's token before returning the
borrow. Clones retain tokens for equal initial values and acquire independent
tokens on mutation, so failed speculative imports cannot make a later entry
appear unchanged. Tokens are invocation-local equality witnesses, not
persistent keys or language identities. Compare the cached complete canonical
bytes with every retained consumer's expected bytes; other identity kinds
still construct their inputs normally. Each staged checking view starts its
own input catalogue. Current source headers and structural naming remain
owned by the existing resolved view.

This is a provisional representation experiment in the existing inventory
and product adapters, not a selected tree revision. Its expected benefit is
one encoding per unchanged entry rather than one per consuming body; its
costs are revision-token storage, extra mutation bookkeeping and retained
canonical bytes. The wrapper must provide no untracked mutable slice or
interior-mutability route. Test append versus replacement, changed values in
both branches of a clone, repeated changes and independent fresh checking;
an unchanged token must never survive a changed entry.

Before selecting the trial, compare five alternating native and compiler-only
pairs with the saved qualified candidate on GrowVector and HashMap. Require
matching LLVM/native results and zero unchanged-library walks, at least 3%
lower HashMap entry-edit time in both modes, and an improving paired direction
in at least four rounds. Neither GrowVector mode may regress more than 2%.
Report every step's RSS and cold/warm/second-entry times; reject median
compiler RSS growth above 5% or cold compiler-time growth above 5%. Report
individual outliers too. A surviving trial still needs seven-pair null and
matched-main qualification, mutation controls and the broader workload suite;
the approximately 5% matched-main target remains unchanged. Otherwise remove
the trial code and preserve its result.

The five-pair screen passed the three mutation controls and 97 driver/cache
tests. All 160 samples preserved paired outputs, and every native entry edit
preserved unchanged-library reuse. HashMap's
compiler-only entry median fell 3.6%, but its native median fell only 0.8%,
with an improving direction in three of five native pairs. This fails the
recorded gain and direction criteria. The
[result](../../experiments/modular-build-cost/RESULTS.md#versioned-current-input-trial)
also reports RSS outliers above 5%, despite all step medians staying below
that limit. Remove the inventory wrapper, memo and dedicated tests. Cheap
revision guards alone did not establish the required consumer gain.

### Shared retained-identity catalogue screen

Test sharing stored metadata and its decoding across bodies, independently
of the rejected current-input memo. Within the existing module source-input
container, intern each complete retained identity record by exact bytes:
its old identity, structural name, expected inputs and formation recipe.
Body records name catalogue slots, and each checking view decodes a slot
once. Old ordinals alone cannot identify a slot: different checking views
can assign the same ordinal to different declarations or instances. Recipes
still use each consuming body's complete mapping, never another body's
ordinal environment.

The driver owns opaque immutable bytes and slot storage; the semantic
adapter owns typed decoding and name resolution. A successful slot-to-current
identity resolution may be shared within the fixed resolved view and its
append-only identity inventories. Speculative formation starts a fresh
resolution map, and failed formation publishes no mappings to its parent.
Every body still reconstructs and compares every complete current input;
neither the shared slot nor a previous consumer's success authorizes reuse.
Missing, malformed or incompatible slots are ordinary cache misses.

This is a bounded unselected representation trial in the existing product
adapters. It may remove repeated byte copies, decoding and source-name
resolution, at the cost of interning on writes and holding a shared catalogue
on reads. It does not select a new cache authority or change composition
judgments. Retaining it would require an updated tree decision and broader
qualification. Do not combine it with versioned input memos or grouped
lowering storage. Check exact-entry deduplication versus equal old ordinals,
module isolation, reload, missing slots, and existing invalidation/rollback
controls before measuring it.

Screen five alternating native and compiler-only pairs against the saved
qualified candidate on GrowVector and HashMap. Require identical outputs and
zero unchanged-library walks, at least 3% lower HashMap entry-edit time in
both modes with improvement in at least four pairs, no GrowVector entry-edit
regression above 2%, and no compiler cold-time or median peak-RSS growth above
5%. Report all steps and individual outliers. A passing screen extends to
seven-pair null/matched-main and broader-workload qualification, repeated
edits/reversions, corruption and mutation controls; it is not completion of
the approximately 5% matched-main target. Otherwise remove the trial code
and retain its evidence.

The screen passed 99 driver/cache tests and 160 paired samples, with equal
outputs and unchanged-library reuse on native entry edits. HashMap improved
only 1.3% native and 1.2% compiler-only; its compiler second-entry peak-RSS
median grew 7.5%. Its native cache shrank 18.3%, which does not meet the
latency or memory criteria. Remove both compiler files' trial changes and
the two dedicated controls. The
[result](../../experiments/modular-build-cost/RESULTS.md#shared-retained-identity-trial)
reports every step and the individual memory spikes. Neither catalogue
screen selects a production change or resolves the import-cost condition.

### Implication for the next representation experiment

The measured catalogue reduces stored bytes without removing each body's
current-input reconstruction, mapping assembly, formation and typed import.
Together with the rejected revision memo and storage grouping, this gives
no measured reason to keep adding local caches to the present adapter.
The next substantial question is the import boundary chosen in
[retained product import](#retained-product-import): whether a module-owned
checked result can remain shared through composition instead of rebuilding
its full function metadata in each consumer inventory. Investigate that
boundary before selecting another implementation. Expected benefit is less
identity/input reconstruction; the open tradeoff is its effect on ordinary
lookup cost and memory while every handle keeps an unambiguous inventory owner.
Any candidate must preserve complete consumed-input equality, speculative
rollback and current composition/target judgments, and face the same paired
cost, memory, history and approximately 5% matched-main criteria. This is an
open alternative, not approval to adopt a replacement for the current Draft import decision.

The separate runtime-input projection opportunity does not yet justify a
second body encoder. The existing instrumented same-image observation gives
HashMap's entire lowering-key construction a 6.30 ms entry-edit median and
the whole lowering stage 19.60 ms; these include observer cost and are not
recoverable savings. The source inspection confirms that Proof payloads and
loop invariants are serialized despite being erased by the builder, but
does not isolate their duration or their effect on subsequent cache reads.
That is a narrower unmeasured opportunity, not evidence that it can close
the remaining matched-main gap. Keep it in the TODO with its actual
allocation, permission and physical-input requirements; no key is weakened
and no new encoder is selected here.

### Qualification after current-main integration

The qualifications remain evidence for their recorded compiler and main
revisions, not for a compiler carrying newer semantic or parser changes. The
five-pair integrated-model observations apply to `7ec0a8b` against main
`f502425`; the subsequent main `4459df88` integration is unmeasured. The first
integration extended the exhaustive typed records while preserving fresh
composition checking. Future integrations must preserve that correspondence
before revisiting the import boundary.
In particular, retained waiting/spawn data, Segments operations, implicit
struct invariants and allocation diagnostic coordinates must follow the
current representations. Source coordinates rebind by module and logical
file path; unchanged module bytes preserve their offsets. Current nominal
inputs include formed type invariants and their referenced inputs.

Before measuring the integrated candidate, compare it with the integrated
main compiler given the identical safe runtime SHA implementation. Run five
alternating pairs on GrowVector and HashMap, both native construction and
compiler-only emission, preceded by five same-image pairs in each mode.
Report every cold, warm, second-entry and entry-edit observation; keep build
latency separate from generated-program execution. The same-image entry-edit
median difference must stay within 3% per workload and mode, with no consistent
four-of-five direction, or the cost result is inconclusive and repeated after
investigating the host. Verify exact LLVM and executable outputs and zero
unchanged-library structural/lowering walks for native candidate entry edits.
Report compiler-only peak RSS and cache bytes alongside latency; a lower
wall-time observation alone does not qualify a higher-memory representation.

The owner's approximately 5% matched-main entry-edit native overhead target
still applies to both workloads. Reaching it in a fresh qualification would
reopen adoption; missing it determines the current gap the next module-owned
consumer-boundary experiment must remove. This run selects neither a new
representation nor a weaker current-input equality condition.

The native same-image comparison failed the direction criterion, including
its one repeat after host inspection. Keep native cost unqualified; do not
repeat until a passing window appears. Compiler-only entry-edit controls
passed, and the integrated candidate remains slower in every matched entry-edit
pair.
Before changing the representation, rerun the existing scratch-only adapter
omissions on the integrated source: bodies, lowerings and both. Use three
alternating compiler-only pairs for both containers, with a five-pair
same-image entry-edit control preceding them. Require equal LLVM at every
step; these controls deliberately repeat library work and cannot qualify an
implementation. Retain the previous two-thirds criterion for investigating
one adapter first; compare the double omission directly with SHA-matched
main to test the joint-cost explanation. Report all pairs and memory/cache
costs, and treat any effect within the observed null variability as unresolved.
This isolates the current gap without selecting another local cache or
assuming historical attribution survived the newer checked model.

The [current-model omission attempt](../../experiments/modular-build-cost/RESULTS.md#current-model-omission-preconditions)
distinguished the scratch configurations and checked their outputs, but its
preceding compiler-only null control failed the direction criterion. No timing
comparison was admitted. The older joint-cost evidence remains historical;
current-model dominance and the wider sharing boundary remain open.

### Shared callable ownership screen

The next bounded representation experiment shares immutable formed callable
metadata and its complete canonical input through speculative composition
forks. This tests a prerequisite of module-owned result sharing; it does not
implement a module-owned checked body or change global handle ownership.
The current import boundary remains the unadopted proposal. Signature entries
own their input encoding, and cloning an inventory shares entries. Mutation
separates the entry and clears its encoding before exposing a mutable borrow.
Every retained consumer still compares its complete expected input. Headers
belong to the same immutable resolved source, and named identities remain
stable within that check; no encoded value crosses a fresh resolved check.
Nominal inputs, including separately stored formed invariants, remain freshly
constructed. No-op allocation-bit assignments should preserve the entry.

This differs from the rejected version-token memo: that trial deeply cloned
values and started an empty memo in each speculative fork. Sharing an owned
entry preserves both the value and its encoding across a fork without looking
up a revision in a separate map. The tradeoff is one pointer lookup per
signature access and retention of canonical bytes. The earlier staging cost
alone does not justify this change; compare total build cost. Existing dense
IDs retain one current inventory owner, and ordinary formation, rollback,
composition and lowering judgments remain unchanged.

Before selecting it, run seven alternating pairs against the same-source
unmodified compiler, in native and compiler-only modes on GrowVector and
HashMap. Precede each mode with seven same-image pairs. For this new screen,
require the null paired median within 3% and at least five of seven pairs
within 5% of zero; report all pairs. The previous four-of-five sign condition
rejects 12 of 32 equally likely fair sign sequences even when differences
are arbitrarily small. It is therefore replaced prospectively by an effect
size control, not used to readmit any previous failed experiment. A failed
new control ends this screen without retries selected for passing.

Require at least 3% lower HashMap paired entry-edit time in both modes, no
GrowVector paired-median loss above 2%, no compiler cold-time or per-step
median RSS increase above 5%, equal LLVM/native outputs and zero unchanged
library structural/lowering walks. Check value/encoding isolation on mutation
in both fork directions, discarded-fork ordinal reuse, changed callable
claims and the existing rollback/current-input tests. A surviving screen
continues to an equally SHA-optimized current-main comparison, edit history
and broader correctness qualification; it does not itself meet the owner's
approximately 5% native overhead target. A failed screen removes the trial
implementation and records what it did and did not discriminate.

The [completed screen](../../experiments/modular-build-cost/RESULTS.md#shared-callable-ownership-trial)
passed its null, output and reuse controls but failed selection: HashMap's
paired entry-edit gain was 5.58% native and only 1.15% compiler-only, while
GrowVector's native paired median regressed 2.57%. The five trial compiler
edits and their dedicated test were removed. Sharing callable metadata alone
did not establish the required gain; module-owned checked bodies and their
consumer lookup costs remain unimplemented and unmeasured. This round closes
at the owner's direction, retaining the useful integration and prior hashing
change, with no new representation selected and no adoption of the Draft
import proposal. Reopening needs an explicit new investigation of the wider
consumer boundary, not another run of this failed screen.

## Recursive dependencies and generic instances

### Keep module, call and proof graphs distinct

The root graph's explicit edges and declaration order certify source-module
acyclicity through local checks. Both interface and implementation references
require a listed edge; neither can introduce another source-graph direction. Shared
lower contracts, ordinary function-kind parameters and a combined module are
the organizational choices described above; their actual suitability depends
on the API. No such choice requires dynamic dispatch, whole-module checking
or a whole-module LLVM unit.

This revises the earlier candidate permitting arbitrary module cycles. That
candidate is technically compatible with incremental compilation; a cycle
does not imply rebuilding all its bodies. It needs joint interface formation,
and preserves distinct module privacy boundaries within the cycle. The new
requirement instead makes permitted source dependencies acyclic by structure.
Its cost is a constraint on decomposition: combining
modules also combines their module-private access domain, and extracting a
common interface may change the public API. Reopen this choice if a concrete
consumer needs distinct cyclic privacy/distribution boundaries that a shared
module and ordinary interfaces cannot preserve satisfactorily; doing so would
reopen the structural source-DAG requirement itself. An acyclic but interleaved
directory decomposition is expressible by independent module rows in the root
graph while preserving that requirement.

An acyclic module graph does not make actual calls acyclic. Functions inside
a module may recurse, and binding a function-kind parameter can create
cross-module concrete call cycles without a reverse source import. Use the
actual template/binding graph for FN-6; a proof component need not coincide
with a module. Header formation still checks constant/group dependency cycles,
finite nominal instantiation and finite layout. Name availability is not
evidence for those judgments.

Retain FN-9's rule that same-component postcondition summaries are unavailable
during checking. Imported declarations are not exempt. Old cached summaries
cannot let A and B prove each other's postconditions after an edit makes them
recursive.

Form components so that a module's verdict depends only on interfaces
([LANGUAGE.md](LANGUAGE.md#module-verdicts-and-proof-availability)). Within a
module, the concrete call graph comes from that module's own bodies. A call to
another module's generic instance adds, besides the call edge, one edge from
that instance to every function-kind actual and bundle member supplied to it,
whether or not the callee's body calls them. The callee's body therefore never
decides which summaries the caller may use, and a caller's check can start
before that body is even parsed. The rule only enlarges components, so it
withholds more summaries and never admits a circular proof; it costs a
postcondition only where a module passes an actual that reaches back into the
calling component.

Such a component can contain another module's instance, which only composition
checks, so FN-9's atomic publication applies to each module's members rather
than to the whole component: the members that a module's own check verifies
publish their clauses for its verdict once all of them verify, and composition
requires every member of the component to verify. Because no member's proof uses a same-component
summary, publishing one module's verified members admits no circular proof;
within one module this is FN-9's existing rule.

Persist adjacency and reverse adjacency by stable node identity. An inserted
edge between components updates the condensation graph; when it closes a
cycle, merge the components in the connecting reachability region and
invalidate membership and summary-availability queries. On an internal edge
deletion, recompute SCCs inside the old component and propagate changed
boundary values. External edge deletion updates incident reachability
dependencies. Consumers always read current membership. A worst-case edit
can affect the entire graph; an unrelated body edit does not justify checking
every body.

Apply the same principle to FN-6's finite function-argument target closure and
the allocation closure used by no-heap and optimization. Deletion must retract
support: an add-only persistent fixed point is unsound across edits. Reset an
affected component's derived values to the specified initial state, recompute
using current predecessors, and compare the result. Every admitted automatic
family still runs to its specified completion without an acceptance budget.

For example, B passes its own function `b` to A's generic `apply` and `b`
reaches the call site. With the real concrete graph, B's proof could use
`apply<b>`'s postcondition while A's body never calls its parameter, and lose
it when an A body edit adds that call without changing either signature. With
the interface-derived edge, B's component contains `b` and `apply<b>` from the
start, so the A edit changes nothing for B. Summary availability remains a
semantic dependency, but only on interfaces and the caller's own bodies.

### Specialization is a shared build computation

Artifacts contain resolved templates and their symbolic checks. A demand for
`f<T, N, fn g>` requests an instance whose stable identity includes the defining
declaration and complete explicit argument vector. Its revision key also
includes the template revision and dependencies actually read. The executable
actual and authoritative formal contract stay distinct under FN-4. Private
helpers are available to the defining module's instance producer without
becoming accessible to client source.

A build-wide instance store coalesces identical requests. Instance identity,
rather than the consumer that requested it first, owns the emitted definition.
Templates and instantiated objects remain separate. Editing a generic body
rechecks affected instances; adding a consumer of an existing instance reuses
it. Parallel equivalent requests join one task rather than emit conflicting
definitions.

FN-6 checks the written template/function-binding graph before permitting
expansion. Newly selected bindings update that finite graph first. Concrete
checking, uninhabited-body judgments, postcondition availability and target
layout remain instance-specific. A symbolic check is not a blanket proof of
all future instances. Instance checks read the template's body, so they are
composition judgments rather than part of the requesting module's verdict: a
failure is reported at the template's definition, naming the requesting
instantiation site. Demand discovery closes deterministically over admitted
instance keys. Symbolic and concrete checking retain distinct context keys;
stable declaration IDs alone do not authorize promoting a symbolic scratch
analysis into a concrete proof. The current generic-validation-scope refusal
of that promotion continues to apply.

Nominal layout, release class and projections have separate keys. A private
representation edit can leave the source contract unchanged while affecting
callers that store, pass, release or optimize that nominal. Record all relevant
capability and representation consumers. Allocation ceilings and target
representability are checked at their actual sites; sharing a generic instance
does not erase per-call target obligations.

## Optimization without a source-module performance boundary

### Distinguish semantic and optimization dependencies

Source checking reads contracts, type properties, specified graph results and
local source, never optimizer decisions. Optimization additionally reads
bodies, layouts, profiles and program summaries. Preserve those different
edges throughout the dependency graph.

| Change | Checks that can remain cached | Required changes |
|---|---|---|
| Nongeneric body; same boundary and summary availability | Ordinary callers' typing, ownership and proofs | Changed body and objects using its old implementation |
| Consumed requirement, effect or postcondition | Unrelated consumers | Dependent call checks/proofs and derived objects |
| Private layout without changed semantic propositions | Layout-independent proofs | Layout, ABI, cleanup and optimized representation consumers |
| Generic template body | Unrelated templates and unchanged caller boundary reasoning | Affected instance checks and implementation consumers |
| Edge that merges proof SCCs | Components with unchanged availability | Merged components and changed summary consumers |
| Profile/inlining policy | Source formation and proofs | Affected optimization plans, objects and final link |
| Runtime/library/link selection | Source results with unchanged declared boundaries | Composition, relevant target checks and final link |

Inlining is a dependency even if the callee's public signature is unchanged.
Cost summaries and rejected import candidates also count: a large function
becoming small can enable new optimization without an old import edge.
Export, reachability and prevailing-definition changes can alter
internalization, propagation or elimination. An old import list alone is an
incomplete optimization key.

### LLVM fragments and optimization regions

Use independently addressable pre-optimization IR fragments for concrete
function families and generated release/parallel helpers. Module boundaries
neither prohibit import nor force every member into one LLVM module. Private
helpers can be imported and inlined through compiler metadata. Native runtime
and linked prelude bodies need equivalent optimization visibility where their
toolchain supports it.

The proposed LLVM integration uses ThinLTO-style summary analysis,
per-backend plans, body import and optimized-object caching. ThinLTO is a
starting mechanism, not evidence that every full-LTO opportunity or runtime
objective is already met. A measured missed specialization or constant
propagation requires a better summary/import plan, checked-IR transformation
before LLVM, or a joint optimization region spanning the relevant modules.
Do not close such a gap as an inevitable cost of modules.

Optimization regions may differ from fine-grained storage units. Compare one
function family per fragment against stable small groups; select grouping by
the validation criteria below. Group identity is derived deterministically
from stable members and policy, not ordinal position, cache history or task
completion order. A changed region can split/merge without globally renumbering
unrelated units. Initially use a concrete function plus its inseparable
local helpers as the independently cached bitcode unit; cross-module import
supplies optimization visibility. Larger stable groups are candidates to adopt
only when their measured construction benefit preserves runtime quality and
isolated-edit criteria, rather than an unspecified prerequisite to implementation. Bodies, generic instances and helpers remain independently
addressable even when jointly optimized. Cross-module recursion is allowed
inside an optimization region when the transformation benefits from it.

Function symbols use stable declaration/instance identity; implementation
revision belongs in the artifact key. Cross-unit declarations must agree on
calling conventions, layouts and target attributes. Emit one prevailing
definition per instance. Optimization-only copies must not become duplicate
native definitions. Constants, prelude bodies, release helpers, sequential
clones, recursive-budget variants and parallel thunks all have explicit owners;
a cross-unit reference cannot retain the old definition's `internal` linkage.

Existing parallel lowering computes clone reachability and recursive frontiers
from program metadata. Make those queries incremental and key each generated
function by its parent and actual policy inputs. Changed clone membership
legitimately invalidates generated bodies. Emit scheduler bootstrap, runtime
fallbacks and initialization once per linked program, not once per LLVM unit.
Direct self-tail lowering remains local and keeps its guarantee.

Preserve checked optimization facts only under a complete mapping to LLVM's
contract. No alias/capture/memory attribute follows merely from a WF effect
spelling. Imported bitcode carries the same justified facts as local bitcode;
removing optional metadata never changes acceptance. No abstraction boundary
adds a runtime bounds check, dictionary, lock or scheduling edge.

### LLVM facilities and required integration

LLVM provides distributed ThinLTO indexes, separate backend work, imports and
object caches [E3, E4]. Its cache includes imported module hashes, exports,
resolution facts and configuration [E5]. This is more conservative than hashing
only imported function text. Broad bitcode modules can cause avoidable
invalidation, so actual module granularity and cache behavior need measurement
on the selected LLVM release.

Stock ThinLTO does not make WF checking incremental, and its combined summary
analysis does not promise persistent incremental planning. The optimized
modular build starts with that stock analysis rerun on every build over
current summaries, while unchanged backend work is reused through the object
cache. Where measurement shows the rerun analysis to matter, extend it with
dependency-tracked optimization planning: persist function summaries, graph
components, resolution results and per-backend decisions; recompute dirty
analyses from their specified initial states; materialize changed backend
plans and retain objects when the plan and imported content are unchanged.
Whole-program facts can legitimately invalidate many plans when their values
change.

An exploratory observation orders this work; it selects no design. With the
compiler at the v0.69 baseline, a release build on one four-core Linux
container, and one or two runs each, checking `tests/programs/wfgrep.wf` (1363
lines) through LLVM IR emission took about 1.6 s, `clang -O2 -c` on that IR
about 0.5 s, and the complete native build about 3.2 s, of which about 1.2 s was
the fixed runtime compile and link that an empty program also pays. A
2713-line container bundle took about 3.7 s to IR and 1.7 s in clang. Source
checking and runtime construction dominate at this scale, so query
persistence, parallel body checking and cached runtime objects come before a
persistent optimization planner. A controlled measurement under the
performance method replaces this observation before any claim.

The integration must expose each enabled analysis's complete read set and
its result. Global reachability, cost thresholds, exports, symbol resolution
and profile aggregates cannot become implicit inputs. An analysis with a
genuinely global dependency has a global query, while local component queries
retain independent results. Cache a global decision only when all its inputs
match; do not drop dependency edges to obtain attractive rebuild counts.
Changing a body while its optimizer summary stays equal avoids redoing
summary-only analysis, although importers of its body still regenerate.

Use LLVM-version-specific index/backend interfaces where sufficient. If
persistent planning needs additional state or instrumentation, a bounded
toolchain extension is required; it is not an existing `clang` flag.
LLVM remains behind the backend process boundary. WF's checker stays safe
Rust without unsafe FFI or another acceptance path. A stable optimizer artifact
protocol across LLVM versions is unnecessary.

### Runtime quality and profile use

The cold and warm optimized builds use the same optimization policy, CPU
features and profile snapshot. Incrementality must not lower optimization
quality. PGO is supported as an explicit tracked input, not a required runtime
measurement during checking. Changing it invalidates optimization consumers
while keeping source proofs.

Full LTO is a comparison, not a universal upper bound on performance. Require
causal investigation of every repeatable runtime regression, inspect missed
optimization remarks and resulting code, and retain the best supported
transformation for the workload. There is no mathematical guarantee of a
globally fastest equivalent executable or of constant rebuild work when a
widely imported implementation changes.

## Final native linking

Ordinary full native linking is permitted. The final link consumes current
cached or rebuilt native objects and runtime objects, together with an exact
composition receipt and satisfied target environment requirements. Its inputs
include the selected entry, build target, machine target, libraries,
linker version/options, export set, layout/profile controls and platform
metadata. An unchanged complete input selection can reuse an already produced
executable; otherwise invoke the normal optimizing native link.

No incremental native linker, permanent padding, extra jump indirection or
reduced link optimization is required. Link time and output construction remain
visible in end-to-end measurements, so a fast compiler stage cannot conceal an
expensive final link. ThinLTO backend work is accounted separately from the
final native-object link even if a tool happens to run both inside one process.

Cache native runtime construction under its actual sources, headers,
preprocessor options, compiler and target. Avoid recompiling unchanged C/LLVM
runtime units on every WF invocation. Runtime objects must match their
declarations and current build selection; changing a link input cannot bypass
the existing SCOPE-3 obligations.

The native definition set must agree with checked composition. Object success
or matching symbol names alone is insufficient: mismatched nominal identity,
calling convention, target layout or implementation selection invalidates the
composition. Full linking does not repeat WF parsing, proofs, specialization
or LLVM optimization of unchanged units.

## Alternatives and selection grounds

| Alternative | Useful property | Disposition |
|---|---|---|
| Whole-program checking followed by LLVM splitting | Small backend change | Refused: every edit still repeats frontend/proof work |
| Whole-module timestamp/object cache | Simple scheduling | Refused: coarse invalidation; timestamps are not exact semantic inputs |
| One indivisible LLVM module/object per WF module | Direct local optimization visibility and no internal backend-object references | Viable comparison, not a language guarantee or the selected incremental endpoint; frontend reuse survives but LLVM work is generally module-grained |
| Independent native objects with permanently opaque bodies | Easy code generation | Refused: source boundaries unnecessarily restrict specialization/inlining |
| Full LTO after every edit | Broad implementation visibility | Quality comparator, not the persistent incremental architecture |
| ThinLTO flag alone | Parallel backends and object cache | Insufficient: supplies neither WF proof reuse nor persistent WF optimization planning |
| Handwritten interfaces accepted as facts | Easy isolated checking | Refused: contracts require verified implementation evidence |
| Cyclic module dependencies with joint interface formation | Retains separate module boundaries in a cyclic decomposition | Technically viable, but contradicts the structural source-DAG requirement; reopening needs a concrete cyclic-boundary consumer |
| Only adjacent/descendant imports or ordered namespace subtrees | Tree structure certifies acyclicity | Superseded: dependency changes can require unnecessary regrouping and path changes |
| Arbitrary cross-subtree imports plus cycle detection | Permits any acyclic grouping | Superseded: the required architecture must certify every permitted edge set before graph analysis |
| Distributed ranks or a central order separate from source imports | Local strict-decrease proof without subtree direction | Not selected: dependency metadata still has several authorities; use one root ordered adjacency file |
| Direct deep imports plus automatic transitive source visibility | Short import lists | Refused: changing an intermediate module's dependencies would silently change a client's lookup surface |
| Parent or child inherits private access | Convenient family implementation | Not selected: separately declared modules use one uniform interface rule; keep private cooperating files in one module, and reopen family visibility only for a concrete separate-module consumer |
| Portable proof/object certificates and new verifier | Untrusted distribution | Not selected: version-private results under the existing compiler trust boundary serve this consumer |
| Fast unoptimized incremental path plus optimized full rebuild | Easy performance split | Refused: optimized incremental compilation is itself required |
| Dependency-tracked checking, specialization and optimization; ordinary final link | Independent reuse with implementation visibility | Proposed; correctness, cost and runtime quality require the evidence below |

The language root's existing rejection calls modules unverifiable fact-loss
surfaces. Verified interface/evidence composition addresses that premise:
callers use the declared boundary they already use, and composition requires
a currently verified implementation. Source privacy does not erase optimizer
visibility. This changes the ground of the old decision; it does not claim
that the old rule already permits modules.

The compiler's refusal of premature stable artifact/replay infrastructure
continues to apply to unrequested product protocols. The concrete new consumer
is reuse of checked work across invocations. Version-private results serve it
without a stable serialization ABI, second checker, crate split or remote
cache service.

## Required specification and implementation changes

This design PR does not edit the active specification. A future amendment
must update the affected rules together, not merely remove PROG-1's prohibition.

| Owner | Before | Proposed change |
|---|---|---|
| PROG-1/2/3, FN-7 | One ordered bundle, no modules, build-selected unqualified entry | One graph's directory fixes the sole package root; ordered adjacency and named entry targets share that graph; source composition follows declared module closure while ordinary startup obligations remain required |
| FORM-2/3, GRAM-1/2/3/4/5, DIAG-1 | One root and unqualified name roles | Complete interface/source and root-graph forms, file alias headers, qualified names and diagnostics joining graph rows, aliases, declarations and definitions |
| TYPE-6, CONST-2, FN-3 | Whole-unit identity; non-function top-level visibility follows source order; source variants are program-wide constructors | Directory-named modules with fixed module.wfm interfaces and shared local names; pkg resolves to the package root and only permitted direct interfaces are source-visible; one visibility rule for code and annotations; type-owned variant constructors with scrutinee-typed arm labels; lexical local scope retained |
| Public declaration correspondence / type representation | No separate interface or public/private source boundary | Declarations and struct fields default private; only .wfm permits public. Every public source struct has one complete definition there, with private support; functions retain declaration-only interfaces with an optional doc entry and exact normalized body correspondence without repeating public |
| TYPE-2 | A readonly field is never a write target anywhere in the program | Only the declaring module writes a readonly field; outside it the field is never a write target or a construction argument; readonly requires public; prelude measures unchanged |
| Type/ownership/release consumers | Descriptions in one inventory | Same judgments over imported descriptions; privacy grants no storage or release exemption |
| FN-2/4/6/9, ENT-3.S12 | Whole-unit instances and summary identities; a component publishes its summaries only after every member verifies | Same instance and SCC rules across modules, with current cached claims and availability; components treat another module's generic instance as calling its function-kind actuals; the component members that one module's check verifies publish their summaries once all of them verify, and composition requires every member to verify; instance failures reported at the template |
| DIAG-2 | One exact-program value owns/discards all evidence | Checked component fragments and assembled receipt; failed composition grants no authority, unrelated valid entries survive |
| STOR-8 | A no-heap unit rejects forbidden type/call spellings throughout its source | An entry target withdraws heap capability from its conservative concrete call/value/layout/release/native closure, reporting the introducing function; ordinary checking still covers every definition in selected modules |
| STOR-6, EFF-3, PAR-1/2 | Whole-program target/allocation/parallel metadata | Same rules over complete tracked layout, allocation and call-summary dependencies |
| CALL-4, FN-9 | A result's measures are admitted only on the bare result place or through one `Box` `inner` step | Admit measures reached from a result place through struct-field and `Box` `inner` owned descendant projections; MSR-3 placements already carry them; calls remain excluded from contracts and pure keeps its existing meaning |
| PRE-1 / native binding | Compiler-owned declarations and linked bodies | Bind selected prelude, runtime and target identity into composition/codegen inputs |

The candidate uses each directory's fixed module.wfm as its module declaration
and puts complete public declarations with explicit external references and
any file-local aliases in that file.
There is no second module-name declaration, source import list,
implementation-side `pub` or namespace block. Direct directory membership
determines implementation records. The one project-root graph file fixes the
primary root by its location and lists ordered modules
with their exact direct dependencies and named entries. Current-package
references use the fixed `pkg::` qualifier in the owning source context.
The graph is named `modules.wfg`. LANGUAGE.md specifies its formation,
namespace/visibility, correspondence, readonly, contract, module-verdict and
target rules; the active specification v0.70 carries the grammar and the rules it now states. External
bindings remain outside the single-package scope. Rule and token deltas and
the active version are computed against the actual integration base; no count
is invented here.

Integration changes some current single-bundle inputs, and each change is a
stated rule rather than an accident of the new implementation: user variant
constructors become type-owned (the worked example's `Neg()` becomes
`Sign::Neg()`); `readonly` on a source field requires `public`, so the TYPE-2
conformance cases over source structs move to module form while the prelude
measure cases keep their verdicts; and `public`, `alias` and `pkg` become
reserved, so current bindings named `alias` are renamed.

| Current implementation owner | Required structural change |
|---|---|
| `source.rs`, syntax/canonical rendering | One canonical package root, direct directory snapshots, interface/source and graph grammar roots, stable path/item identity and source maps |
| `resolution/engine*` | Owning-package resolution, canonical path namespaces, root-graph adjacency and earlier-target validation, file-local aliases, direct-dependency permission checks, shared local inventories, public closure over declarations and fields, type-owned variants, correspondence and positive/negative lookup dependencies |
| `semantic/check.rs`, `check/generics*` | Query-owned body/instance checking and reusable owned results instead of whole-unit borrow chains |
| `semantic/entailment*`, `postcondition.rs` | Stable claims, retained derivations, interface-derived SCC availability, CALL-4 result projections and composition |
| `semantic/model.rs`, allocation/permission consumers | Stable identities and tracked fixed-point/target dependencies |
| `lowering*`, `backend/emitter*` | Owned IR fragments, external declarations, helper ownership and reusable plans |
| `driver.rs`, `bin/whitefootc.rs` | Interface check, module check, impact report, entry selection including unnamed entries, supplementary interface comparison, persistent scheduling, file-independent backend tasks, cached runtime objects and ordinary final linking |
| Diagnostics, stack/parallel ledgers, conformance adapter | Current locations, composition-wide reports and one cold/incremental checker entry |

Do not retain the old whole-program checker as a second semantic path.
Establish ordinary query responsibilities and dependencies, then persist
results. An empty cache executes the cold path through the same engine.
Implementation may land in reviewable slices, but a split-only backend or
object-only cache is not the completed capability.

Completion requires a real multi-module consumer exercising imported
contracts, an independently edited implementation, a module checked while its
dependency's implementation is absent, generic specialization, a cross-module
proof-cycle edit, optimized body import and ordinary final linking through that
same pipeline. Public artifact stability is unnecessary;
correct composition and complete dependency tracking are required.

## External evidence

Primary sources were inspected during 2026-09-21 through 2026-09-23. They support mechanisms
and expose limits; they are not measurements of WF or proofs of this design.

- **E1 — [Rust incremental queries](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation-in-detail.html).**
  Explicit dependencies, result comparison and stable identities support
  stopping invalidation when semantic results stay equal. WF additionally
  needs its specified proof-availability conditions.
- **E2 — [Rust monomorphization and partitioning](https://rustc-dev-guide.rust-lang.org/backend/monomorph.html).**
  Instance collection and codegen partitioning separate source organization
  from generation. WF's build-wide ownership is a proposed design difference.
- **E3 — [LLVM ThinLTO](https://clang.llvm.org/docs/ThinLTO.html).**
  Summary analysis, body importing, parallel backends and object caches provide
  optimization across units. They do not establish runtime optimality.
- **E4 — [Distributed ThinLTO](https://www.llvm.org/docs/DTLTO.html).**
  Separate index/backend work offers per-backend integration points.
  Distribution itself is not required.
- **E5 — [LLVM LTO cache keys](https://llvm.org/doxygen/LTO_8cpp_source.html).**
  `computeLTOCacheKey` includes compiler/configuration inputs, imported module
  hashes, exports and resolution information. This motivates complete
  optimization dependencies and measuring fragment granularity.
- **E6 — [F* interfaces](https://fstar-lang.org/tutorial/book/part3/part3_interfaces.html).**
  Logical interfaces and implementing models illustrate modular verification.
  WF retains its own deterministic proof rules rather than importing another
  theorem language or solver.
- **E7 — [GHC separate compilation](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/separate_compilation.html).**
  Recompilation and inlined-definition dependencies show why direct source
  imports alone do not describe all implementation dependencies.
- **E8 — [Clang module maps](https://clang.llvm.org/docs/Modules.html#module-maps).**
  A separate record can map source headers to a logical module. WF does not
  inherit textual inclusion, umbrella discovery, configuration macros or
  wildcard forwarding from that system.
- **E9 — [Java module declarations](https://docs.oracle.com/javase/specs/jls/se25/html/jls-7.html#jls-7.7).**
  A dedicated declaration centralizes module dependencies and package exports.
  Java also checks public access on declarations; WF instead puts its full
  public declarations in the one interface without a second publication switch.
  [Package naming and access](https://docs.oracle.com/javase/specs/jls/se25/html/jls-7.html#jls-7.1)
  separately show that hierarchical names need not grant parent/child access,
  and that filesystem organization does not eliminate declaration-name conflicts.
- **E10 — [Haskell export lists](https://www.haskell.org/onlinereport/haskell2010/haskellch5.html).**
  An export list selects declared/imported entities without duplicating their
  definitions. This is a comparator for the superseded thin-list candidate,
  not the selected self-contained handwritten interface.
- **E11 — [OCaml interface checking](https://ocaml.org/docs/compiler-frontend).**
  Explicit interfaces are checked against implementations. This supports the
  selected full-declaration mechanism as a legitimate checked design, not as
  an inherently unverified boundary. WF's contract and nominal correspondence
  rules are selected in LANGUAGE.md and still need compiler evidence.
- **E12 — [Rust use declarations](https://doc.rust-lang.org/reference/items/use-declarations.html).**
  A use declaration creates synonymous local bindings and supports explicit
  renaming. Rust also permits module/block scopes, grouped and glob imports,
  and public re-exports. WF borrows the name-binding purpose, not that complete
  scope/visibility system: aliases have file-header scope and grant no graph
  edge, publication or new type identity.
- **E13 — [Rust crate qualifier](https://doc.rust-lang.org/reference/paths.html#crate).**
  `crate` resolves from the current crate's root. This is a comparator for one
  fixed own-source qualifier, not a reason to adopt Rust's other path forms,
  crate build boundaries or package machinery. WF uses the spelling `pkg`
  and retains its one explicit module graph and separately tracked
  checking/backend partitions.
- **E14 — [Rust module filenames](https://doc.rust-lang.org/reference/items/modules.html#module-source-filenames).**
  Rust permits a named sibling source file or a directory's `mod.rs`, but not
  both for one module. WF has no compatibility requirement to retain two forms;
  its proposed `module.wfm` puts the complete public contract beside the direct
  implementation files. Repeated interface basenames remain a navigation cost.

- **E15 — [OpenJML specification visibility](https://www.openjml.org/tutorial/Visibility).**
  Executable and specification visibility are separate dimensions there, and
  specification-visible fields couple clients to representation. WF keeps one
  visibility for code and annotations and publishes the fields contracts need,
  without JML's extra field modifier, solver or logical method-call mechanism.

## Implementation contract and sequence

The source-language design is selected in [LANGUAGE.md](LANGUAGE.md); its
grammar is now the active specification's, checked by the grammar generator
at every build. No source-package resolver, general termination prover,
implicit type-invariant mechanism or incremental native linker is needed to
start. They are not missing pieces of this implementation contract.

### Responsibilities and concrete values

Keep the current safe-Rust checker and backend process boundary. Extend the
existing driver and semantic ownership points; do not build a second modular
checker. The following are responsibility boundaries, not mandatory new files.
Read the corresponding live compiler nodes before implementing their structure.

| Owner | Inputs and outputs | First existing consumer to change |
|---|---|---|
| Source/graph session | Immutable input snapshot, `ModuleKey`, direct source inventory, graph rows/entries | `compiler/src/driver.rs` and source formation |
| Syntax and resolution | Role-aware `.wfm`/`.wf` trees, factored qualified syntax, file aliases, canonical `DeclKey` | `compiler/src/syntax` and semantic declaration formation |
| Interface index | Public claims, complete nominal schemas, published fields, derived capability projections, correspondence result | Nominal/call formation and visibility checks |
| Visibility and contract checking | One accessibility check for code and annotations, module-relative readonly, CALL-4 result projections over MSR-3 placements | Name resolution, TYPE-2 write-target checks, `semantic/check/ensures.rs` and result transfer |
| Dependency query store | Stable keys, canonical values, recorded reads, reverse edges, status and receipts | Existing checker entry points called by the driver |
| Component scheduler | Current ordinary-call SCCs with interface-derived edges to supplied function actuals, generic/function-binding closure, predecessor availability | `semantic/check/publication.rs` and generic finiteness |
| Proof fragment store | Local proof nodes plus imported claim slots; checked composition map | Current checked-program publication and audit/remapping |
| Lowering/backend | Per-instance checked IR, layout/release keys, stable symbols and fragment plans | `compiler/src/backend/emitter.rs`, ABI and generated helpers |
| Native construction | Pinned LLVM planner/worker process, optimized objects, final link manifest | Existing launcher/native build path |

Use these logical key shapes (typed serialized tuples, not concatenated names):

```text
ModuleKey = (package input namespace, normalized module components)
DeclKey = (ModuleKey, declaration domain, optional type owner, declared name)
InstanceKey = (DeclKey, ordered resolved type/const/function argument vector)
ClaimKey = (InstanceKey, clause role/ordinal, normalized relation)
QueryKey = (query family/schema, subject key, explicit configuration inputs)
Receipt = (producer QueryKey, canonical result, dependency results, local evidence)
ObjectKey = (fragment identity, IR, backend plan, imported bodies, target/toolchain)
```

In this single-package implementation the package input namespace is the
canonical selected graph location, scoped by compiler/specification identity.
Moving a whole checkout may miss this version-private cache; it cannot alias
another root. Within that namespace, physical source filenames, graph row
positions, aliases and dense arena ordinals do not enter declaration identity.
Function-local node paths identify proof occurrences only within their
canonical body revision. Statement insertion may recheck that function; it
must not renumber unrelated functions. No persistent statement identity
matching heuristic is required.

A stored query record contains schema/version, key, canonical input/result
values, consumed dependency keys and values, typed payload, and a complete
publication marker. Hashes address records; canonical equality resolves
collisions in acceptance-bearing records. Decode/schema/checksum failure is a
miss. Publish by temporary write plus atomic rename after success. One in-flight
producer per key coalesces parallel demand. Cycles go through the specified
component query, never recursive memoization that treats an unfinished result
as success. A bounded memory cache and disk reclamation may discard results;
resource policy changes work performed, never source acceptance.

At each build: capture inputs; validate graph and selected source membership;
form interfaces and inventories; resolve/check correspondence; discover finite
instances and current components; validate/recompute demanded body and proof
queries; compose current receipts; lower/plan dirty fragments; reuse or rebuild
objects; perform an ordinary native link and publish only a complete result.
Interface formation can overlap independent work. A source module DAG does
not impose serial LLVM execution or replace the concrete proof graph.

For a queried record, recursively validate its recorded dependency results.
If they are equal, reuse. Otherwise recompute with the ordinary producer while
recording a fresh read set; an equal resulting semantic value stops downstream
invalidation. Retire removed edges, negative lookups and obsolete witnesses.
Do not replace the old valid executable after a failed prospective build.
Freshly validated independent results may still enter the cache.

Source input detection is an explicit cost: a fresh CLI process reads/hashes
the selected source snapshot and directory inventory before trusting its content.
Timestamps alone and advisory file watchers are not acceptance authority.
A future verified content-snapshot provider can avoid rereading bytes, but no
such service is required or claimed here. Warm checking can therefore have
linear input-validation I/O while doing zero unchanged parsing/proof/backend
work. Report that I/O separately instead of calling the entire no-op build
constant-time.

A callable's written claims and checked body have separate dependencies. A
caller reads the public contract's resolved field identities, projections and
current proof availability. Editing only the body rechecks that implementation;
unchanged claims and availability permit caller proof reuse. Optimized
consumers of the old body must still regenerate. A published field that a
consumed contract or client annotation mentions is part of that consumer's
semantic input, so changing it may require source-proof edits and rechecking.
Private fields are never another module's proof input; unused fields do not
become all-body dependencies through a whole-interface hash.

### LLVM construction protocol

Start with one concrete function plus inseparable local helpers per bitcode
fragment, with private constants/release helpers assigned explicit owners,
and compare that granularity with one fragment per module before relying on it:
the finest fragments give the best reuse and the greatest risk of lost
optimization and per-object overhead.
Use the same optimized path on cold and warm builds. A persistent planner
consumes LLVM summaries and symbol resolution through a pinned LLVM-version
backend process. A worker request names its own bitcode, exact imports,
exports/internalization, prevailing definitions, target/features, optimization
pipeline and profile content. Its successful response is the optimized object
and dependency/diagnostic metadata. Rust consumes files/protocol values rather
than linking unsafe LLVM FFI into the acceptance checker.

Expose planner stages as queries: symbol resolution, current call/reference
components, live/export sets, cost/import candidates including rejected
candidates, prevailing definitions, per-fragment import/internalization plans,
and worker actions. Each enabled LLVM planning transform must declare all its
read inputs; a truly global analysis gets an honest global query with result
comparison. Cross-module import and specialization are enabled from the first
native modular experiment. Never cache solely by the previous import list.

The first optimized modular build uses stock ThinLTO planning, a full thin
link over summaries on every build, with LLVM's backend object cache. It
already reuses unchanged optimized objects. An LLVM-version-specific planner
adapter that persists planning state is added where upstream APIs do not
expose the required read set, once warm-build measurements show thin-link
planning to be a material share of edit latency; until then the stock full
index rebuild is both the delivered planner and the differential oracle for
any later adapter. No stable cross-LLVM protocol or remote worker service is
selected. Changing LLVM invalidates its artifacts.

Full-LTO is a runtime-quality comparator. If a representative workload loses
an optimization because a fragment boundary hides information, improve the
summary/import transform or join the affected optimization region; keep the
source/checking units unchanged. Use measured cost to choose larger groups,
not a permanent module-sized LLVM unit. Global invalidation when a real global
fact changes is valid; omitting that dependency is not an optimization.

### Ordered implementation slices and completion evidence

Each slice advances the same final system; none is a reduced completion target.
Do not mark the full work finished after merely generating several objects.

| Slice | Implement | Required discriminating evidence |
|---|---|---|
| 1. Normative boundary | Reconcile this branch's v0.69 grammar with the exact integration base, amend/archive the active spec once, implement graph/source roles, names, publication, correspondence, complete nominal ownership, type-owned variants | Grammar and parser cases; wrong-role, missing-edge, private access, duplicate definition and graph-order negatives; existing single-bundle cases keep their behavior under the selected entry path except for the stated changes to variant construction, source readonly fields and the three reserved words |
| 2. Checked interfaces and module verdicts | One visibility rule for code and annotations, module-relative readonly, CALL-4 result projections, exact structural effects, public enum/group rules, interface-derived proof components with per-module summary publication, interface check and module check with pending declarations | Queue factory/client; GrowVector external wrapper, function-kind actual and explicit invariant/certificate; private-field, readonly write/construction, stale-state, hidden linear remainder, exact-effect and unproved postcondition negatives; a module checked with a missing dependency implementation; an unchanged caller verdict after a callee body starts calling a supplied actual; a module verdict that uses a summary of its own member of a component containing another module's instance before that instance is checked |
| 3. Query and proof persistence | Canonical keys, recorded read sets, local proof fragments, current SCC availability, atomic receipts, source-map remapping, impact report and cached runtime objects | Cold/warm edit sequences with equal verdicts, changed cycle/edge deletions, failed producer and corrupted cache miss; impact reports that equal the failures a cold check finds after the same interface edit; same source observations with optional optimizer facts disabled |
| 4. Shared specialization and targets | Build-wide instance ownership, layout/release projections, named and unnamed entry binding, target heap closure, attribution of instance and target failures, runtime selection | One instance requested by several modules; kernel/tool shared module including unused allocating helper; hidden heap and called generic actual negatives reported at the introducing function or template; no allocator symbol required by kernel output |
| 5. Optimized fragments | Stable symbols, one prevailing definition, cross-module imports with stock ThinLTO planning, cached optimized objects, and a persistent planner once measurement justifies it | Inline-body and formerly rejected import edits; layout/ABI changes; recursive helper and scheduler/runtime ownership; clean/warm executable equivalence; fragment-granularity comparison |
| 6. Cost and quality | Explicit paired experiments on real programs plus controlled scaling | Separate input/check/proof/plan/backend/link costs, affected queries and object counts, peak memory/cache size; account for each repeatable runtime loss against the same-image and full-LTO comparisons |

Preserve a legacy source-bundle CLI as a driver-formed synthetic single module
feeding the same checker during integration. It cannot combine with a graph,
act as a second visibility policy inside a graph, or bypass the new checks.
Its compiler-owned synthetic interface derives the existing entry signature
from that same input inventory and grants no cross-module source exports. The
legacy `program no_heap` input keeps its current source-wide formation rule
in this entry mode; graph sources reject that spelling. This is an explicit
input compatibility rule feeding the same checker, not an alternate cache or
proof path; the stated language changes, such as type-owned variant
constructors, apply to it as well. It does not permit `.wfm` bodies. Retire this compatibility entry only as a separately
explained interface change, not by weakening existing conformance coverage.

The implementation must also provide the interface check, module check,
impact report and composition check of the
[workflow section](#architect-and-implementer-workflow), a `check` over all
registered modules without requiring an executable target, a build of one
named entry or of an unnamed entry function, a way to disable cache reuse for
differential verification, and a machine-readable query/phase report. The
module check and impact report are structured outputs an orchestrating agent
can read, not only rendered diagnostics. CLI spellings belong to the driver;
source acceptance and graph meaning cannot depend on them. No daemon, package
server, installation manager or distributed build service is required.

### Grammar qualification

The candidate grammar and its standalone qualification adapter were retired
when the active specification v0.70 took the productions. The generator's
FIRST/FOLLOW, strong-LL(2) and overlapping-predicate checks now run over them,
for the `program` and `graph_file` starts, at every compiler build, and the
parser's production-coverage test derives every production.


## Discriminating validation criteria

These criteria precede any experiment for selecting this design. No controlled
performance measurement has been made for this proposal; the exploratory
baseline above only orders the work.

### Interface, module and collaboration qualification

Verify that a caller can determine every public signature, capability, effect
and proof clause from the handwritten interface and explicit dependency
interfaces, without implementation browsing or generated missing clauses.
Every alias used by that interface must be declared in its own header.
Use ordinary complete declarations, including generic/function-kind APIs.
Preserve GrowVector's actual proof requirements through its published storage
field, without weakening the library contract. Record declaration-edit costs,
reading errors, interface and root-graph editing conflicts and cross-module
coordination before claiming collaboration benefits. No such trial has been
performed.

For the workflow, check a module whose dependency has declarations without
definitions, a failing body and a body under edit: the module's verdict and
diagnostics must equal those obtained with the dependency complete. Edit a
callee body to start calling a function actual supplied by a caller in another
module and confirm the caller's verdict and proof reuse are unchanged. After an
interface edit, the impact report must list exactly the definitions and bodies
that a clean check then rejects. An interface check must succeed or fail
without reading any `.wf`, and a module check must report every pending
declaration while still checking the module's other definitions.

Require negative witnesses for absent/duplicate implementations, mismatched
labels, parameter kinds, bounds, effects or contracts, private access from
another module in any role, private top-level names or fields in public
signatures and contracts, conflicting dependency roots and cycles involving private
dependencies. Changing only an implementation requirement must diagnose a
correspondence failure. Interface-only declaration checking must not authorize
lowering without a checked implementation. A private helper in one file must
be usable from another without a public declaration or per-file import.

Require equivalent interface/implementation signatures with different local
aliases, and rejection when an alias instead names a different nominal or
callable. Exercise module, function, constant, type/constructor and group
aliases in their actual grammar roles, including generic calls, matches and
contracts. Check file isolation, same short name with different targets in two
implementation files, missing graph edges, alias chains, duplicate names,
wrong-case/domain aliases, private targets, shadowing and attempted re-export.
An alias in `.wfm` must not become a public member or silently enter a `.wf`.
Owner-dependent field/argument/payload labels must keep their declared spelling.

Reject executable bodies in `.wfm` and `public` anywhere in `.wf`. Exercise a
public record whose fields are individually public, a mixed-field struct, a
struct with a `public readonly` field, and a public struct whose complete field
list is private. Keep private support in `.wfm`; reject missing support in
`.wf`, inaccessible types in public signatures/fields, a `public` alias,
`public` on a member of a private type, `readonly` on a private field and
duplicate/extended struct definitions. Qualify direct reads, writes, disjoint
field borrows and the selected consuming operations, including droppable and
linear private remainders. Accept in-module writes of a readonly field; reject
external `set`, written-reference arguments and construction through it, and
reject a private field in another module's code, contract, invariant, `use`
premise, effect row or formal. Derive and check all capabilities rather than
trusting a type's publication modifier. Retain ordinary `opaque` behavior and
REF-3 rather than synthesizing reference-returning getters. Compare private
layout changes against published-field changes for semantic, layout, release
and codegen invalidation. Qualify by-value allocation-free use instead of
forcing handles or claiming unmeasured accessor inlining.

Permute directory enumeration and top-level item order; preserve local lexical scope
and reject constant/group cycles and invalid recursive layouts by their actual
rules. Move a function between files, add a private file, and change one public
declaration with its implementation. Compare checking, correspondence and
backend query counts plus current-source diagnostics. A whole-interface or
build-file fingerprint invalidating all bodies fails precision. Verify public
concrete type identity is shared with implementation uses, and separately
qualify imported capability/release facts.

Compare an indivisible LLVM module per WF module with compiler-owned backend
partitions on the same source and optimization policy. Count frontend/proof
reuse separately from LLVM work: retaining source judgments while regenerating
a whole module object is not fine-grained backend reuse. Record object counts,
link cost, peak memory and missed inlining/layout opportunities. File moves
must not define new semantic compilation boundaries; debug-info updates may
still require output changes. Runtime quality and required edit precision,
not the number of object files alone, select the backend grouping.

### Namespace and dependency qualification

Exercise `vector/module.wfm` with `vector/*.wf` and
`vector/other/module.wfm` with `vector/other/*.wf`. Reject the former sibling
and repeated-name paths as alternative interface lookup forms. Exercise an
explicitly registered root module and an unregistered namespace-only root.
Parent compilation must not
collect child implementation files; an unmatched implementation directory must
not acquire an ancestor owner. Check that canonical directory enumeration,
member addition/removal, duplicate declarations, namespace/declaration clashes
and ambiguous root/path bindings have deterministic results across supported
hosts. All graph-registered modules and their prefixes enter namespace lookup,
independently of the selected target; adding an unregistered module on disk must not silently add a declaration or
name collision. No implementation filename introduces another namespace.

Check that the current package uses `pkg::` without an application/library
nickname and reject attempts to rebind it. Resolve graph and source paths from
the same explicitly selected graph directory, independent of working directory.
Reject a second active graph or an external package binding in this grammar.
The future external-package investigation, if selected, must separately test
consumer renaming, versions, owning-package references and graph authority;
those cases are not required for this single-package implementation.

Require a declared direct grandchild dependency and a cross-subtree
`a/b/c -> d/e/f` edge when the target row is earlier. Exercise child-to-parent
and parent-to-child dependencies in separate valid graphs; ancestry grants
neither a permission nor a prohibition. Admit the two-branch interleaving
example without moving directories. Reject missing/duplicate module records,
missing/duplicate/forward/self edges, unknown paths, ambiguous roots/aliases,
hidden source imports and unlisted use of an earlier or transitive module.
Public-interface and implementation references use the same adjacency
authority. Preserve private-access failures independently of graph validity.

For any attempted cycle, at least one edge must fail the earlier-target check
under every declaration order. Validate that the checker never infers or
silently repairs ordering. Test a valid explicit edge to an earlier module and
an invalid reference to an unlisted earlier module separately: order is not
adjacency. A graph edge also does not make the target's implementation proved.

Compare matched graph additions, removals and reorderings with unchanged API
definitions, including the former subtree interleaving witness. Confirm that
all dependency declarations are edited in the root file, with no repeated
source import list or distributed rank. Count graph rows moved, concurrent
textual conflicts, source edits required by actual API use, and revalidated
queries separately. A single-file declaration does not imply a one-line diff,
no merge conflicts or a solution for truly cyclic requirements. Consumer-scale
coordination costs remain unmeasured.

Exercise check-only module selection and all-module checking, graphs with no
targets, and multiple targets sharing one graph. Build a no-heap kernel and a
heap-using tool over the same heap-free library without duplicate APIs or
dependency maps. Target selection must not change module identity, namespace
collisions or permissions. Each selected source module's unused definitions
still receive normal safety checks; disconnected unselected target modules
are not silently folded into that executable's source composition.

Check that a heap-using helper outside the selected conservative execution
closure does not reject a no-heap entry, but a reachable private call, generic
actual, heap-bearing representation, entry argument or derived release does.
Include required native/runtime supplies and confirm that a source-only
summary cannot hide their heap requirement. A potentially executable call
cannot pass just because LLVM later deletes it. Unused implicit prelude
availability alone is not a call. Entry/target/heap-policy edits must reuse
unaffected ordinary proofs while validating the newly selected composition;
changing a callee's heap requirement must invalidate the relevant target check.
Working-directory changes must not change root binding, and canonical path
aliases must not let one module appear twice in the graph.

Check incremental invalidation for graph edges, graph row ordering, root
bindings, directory inventory, interface/body edits and path renames. A valid
order-only edit must preserve module/declaration identities and unchanged
source proofs; it can revalidate order checks and source locations. An unused
edge addition must not by itself reprove every body; selected-graph closure
and current checked-composition obligations still apply. Deleting a used edge
must invalidate the corresponding permission/use query even if target APIs
are unchanged. Root/graph-file digests and numeric row positions must not
become all-body cache keys. Changing an ancestor's API has no effect on a leaf
consumer solely because the names share a directory prefix. The strict
position argument establishes the abstract guarantee, not implementation or
performance.

For aliases, compare renaming with the same target against retargeting to a
different declaration. A semantics-preserving rename may update locations but
must not duplicate generic instances or reprove unrelated bodies. Moving a
body to a file with a differently bound alias must change its resolved input;
adding an unused alias that collides with a local must still invalidate the
scope check. These witnesses distinguish identity from spelling and prevent a
blanket claim that alias-only edits never affect acceptance.

### Correctness and dependency precision

For a fixed specification, compiler, target, source snapshot, dependency
selection, declared architecture order and optimization policy, compare a fresh build with builds reached
through edits, reversions, process restarts, different worker counts, and cache
eviction. Require identical acceptance, rule attribution and current-source
diagnostic locations; accepted executables must have the same independently
checked results. Report diagnostic ordering separately where DIAG-1 permits
implementation choices.

Include private-body changes, contract changes, published-field and
nominal-layout changes, unused and newly visible declarations, generic body and
argument changes, function-kind bindings, new and deleted dependency edges,
recursive-component merges and splits, no-heap propagation, optimizer imports,
and linker inputs. Cold and incremental runs must agree even when a newly
formed recursive component removes a previously usable postcondition.

Count query execution and invalidation by phase. A repeated no-change build
executes no body checking, proof derivation, LLVM optimization, or object
generation. An isolated nongeneric body edit with unchanged semantic boundary
and recursion membership rechecks that body's verification unit; unchanged
callers reuse source proofs. Optimizer consumers that imported the old body
must be rebuilt. Invalidating every importer solely because a whole module's
source hash changed fails the precision criterion.

Cross-module privacy needs paired witnesses: a private field selected from
another module rejects identically in executable code and in a contract,
invariant, `use` premise or effect row, while the same path through a published
field is accepted in every role. No private top-level type/function becomes
public. Interface capabilities must match checked representations, and
construction/destructuring cannot bypass linear release, readonly or existing
opacity. Cache eviction and an unrelated failed module
never grant authority to an unverified component. Keep normative cold conformance
execution and targeted incremental edit sequences distinct; do not replace
conformance execution with shared cached test verdicts.

### Runtime quality and construction cost

Hold WF source, algorithms, target CPU, LLVM version, runtime, profiles and
observable results fixed. Compare the current monolithic backend, separate
objects without cross-module optimization, and the proposed optimized
incremental backend. A full-LTO build is a quality comparator, not an assumed
performance optimum. Attribute every repeatable loss to a concrete missed
optimization or layout decision; do not average away a regressing workload.

Measure cold construction, unchanged rebuild, implementation-only edit,
interface edit, generic edit, and broad dependency change. Separate WF parsing,
resolution, checking/proof, specialization, optimization planning, LLVM
backend, native linking, and executable publication. Record peak memory, CPU,
wall time, loaded bodies, rebuilt partitions, and cache size. Run same-image
controls and independent output oracles under the maintained performance
method. Use real multi-module consumers plus controlled scaling cases; neither
a tiny corpus nor synthetic scale establishes large-project runtime quality.

An optimization policy is selected only after these observations distinguish
it from the alternatives. Broad rebuilds caused by actual dependency changes
are reported as such; a small source edit is not a promise of constant work.

## Design suitability and implementation evidence

The proposed boundary is one explicit source DAG, self-contained interfaces
with one representation definition, one visibility rule for code and
annotations, module verdicts that depend only on interfaces, finer-grained
source/proof/codegen queries, and ordinary native linking. Published
`public readonly` fields and direct structural annotations cover the selected
container, wrapper and explicit-proof witnesses without getters in contracts,
logical function kinds, termination admission or effect-alias expansion. The
deliberate cost is that a field a contract needs is part of the interface, so
changing it is an explicit interface change; that is the property the
architect/implementer workflow wants. Representation-independent models remain
a deferred opportunity with reopening criteria in LANGUAGE.md and the
maintained TODO. Implicit type invariants remain unselected; operations state
and prove their own boundaries.

The main engineering risks are complete dependency tracking, safe claim
rebinding after component changes, the conservative component rule's cost in
real higher-order code, the fidelity of impact reports, and optimization
quality across fragments. Their consumers and qualification controls are specified
above. Runtime and build-time superiority are not established by this design;
the paired experiments are implementation acceptance work. A stable artifact
ABI, remote cache service, package resolution and incremental native linker
remain outside the selected scope.

The initial grammar candidate was qualified using the existing compiler
generator, including a prefix check that it kept every active form. The source
demo, container argument and cold/warm transition matrix began as design
evidence. Execution and performance evidence is recorded separately in the
[demo walkthrough](demo/README.md) and the
[build-cost results](../../experiments/modular-build-cost/RESULTS.md), scoped
to their named revisions. The [import disposition](#disposition-of-the-import-implementation)
distinguishes that retired prototype from the compiler retained by this PR.
The live specification is unchanged. The owner approved the module, name,
visibility, readonly, proof, effect and compiler decisions, including retained
component evidence, the legacy source-bundle entry and per-module summary
publication, into the live design trees. Exact spec
rule/token deltas and new version identity are
computed against the integration revision, not copied from this branch after
other language work has merged. The maintained TODO records the implementation
and measurement obligations rather than leaving these choices undecided.
