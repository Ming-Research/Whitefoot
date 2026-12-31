# Safety claims

This page lists what Whitefoot claims about a program the compiler accepts, what each claim rests on, what is not claimed, and what the claims trust. Every line can be checked against the [specification](../spec/kernel-spec.md) and the [conformance cases](../tests/conformance/manifest.jsonl) without taking the project's word for it.

All claims hold under one condition, stated by the specification's scope rule `SCOPE-3`: the trusted base ([below](#the-trusted-base)) is correct.

## How to read this page

Each claim below has a table. Its rows are specification rules; the columns say how the rule is checked.

| Column | Meaning |
|---|---|
| Rule | A rule of the specification, by its stable ID. |
| Contribution | What the rule adds to the claim, in a clause. |
| Rejecting cases | Conformance cases whose declared verdict is a rejection citing that rule. They show that an accepted program has cleared the rule. |
| Accepting cases | Cases that cite the rule and are declared accepted, or compiled and run to a declared exit status. They show that the rule admits the safe form and that the safe form executes. |
| Other evidence | For a rule that no source verdict can tell apart (such as a permission an implementation may or may not take), the `covered_by` key of the rule's annotation in `tests/conformance/annotations.jsonl`, then the test files that name the rule. The key is the manifest's name for a kind of evidence, not a file: the annotation's `reason` describes in prose what the tests do, and `policy` marks a standing disposition of the checker that no test asserts on its own. The files are compiler and program tests that `make check` runs; `make conformance-run` does not. The check requires each file to exist and to contain the rule's ID, and cannot say that the test checks what the rule requires. |

The cases are a readable sample: the manifest lists every case, and each case's `rules` field names the rules it exercises. A case named here can be opened at `tests/conformance/cases/<id>.wf`, or a directory of that name for a module-form case, and its `doc` field in the manifest says what it protects.

`make safety-claims` checks this page against the specification and the manifest on every `make static`. It fails when:

- a rule named here is not defined in the specification;
- a case named here is not in the manifest, no longer cites the rule, or no longer has the verdict its column promises;
- an "other evidence" key differs from the rule's annotation in `tests/conformance/annotations.jsonl`, or a test file named beside it is missing or does not contain the rule's ID;
- a claim has no rejecting case or no accepting case;
- a table's header differs from the one this page uses;
- one of the five limits under [Not claimed](#not-claimed) is missing, or its quotation no longer occurs verbatim in the rule it cites;
- a `make` target named under [Reproducing](#reproducing) does not exist.

The check reads declared verdicts. That the compiler reaches each declared verdict is what the gate's conformance run decides, and `make conformance-run` repeats it.

## Claims

### No memory corruption

An accepted program does not read or write outside an object's storage, use a value after its owner released or moved it, release a value twice, or keep a reference to storage that was released or changed shape.

| Rule | Contribution | Rejecting cases | Accepting cases | Other evidence |
|---|---|---|---|---|
| `OP-4` | Every subscript carries the obligation `i < len`. The checker proves it or rejects the program; no bounds check is emitted. | `op4-neg-index-undischarged`, `op4-neg-counted-past-array-end`, `op4-neg-segments-index-past-count` | `op4-pos-index-discharged` | |
| `OWN-1` | Every value has one owner, and a consumption of it is written once. | `own1-neg-return-borrowed-box` | `own1-pos-consume-once` | |
| `OWN-17` | A binding any part of which was moved is dead, and a later use is rejected. | `own1-neg-index-atom-after-move` | `own1-pos-moved-owner-local-origin` | |
| `REF-2` | A reference is valid only until a write, move, release or window change reaches its path; using an invalid one is rejected. | `ref2-neg-paged-element-after-grow`, `ref2-neg-update-takes-the-key-of-a-later-entry-with-its-binding` | `ref2-pos-reference-used-before-sibling-move` | |
| `REF-3` | A reference never escapes the function that formed it: it cannot be returned or stored in an aggregate. | `own4-neg-return-local-borrow` | `ref3-pos-index-result` | |
| `LIV-1` | Every join agrees on which bindings are live, so each release at scope exit is unconditional and runs once. | `liv1-neg-branches-disagree-on-liveness` | `liv1-pos-loop-moves-and-restores-an-outer-binding` | |
| `STOR-3` | Releases are derived by the compiler and run exactly once on every edge that leaves the owner's scope. | | `stor3-pos-release-cell-parts`, `stor3-run-a-handle-is-released-where-its-block-ends` | |
| `OP-14` | `free_empty` consumes a window of the shapes its row names, and a window of linear elements is released only through it. | `prov6-neg-dispose-without-a-capability-leaf` | `op14-pos-free-empty-empty-window` | |
| `REL-6` | Every requirement of a call is proved there, `window.len == 0_u64` of `free_empty` among them, so an element that may not be dropped never is. | `op14-neg-free-empty-nonempty-window` | `inv1-pos-linear-container-reinit-length` | |
| `STOR-6` | A size, alignment, offset or stride that is not representable on the selected target stops compilation before any target-dependent output containing it is emitted; it is never wrapped, truncated or underallocated. | | | `compiler-target-layout-tests` `compiler/src/backend/tests/windows.rs` `compiler/src/backend/tests/exhaustion.rs` |

The cases show that the checker rejects each unsafe shape it is declared to reject. They do not enumerate unsafe programs: a program the checker accepts by mistake is a soundness defect, not a failing case. Memory safety of the generated code and of the runtime rests on the trusted base.

### No data races

The specification states this guarantee in `SAFE-3`: no execution of an accepted program has a race, for every input and every host that keeps to its histories, on the condition of `SCOPE-3`. It follows from the rules together, and these carry most of it: a spawned context is given only the storage its arguments moved or copied into it; the state of a shared object is reached only through the bindings of an atomic statement; the shared effects take effect in one total order; and an implementation may overlap two statements (`PAR-1`) or two iterations of a counted loop (`PAR-2`) only where their accesses are proved disjoint or accumulate one cell. [Not claimed](#not-claimed) says what the guarantee leaves out.

| Rule | Contribution | Rejecting cases | Accepting cases | Other evidence |
|---|---|---|---|---|
| `CAP-1` | The kernel defines no capability category and no concurrency permission beyond the overlap relation, the effect row and the overlap permissions of `PAR-1` and `PAR-2`; its one concurrency construct is the start of a context, and a shared object adds no permission. | | | `compiler-ownership-model` `compiler/src/semantic/tests/kernel_permission/shared_handles.rs` |
| `WAIT-3` | A spawn's callee has only value parameters, and the started context's footprint is the storage its arguments moved or copied into it, so no statement of the starting context overlaps it. | `wait3-neg-reference-parameter` | `wait3-pos-spawn-let` | |
| `SHARE-2` | The bindings of an atomic statement are the only paths to a shared object's state; a statement names at most one ordinary object, beside cancellation states it only reads. | `share2-neg-second-target` | `share-pos-handle-moved-in-block` | |
| `SHARE-3` | The shared effects (atomic statements, closes, and the reads and claims of a one-word cell) take effect in one total order, and an atomic statement's guard and block have exclusive access to the states of the objects it names. | | `share-pos-map-keyed-counter-one-object` | |
| `EFF-5` | A call's declared effect row is applied to the actual paths; two paths of one call that are not proved disjoint, one of them written, are rejected. | `own12-neg-alias-uniq-args` | `own12-pos-distinct-uniq-args` | |
| `OWN-7` | Two places of one root overlap unless a position of their paths separates them, and two subscripts separate them only where they are proved distinct. | | `own7-pos-distinct-noverlap` | |
| `PAR-1` | An implementation may overlap two members of a strand when each pair of their accesses of which one writes is proved disjoint or accumulates one cell, and each obligation of a member is derived with no fact an earlier member establishes. A member that contains a waiting step, reaches a one-word cell, writes or consumes a place holding a shared handle outside the storage it creates, or can leave other than by its normal end has no permission. | | `par1-pos-a-view-argument-is-a-footprint-on-its-origin` `par1-run-calls-that-end-shared-handles` | `compiler-permission-judgment` `compiler/src/semantic/tests/kernel_permission.rs` `compiler/tests/programs/parallel.rs` |
| `PAR-2` | An implementation may overlap the iterations of a counted loop when any two of them at distinct values of the binder may overlap under `PAR-1`, with no fact another iteration establishes. | | | `compiler-permission-judgment` `compiler/src/semantic/tests/kernel_permission.rs` `compiler/tests/programs/parallel.rs` |

The two permission rules grant an implementation room over an already accepted sequential program, and the lack of a permission never rejects the source (`ERR-4`). Under a permitted overlap every place holds, at the end, the value it holds when the members execute in order (`PAR-1`), so no source verdict can tell an overlapped execution from a sequential one. The permission judgment and that equality are therefore checked by compiler and program tests, which the files in the last column name and the annotation of each rule in `tests/conformance/annotations.jsonl` describes.

### No uninitialized reads

An accepted program does not read storage that holds no value. A slot outside a window's length cannot be read, because a subscript is bounded by `len`; a moved-from binding cannot be read until it is assigned again; and no operation leaves a hole in a window or an array.

| Rule | Contribution | Rejecting cases | Accepting cases | Other evidence |
|---|---|---|---|---|
| `WIN-1` | The initialized slots of a window are exactly the `len` slots beginning at `head` modulo `cap` (at slot zero on `Slots` and `Paged`), every other slot holds nothing, and a subscript is bounded by `len`, never by capacity. | | `win1-pos-window-is-len-slots` | |
| `OP-4` | The subscript obligation is `i < len`, so a read or an assignment target of a slot below capacity but not below `len` is rejected, as is a read of a window formed empty. | `win1-neg-subscript-above-len`, `op4-neg-a-run-element-read-carries-its-obligation`, `set1-neg-rhs-shifts-the-target-slot` | `op4-pos-index-discharged` | |
| `OP-13` | `slots_new`, `ring_new`, `box_slots_new`, `box_ring_new` and `box_paged_new` build an empty window, `slots_from_array` consumes a full array into a full window, and `array_filled` and `box_array_filled` fill every slot with the supplied value, so no construction leaves an uninitialized slot inside a window or an array. | | `op13-pos-segments-empty-run`, `type9-pos-segments-fill-and-join` | |
| `WIN-3` | There is no take operation and no hole: a move out of a window slot or an array element is rejected. | `win3-neg-move-out-of-window-slot` | `win3-pos-payload-move-walks-a-list` | |
| `OWN-17` | A dead binding cannot be read. | `own1-neg-index-atom-after-move` | `own1-pos-moved-owner-local-origin` | |
| `LIV-1` | At every join all predecessors agree on which bindings are live, so no path reads a binding another path moved. | `liv1-neg-branches-disagree-on-liveness` | `liv1-pos-loop-moves-and-restores-an-outer-binding` | |
| `OWN-11` | A loop body may not leave an outer binding dead at its backedge, so no iteration starts with a binding the previous one consumed. | `own11-neg-move-outer-in-loop` | `own11-pos-loop-inner-region` | |
| `SET-1` | Assignment revives a dead binding, and its target is evaluated and judged after the right-hand side, so the store never reaches storage the right-hand side moved or released. | | `win3-pos-affine-set-target-releases-old-value`, `set1-pos-rhs-grows-the-target-block` | |

### No silent overflow

An accepted program computes no integer result outside its type unless the program names a mode (`+wrap`, `+sat`, `+checked`) that defines the result. A bare operation, a conversion or a constant expression whose result could leave the range is rejected before the program is built.

| Rule | Contribution | Rejecting cases | Accepting cases | Other evidence |
|---|---|---|---|---|
| `OP-7` | Every occurrence of an operation resolves to one row of the operation table, its mode included, so no operation has an implicit overflow behavior. | `op7-neg-missing-prefix` | `op7-pos-name-convention` | |
| `OP-17` | A row whose domain is not every value carries it as an obligation: `+ - * / %`, `ineg`, `iabs`, `ishl`, `ishr` and `cvt` written bare must be proved to fit, with a nonzero divisor and an in-range shift; the checked form returns a `Result`; and the wrapping and saturating rows give a stated value at every operand. | `op2-neg-exact-absolute-minimum`, `op2-neg-left-shift-amount-unbounded`, `op6-neg-unproved-domain`, `op6-neg-inexact-constant` | `op2-pos-early-return-divisor-guard`, `op6-pos-cvt-checked`, `op2-pos-sat-mode`, `op8-pos-integer-width-edges-run`, `x-arith-wrapping-overflow-observed`, `x-arith-iadd-checked-overflow-err-arm-runs` | |
| `CONST-1` | Constant expressions are evaluated exactly in the unsigned 64-bit domain; one that leaves it is rejected. | `const1-neg-eval-overflow` | `const1-pos-array-size` | |

### No runtime traps

An accepted program contains no abort, exception, unwinding edge, runtime check or fallback that a failed proof could reach. Every partial operation was proved to be within its domain before lowering, and a proof the checker cannot complete rejects the program instead.

| Rule | Contribution | Rejecting cases | Accepting cases | Other evidence |
|---|---|---|---|---|
| `SCOPE-2` | A program is accepted only if every obligation of a partial operation is proved before lowering; an unproved one rejects the program, and no statement can request a runtime fallback. | | `scope2-pos-accepted` | |
| `EFF-4` | Accepted source has no abort, exception, unwinding edge or runtime proof fallback: the only endings of an execution its source causes are the entry's return and a call of `exit_now`, neither taken because a proof or a check failed. | | `wait2-run-exit-from-nested-call` | `compiler-source-proof-erasure` |
| `ERR-4` | Expected environment and input failures are values; every other obligation of a function, an operation's domain, a bound, a reference or a separation is a source obligation whose failure is a rejection. | | `err4-pos-recoverable-value-test-undecided`, `err4-checked-domain-violation` | |
| `OWN-8` | The checker rejects any program it cannot prove conformant. | | | `policy` |
| `DER-1` | One fixed and terminating derivation proves every obligation, so acceptance depends on no timeout, machine speed or search budget. | | `ent1-pos-instantiation-judged-at-value` | |
| `DER-2` | The derivation's only ceilings count a problem's integers and the instances of a fact, which the source fixes; a problem over one is not proved. | | `rel6-pos-instances-at-the-ceiling` | |
| `OP-4` | Index: the bounds obligation is discharged or the program is rejected. | `op4-neg-index-undischarged` | `op4-pos-index-discharged` | |
| `OP-17` | Arithmetic, shifts and conversions: the domain obligation is discharged or the program is rejected. | `op2-neg-exact-absolute-minimum`, `op6-neg-unproved-domain` | `op2-pos-early-return-divisor-guard` | |

A failed layout, address or target-domain obligation is no source rejection but a target-layout failure (`ERR-4`, `STOR-6`), and that stop emits no target-dependent output containing the failing object.

## Not claimed

The specification states these limits itself. Each quotation is verbatim from the rule cited, and the check above fails if the rule changes.

| Not claimed | Specification | Rule |
|---|---|---|
| Freedom from race conditions in general | “The order in which atomic statements take effect is an input of the execution [EXEC-7], so this theorem excludes data races and no other race condition.” | `SAFE-3` |
| Termination | “The empty row excludes state reads and state writes and does not promise termination.” | `EFF-3` |
| Freedom from deadlock | “An execution in which every strand that has not completed waits for an atomic statement whose guard is false or for another strand, and no host operation is outstanding, takes no further step and does not complete; an implementation may stop it with a report, which is not a program outcome [SCOPE-3].” | `EXEC-8` |
| Resource availability | “The availability of resources is outside the source outcome model: exhaustion of the heap, of a stack, of an operating-system quota or of a resource the runtime needs to start may stop an execution [EXEC-8] with no value, status or release of the language.” | `SCOPE-3` |
| Freedom from undefined behavior if the trusted base is wrong | “The safety statement [SAFE-1, SAFE-2, SAFE-3] holds on the condition that the trusted base is correct” | `SCOPE-3` |

Shared objects can retain one another through a cycle of handles. An object in an intact cycle never reaches its last handle end, so its storage is not reclaimed. SHARE-1 rules out the self-handle type for linear state, and EXEC-2 ties reclamation to the last handle ending. The accepted case `share1-pos-droppable-generic-state-holds-its-own-handle` exercises admission of the droppable type.

A contract states what its author wrote down. Nothing on this page says an accepted program computes what its author meant.

## The trusted base

An accepted program is safe if the following are correct. They are not verified by Whitefoot's checker.

| Part | Trusted for | Size |
|---|---|---|
| The Whitefoot compiler, in safe Rust | Parsing and checking, so that it accepts only what the specification accepts; lowering and emitting LLVM IR that means what the checked program means. | 221,514 lines in 261 files |
| The runtime, in C and LLVM IR, linked into every program | The scheduler (`sched/`); the completion runtime, which carries file, network and timer operations and stop signals (`completion/`); the heap allocator (`heap.c`); the concurrent map and the keyed table behind shared maps (`concurrent_map.c`, `keyed_table.c`); the prelude implementations (`ordinary_values.*`); and the resource-exhaustion floor (`wf_floor.c`). It is also trusted to keep the progress promise of `WAIT-2`, under the conditions that rule states; that is a promise of progress, and no claim on this page rests on it. | 28,549 lines of C and headers in 39 files; 1,036 lines of LLVM IR in 1 file |
| Linked function definitions | Each definition supplied outside Whitefoot source, such as a C function bound by the build, implements its declaration with the same value, ownership, effect, contract and call-lifetime meaning as a Whitefoot body (`SCOPE-3`). The prelude implementations above are the runtime's own and are counted with it. | Not counted: a definition a program binds in is that program's own |
| The Rust crates the compiler depends on | `sha2` and what it pulls in, as listed in `compiler/Cargo.lock`. | Not counted |
| LLVM 22.1.8: clang, lld and the optimizer | Compiling the runtime's C, optimizing and generating code for the emitted IR, and linking. | 5,938,981 lines (LLVM 3,954,214; clang 1,873,115; lld 111,652) |
| The C library | The functions the runtime calls, including `malloc` and `free` under the heap allocator. | Not counted |
| The operating system | The kernel interfaces the runtime uses, such as threads, memory mapping, signals, `io_uring` on Linux and I/O completion ports on Windows. | Not counted |

How the counted figures are made, so that anyone can repeat them:

- The compiler count is every `.rs` file under `compiler/src` plus `compiler/build.rs`, minus test sources (a file in a `tests` directory, or named `tests.rs`, `*_test.rs` or `*_tests.rs`) and minus inline `#[cfg(test)] mod` blocks. Lines are physical lines, blank and comment lines included.
- The runtime count is the files the compiler stages for every link: the `unit(...)` entries in `compiler/src/bin/whitefootc.rs`. It counts the units of every platform. A program on one platform links the shared units and that platform's own, so its runtime is smaller than the total.
- The LLVM count is the lines of the `.cpp`, `.h`, `.c`, `.def`, `.inc` and `.td` files under `llvm/lib`, `llvm/include`, `clang/lib`, `clang/include` and `lld` in the `llvm-project-22.1.8.src.tar.xz` source release, leaving out `test` and `unittests` directories: `find llvm/lib llvm/include -type f \( -name '*.cpp' -o -name '*.h' -o -name '*.c' -o -name '*.def' -o -name '*.inc' -o -name '*.td' \) -not -path '*/test/*' -not -path '*/unittests/*' -print0 | xargs -0 cat | wc -l`, and the same for the other directories. It counts the whole of LLVM, clang and lld, more than any one program exercises. It was run once, on 2026-10-21.
- `python3 .github/check-safety-claims.py --tcb` prints these counts for the checkout, and the list of system headers the runtime includes (49 distinct headers at the time of writing, covering POSIX, Linux, macOS and Windows).
- The figures above were taken from `main` at commit `d1f2a19d2`. They are a snapshot and the check does not hold them to the checkout; run the command for the present figures.

Parts marked "Not counted" are other projects, the machine's own, or a program's own definitions, and their size is not a property of this repository: the version of the C library and the kernel is whatever the host provides, and the crates are resolved by `compiler/Cargo.lock`. The LLVM release is pinned in `.github/toolchain/llvm-assets.json`.

What AddressSanitizer checks of the memory the runtime manages itself:

A build with `--sanitize address` instruments the program and the runtime. AddressSanitizer knows by itself only the memory that `malloc` hands out, which holds the program's heap storage. The runtime takes other memory from the host directly, for the frames of waiting functions, shared objects and concurrent maps, and marks in it what must not be read or written. These are checks of the runs that are made, by the project's tests or by a program's own; they prove nothing about a run that is not made, and no claim on this page rests on them.

| Memory | An access is reported | Tested by |
|---|---|---|
| A block given back to the runtime's pool, until it is handed out again | yes | `frame_pool_poison_test.c` |
| A frame that was released, and the frame memory of a context that no frame uses | yes; a live frame is open to its requested bytes only | `frame_pool_poison_test.c` |
| A part of the pool's host memory that was never handed out | yes | `frame_pool_poison_test.c` |
| The cell array a concurrent map keeps for reuse | yes | `concurrent_map_test.c` |
| A concurrent map's old table while a statement may still use it | no: such a use is allowed, and nothing marks a use that is not | |
| A freed cell array of 2 MiB or more, or another freed block over 2 MiB | only until its addresses are used again: before that the access is a fault | |
| The unused end of a pool block that holds no frames, since a block's size is rounded up | no | |
| A concurrent map's released entry that it keeps in a chunk of host memory for reuse | no | |
| The `io_uring` rings and buffers, and all other runtime memory not named here | not verified | |

## Reproducing

Prerequisites are those of the README's *Try it*: rustup with the [pinned Rust nightly](../rust-toolchain.toml), clang, `make`, `perl` and `python3`. From a clone:

```sh
# once: fetch the locked dependencies, since the run below is offline
cargo fetch --locked --manifest-path compiler/Cargo.toml
make conformance-run
```

`make conformance-run` builds the compiler's test harness and runs every case in the manifest through the ordinary compiler, comparing each result with the verdict the manifest declares. The gate runs the same test as part of `make check`.

`make safety-claims` runs this page's check: the checker's own tests, then the page against the specification, the manifest and the annotations.
