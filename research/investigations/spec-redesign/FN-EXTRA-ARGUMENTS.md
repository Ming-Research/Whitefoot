# Extra generic arguments on selected callables

Item 1404 specifies the draft's FN-2 and FN-3 rejections when a written
generic argument list has no receiving parameters. Item 1386 owns
constructions and calls through function formals or interface members.

## Before the draft and model changes

[Proof CI on `42552d08a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49776348251/job/153347864859)
built `proof/Fixtures/ExtraGenericArguments.lean` against the draft Lean
model's full module verdict, and its build failed. The fixture throws an
error that lists every case when any expectation differs. The record kept
of that run has no Lean error lines, so a [replay on a trial commit](https://github.com/Ming-Research/Whitefoot/actions/runs/50481385072/job/155764002397)
built the same tree with one workflow file added and printed the fixture's
message beside the fixture's own `examples` list. The replay ends with
`lake exit status: 1`, and its only error is the fixture's `#eval` at line
139. The table is that message: the stage, rule, byte span and payload of
each case before the change.

| Written form | Verdict before the change |
| --- | --- |
| `f::<u8>()` | Semantic FN-2 condition 1 at the whole call, bytes 800–814, with `f`, `[]`, and `[type]`. |
| `f::<EmptyBinding>()` | Accepted. The written binding expands to zero arguments. |
| `fn p::<u8>` | Semantic FN-3 condition 6 at the argument, bytes 810–830, with `p` and `a function parameter`. |
| `fn f::<u8>` | Semantic FN-3 condition 6 at the argument, bytes 810–830, with `f` and `1 of 0 arguments`. |
| `m = f::<u8>;` | Semantic FN-2 condition 1 at the entry, bytes 312–335, with `f`, `[]`, and `[type]`. |
| `fn A::m::<u8>` and `m = A::m::<u8>;` | Both accepted. |
| `fn A::m` and `m = A::m;` | Both accepted, but neither accepting program's typed calls retain the call to `take` with `f` as the selected actual. |
| `f()`, `fn p`, `fn f`, `m = f;`, `fn helper::<T>`, and `I<T>::m()` | Accepted. |
| `fn helper` | Semantic FN-3 condition 6 at the argument, bytes 810–830, with `helper` and `0 of 1 arguments`. |
| `fn missing::<u8>` and top-level `m = p::<u8>;` | Resolution FN-3 condition 1 at the argument or entry, with the unresolved spelling and the lookup role and classes. |
| `m = takes_value;` | Semantic FN-4 condition 1 at the entry, with member `m` and `parameter 0`. |

The results are consistent with three existing judgment paths.
`Typing.callTy` compares expanded argument kinds after lookup, so it
reports the generic arity condition or accepts an empty expansion.
`Generics.rawArgFaults` and `entryArgumentFaults` report their existing
kind and count conditions, which do not retain the written arguments.
For members, `Declarations.fnTarget` reads the ordinary function lookup
and `resolveFnsAt` has no result for a binding member. The report
producers also use that lookup, and the qualified lookup failure yields
no FN-3 report from `Names.missRejection`. The missing typed call in
both positive probes exposes the lost target independently of the verdict;
the fixture's message printed `raw forwarding: []` and `binding forwarding: []`
where it expects the call to `take` with `f`.

## Qualified interface formals

[Conformance CI on `74aee776b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49777698983/job/153352538806)
passed both existing qualified-member cases. The active manifest expects
`fn Work::run::<u64>` to reject under FN-2 in
`fn2-neg-qualified-member-specialization-1` and accepts `fn Work::run`
in `fn2-pos-qualified-member-specialization-2`. Both names refer to the
in-scope interface introduction. This run exercised the active manifest.

## Lean model results

The [strengthened baseline on `1b158b44b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49782186079/job/153367971990)
failed the callable fixture. Its workflow printed
`raw forwarding: calls [], edges []` and `binding forwarding: calls [], edges []`:
both forwarding paths lost the typed call and the edge to the selected
second member. It also printed `qualified formal: []`, so the qualified
interface formal was missing from the typed call.

The [proof check on `06618990`](https://github.com/Ming-Research/Whitefoot/actions/runs/49789755543/job/153394017375)
passed the same assertions. The new direct-call reports mark the callee
and carry the written list in order, including when it expands to zero.
The raw-argument and binding-entry reports carry the written target and
suffix at their own sites. The fixture also checks the selected
`helper::<u8>` and its edge argument in both forwarding paths, the
interface formal at a nonzero position, the two refinement failures, and
the member-forwarding cycle.

The [joint proof trial on `215c6b732`](https://github.com/Ming-Research/Whitefoot/actions/runs/49790340766/job/153395998889)
ran `static` and `proof` on a merge of this work with the branch of #1379
at `4436fc115`. That commit is not in this branch's history. In the merged
source, `extraCallArgs` reads the callee's span through #1379's
`boundCalleeSite`, and both branches render written arguments with
`argumentSpelling` (`git show --cc 215c6b732`). The run shows only that the
merged tree passes both checks, with both branches' fixtures; it prints
nothing about the shared helpers. #1379 has since reached `main`; after
merging it this branch calls `boundCalleeSite` for FN-2 condition 4 and no
longer defines a `calleeArgumentSite` of its own.

## Review regressions

The [review baseline on `69ef40dfd`](https://github.com/Ming-Research/Whitefoot/actions/runs/49794275499/job/153409549099)
failed its build, and the record kept of it has no error lines. A [replay
of that tree](https://github.com/Ming-Research/Whitefoot/actions/runs/50481385250/job/155764002913)
printed the fixture's message. It accepted the mismatching interface
receiver and the mismatching qualified formal, where the fixture expects
FN-4 condition 1 at the raw argument. Its instance requests printed as
`([], [exit_status …], [])`, with none of the three calls to `take` the
fixture expects. A use of an invalid binding table carried FN-3 condition 9
(`A::bogus` or `A::m` with `u8`) beside the table's condition 4 reports.
In that tree `WTok.fnArg` held only a path and an argument count, so the
record view could not express a callable's qualified interface application.

The [proof check on `65ce580be`](https://github.com/Ming-Research/Whitefoot/actions/runs/49806995341/job/153453633230)
accepted `fn Work<T>::run` and `fn Work<U>::run` in the same scope and kept
their distinct formal positions in typed calls and instance requests.
`fn Work<T>::run::<u8>` gave FN-3 condition 9 at the raw argument, with
`Work<T>::run` and `u8` as payload fields. Matching instantiated member
signatures passed and mismatches gave FN-4 condition 1 at the raw
argument. Requests from both binding forwarding paths carried
`helper::<u8>`. The malformed binding retained its condition 4
diagnostic when a use named either its undeclared entry or a declared
member alongside that entry.

The [second review baseline on `7a8b3e26a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49828325196/job/153529236335)
also failed its build without recorded error lines. Two replays of that
tree, [one](https://github.com/Ming-Research/Whitefoot/actions/runs/50481384972/job/155764001921)
and [one that printed the whole message](https://github.com/Ming-Research/Whitefoot/actions/runs/50482606498/job/155767728285),
show that it accepted `fn Work<u8>::run` when only `Work<T>` was in scope
and accepted a nested function actual with a mismatching signature. The
fixture's check of the three local qualified uses printed
`source records for member uses: [false, false, false]`. A binding missing
its interface type argument gave condition 3 at its declaration, bytes
50–65, and also condition 9 at the suffixed use of its member, bytes
810–830.

The [proof check on `12a708bd6`](https://github.com/Ming-Research/Whitefoot/actions/runs/49840563059/job/153572752005)
passed the same fixture after the module model changed. `fn Work<u8>::run`
gave FN-3 condition 3 at the qualifier's span with `Work<u8>` and
`the application names no introduction in scope` as payload fields, while `fn Work<T>::run` and
`fn Work<U>::run` kept their formal positions. The nested actual with a
mismatching signature gave FN-4 condition 1 at the nested argument, and the
matching one was accepted. The three local qualified uses passed the source
record checks. The binding missing its interface type argument kept
condition 3 at its declaration and no condition 9 at the use of its member.

The [proof check on `5c4fd6fd2`](https://github.com/Ming-Research/Whitefoot/actions/runs/50478146174/job/155754113886)
passed the same assertions after `main` moved TYPE-9's ordering of exchange
operands into Chapter 6. The raw exchange reader there takes the callable
qualifier count with each raw function argument.

## Draft front-end verdicts

The draft adapter compared rule and half-open byte span for rejections.
It does not compare semantic payloads. The [first named probe on
`3d85cb9d4`](https://github.com/Ming-Research/Whitefoot/actions/runs/49784071065/job/153374476959)
reached the unsuffixed ordinary call, the unsuffixed existing qualified
interface formal, the ordinary and explicit formal actuals, the complete
generic actual, and the call that writes the interface's own arguments.
The [second probe on
`97e961add`](https://github.com/Ming-Research/Whitefoot/actions/runs/49787364214/job/153385784836)
used the draft's binding-colon spacing and empty-block layout. It reached
the remaining three accepting controls and both FN-4 mismatches at their
intended spans. Those eleven entries are in
`tests/conformance/next/ledger/t3-extra-arguments.jsonl`.

The other twelve probes reached these verdicts. The source for the
qualified formal is in the active corpus. The other source records are
under `tests/conformance/next/cases/`. The intended diagnostics are the
ready lines below. FN-2 condition 4 and FN-3 condition 9 are semantic.
FN-3 condition 6 is the incomplete generic actual. FN-3 condition 1 is
resolution in the two missing-target cases.

| Case | Reached |
| --- | --- |
| `fn2-neg-nongeneric-call-with-empty-binding` | accept |
| `fn2-neg-nongeneric-call-with-ordered-types` | FN-2 at 185–199 |
| `fn2-neg-nongeneric-call-with-type` | FN-2 at 185–194 |
| `fn2-neg-qualified-member-specialization-1` | FN-2 at 217–236 |
| `fn3-neg-binding-entry-with-out-of-scope-formal` | FN-3 at 240–241 (target name) |
| `fn3-neg-incomplete-generic-actual` | FN-2 at 290–299 |
| `fn3-neg-suffixed-binding-entry` | FN-2 at 207–219 |
| `fn3-neg-suffixed-bound-actual` | FN-2 at 480–494 |
| `fn3-neg-suffixed-bound-binding-entry` | FN-2 at 408–424 |
| `fn3-neg-suffixed-formal-actual` | FN-2 at 260–270 |
| `fn3-neg-suffixed-ordinary-actual` | FN-2 at 279–289 |
| `fn3-neg-unresolved-actual-with-suffix` | FN-3 at 234–241 (target name) |

```jsonl
{"id": "fn2-neg-nongeneric-call-with-empty-binding", "target": {"kind": "reject", "rule": "FN-2", "span": {"start": 240, "end": 241}}, "rules": ["FN-2"], "class": "new-case", "why": "Owner decision for item 1404. Written generic arguments on a nongeneric ordinary call reject at the callee, even where the argument list expands to zero."}
{"id": "fn2-neg-nongeneric-call-with-ordered-types", "target": {"kind": "reject", "rule": "FN-2", "span": {"start": 185, "end": 186}}, "rules": ["FN-2"], "class": "new-case", "why": "Owner decision for item 1404. Written generic arguments on a nongeneric ordinary call reject at the callee, even where the argument list expands to zero."}
{"id": "fn2-neg-nongeneric-call-with-type", "target": {"kind": "reject", "rule": "FN-2", "span": {"start": 185, "end": 186}}, "rules": ["FN-2"], "class": "new-case", "why": "Owner decision for item 1404. Written generic arguments on a nongeneric ordinary call reject at the callee, even where the argument list expands to zero."}
{"id": "fn2-neg-qualified-member-specialization-1", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 217, "end": 236}}, "rules": ["FN-3"], "class": "renumbered", "why": "Owner decision for item 1404. An interface-introduced formal can be forwarded with no further arguments."}
{"id": "fn3-neg-binding-entry-with-out-of-scope-formal", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 236, "end": 248}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. A top-level binding does not see a function formal local to another declaration."}
{"id": "fn3-neg-incomplete-generic-actual", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 290, "end": 299}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. An ordinary generic function must receive its complete argument list."}
{"id": "fn3-neg-suffixed-binding-entry", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 207, "end": 219}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. Further generic arguments are rejected at the binding entry."}
{"id": "fn3-neg-suffixed-bound-actual", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 480, "end": 494}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. A bound member cannot take a second argument list."}
{"id": "fn3-neg-suffixed-bound-binding-entry", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 408, "end": 424}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. A binding entry cannot supply further arguments to an already bound member."}
{"id": "fn3-neg-suffixed-formal-actual", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 260, "end": 270}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. The selected function has no parameters for the additional written arguments."}
{"id": "fn3-neg-suffixed-ordinary-actual", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 279, "end": 289}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. The selected function has no parameters for the additional written arguments."}
{"id": "fn3-neg-unresolved-actual-with-suffix", "target": {"kind": "reject", "rule": "FN-3", "span": {"start": 231, "end": 247}}, "rules": ["FN-3"], "class": "new-case", "why": "Owner decision for item 1404. A failed lookup precedes the check of the additional written arguments."}
```
