# Extra generic arguments on selected callables

Item 1404 specifies the draft's FN-2 and FN-3 rejections when a written
generic argument list has no receiving parameters. Item 1386 owns
constructions and calls through function formals or interface members.

## Before the draft and model changes

[Proof CI on `42552d08a`](https://github.com/Ming-Research/Whitefoot/actions/runs/49776348251/job/153347864859)
ran the program records in `proof/Fixtures/ExtraGenericArguments.lean`
through the draft Lean model's full module verdict. The fixture printed
the selected rule, stage, byte span and payload. It also checked that the
typed calls of the accepting member-forwarding programs retain their
actual function. The fixture exits with an error when any expectation
differs, which is the reported build failure on this revision. Coverage
and syntax checks passed in the same run.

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
both positive probes exposes the lost target independently of the verdict.

## Qualified interface formals

[Conformance CI on `74aee776b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49777698983/job/153352538806)
passed both existing qualified-member cases. The active manifest expects
`fn Work::run::<u64>` to reject under FN-2 in
`fn2-neg-qualified-member-specialization-1` and accepts `fn Work::run`
in `fn2-pos-qualified-member-specialization-2`. Both names refer to the
in-scope interface introduction. This run exercised the active manifest.
