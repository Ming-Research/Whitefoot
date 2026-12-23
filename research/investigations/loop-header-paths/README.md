# Paths entering a loop header

[REF-1] of the draft kept, for each reference a loop may rebind and each root,
the set of path shapes that enter the header. The set doubles with each two-way
choice before the loop. The question: how many shapes do existing programs
bring there, and which programs change when more than a fixed number K becomes
one cover, `R.**` below the longest common prefix R?

A K is rejected if an existing program brings more than K shapes of one root.

The rule chosen has no number. The draft keeps one shape for each root, and a
second shape turns the description into the cover at the longest common prefix
by step kinds. It is the case K = 1, and existing programs are held to it by
the same test. The active rules keep the entering set until the draft becomes
active.

## Existing programs (preliminary count)

A counter in a scratch build of the structural checker, at the point that forms
a header's description. It counts distinct shapes of one root, after captured
offsets have become the header's identities. One row counts distinct
descriptions, not visits. Run 51277883774, commit `9af065107`; the counter is
not on main.

| Programs | Descriptions | Most shapes of one root |
| --- | --- | --- |
| `.wf` files of `tests`, `lib` and `docs`, each checked alone | 31, of which 3 hold a cover | 1 |
| the corpus target, conformance and whole programs | 31, of which 3 hold a cover | 1 |
| Firn, Halo and Snowghost at `.github/measure-programs.pin` | 0 | - |

The corpus target ran without its three deadlock-report tests, which passed
their time limit on the runner. Paths at joins without a loop were not counted.
#1751 counts again with its own instrument, in the new checker. The rule is
rejected if more than one shape of one root enters a header there, or if a
program accepted before is refused.

## #1751's count, before this rule

Runs 51360788309 and 51364519684, commits `f3a1a7ecc` and `a59854c3e`, before
#1664 (`research/investigations/checker-case-counts/RESULTS.md`, "Paths at a
loop's header"). In the conformance cases, the draft's cases and the whole
programs, at most 1 shape of one root enters a header. Firn, Halo and
Snowghost carry no reference through a header that they rebind.

The loop's own back edges carry 2 shapes of one root at 20 descriptions and 3
at 2, five functions of `tests/programs/owned_link_cursors.wf` among them.
These do not enter, and the draft made one cover of them before the rule
changed, too.

`ref1-pos-wildcard-three-holder-join`, one of these programs, is accepted, and
`ref2-neg-wildcard-three-holder-join` is refused at [REF-2], under the active
and the draft's rules alike, with the rule (run 51321817972) and with the
headers as they were before it (run 51321824543). The others are to be
compared in the same way.

The count is to be run once more on this rule's branch after #1664 merges.

## The counter counts, and the program that changes

Run 51282223127, commit `0d66f6eb1`. `n` levels of a two-way choice precede a
loop that writes through the reference and rebinds it. The counter read 4, 16
and 64 shapes at n = 2, 4 and 6, and one more with the extra arm below. This is
n = 2 with the extra arm, 5 shapes:

```wf
struct T1 {
  a: Box<u64>;
  b: Box<u64>;
}

struct T2 {
  a: T1;
  b: T1;
}

struct Top {
  a: T2;
  c: Box<u64>;
  d: Box<u64>;
}

struct Root {
  top: Top;
}

fn probe(root: &Root, n: u64) -> result: u64 writes(root) {
  let kept = &root^.top.c.inner;
  let q2 = &root^.top.a;
  let q1 = &q2^.a;
  if n > 1_u64 {
    set q1 = &q2^.b;
  }
  let q0 = &q1^.a;
  if n > 0_u64 {
    set q0 = &q1^.b;
  }
  if n > 90_u64 {
    set q0 = &root^.top.d;
  }
  for (i in 0_u64..2_u64) {
    set q0^ = box_new::<u64>(value: 5_u64);
    set q0 = &q1^.a;
  }
  return kept^;
}
```

Under the active rules it is accepted at every n tried. Under the chosen rule `q0` is
`root^.top.**` at the header, the write may replace `root^.top.c`, and the read
of `kept^` is refused at [REF-2]. Forming `kept` again after the loop is the
way out; the section below shows it on a smaller program. With `kept` below `root^.top.d`, one of the
places `q0` may name, the program is refused today, as it should be.

## What a set at the header buys, against one shape

Run 51283304894, commit `a124075c83f423eacba7542929c709b67e4a90e6`. The
function below holds `kept` across the loop. The rows vary the choice before
the loop and the place the loop sets `q` to. "Entering set" is the active rule,
which the draft also had when this was run.

```wf
struct Three {
  a: Box<u64>;
  b: Box<u64>;
  c: Box<u64>;
}

fn probe(s: &Three, pick: u64) -> result: u64 writes(s) {
  let kept = &s^.c.inner;
  let q = &s^.a;
  if pick == 1_u64 {
    set q = &s^.b;
  }
  for (i in 0_u64..2_u64) {
    set q^ = box_new::<u64>(value: 5_u64);
    set q = &s^.a;
  }
  return kept^;
}
```

| Choice before the loop | The loop sets `q` to | Entering set | One shape for each root |
| --- | --- | --- | --- |
| `a` or `b`, as above | `s^.a` | accepted | refused |
| none, `q` is `s^.a` | `s^.a` | accepted | accepted |
| none, `q` is `s^.a` | `s^.b` | refused at [REF-2] | refused |
| none, `q` is `s^.a`; `kept` formed again after the loop | `s^.b` | accepted | accepted |

The first and third rows name the same two places in the loop, and only the
first is accepted, because its choice also stands before the loop. The last
column is read from the rule. The draft's verdict ledger holds its first row
as `ref2-neg-loop-entered-on-two-fields-covers-a-third`, and that program with
`kept` formed again after the loop, accepted, as
`ref2-pos-loop-entered-on-two-fields-reference-formed-again`.
