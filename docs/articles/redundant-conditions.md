# A test the compiler can decide is an error

An agent adds a bounds check before reading a byte. That check belongs in
the function when the index could be out of range. Give the function a
contract that already guarantees the bound, and Whitefoot rejects the same
`if`.

## 1. The same test, necessary and then redundant

This function returns the byte at `i`, if there is one. `b` is a reference to
a run of bytes, and `b^` is what it refers to.

```whitefoot
fn get(b: &[u8], i: u64) -> value: Option<u8> reads(b) {
  if i < b^.len {
    return Some<u8>(value: b^[i]);
  }
  return None<u8>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

The function accepts any `u64` index. Both outcomes of the test are possible,
and taking the `then` branch establishes the bound needed for the subscript.

Add a requirement that makes callers establish the bound, keeping the same
body.

```whitefoot reject OP-5
fn get(b: &[u8], i: u64) -> value: Option<u8> reads(b) contract {
  requires i < b^.len;
} {
  if i < b^.len {
    return Some<u8>(value: b^[i]);
  }
  return None<u8>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

```whitefoot-output
example.wf:4:6: error[OP-5]: RedundantCondition
  source:   if i < b^.len {
  marker:      ^^^^^^^^^^
  residual: i < b^.len
  decided: True
  facts: ["Positive: i < b^.len", "i - b^.len <= -1_i64"]
  mechanical_fix: the condition always holds here: delete the test and its else branch, keep the then branch's statements and delivery in place, and delete any statement that leaves unreachable; it is decided by Positive: i < b^.len; i - b^.len <= -1_i64
```

The `requires` clause supplies `i < b^.len` as a fact at function entry.
The compiler already has that fact at the `if`, so it reports `decided: True`.
The repair keeps the `Some` return and removes the test and the unreachable
`None` return.

```whitefoot
fn get(b: &[u8], i: u64) -> value: Option<u8> reads(b) contract {
  requires i < b^.len;
} {
  return Some<u8>(value: b^[i]);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

The repaired program passes. Its interface still returns `Option<u8>`.

A condition the compiler decides is false gets the corresponding repair:
delete the test and its `then` branch, or the whole `if` when it has no
`else`. [Conformance case for a false condition](../../tests/conformance/cases/op5-neg-redundant-refuted.wf)

## 2. Why an error and not a warning

Whitefoot makes removing a decided test a requirement for acceptance. A
warning would let `get` keep a `None` path that reads like a possibility even
after the contract has ruled it out. The rule also leaves each proof with the
same facts after the test goes away, since the selected edge only establishes
what the compiler can already derive there.

The same rule of economy applies to written proofs. Whitefoot rejects
certificate steps when their target already follows from the facts used to
decide redundancy.

The specification fixes the reasoning the compiler uses to decide
redundancy. It calls this the *basis*. The basis uses facts in scope and
the ranges of their types. The verdict follows from those rules on every
machine, regardless of elapsed time. The specification also keeps this
judgment independent of improvements to the reasoning used for other proofs.

## 3. What this is for when an agent writes the code

The rule is designed to give an agent feedback at the point where its
assumptions diverge from the program's contracts. In `get`, the rejection
tells the agent which fact it can rely on for the subscript. Removing the
guard also lets a reviewer read the body without tracing an apparent `None`
path that the contract has already ruled out.

## 4. Conditions that are admitted

OP-5 allows a condition whose outcome the basis leaves open. That includes
tests with two possible outcomes and tests whose outcome follows from facts
or reasoning outside that judgment.

A call tells the caller only what the callee's contract states. `echo`
returns its argument, but it promises nothing about it, so testing the result
is admitted:

```whitefoot
fn echo(x: u64) -> r: u64 pure {
  return x;
}

fn choose() -> r: u64 pure {
  let value = echo(x: 0_u64);
  if value == 0_u64 {
    return 1_u64;
  }
  return 2_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

Where paths meet, a fact survives only if every path brings it. Here the path
through the outer `if` knows that `x < 8_u64` and the other one does not:

```whitefoot
fn choose(x: u64, flag: Bool) -> r: u64 pure {
  if flag {
    if x >= 8_u64 {
      return 0_u64;
    }
  }
  if x < 8_u64 {
    return 1_u64;
  }
  return 2_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

Three more cases, each in the conformance suite:

- A [flag that a loop sets](../../tests/conformance/cases/op5-pos-redundant-loop-carried-flag.wf)
  is false on entry but not on every iteration, so the test of it at the top
  of the body is admitted.
- A [generic body](../../tests/conformance/cases/op5-pos-redundant-generic-instance.wf)
  is judged once, for its parameters in general. A test that one instance
  would decide stays, because other instances need it.
- The basis leaves some always-true conditions open. For example, a write
  to index `2` leaves index `1` alone, but the basis leaves the test open
  when the written index comes from a named constant whose definition it
  does not open. [Conformance case for the named constant](../../tests/conformance/cases/op5-pos-an-element-beside-one-written-at-a-named-const.wf)

## The rules behind this

| Step | Rule in the [specification](../../spec/kernel-spec.md) |
|---|---|
| Which conditions are rejected | OP-5 |
| Requirements and branch conditions as facts | STATE-2 |
| How the basis decides a condition | DER-3 |
| A rejection and its repair | DIAG-1, DIAG-5 |
| An unneeded written proof | PRF-1 |

The programs in this article are accepted, or rejected as shown, by the
compiler at commit `b0a4aab5f7bdc8985904922fd464d21f8e765ee1` using
`whitefootc --check example.wf`.
