# A test the compiler can decide is an error

Most languages let you check something twice. A guard that can never fail
costs a line, and nobody has to think about whether it can. Whitefoot does
not accept it: when the facts it has already proved tell the compiler which
way an `if` will go, the program does not compile.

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

It is accepted. Nothing is known about `i`, so the test can go either way,
and it is what proves the subscript in range.

Now the function is changed to make its callers establish the bound, and the
body is left as it was:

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

```text
example.wf:4:6: error[OP-5]: RedundantCondition
  source:   if i < b^.len {
  marker:      ^^^^^^^^^^
  residual: i < b^.len
  decided: True
  facts: ["Positive: i < b^.len", "i - b^.len <= -1_i64"]
  mechanical_fix: the condition always holds here: delete the test and its else branch, keep the then branch's statements and delivery in place, and delete any statement that leaves unreachable; it is decided by Positive: i < b^.len; i - b^.len <= -1_i64
```

The `requires` clause is a fact from the first line of the body, so the
condition is true every time it is evaluated, and `return None<u8>();` can
never run. The `facts` are what decides it: the condition itself, as the
requirement supplies it, and the same bound written as a difference. The
rejection also says what to do: delete the test, keep the branch that is
taken, and delete what that leaves unreachable.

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

The return type still says `Option<u8>`, although the function now always
returns `Some`. Whether to narrow it is a change to the interface, which is
the author's to make.

A condition that is always false is rejected in the same way. There the then
branch is the one to delete, or the whole statement if it has no `else`, as
in [this conformance case](../../tests/conformance/cases/op5-neg-redundant-refuted.wf).

## 2. Why an error and not a warning

A Whitefoot source file is meant to hold only the tests its proofs still
need. A warning would let the others stay, and each one that stays reads like
a real possibility: whoever reads the first version of `get` under the new
contract would suppose that some call can still receive `None`.

The same holds for proofs. A written proof of something the compiler
[proves by itself](proofs-by-hand.md) is rejected too.

An error is only reasonable if the writer can tell what will be rejected.
The compiler's derivation is a fixed procedure: no solver, no time limit and
no work budget, so the same program gets the same verdict on every machine.
Deleting a test it decides also removes no fact that a later proof could
have used, so the repair does not break the rest of the function.

## 3. What this is for when an agent writes the code

The following is the intent of the rule. We have not run a trial that
measures it.

A redundant guard is often a sign that the writer does not know what already
holds at that point: an agent adds a bounds test out of caution, or keeps one
after a contract has made it pointless. The rejection tells it which
condition is already settled, and the deciding fact, at the point where the
belief was wrong. And whoever reviews the result does not have to work out
which branches are real: none of them is one the compiler has already ruled
out.

## 4. Conditions that are admitted

The rule is not "this condition is always true". It is "the compiler, from
the facts it has at this point, derives which way it goes". A test stays
whenever it does not.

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
- A condition that is true but [beyond what the compiler derives on its
  own](../../tests/conformance/cases/op5-pos-redundant-explicit-use-needed.wf)
  is admitted when no written proof before it establishes what it tests.

## The rules behind this

| Step | Rule in the [specification](../../spec/kernel-spec.md) |
|---|---|
| Which conditions are rejected | OP-5 |
| Requirements and branch conditions as facts | ENT-3 |
| What is derivable from the facts | ENT-4, ENT-6 |
| A rejection and its repair | DIAG-1 |
| An unneeded written proof | PRF-1 |

The programs in this article are accepted, or rejected as shown, by the
compiler at commit `5f13021c4`. `whitefootc --check file.wf` checks a file
without building it.
