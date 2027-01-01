# An 80-bit extended number in the standard library

## Question

How should the standard library offer the x87 80-bit extended format, so that
a program gets the results C's `long double` gives on x86-64 Linux, with its
decimal text read and written by the decimal arithmetic of `std::float_text`?
The item is #151; the first user is Firn, for Redis 7.2.16's
`INCRBYFLOAT`, `HINCRBYFLOAT` and blocking timeouts.

## What Redis 7.2.16 asks of it

Read on 2026-12-31 in the public sources of redis/redis at tag 7.2.16.

- `string2ld` (`src/util.c`) reads the whole text with `strtold`. It refuses a
  leading space, trailing bytes, NaN, and a range error whose value is an
  infinity or zero. It accepts hexadecimal text, infinities and a nonzero
  subnormal.
- `getTimeoutFromObjectOrReply` (`src/timeout.c`) multiplies by 1000, compares
  with `LLONG_MAX`, applies `ceill` and converts to `long long`.
- `ld2string` in its human mode writes `%.17Lf`, then drops trailing zeros and
  a trailing point, and writes `-0` as `0`.
- A hash field held as an integer is converted from `long long` exactly
  (`src/t_hash.c`).
- The tests give the timeout `0x7FFFFFFFFFFFFF` ("BLPOP: timeout value out of
  range", `tests/unit/type/list.tcl`) and the increment `+inf`
  (`tests/unit/type/incr.tcl`), so hexadecimal text and infinities are part of
  what the suite reaches.

## What the hardware gives

Measured on 2026-12-31 with a C program on GitHub's x86-64 Ubuntu 24.04
runner, glibc 2.39 (run 53052496895, repeated by run 53052840755; program in
commit 51e4ddb7d7). `ms` is `ceill(strtold(text) * 1000)` stored by `fistp`;
the f64 column does the same with `strtod` and `double`.

| Text | ms | f64 |
|---|---|---|
| `0.253` | 254 | 253 |
| `0.501` | 502 | 501 |
| `2.003` | 2004 | 2003 |
| `0.00100000000000000001` | 2 | 1 |
| `9223372036854775.807` | 9223372036854775807 | 9223372036854775808 |
| `9223372036854775.808` | out of range | out of range |
| `3e-4951` | 1 | 0 |

The invalid operations 0/0, inf-inf and 0*inf give the one encoding
`ffff:c000000000000000`; `strtold("nan")` gives the same with a positive sign,
and `nan(12)` keeps a payload. The longest `%.17Lf` text has 4,952 bytes and
the longest exact text, at 16,445 places, 21,380.

An exact rational model in Python gives the same `ms` values for the texts it
was run on. Of the timeouts 0.001 to 2.999 in steps of 0.001 it finds 31
where f64 and the extended format differ by one millisecond.

## Digits the decimal must hold

A decimal that drops digits past its capacity and notes a nonzero one rounds
correctly when every rounding midpoint, and every value reached by shifting it
by powers of two on the way to the significand, is held exactly: each shift
truncates monotonically, so the held value stays on the true value's side of
the midpoint, and the note decides an apparent tie. A midpoint of the smallest
normal binade is an odd n below 2^65 times 2^-16446, which has at most
11,515 significant digits; larger exponents have fewer. `std::float_text`
holds 800 digits for binary64, too few here.

## Does the language carry it

- `Decimal` and its operations with the capacity as a const parameter, and
  `requires 20_u64 <= capacity` where a function needs it, are accepted with the
  same proofs; binary64 uses capacity 800 as before. `integer_write.wf` checks
  the whole module and passed on commit 51e4ddb7d7 (run 53052494023).
- A 128-by-64-bit division by shift and subtract is accepted without a
  wrapping workaround for its remainder (`probe/divide.wf`, run 53052496895).
- A struct of sign, biased exponent and significand may carry the conditional
  invariants that a nonzero exponent has the leading bit and a zero exponent
  lacks it. In a rounding function whose normal and subnormal paths join
  before one construction, the second invariant was not proved (REL-6, run
  53052840755, commit 38683cdbde). Constructing the value on each path is
  accepted, and the library does so.
- Moving the top bit of a 128-bit magnitude up in steps, by setting one
  variable in each of several conditional statements, loses the lower bound
  the steps give. The smallest form found has two steps:

  ```whitefoot
  fn raised(value: u64) -> result: u64 pure contract {
    requires 1_u64 <= value;
    ensures 64_u64 <= result;
  } {
    let current = value;
    if current < 16_u64 {
      set current = ishl(current, 4_u32);
    }
    if current < 64_u64 {
      set current = ishl(current, 2_u32);
    }
    return current;
  }
  ```

  It is refused with REL-6; with the first step alone and a bound of 4 it is
  accepted (run 53056865723). Binding the result of each step to a new name
  with a value conditional is accepted, and the library does so.
- `imulhi` of two u64 values of at least 2^63 publishes no lower bound,
  because the corner products do not fit i128 and OP-17 then publishes none.
  The multiplication therefore rounds its product with the function that
  takes a magnitude with its top bit anywhere, which subtraction needs too.

## One conversion for both formats

A decimal brought to [1/10, 1) gives its first 120 bits as the integer parts
of two products by 2^60, and whether anything nonzero follows. That is more
than either format keeps, so each rounds once from them in integers: binary64
to 53 bits or fewer, the extended number to 64 or fewer. The exact expansion
for writing and the decision whether a decimal tail rounds up are shared the
same way; only the carry into the kept digits differs, since binary64 keeps
at most 17 of them as one integer.

## Results

`tests/programs/extended_float/reference.py` computes each result from its
definition with exact rationals. On x86-64 Ubuntu 24.04 C's `long double`
gives the same replies to all ten families of requests it can answer, and the
library gives them to all eleven (run 53064056076).

One difference from glibc 2.39 is known, and there the library is right. Its
`strtold` loses the 65th significant bit of some numbers that round to a
subnormal one, so it rounds them down where they lie above half a spacing.
Of 108 texts built around such values, hexadecimal and decimal, it answers
three wrong (the same run, package 2.39-0ubuntu8.12):

| Text | Exact result and the library's | glibc 2.39 |
|---|---|---|
| `0x10000000000000001p-16510`, which is 2^-16446 + 2^-16510 | 2^-16445 | 0, with a range error |
| `0x10000000000000003p-16447`, which is 2^-16383 + 3 times 2^-16447 | 2^-16383 + 2^-16445 | 2^-16383 |
| the same number written out in decimal | 2^-16383 + 2^-16445 | 2^-16383 |

The comment in `tests/programs/extended_float/long_double.c` takes this for
glibc bug 30220, "String to double returns incorrectly rounded value for
hexadecimal subnormal", fixed in glibc 2.41. That it has the same cause is a
guess: no run here used a fixed glibc. `extended_read` rounds correctly and
does not reproduce it, as Firn does not for binary64. So a Redis 7.2.16 on
that glibc can read such a number differently; its own tests send none.
