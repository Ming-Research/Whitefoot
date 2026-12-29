# A segment reference's formation and an enum with no variant (#1904)

What the active compiler and the new checker did on 2026-12-23 with two cases
`spec/next/kernel-spec.md` then left open. Both are since settled. REF-4 of
both specifications states that forming `&s[i]` reads `s[i].len` and forming
`&s.all` reads `s.len`, and a type with no variant gives no range fact
(STATE-2 of the draft). The tables below show the state before that. The programs ran in CI on commit
91de058ad (run 51461556707) and on 47e93d7d8 (run 51460370753).

## A statement that replaces the whole, then `&s.all`

`&s[i]` and `&s.all` capture a length at formation. [REF-4] stated a read for
a page's formation, `p.len`, and none for these two, so a statement that
replaced all of `s` and the formation after it had no conflicting access.

```wf
fn slow(n: u64) -> r: u64 pure {
  let total = n;
  for (i in 0_u64..400000000_u64) {
    set total = total *wrap 6364136223846793005_u64;
    set total = total +wrap i;
  }
  return total;
}

fn build(n: u64, width: u64) -> r: Box<Segments<u64>> pure {
  let lengths = box_array_filled::<u64>(count: n, value: width);
  let count = lengths.inner.len;
  return box_segments_filled::<u64>(lengths: &lengths.inner[0_u64..count], value: 7_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  let s = build(n: 2_u64, width: 1_u64);
  let t = build(n: 6_u64, width: 5_u64);
  swap(first: &s, second: &t);
  let run = &s.inner.all;
  let other = slow(n: 3_u64);
  if other == 0_u64 {
    return std::process::exit_status(code: 99_u8);
  }
  let seen = run^.len;
  if seen != 30_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
```

| Judge | `swap` beside `&s.inner.all` |
| --- | --- |
| active permission report | permitted |
| new checker's PAR-1 judgment | granted |
| active lowering | separates the two: the swap may release storage the formation borrows |

The program returned 0 sequentially, with `--par`, and with `--par` under
AddressSanitizer and ThreadSanitizer, twice each. The same held where a called
function did slow work before the swap or before replacing `s` with a new
`Segments`. So the permission is wrong by the reads the machine makes, and the
lowering's own storage check is what keeps the emitted program right. No
emitted program that computes a wrong value was found.

A function that forms `&s^[i]` or `&s^.all` and passes it to a `pure`
function was accepted with the row `pure` by both (run 51459271664).

## A `Box`'s content has no such gap

`let cell = &s.inner[2_u64];` after the same swap is permitted and separated
in the same way. That formation captures no value from storage: the reference
names a path, and the pointer it loads is the lowering's own, which its storage
check covers. No read is missing from the language there.

## An enum with no variant

```wf
enum Never {
}

fn never() -> r: Never pure {
  loop @spin {
    let idle = 0_u64;
  }
}

fn pick(flag: Bool, i: u64, cells: &Array<u64, 4>) -> r: u64 reads(cells) {
  if flag {
    let x = never();
    let y = never();
    if x == y {
      return cells^[i];
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u64, 4>(value: 1_u64);
  let no = False();
  let got = pick(flag: no, i: 90_u64, cells: &cells);
  return std::process::exit_status(code: 0_u8);
}
```

| Program | Active rules | Draft rules |
| --- | --- | --- |
| above | rejected, OP-4 | accepted |
| the same with one variant, `Only()` | rejected, OP-4 | rejected, OP-4 |
| the two values as parameters | rejected, OP-4 | accepted |
| the unproved subscript after the arms join | rejected, OP-4 | rejected, OP-4 |

The new checker gave the tag of such a value the range 0 to -1, which is a
contradiction, so every obligation in a problem that named the tag was proved.
[STATE-2] stated no fact for a type with no variant, [DER-1] read as an empty
range, and the Lean model gives no fact. No value of the type can be made, so
the accepted subscript was never reached. The contradiction did not pass a join.

## Downstream functions a stated read would reject

Since forming `&s[i]` reads `s[i].len` and forming `&s.all` reads `s.len`, a
function is newly rejected when it forms one through a reference parameter and
its row covers neither. The sources of three programs were searched for
`Segments`, `box_segments_filled` and `.all` in their `.wf` files, at the main
commits of 2026-12-13, the newest ones at hand.

| Program | Commit | Formations | Newly rejected |
| --- | --- | --- | --- |
| Firn-wf | 4ae418e0d | none, no `Segments` | none |
| Halo-wf | 6be1efed8 | none, no `Segments` | none |
| Snowghost-wf | 906f23487 | five `&s[i]`, no `&s.all` | none |

The five are in `level_index` and `cascade_levels`, one of each in
`renderer/proto/style/shapes.wf` and in `renderer/style/levels.wf`. Each
`Segments` is a local value of the function, so the read adds nothing to its
row [EFF-2]. This was found by reading, not by compiling.
