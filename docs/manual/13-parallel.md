# 13. 并行

## `apart` 只能用一次迭代自己证得出的事实

有无 `apart`，都要看两次访问的分支条件能否同时成立。例如只有 `i == 1_u64` 时才写第 0 个元素，不同迭代就不会一起写它。相邻语句也一样，若一个只在 `k < 2_u64` 时写，另一个只在同一个值满足 `k >= 2_u64` 时写，这两次写入不会相遇。

`apart` 要证的是任意两次迭代不碰同一个元素。它让两次迭代各自从循环入口的状态走一遍循环体，这时前面的迭代都还没有做，所以这个循环自己的头部不变式不成立。循环有头部不变式时，循环体里写的 `invariant`、里层循环的头部不变式，都要由这一次迭代自己再证一遍，证得出才算数；循环体里调用的函数，它的 `requires` 要由这一次迭代自己证得出，它的 `ensures` 才算数。有条件的运算也一样，例如 `a - b` 要求不小于零、`a % b` 要求 `b` 不为零、精确的 `cvt` 要求放得下、`&s^[a..b]` 要求 `a <= b`、`take_back` 要求窗口不空：这一次迭代自己证不出条件，结果就只当成一个不知道的值。

能过：下标是 `k`，两次迭代的 `k` 本来就不同。

```whitefoot
fn mark(out: &[u64]) -> result: unit writes(out) {
  let n = out^.len;
  let done = 0_u64;
  for (
    k in 0_u64..n,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    invariant same: done == k;
    set out^[k] = 1_u64;
    set done = done +wrap 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

被拒：下标换成 `done`。`done == k` 靠前面每次迭代都给 `done` 加了一才成立，一次迭代自己证不出来，两次迭代的 `done` 就分不开。

```whitefoot reject PAR-3
fn mark(out: &[u64]) -> result: unit writes(out) {
  let n = out^.len;
  let done = 0_u64;
  for (
    k in 0_u64..n,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    invariant same: done == k;
    set out^[done] = 1_u64;
    set done = done +wrap 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

改法有两种：把靠前面迭代才成立的事实换成一次迭代自己就有的（这里是用 `k` 做下标）；或者删掉 `apart`，循环照样能过，只是各次迭代按顺序做。
