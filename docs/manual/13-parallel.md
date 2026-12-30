# 13. 并行

## `apart` 只能用一次迭代自己证得出的事实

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

## 相邻语句可以在访问互不干扰时重叠

`--par` 允许编译器重叠执行已证独立的工作。两个成员之一会写的地方，要和另一个成员读写的地方分开，或满足同一格的归约规则。函数调用按其写在签名里的效果判断。单有依赖的两条语句仍可写，编译器保留它们的顺序。

## 对同一格的归约只读要更新的旧值

计数循环可以把多次迭代归约到同一格。无符号环绕加法的结果和迭代顺序无关。取元素引用会另产生一次读取，不能算作归约读取。

能过：

```whitefoot
fn count_up(hist: &Ring<u64, 4>, keys: &[u64]) -> result: unit reads(keys), writes(hist) {
  let count = keys^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let at = keys^[k];
    if at < hist^.len {
      set hist^[at] = hist^[at] +wrap 1_u64;
    }
  }
  return unit;
}
```

被拒：先取了可与其他迭代重叠的元素引用。

```whitefoot reject PAR-3
fn count_up(hist: &Ring<u64, 4>, keys: &[u64]) -> result: unit reads(keys), writes(hist) {
  let count = keys^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let at = keys^[k];
    if at < hist^.len {
      let cell = &hist^[at];
      set cell^ = cell^ +wrap 1_u64;
    }
  }
  return unit;
}
```

## 接受了也要看

用 `whitefootc --par-ledger` 查看哪些工作有重叠许可，哪些在构建时实际生成了并行工作。源程序可以通过检查并保持顺序执行。

## 怎样选

直接按迭代下标切开访问时，让编译器从路径得出独立。访问关系需要额外的代数事实时，用 `apart` 证分离。
