# 13. 并行

`--par` 可让相邻语句重叠。写入须与另一条的访问分开，或符合归约规则。调用按声明的效果判断。有依赖时顺序执行。

## `apart` 只能用一次迭代自己证得出的事实

有无 `apart`，都要看两次访问的分支条件能否同时成立。例如只有 `i == 1_u64` 时才写第 0 个元素，不同迭代就不会一起写它。相邻语句也一样，若一个只在 `k < 2_u64` 时写，另一个只在同一个值满足 `k >= 2_u64` 时写，这两次写入不会相遇。

`apart` 比较任意两次迭代。每次从循环入口独立执行，不能用靠更早迭代累积出来的循环头事实。内层不变式、调用保证和有条件运算的结果，只有该次迭代能独立证明其前提时才可用。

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

改用 `k`，或删掉 `apart` 并顺序迭代。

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

用 `whitefootc --par-ledger` 区分重叠许可和实际并行。

## 怎样选

直接按迭代下标切开访问时，让编译器从路径得出独立。访问关系需要额外的代数事实时，用 `apart` 证分离。
