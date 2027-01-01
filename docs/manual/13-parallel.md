# 13. 并行

`--par` 可让相邻语句重叠。写入须与另一条的访问分开，或符合归约规则。调用按声明的效果判断。有依赖时顺序执行。

## `apart` 只能用一次迭代自己证得出的事实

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

## 相邻语句能否同时写到同一处，要看两边的条件

第一例的两次写入互斥，允许重叠。连续多条要两两检查。等待调用和可能结束外部共享句柄的成员不能重叠。

能过：

```whitefoot
fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {
  if k < 2_u64 {
    set out^[0_u64] = 1_u64;
  }
  if k >= 2_u64 {
    set out^[0_u64] = 2_u64;
  }
  return unit;
}
```

也能过：`k` 为 1 时两次都写，须保持先后顺序。

```whitefoot
fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {
  if k < 2_u64 {
    set out^[0_u64] = 1_u64;
  }
  if k >= 1_u64 {
    set out^[0_u64] = 2_u64;
  }
  return unit;
}
```

## 同一格只有一次迭代能写，也可以重叠

写入位置即使固定，也要看两次不同的迭代能否都走到这里。

能过：

```whitefoot
fn probe(out: &Array<u64, 4>) -> result: unit writes(out) {
  for (k in 0_u64..4_u64) {
    if k == 1_u64 {
      set out^[0_u64] = k;
    }
  }
  return unit;
}
```

也能过：第 0、1 次迭代都写这一格，不能重叠。

```whitefoot
fn probe(out: &Array<u64, 4>) -> result: unit writes(out) {
  for (k in 0_u64..4_u64) {
    if k <= 1_u64 {
      set out^[0_u64] = k;
    }
  }
  return unit;
}
```

## 读长度的函数应当把效果写到长度

这里按下标填入，每次迭代只读共同的长度。调用按声明判断；同理，写记录的一个字段时，写整条记录的声明会挡住对其他字段的并行访问。

能过：

```whitefoot
fn length(a: &Slots<u64, 4>) -> result: u64 reads(a.len) {
  return a^.len;
}

fn helper_slots(a: &Slots<u64, 4>) -> result: unit writes(a) {
  let count = a^.len;
  for (i in 0_u64..count) {
    let size = length(a: a);
    set a^[i] = size;
  }
  return unit;
}
```

也能过：声明读整个窗口，包含其他迭代要写的元素。

```whitefoot
fn length(a: &Slots<u64, 4>) -> result: u64 reads(a) {
  return a^.len;
}

fn helper_slots(a: &Slots<u64, 4>) -> result: unit writes(a) {
  let count = a^.len;
  for (i in 0_u64..count) {
    let size = length(a: a);
    set a^[i] = size;
  }
  return unit;
}
```

## 追加与按下标填入的依赖不同

追加会改写长度和下一个空槽。下面的循环可以顺序执行。

能过：

```whitefoot
fn append_while_mapping(a: &Slots<u64, 8>) -> result: unit writes(a) {
  for (i in 0_u64..4_u64) {
    if i < a^.len {
      set a^[i] = i;
    }
    if a^.len < a^.cap {
      place_back(window: a, value: i);
    }
  }
  return unit;
}
```

被拒：要求证明各次追加互不干扰。

```whitefoot reject PAR-3
fn append_while_mapping(a: &Slots<u64, 8>) -> result: unit writes(a) {
  for (
    i in 0_u64..4_u64,
    apart(a1, b1) {
    }
  ) {
    if i < a^.len {
      set a^[i] = i;
    }
    if a^.len < a^.cap {
      place_back(window: a, value: i);
    }
  }
  return unit;
}
```

## `apart` 的第一个名字代表较小的下标

行宽在运行时给出，也能用它放大两行的次序关系。乘积在进入每次迭代时就要能证明安全，不能只靠循环体内的判断。

能过：

```whitefoot
fn first(bits: &[u64], words: u64, count: u64) -> r: unit writes(bits) contract {
  requires 0_u64 < words;
  requires words <= 65536_u64;
  requires count <= 4294967296_u64;
} {
  for (
    i in 0_u64..count,
    apart(a, b) {
      use words times (a + 1_u64 <= b);
    }
  ) {
    let start = words * i;
    if start < bits^.len {
      set bits^[start] = i;
    }
  }
  return unit;
}
```

被拒：相邻两次只差一。

```whitefoot reject PRF-1
fn first(bits: &[u64], words: u64, count: u64) -> r: unit writes(bits) contract {
  requires 0_u64 < words;
  requires words <= 65536_u64;
  requires count <= 4294967296_u64;
} {
  for (
    i in 0_u64..count,
    apart(a, b) {
      use words times (a + 2_u64 <= b);
    }
  ) {
    let start = words * i;
    if start < bits^.len {
      set bits^[start] = i;
    }
  }
  return unit;
}
```

## 多次写同一个标记，值必须一致

标量、按下标选的元素和记录的固定字段都能归约。可反复写同一个常量，或用同一种有归约单位元的运算更新，例如无符号饱和加；有符号饱和加不行。

能过：

```whitefoot
fn mark(flags: &[u64], keys: &[u64]) -> r: unit reads(keys), writes(flags) {
  for (
    i in 0_u64..keys^.len,
    apart(a, b) {
    }
  ) {
    let k = keys^[i];
    if k < flags^.len {
      set flags^[k] = 1_u64;
    }
  }
  return unit;
}
```

被拒：同一个键可能收到不同的值。

```whitefoot reject PAR-3
fn mark(flags: &[u64], keys: &[u64]) -> r: unit reads(keys), writes(flags) {
  for (
    i in 0_u64..keys^.len,
    apart(a, b) {
    }
  ) {
    let k = keys^[i];
    if k < flags^.len {
      set flags^[k] = i;
    }
  }
  return unit;
}
```

## 辅助函数也能做归约

各次更新只为累加而读旧值。辅助函数还能读所指对象或其部分的度量，前提是写入的值及其各部分都没有度量，且写入不触及所读的度量。这里写的是 `u8`，可以先查数组长度。若改为整条写入含数组的记录，调用链又读该数组的长度，就不能按这种方式归约。

能过：

```whitefoot
fn mark(a: &Box<Array<u8>>, n: u64, bits: u8) -> r: unit writes(a) {
  for (i in 0_u64..n) {
    if i < a^.inner.len {
      let old = a^.inner[i];
      set a^.inner[i] = ior(old, bits);
    }
  }
  return unit;
}

fn reduce() -> r: unit pure {
  let a = box_array_filled::<u8>(count: 4_u64, value: 16_u8);
  for (row in 0_u64..4_u64) {
    mark(a: &a, n: 2_u64, bits: 3_u8);
  }
  return unit;
}
```

也能过：旧值还决定要不要更新，外层迭代只能顺序执行。

```whitefoot
fn mark(a: &Box<Array<u8>>, n: u64, bits: u8) -> r: unit writes(a) {
  for (i in 0_u64..n) {
    if i < a^.inner.len {
      let old = a^.inner[i];
      if old == 16_u8 {
        set a^.inner[i] = ior(a^.inner[i], bits);
      }
    }
  }
  return unit;
}

fn reduce() -> r: unit pure {
  let a = box_array_filled::<u8>(count: 4_u64, value: 16_u8);
  for (row in 0_u64..4_u64) {
    mark(a: &a, n: 2_u64, bits: 3_u8);
  }
  return unit;
}
```

## 接受了也要看

`whitefootc --par-ledger` 查许可和理由，加 `--par` 看实际分出的任务。许可受路径、控制流和证明约束；仅靠前一个调用的保证才能安全执行后一个调用时，不能让它们重叠。

## 怎样选

直接按迭代下标切开访问时，让编译器从路径得出独立。访问关系需要额外的代数事实时，用 `apart` 证分离。
