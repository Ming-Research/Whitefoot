# 10. 证明

推导取两轮实例，第二轮能用第一轮带来的读取和比较，例如据此选出整数商的上界。两轮合计每条事实最多 256 个实例，一个问题最多 4096 个原子。证书最多 4096 步，只把证明完的目标交给后文。

## 区间事实的 `use` 按声明给出实参

局部不变式用 `use` 在指定下标实例化区间事实，证明 `t` 是第二张表的有效下标。

能过：

```whitefoot
fn probe(targets: &Array<u64, 4>, table: &Array<u64, 4>, i: u64) -> result: unit reads(targets), reads(table) contract {
  requires i < 4_u64;
  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;
} {
  let t = targets^[i];
  invariant bounded: t < 4_u64 {
    use valid(i);
  }
  let v = table^[t];
  return unit;
}
```

被拒：事实只声明一个下标，步骤却给了两个。

```whitefoot reject PRF-2
fn probe(targets: &Array<u64, 4>, table: &Array<u64, 4>, i: u64) -> result: unit reads(targets), reads(table) contract {
  requires i < 4_u64;
  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;
} {
  let t = targets^[i];
  invariant bounded: t < 4_u64 {
    use valid(i, i);
  }
  let v = table^[t];
  return unit;
}
```

## 自动事实已经证明的目标不用写证书

函数体入口有 `requires` 给出的事实。局部证明的目标若已由基本事实证明，直接写关系。

能过：

```whitefoot
fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit;
  return unit;
}
```

被拒：把入口已有的关系又写进了证书。

```whitefoot reject PRF-1
fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit {
    use (value <= limit);
  }
  return unit;
}
```

## 循环头的不变式在第一次和每次回到头部时成立

初值证第一次，循环体和计数器的更新证下一次。

能过：

```whitefoot
fn count(limit: u64) -> result: u64 pure {
  let count = 0_u64;
  for (
    i in 0_u64..limit,
    invariant so_far: count == i
  ) {
    set count = count +wrap 1_u64;
  }
  return count;
}
```

被拒：计数器走一步，`count` 却走两步。

```whitefoot reject REL-6
fn count(limit: u64) -> result: u64 pure {
  let count = 0_u64;
  for (
    i in 0_u64..limit,
    invariant so_far: count == i
  ) {
    set count = count +wrap 2_u64;
  }
  return count;
}
```

## 实例失效时，这一步不给事实

泛型证书是否多余、步骤是否重复，按模板判断一次。整数实例能用元素传递上下界；换成 `Bool` 后顺序关系失效，目标仍要证明。

能过：

```whitefoot
fn probe<T: copy, const n: u64>(values: &Array<T, 1>, count: u64) -> result: unit pure contract {
  requires forall between(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count;
} {
  invariant enough: n <= count {
    use between(0_u64);
  }
  return unit;
}

fn forward(words: &Array<u64, 1>, flags: &Array<Bool, 1>, count: u64) -> result: unit pure contract {
  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;
} {
  probe::<u64, 5>(values: words, count: count);
  probe::<Bool, 0>(values: flags, count: count);
  return unit;
}
```

被拒：失效的步骤不能证明 5 不超过任意计数。

```whitefoot reject REL-6
fn probe<T: copy, const n: u64>(values: &Array<T, 1>, count: u64) -> result: unit pure contract {
  requires forall between(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count;
} {
  invariant enough: n <= count {
    use between(0_u64);
  }
  return unit;
}

fn forward(words: &Array<u64, 1>, flags: &Array<Bool, 1>, count: u64) -> result: unit pure contract {
  requires forall within(q in 0_u64..1_u64): 5_u64 <= words^[q], words^[q] <= count;
} {
  probe::<u64, 5>(values: words, count: count);
  probe::<Bool, 5>(values: flags, count: count);
  return unit;
}
```

## 用已有的区间事实时可以直接给字面量

每个 `use` 都从证书入口取事实，不能借用上一步的结论。这里第一个实参选元素，第二个给下界。

能过：

```whitefoot
fn probe(a: &Array<u64, 4>, v: u64, n: u64) -> r: u64 reads(a) contract {
  requires v < n;
  requires forall f(k in 0_u64..4_u64, q in 0_u64..n): q <= a^[k];
} {
  let x = a^[1_u64];
  invariant small: v <= x {
    use f(1_u64, v);
  }
  return x;
}
```

被拒：给了另一个元素的下界。

```whitefoot reject REL-6
fn probe(a: &Array<u64, 4>, v: u64, n: u64) -> r: u64 reads(a) contract {
  requires v < n;
  requires forall f(k in 0_u64..4_u64, q in 0_u64..n): q <= a^[k];
} {
  let x = a^[1_u64];
  invariant small: v <= x {
    use f(2_u64, v);
  }
  return x;
}
```

## 等式换边仍是同一步

两个不同名字实例化后，也不能重复同一个等式或不等式 `!=`。

能过：

```whitefoot
fn f(x: &Array<u64, 4>, y: &Array<u64, 4>, z: &Array<u64, 4>, i: u64) -> r: unit reads(x), reads(z) contract {
  requires i < 4_u64;
  requires forall one(k in 0_u64..4_u64): x^[k] == y^[k];
  requires forall two(k in 0_u64..4_u64): z^[k] == y^[k];
} {
  let first = x^[i];
  let last = z^[i];
  invariant same: first == last {
    use one(i);
    use two(i);
  }
  return unit;
}
```

被拒：第二步把第一步的等式倒过来写了。

```whitefoot reject PRF-1
fn f(x: &Array<u64, 4>, y: &Array<u64, 4>, z: &Array<u64, 4>, i: u64) -> r: unit reads(x), reads(z) contract {
  requires i < 4_u64;
  requires forall one(k in 0_u64..4_u64): x^[k] == y^[k];
  requires forall two(k in 0_u64..4_u64): y^[k] == x^[k];
} {
  let first = x^[i];
  let last = z^[i];
  invariant same: first == last {
    use one(i);
    use two(i);
  }
  return unit;
}
```

## 乘数用无符号值，乘积要在程序里算过

`times` 放大整数比较。精确乘法调换两个操作数仍是同一个值。类型不变式按名字引用，第一个实参给出值。

能过：

```whitefoot
struct Cup<const n: u64> {
  used: u64;
  invariant fits(ring): ring.used <= n;
}

fn probe(ring: Cup<4>, n: u64, x: u64, y: u64) -> result: unit pure contract {
  requires n <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
} {
  let sx = x * n;
  let sy = n * y;
  invariant scaled: ring.used + sx <= sy + 4_u64 {
    use n times (x <= y);
    use fits(ring);
  }
  return unit;
}
```

被拒：只有顺序，没有相等的根据。

```whitefoot reject PRF-1
struct Cup<const n: u64> {
  used: u64;
  invariant fits(ring): ring.used <= n;
}

fn probe(ring: Cup<4>, n: u64, x: u64, y: u64) -> result: unit pure contract {
  requires n <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
} {
  let sx = x * n;
  let sy = n * y;
  invariant scaled: ring.used + sx <= sy + 4_u64 {
    use n times (x == y);
    use fits(ring);
  }
  return unit;
}
```

## 循环可以逐格建立区间事实

循环头只承诺前面已经填过的部分。返回时把它交给调用者。

能过：

```whitefoot
fn fill(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
  ensures result.inner.len == n;
  ensures forall all(k in 0_u64..result.inner.len): result.inner[k] == v;
} {
  let cells = box_array_filled::<u64>(count: n, value: 0_u64);
  for (
    k in 0_u64..n,
    invariant forall built(q in 0_u64..k): cells.inner[q] == v
  ) {
    set cells.inner[k] = v;
  }
  return move cells;
}
```

被拒：新写的元素未必等于指定值。

```whitefoot reject REL-6
fn fill(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
  ensures result.inner.len == n;
  ensures forall all(k in 0_u64..result.inner.len): result.inner[k] == v;
} {
  let cells = box_array_filled::<u64>(count: n, value: 0_u64);
  for (
    k in 0_u64..n,
    invariant forall built(q in 0_u64..k): cells.inner[q] == v
  ) {
    set cells.inner[k] = 0_u64;
  }
  return move cells;
}
```

## 自动推导最多嵌套两层分情况

四个数都只取 0、1、2，前两个互异且都与后两个不同。先写明前两个的顺序，剩下的推导就能证明后两个相等。

能过：

```whitefoot
fn probe(a: u64, b: u64, c: u64, d: u64) -> r: unit pure contract {
  requires a < 3_u64;
  requires b < 3_u64;
  requires c < 3_u64;
  requires d < 3_u64;
  requires a != b;
  requires a != c;
  requires a != d;
  requires b != c;
  requires b != d;
} {
  if a < b {
    invariant left: c == d;
  } else {
    invariant right: c == d;
  }
  return unit;
}
```

被拒：不分支要同时试三层。

```whitefoot reject REL-6
fn probe(a: u64, b: u64, c: u64, d: u64) -> r: unit pure contract {
  requires a < 3_u64;
  requires b < 3_u64;
  requires c < 3_u64;
  requires d < 3_u64;
  requires a != b;
  requires a != c;
  requires a != d;
  requires b != c;
  requires b != d;
} {
  invariant equal: c == d;
  return unit;
}
```

## 区间事实属于写入前的值

按名字用类型的区间不变式，先给值再给下标。写过以后，入口的事实不能证明新内容。

能过：

```whitefoot
struct Row {
  cells: Array<u64, 2>;
  invariant(it): forall low(k in 0_u64..2_u64): it^.cells[k] <= 5_u64;
}

fn probe(row: Row, n: u64) -> r: unit pure {
  let a = row;
  set a.cells[1_u64] = n;
  invariant first: a.cells[0_u64] <= 5_u64 {
    use low(row, 0_u64);
  }
  return unit;
}
```

被拒：改写了要证明的元素。

```whitefoot reject REL-6
struct Row {
  cells: Array<u64, 2>;
  invariant(it): forall low(k in 0_u64..2_u64): it^.cells[k] <= 5_u64;
}

fn probe(row: Row, n: u64) -> r: unit pure {
  let a = row;
  set a.cells[0_u64] = n;
  invariant first: a.cells[0_u64] <= 5_u64 {
    use low(row, 0_u64);
  }
  return unit;
}
```

## 逐个检查元素能建立区间事实

循环体里的比较能证明元素本身的界或运算的定义域。对运算结果做同样的归纳时，仅能证明操作数相等还不够，运算要能直接认出同一个值。

能过：循环体检查两个界，循环头只要求元素不超过 5。

```whitefoot
fn scan(v: &[u64], high: u64) -> r: unit reads(v) {
  for (
    i in 0_u64..v^.len,
    invariant forall low(k in 0_u64..i): v^[k] <= 5_u64
  ) {
    if v^[i] > 5_u64 {
      return unit;
    }
    let x = imin(v^[i], high);
    if x > 4_u64 {
      return unit;
    }
  }
  return unit;
}
```

被拒：只把循环头的目标改为最小值不超过 4，不能续证。

```whitefoot reject REL-6
fn scan(v: &[u64], high: u64) -> r: unit reads(v) {
  for (
    i in 0_u64..v^.len,
    invariant forall low(k in 0_u64..i): imin(v^[k], high) <= 4_u64
  ) {
    if v^[i] > 5_u64 {
      return unit;
    }
    let x = imin(v^[i], high);
    if x > 4_u64 {
      return unit;
    }
  }
  return unit;
}
```

## 循环写回带不变式的元素，要逐轮保持它

只写泛型的 `copy` 界，不能替所有类型写出这个保证。已知具体类型时，把约束写进循环头。

能过：

```whitefoot
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn fill(a: &[Id]) -> r: unit writes(a) contract {
  requires 0_u64 < a^.len;
} {
  let first = a^[0_u64];
  for (
    i in 0_u64..a^.len,
    invariant forall kept(k in 0_u64..a^.len): a^[k].n < 4_u8
  ) {
    set a^[i] = first;
  }
  return unit;
}
```

被拒：没有把元素的约束带到下一轮。

```whitefoot reject REL-6
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn fill(a: &[Id]) -> r: unit writes(a) contract {
  requires 0_u64 < a^.len;
} {
  let first = a^[0_u64];
  for (i in 0_u64..a^.len) {
    set a^[i] = first;
  }
  return unit;
}
```

## 写整个容器的调用也能交还未改元素的事实

区间中的 `unchanged` 让调用者继续使用已知字段，前提是保证覆盖该位置。

能过：

```whitefoot
struct Cell {
  n: u8;
}

fn write(a: &Array<Cell, 2>) -> r: unit writes(a) contract {
  ensures forall kept(k in 0_u64..1_u64): a^[k] unchanged;
} {
  set a^[1_u64].n = 2_u8;
  return unit;
}

fn call(a: &Array<Cell, 2>) -> r: unit writes(a) contract {
  requires a^[0_u64].n == 3_u8;
  ensures a^[0_u64].n == 3_u8;
} {
  write(a: a);
  return unit;
}
```

被拒：删掉被调方的保证，调用者无法得知首元素没动。

```whitefoot reject REL-6
struct Cell {
  n: u8;
}

fn write(a: &Array<Cell, 2>) -> r: unit writes(a) {
  set a^[1_u64].n = 2_u8;
  return unit;
}

fn call(a: &Array<Cell, 2>) -> r: unit writes(a) contract {
  requires a^[0_u64].n == 3_u8;
  ensures a^[0_u64].n == 3_u8;
} {
  write(a: a);
  return unit;
}
```

## 类型不变式按顺序给后面的读取提供界

不变式可以同时约束多个字段；常量构造也检查这些约束。

能过：

```whitefoot
const table: Array<u8, 2> =[3_u8, 4_u8];

struct Pick {
  at: u64;
  value: u8;
  invariant inside(v): v.at < 2_u64;
  invariant low(v): v.value <= table[v.at];
}

const item: Pick = Pick(at: 0_u64, value: 3_u8);
```

被拒：在类型声明处无法证明下标有界。

```whitefoot reject REL-6
const table: Array<u8, 2> =[3_u8, 4_u8];

struct Pick {
  at: u64;
  value: u8;
  invariant low(v): v.value <= table[v.at];
}

const item: Pick = Pick(at: 0_u64, value: 3_u8);
```

被拒：常量超过选中项。

```whitefoot reject REL-6
const table: Array<u8, 2> =[3_u8, 4_u8];

struct Pick {
  at: u64;
  value: u8;
  invariant inside(v): v.at < 2_u64;
  invariant low(v): v.value <= table[v.at];
}

const item: Pick = Pick(at: 0_u64, value: 4_u8);
```

## 乘法步骤不能放大布尔相等

`times` 后是整数比较，布尔相等只能作为普通比较。

能过：

```whitefoot
fn scale(n: u64, x: u64, y: u64, a: Bool, b: Bool) -> r: unit pure contract {
  requires n < 10_u64;
  requires x < 10_u64;
  requires x == y;
  requires a == b;
} {
  let u = n * x;
  let v = n * y;
  invariant same: u == v {
    use n times (x == y);
  }
  return unit;
}
```

被拒：没有布尔乘积。

```whitefoot reject PRF-1
fn scale(n: u64, x: u64, y: u64, a: Bool, b: Bool) -> r: unit pure contract {
  requires n < 10_u64;
  requires x < 10_u64;
  requires x == y;
  requires a == b;
} {
  let u = n * x;
  let v = n * y;
  invariant same: u == v {
    use n times (a == b);
  }
  return unit;
}
```

## 泛型循环也得交还每个实例的元素不变式

`copy` 不保证类型没有不变式。只写回一个元素时，其他元素的事实仍在。

能过：

```whitefoot
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn spread<T: copy>(a: &[T]) -> r: unit writes(a) contract {
  requires 0_u64 < a^.len;
} {
  let first = a^[0_u64];
  set a^[0_u64] = first;
  return unit;
}

fn call(a: &Array<Id, 2>) -> r: unit writes(a) {
  spread::<Id>(a: &a^[0_u64..2_u64]);
  return unit;
}
```

被拒：循环没有逐轮保持 `Id` 所需的事实。

```whitefoot reject REL-6
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn spread<T: copy>(a: &[T]) -> r: unit writes(a) contract {
  requires 0_u64 < a^.len;
} {
  let first = a^[0_u64];
  for (i in 0_u64..a^.len) {
    set a^[i] = first;
  }
  return unit;
}

fn call(a: &Array<Id, 2>) -> r: unit writes(a) {
  spread::<Id>(a: &a^[0_u64..2_u64]);
  return unit;
}
```

## 经引用写入，未波及处保留事实

`x` 指向 `a` 或 `b`，写入不会改变 `mark`。引用整个数组时，循环后写首元素也不影响第二个。

能过：

```whitefoot
struct Row {
  a: u64;
  b: u64;
  mark: u32;
}

fn edit(r: &Row, n: u64) -> done: unit writes(r) contract {
  requires r^.mark == 7_u32;
  requires r^.a == 2_u64;
} {
  let x = &r^.a;
  for (i in 0_u64..n) {
    set x = &r^.b;
  }
  set x^ = 5_u64;
  invariant kept: r^.mark == 7_u32;
  return unit;
}
```

被拒：循环可能一次也没执行，这时写到的就是 `a`。

```whitefoot reject REL-6
struct Row {
  a: u64;
  b: u64;
  mark: u32;
}

fn edit(r: &Row, n: u64) -> done: unit writes(r) contract {
  requires r^.mark == 7_u32;
  requires r^.a == 2_u64;
} {
  let x = &r^.a;
  for (i in 0_u64..n) {
    set x = &r^.b;
  }
  set x^ = 5_u64;
  invariant kept: r^.a == 2_u64;
  return unit;
}
```

## 接受了也要看

证明只约束写出的目标。一个下标在范围内，仍可能指向程序没想读的元素。

## 怎样选

先用类型、分支和调用带来的事实。跨迭代保留的关系写在循环头，局部仍需显式实例的事实在用到的地方写 `use`。
