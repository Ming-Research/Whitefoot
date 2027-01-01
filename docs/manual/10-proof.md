# 10. 证明

## 区间事实的 `use` 按声明给出实参

局部不变式可用 `use` 把区间事实实例化到需要的下标。这个实例把取出的 `t` 限在第二张表的下标范围内。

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

```whitefoot reject REL-6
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

## 接受了也要看

证明只约束写出的目标。一个下标在范围内，仍可能指向程序没想读的元素。

## 怎样选

先用类型、分支和调用带来的事实。跨迭代保留的关系写在循环头，局部仍需显式实例的事实在用到的地方写 `use`。
