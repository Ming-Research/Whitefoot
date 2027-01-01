# 9. 契约

## 条件要写出 `Bool` 持有的变体

`requires` 是调用者要证明的关系，`ensures` 是函数交回时要证明的关系。保证、不变式、区间守卫和证书里也要写 `is True` 或 `is False`。

能过：

```whitefoot
fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag is True;
} {
  return unit;
}
```

被拒：只写了布尔值。

```whitefoot reject REL-5
fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag;
} {
  return unit;
}
```

## `entry` 只能在后置条件中读取调用入口的值

`entry` 在后置条件中读取已写引用参数所指位置的旧值。函数体可以在写入前先读一次。

能过：

```whitefoot
fn update(buf: &Array<u64, 4>) -> result: u64 writes(buf) contract {
  define t = buf;
  ensures result == entry(t)^[0_u64];
} {
  let first = buf^[0_u64];
  set buf^[0_u64] = 1_u64;
  return first;
}
```

被拒：在函数体里写了 `entry`。

```whitefoot reject REL-5
fn update(buf: &Array<u64, 4>) -> result: u64 writes(buf) contract {
  define t = buf;
  ensures result == entry(t)^[0_u64];
} {
  let first = entry(buf^[0_u64]);
  set buf^[0_u64] = 1_u64;
  return first;
}
```

## 前置条件直接读入口的参数

`requires` 里的普通参数读取已经发生在入口。

能过：

```whitefoot
fn update(cell: &Array<u64, 1>) -> result: unit writes(cell) contract {
  requires forall preserved(k in 0_u64..cell^.len): cell^[k] == 0_u64;
} {
  set cell^[0_u64] = 9_u64;
  return unit;
}
```

被拒：又在区间端点上写了 `entry`。

```whitefoot reject REL-5
fn update(cell: &Array<u64, 1>) -> result: unit writes(cell) contract {
  requires forall preserved(k in 0_u64..entry(cell)^.len): cell^[k] == 0_u64;
} {
  set cell^[0_u64] = 9_u64;
  return unit;
}
```

## 构造的常量要满足类型不变式

构造常量也要证明结构体的不变式。

能过：

```whitefoot
struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}

const it: Below<u8> = Below<u8>(value: 1_u8, v: 9_u64);
```

被拒：只把字段改成了超出不变式的值。

```whitefoot reject REL-6
struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}

const it: Below<u8> = Below<u8>(value: 1_u8, v: 99_u64);
```

## 类型携带的不变式路径有上限

不变式的路径数最多是通向它的不同步骤数的 16 倍。步骤指字段、载荷或下标，按类型实例分别计。

能过：

```whitefoot
struct Leaf {
  value: u64;
  invariant small(x): x.value <= 9_u64;
}

struct Triple<T> {
  a: T;
  b: T;
  c: T;
}

fn keep(t: &Triple<Triple<Triple<Triple<Leaf>>>>) -> result: unit pure {
  return unit;
}
```

被拒：5 层有 243 条路径，超过 16×15=240（4 层 81 条，上限 192）。

```whitefoot reject INV-2
struct Leaf {
  value: u64;
  invariant small(x): x.value <= 9_u64;
}

struct Triple<T> {
  a: T;
  b: T;
  c: T;
}

fn keep(t: &Triple<Triple<Triple<Triple<Triple<Leaf>>>>>) -> result: unit pure {
  return unit;
}
```

## 发布给调用者的后置条件要能同时成立

所有可调用的实例都要检查。

能过：

```whitefoot
fn measure(taken: Slots<u8, 4>) -> measured: u64 pure contract {
  ensures measured <= taken.len;
  ensures taken.len >= measured;
} {
  return 0_u64;
}
```

被拒：第二条保证与第一条矛盾。

```whitefoot reject CALL-6
fn measure(taken: Slots<u8, 4>) -> measured: u64 pure contract {
  ensures measured <= taken.len;
  ensures taken.len < measured;
} {
  return 0_u64;
}
```

## 契约可起别名，不能执行赋值

`define` 给关系或值起一个只在契约中用的名字。

能过：

```whitefoot
fn mutable_clause(x: i32) -> result: i32 pure contract {
  define candidate = x;
  define permitted = candidate == x;
  requires permitted;
} {
  return x;
}
```

被拒：在契约里加了赋值语句。

```whitefoot reject REL-1
fn mutable_clause(x: i32) -> result: i32 pure contract {
  define candidate = x;
  set candidate = candidate +wrap 1_i32;
  define permitted = candidate == x;
  requires permitted;
} {
  return x;
}
```

## 调用前证明每条要求，返回时兑现每条保证

调用者只看签名、效果和契约。

能过：

```whitefoot
fn prev(n: u64) -> r: u64 pure contract {
  requires 0_u64 < n;
  ensures r < n;
} {
  return n - 1_u64;
}

fn step() -> r: u64 pure {
  return prev(n: 1_u64);
}
```

被拒：实参不满足前置条件。

```whitefoot reject REL-6
fn prev(n: u64) -> r: u64 pure contract {
  requires 0_u64 < n;
  ensures r < n;
} {
  return n - 1_u64;
}

fn step() -> r: u64 pure {
  return prev(n: 0_u64);
}
```

被拒：返回值不比入口的参数小。

```whitefoot reject REL-6
fn prev(n: u64) -> r: u64 pure contract {
  requires 0_u64 < n;
  ensures r < n;
} {
  return n;
}

fn step() -> r: u64 pure {
  return prev(n: 1_u64);
}
```

## 浮点比较的结果也是值

可以把比较结果和布尔值比较。要断言它成立，写 `is True`；藏在 `define` 里也一样。

能过：

```whitefoot
fn check(v: f64, flag: Bool) -> r: unit pure contract {
  requires fge(v, 0.0_f64) is True;
  requires fge(v, 0.0_f64) == flag;
} {
  return unit;
}
```

被拒：第一条只给了布尔值。

```whitefoot reject REL-5
fn check(v: f64, flag: Bool) -> r: unit pure contract {
  requires fge(v, 0.0_f64);
  requires fge(v, 0.0_f64) == flag;
} {
  return unit;
}
```

## 两个关系用逻辑运算组合

`==` 和 `!=` 比较值。两个条件是否一致，可写成异或再取反。

能过：

```whitefoot
fn same(x: u64, y: u64, flag: Bool, other: Bool) -> r: unit pure contract {
  define below = x < y;
  requires flag == other;
  requires bnot(bxor(below, flag is True));
} {
  return unit;
}
```

被拒：把关系当成了值。

```whitefoot reject REL-5
fn same(x: u64, y: u64, flag: Bool, other: Bool) -> r: unit pure contract {
  define below = x < y;
  requires flag == other;
  requires below == flag;
} {
  return unit;
}
```

## 定义里的整数按数学值计算

`define` 在使用处展开，不保存快照。可写精确算术、比较和定义域查询，不能选回绕、饱和或带结果标记的算术。

能过：

```whitefoot
fn triple(count: u64) -> r: unit pure contract {
  define total = count * 3_u64;
  requires total <= 60_u64;
} {
  return unit;
}
```

被拒：指定了回绕。

```whitefoot reject REL-1
fn triple(count: u64) -> r: unit pure contract {
  define total = count *wrap 3_u64;
  requires total <= 60_u64;
} {
  return unit;
}
```

## 嵌套下标从内到外逐个证明

按顺序先保证能读出下标，再保证下标不越界。

能过：

```whitefoot
fn narrow(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 reads(a), reads(b) contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
  requires a^[b^[i].len].len <= 3_u64;
  ensures r <= 3_u64;
} {
  let at = b^[i].len;
  return a^[at].len;
}
```

被拒：没有给外层下标上界。

```whitefoot reject REL-6
fn narrow(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 reads(a), reads(b) contract {
  requires i < b^.len;
  requires a^[b^[i].len].len <= 3_u64;
  ensures r <= 3_u64;
} {
  let at = b^[i].len;
  return a^[at].len;
}
```

## 定义的算式也能作下标

要证明的是整个算式有界。

能过：

```whitefoot
fn pick(a: &[u64], i: u64) -> r: unit pure contract {
  define at = i * 2_u64;
  requires at < a^.len;
  requires a^[at] == 0_u64;
} {
  return unit;
}
```

被拒：只约束了原下标。

```whitefoot reject REL-6
fn pick(a: &[u64], i: u64) -> r: unit pure contract {
  define at = i * 2_u64;
  requires i < a^.len;
  requires a^[at] == 0_u64;
} {
  return unit;
}
```

## 只在返回对应变体时证明带条件的保证

这里 `Ok` 的字段给出下标，`Err` 不交出这个下标。没指定变体的保证在传播错误时也要成立。

能过：

```whitefoot
fn find(table: &Array<u64, 8>) -> result: Result<u64, unit> reads(table) contract {
  ensures when Ok(value: index): forall at(k in index..index + 1_u64): table^[k] > 0_u64;
} {
  let first = table^[0_u64];
  if first > 0_u64 {
    return Ok<u64, unit>(value: 0_u64);
  }
  return Err<u64, unit>(error: unit);
}
```

被拒：允许第一个元素为零时也返回成功。

```whitefoot reject REL-6
fn find(table: &Array<u64, 8>) -> result: Result<u64, unit> reads(table) contract {
  ensures when Ok(value: index): forall at(k in index..index + 1_u64): table^[k] > 0_u64;
} {
  let first = table^[0_u64];
  if first < 100_u64 {
    return Ok<u64, unit>(value: 0_u64);
  }
  return Err<u64, unit>(error: unit);
}
```

## 写过的引用可以保证某个元素不变

`unchanged` 比较整个选中位置在入口和出口的值。区间保证如何传给调用者见[证明](10-proof.md)。

能过：

```whitefoot
fn put(a: &Array<u64, 2>) -> r: unit writes(a) contract {
  ensures a^[0_u64] unchanged;
} {
  set a^[1_u64] = 2_u64;
  return unit;
}
```

被拒：写的正是承诺不变的元素。

```whitefoot reject REL-6
fn put(a: &Array<u64, 2>) -> r: unit writes(a) contract {
  ensures a^[0_u64] unchanged;
} {
  set a^[0_u64] = 2_u64;
  return unit;
}
```

## 区间要求可以为每个元素证明运算安全

`forall` 按半开区间绑定一或两个下标，操作所用的下标必须被覆盖。

能过：

```whitefoot
fn raised(row: &[u64], high: u64) -> made: u64 reads(row) contract {
  requires row^.len == 4_u64;
  requires forall fits(k in 0_u64..row^.len): row^[k] +defined high;
} {
  let one = row^[1_u64];
  let sum = one + high;
  return sum;
}
```

被拒：区间没有覆盖下标 1。

```whitefoot reject OP-17
fn raised(row: &[u64], high: u64) -> made: u64 reads(row) contract {
  requires row^.len == 4_u64;
  requires forall fits(k in 0_u64..1_u64): row^[k] +defined high;
} {
  let one = row^[1_u64];
  let sum = one + high;
  return sum;
}
```

## 区间变量能选元素，不能直接当有宽度的整数

下标是数学整数。`imin` 需要两个同型的整数值。

能过：

```whitefoot
fn needs(row: &[u64], high: u64) -> made: unit pure contract {
  requires forall each(k in 0_u64..row^.len): imin(row^[k], high) <= 4_u64;
} {
  return unit;
}
```

被拒：把下标本身传给了运算。

```whitefoot reject REL-5
fn needs(row: &[u64], high: u64) -> made: unit pure contract {
  requires forall each(k in 0_u64..row^.len): imin(k, high) <= 4_u64;
} {
  return unit;
}
```

## 写完区间，交还时要恢复元素的不变式

`&[T]` 和 `&Run<T>` 都带着元素的不变式。传入时调用者要证明，函数内可使用；写过以后，返回时再证明。

能过：

```whitefoot
struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

fn one(part: &[Sealed]) -> result: unit writes(part) contract {
  requires 0_u64 < part^.len;
} {
  set part^[0_u64].value = 1_u64;
  return unit;
}

fn whole(w: &Slots<Sealed, 4>) -> result: unit writes(w) contract {
  requires w^.len == 3_u64;
} {
  one(part: &w^[0_u64..3_u64]);
  return unit;
}
```

被拒：第一个元素交还时超过上限。

```whitefoot reject REL-6
struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

fn one(part: &[Sealed]) -> result: unit writes(part) contract {
  requires 0_u64 < part^.len;
} {
  set part^[0_u64].value = 31_u64;
  return unit;
}

fn whole(w: &Slots<Sealed, 4>) -> result: unit writes(w) contract {
  requires w^.len == 3_u64;
} {
  one(part: &w^[0_u64..3_u64]);
  return unit;
}
```

## 递归调用也给出后置条件

递归结果的上界相加后仍须满足保证。

能过：

```whitefoot
fn halves(n: u64) -> total: u64 pure contract {
  ensures total <= n;
} {
  if n <= 1_u64 {
    return n;
  }
  let half = n / 2_u64;
  let rest = n - half;
  let a = halves(n: half);
  let b = halves(n: rest);
  let total = a + b;
  return total;
}
```

被拒：两次各至多返回 1，和可能超过 1。

```whitefoot reject REL-6
fn halves(n: u64) -> total: u64 pure contract {
  ensures total <= 1_u64;
} {
  if n <= 1_u64 {
    return n;
  }
  let half = n / 2_u64;
  let rest = n - half;
  let a = halves(n: half);
  let b = halves(n: rest);
  let total = a + b;
  return total;
}
```

## 保证里的下标要在相应出口有界

只有成功才读元素。下标在 `entry` 里时，界也要对入口的容器成立。

能过：

```whitefoot
fn get(a: &[u64]) -> r: Option<u64> reads(a) contract {
  ensures when Some(value: v): v == a^[0_u64];
} {
  if 0_u64 < a^.len {
    return Some<u64>(value: a^[0_u64]);
  }
  return None<u64>();
}
```

被拒：空区间也选中了要读第一个元素的保证。

```whitefoot reject REL-6
fn get(a: &[u64]) -> r: Option<u64> reads(a) contract {
  ensures when Some(value: v): v == a^[0_u64];
} {
  if 0_u64 < a^.len {
    return Some<u64>(value: a^[0_u64]);
  }
  return Some<u64>(value: 0_u64);
}
```

## 关系按展开后的大小计数

每个名字或字面量、`entry`、选择、下标、度量、运算、比较和变体测试各算一个节点，括号和定义名不另算。每个区间端点、守卫、结论分别至多 4096 个。

能过：

```whitefoot
fn limit(x: u64) -> r: unit pure contract {
  define a = x == 0_u64;
  define b = band(a, a);
  define c = band(b, b);
  define d = band(c, c);
  define e = band(d, d);
  define f = band(e, e);
  define g = band(f, f);
  define h = band(g, g);
  define i = band(h, h);
  define j = band(i, i);
  define k = band(j, j);
  define l = band(k, k);
  requires k;
} {
  return unit;
}
```

被拒：再展开一层，节点数从 4095 变成 8191。

```whitefoot reject REL-5
fn limit(x: u64) -> r: unit pure contract {
  define a = x == 0_u64;
  define b = band(a, a);
  define c = band(b, b);
  define d = band(c, c);
  define e = band(d, d);
  define f = band(e, e);
  define g = band(f, f);
  define h = band(g, g);
  define i = band(h, h);
  define j = band(i, i);
  define k = band(j, j);
  define l = band(k, k);
  requires l;
} {
  return unit;
}
```

## 载荷值不同，不一定是变体不同

比较整个 `Option`，两个 `Some` 也可以不同。要读载荷还得知道变体。

能过：

```whitefoot
fn need(a: &[Option<u32>], b: &[Option<u32>]) -> r: unit pure contract {
  requires forall unlike(k in 0_u64..2_u64): a^[k] != b^[k];
} {
  return unit;
}

fn send(a: &[Option<u32>], b: &[Option<u32>]) -> r: unit pure contract {
  requires a^.len == 2_u64;
  requires b^.len == 2_u64;
  requires forall diff(k in 0_u64..2_u64): a^[k] != b^[k];
} {
  need(a: a, b: b);
  return unit;
}
```

被拒：只保证首元素不同。

```whitefoot reject REL-6
fn need(a: &[Option<u32>], b: &[Option<u32>]) -> r: unit pure contract {
  requires forall unlike(k in 0_u64..2_u64): a^[k] != b^[k];
} {
  return unit;
}

fn send(a: &[Option<u32>], b: &[Option<u32>]) -> r: unit pure contract {
  requires a^.len == 2_u64;
  requires b^.len == 2_u64;
  requires forall diff(k in 0_u64..1_u64): a^[k] != b^[k];
} {
  need(a: a, b: b);
  return unit;
}
```

## 前置条件能读常量表

读哪个元素，就用那个元素的值。

能过：

```whitefoot
const cap: Array<u8, 2> =[2_u8, 4_u8];

fn take(n: u8) -> r: unit pure contract {
  requires n <= cap[1_u64];
} {
  return unit;
}

fn call() -> r: unit pure {
  return take(n: 4_u8);
}
```

被拒：超过表中给出的界。

```whitefoot reject REL-6
const cap: Array<u8, 2> =[2_u8, 4_u8];

fn take(n: u8) -> r: unit pure contract {
  requires n <= cap[1_u64];
} {
  return unit;
}

fn call() -> r: unit pure {
  return take(n: 5_u8);
}
```

## 保证也要和类型不变式相容

同一路线合看前置条件、区间和各项保证。要求本身矛盾时函数不可调用。

能过：

```whitefoot
struct Span {
  a: u8;
  b: u8;
  invariant order(s): s.a <= s.b;
}

fn keep(x: Span) -> r: Span pure contract {
  ensures r.a <= r.b;
} {
  return x;
}
```

被拒：返回值不可能满足两者。

```whitefoot reject CALL-6
struct Span {
  a: u8;
  b: u8;
  invariant order(s): s.a <= s.b;
}

fn keep(x: Span) -> r: Span pure contract {
  ensures r.b < r.a;
} {
  return x;
}
```

## 接受了也要看

用行为测试核对契约没写出的结果。

## 怎样选

字段间的关系写类型不变式，涉及其他实参时写函数契约。
