# 8. 函数边界

调用者只看参数、结果、效果行和[契约](09-contracts.md)。

结果后写 `reads(路径)` 和 `writes(路径)`，空行写 `pure`。路径从引用参数开始，不写 `^`。

## 效果行要和函数体一模一样

每次访问都要有声明覆盖，每条声明也要有访问支持。声明覆盖本路径及其下方的访问。

能过：直接传度量只读它自己的路径。

```whitefoot
fn same(x: u64) -> result: u64 pure {
  return x;
}

fn head(r: &Ring<u64, 8>) -> result: u64 reads(r.head) {
  return same(x: r^.head);
}
```

被拒：声明了写，函数体只读。

```whitefoot reject EFF-2
fn peek(n: &u64) -> r: u64 writes(n) {
  return n^;
}
```

被拒：没声明这次度量读取。

```whitefoot reject EFF-2
fn same(x: u64) -> result: u64 pure {
  return x;
}

fn head(r: &Ring<u64, 8>) -> result: u64 pure {
  return same(x: r^.head);
}
```

## 取一段的引用，行里要写读了段的长度

`&s^[i]` 要把这一段的长度记进引用，所以读了 `s[i].len`；`&s^.all` 读了 `s.len`。行里已经有 `writes(s[i])` 的，不用再写这个读。直接读写元素 `s^[i][j]` 不取引用，不读长度。

能过：

```whitefoot
fn ignore(run: &[u64]) -> out: unit pure {
  return unit;
}

fn touch(s: &Segments<u64>) -> out: unit reads(s.len) {
  ignore(run: &s^.all);
  return unit;
}
```

被拒：取了引用，行里却写 `pure`。

```whitefoot reject EFF-2
fn ignore(run: &[u64]) -> out: unit pure {
  return unit;
}

fn touch(s: &Segments<u64>) -> out: unit pure {
  ignore(run: &s^.all);
  return unit;
}
```

## 行里先写全部的读，再写全部的写，一条不能被另一条盖住

读写分别排序。`writes(p.x)` 已包括读，别再写 `reads(p.x)`。

能过：

```whitefoot
struct Stats {
  count: u64;
  total: u64;
}

fn record(stats: &Stats) -> out: unit reads(stats.total), writes(stats.count) {
  let old = stats^.count;
  let extra = stats^.total;
  set stats^.count = old +wrap extra;
  return unit;
}
```

被拒：写在读的前面。

```whitefoot reject EFF-1
struct Stats {
  count: u64;
  total: u64;
}

fn record(stats: &Stats) -> out: unit writes(stats.count), reads(stats.total) {
  let old = stats^.count;
  let extra = stats^.total;
  set stats^.count = old +wrap extra;
  return unit;
}
```

被拒：`reads(stats.count)` 被 `writes(stats.count)` 盖住。

```whitefoot reject EFF-1
struct Stats {
  count: u64;
  total: u64;
}

fn record(stats: &Stats) -> out: unit reads(stats.count), reads(stats.total), writes(stats.count) {
  let old = stats^.count;
  let extra = stats^.total;
  set stats^.count = old +wrap extra;
  return unit;
}
```

## 行里只写引用参数的路径，按值的参数没有条目

调用处可直接看出按值参数的复制或移走。

能过：

```whitefoot
struct Stats {
  count: u64;
}

fn bump(stats: &Stats, step: u64) -> out: unit writes(stats.count) {
  let old = stats^.count;
  set stats^.count = old +wrap step;
  return unit;
}
```

被拒：给按值的 `step` 写了读条目。

```whitefoot reject EFF-1
struct Stats {
  count: u64;
}

fn bump(stats: &Stats, step: u64) -> out: unit reads(step), writes(stats.count) {
  let old = stats^.count;
  set stats^.count = old +wrap step;
  return unit;
}
```

## 两个实参碰到同一块存储，其中一个要写，这个调用被拒

代入实参路径后，两两比较。两个读可以重叠；有写就要证明分开。`swap` 也允许同一位置。元素不变式也算读，见[所有权](05-ownership.md)。

传按键集选出的引用或其派生引用算读键集，同一调用不能写或移走该集，包括经本参数写。`swap` 除外。

能过：

```whitefoot
struct Cell {
  value: u64;
}

fn send(source: &Cell, dst: &Cell) -> out: unit reads(source.value), writes(dst.value) {
  let v = source^.value;
  set dst^.value = v;
  return unit;
}

fn demo() -> out: unit pure {
  let a = Cell(value: 4_u64);
  let b = Cell(value: 0_u64);
  send(source: &a, dst: &b);
  return unit;
}
```

被拒：同一个 `a` 既读又写。

```whitefoot reject EFF-5
struct Cell {
  value: u64;
}

fn send(source: &Cell, dst: &Cell) -> out: unit reads(source.value), writes(dst.value) {
  let v = source^.value;
  set dst^.value = v;
  return unit;
}

fn demo() -> out: unit pure {
  let a = Cell(value: 4_u64);
  let b = Cell(value: 0_u64);
  send(source: &a, dst: &a);
  return unit;
}
```

## 同一个参数的两个条目，下标在调用处也要比

调用时比较 `i` 和 `j`，必须证明两者不同。

能过：

```whitefoot
fn copy_to(values: &Array<u8, 4>, i: u64, j: u64) -> out: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let old = values^[i];
  set values^[j] = old;
  return unit;
}

fn demo() -> out: unit pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_to(values: &values, i: 1_u64, j: 2_u64);
  return unit;
}
```

被拒：两个下标都是 1。

```whitefoot reject EFF-5
fn copy_to(values: &Array<u8, 4>, i: u64, j: u64) -> out: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let old = values^[i];
  set values^[j] = old;
  return unit;
}

fn demo() -> out: unit pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_to(values: &values, i: 1_u64, j: 1_u64);
  return unit;
}
```

## 契约里读到的地方，也算这个参数读了一次

契约擦除，不计效果。契约读须与其他参数的写分开，区间捕获的长度不计。`swap` 除外。

能过：

```whitefoot
struct Pair {
  marker: u64;
  value: u64;
}

fn helper(frame: &Pair, other: &Pair) -> out: unit writes(frame.marker), writes(other.value) contract {
  requires frame^.value == 0_u64;
} {
  set frame^.marker = 1_u64;
  set other^.value = 1_u64;
  return unit;
}

fn caller() -> out: unit pure {
  let first = Pair(marker: 0_u64, value: 0_u64);
  let second = Pair(marker: 0_u64, value: 0_u64);
  helper(frame: &first, other: &second);
  return unit;
}
```

被拒：契约读的 `frame.value`，正好是 `other.value` 要写的那块。

```whitefoot reject EFF-5
struct Pair {
  marker: u64;
  value: u64;
}

fn helper(frame: &Pair, other: &Pair) -> out: unit writes(frame.marker), writes(other.value) contract {
  requires frame^.value == 0_u64;
} {
  set frame^.marker = 1_u64;
  set other^.value = 1_u64;
  return unit;
}

fn caller() -> out: unit pure {
  let first = Pair(marker: 0_u64, value: 0_u64);
  let second = Pair(marker: 0_u64, value: 0_u64);
  helper(frame: &first, other: &first);
  return unit;
}
```

## 把两个引用参数传下去时，对方契约读到的地方要写进自己的边界

调用者只比较效果行和契约提到的位置。传下去时，一边的契约读要和另一边的写分开，就把读的位置写进自己的行或契约。区间的固定长度除外。

能过：

```whitefoot
fn note(p: &u64, q: &u64) -> out: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  set q^ = 10_u64;
  return unit;
}

fn outer(p: &u64, q: &u64) -> out: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  note(p: p, q: q);
  return unit;
}
```

被拒：`outer` 没有提到 `p`，它的调用者可以把同一处传给 `p` 和 `q`，`note` 写完 `q` 以后，还以为 `p^` 不超过 9。

```whitefoot reject EFF-5
fn note(p: &u64, q: &u64) -> out: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  set q^ = 10_u64;
  return unit;
}

fn outer(p: &u64, q: &u64) -> out: unit writes(q) {
  note(p: p, q: q);
  return unit;
}
```

## 当作函数实参的函数，契约只能谈形式签名写到的地方

实际契约可以更强，读的位置须在形式边界中写明。

能过：

```whitefoot
fn bump(p: &u64, r: &u64) -> out: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> out: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
}>(x: &u64) -> out: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn use_it(x: &u64) -> out: unit writes(x) {
  apply::<fn bump>(x: x);
  return unit;
}
```

被拒：形式签名没有提到 `r`，`bump` 的契约却读了它。

```whitefoot reject FN-4
fn bump(p: &u64, r: &u64) -> out: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> out: unit writes(p)>(x: &u64) -> out: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn use_it(x: &u64) -> out: unit writes(x) {
  apply::<fn bump>(x: x);
  return unit;
}
```

## 移走的按值实参，也算对那个位置的一次访问

`move` 一个字段会消耗整个所有者。同一调用里，按值或借用实参为求下标和区间端点而读的位置都参加冲突比较。

能过：先绑定 `s.k`，再借用 `&v[k]`。

```whitefoot
nocopy struct Slot {
  k: u64;
  token: Box<u64>;
}

fn look(at: &u64, token: Box<u64>) -> result: u64 reads(at) {
  return at^ +wrap token.inner;
}

fn demo() -> out: unit pure {
  let v = array_filled::<u64, 3>(value: 3_u64);
  let t = box_new::<u64>(value: 1_u64);
  let s = Slot(k: 1_u64, token: move t);
  let k = s.k;
  let x = look(at: &v[k], token: move s.token);
  return unit;
}
```

被拒：借用实参求下标时读了 `s.k`，另一个实参消耗整个 `s`。

```whitefoot reject EFF-5
nocopy struct Slot {
  k: u64;
  token: Box<u64>;
}

fn look(at: &u64, token: Box<u64>) -> result: u64 reads(at) {
  return at^ +wrap token.inner;
}

fn demo() -> out: unit pure {
  let v = array_filled::<u64, 3>(value: 3_u64);
  let t = box_new::<u64>(value: 1_u64);
  let s = Slot(k: 1_u64, token: move t);
  let x = look(at: &v[s.k], token: move s.token);
  return unit;
}
```

按值传并发表的条目 `m^[key]`，也读了 `key` 指的那段字节，所以同一个调用里别的实参不能移走或写那段字节。

能过：键指的是另一个局部变量。

```whitefoot
const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(seen: Option<u8>, old: Box<Array<u8, 2>>) -> out: unit pure {
  return unit;
}

fn turn(m: &ConcurrentHashMap<u8>) -> out: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let key = &names[0_u64..2_u64];
  keep(seen: m^[key], old: move w);
  return unit;
}
```

被拒：键指的是被移走的 `w` 里的字节。

```whitefoot reject EFF-5
const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(seen: Option<u8>, old: Box<Array<u8, 2>>) -> out: unit pure {
  return unit;
}

fn turn(m: &ConcurrentHashMap<u8>) -> out: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let key = &w.inner[0_u64..2_u64];
  keep(seen: m^[key], old: move w);
  return unit;
}
```

## `musttail` 的调用必须是 `return` 的整个表达式，并且直接调自己

转移后不能再做别的事，也不能互相尾调。

能过：

```whitefoot
fn count(n: u64) -> r: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  return musttail count(n: next);
}

fn step(n: u64) -> r: u64 pure {
  return count(n: n);
}
```

被拒：结果先放进变量，调用后面还有 `return again`。

```whitefoot reject FN-10
fn count(n: u64) -> r: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  let again = musttail count(n: next);
  return again;
}

fn step(n: u64) -> r: u64 pure {
  return count(n: n);
}
```

被拒：调的是 `step`，不是自己。

```whitefoot reject FN-10
fn count(n: u64) -> r: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  return musttail step(n: next);
}

fn step(n: u64) -> r: u64 pure {
  return count(n: n);
}
```

## `musttail` 的引用实参不能指向本次调用自己的存储，要先放掉的东西不能被引用住

转移后本次存储消失，引用和它依赖的键集都须来自传入的引用参数。不能引用转移前要释放的值。

能过：

```whitefoot
fn walk(value: &u64, n: u64) -> r: u64 reads(value) {
  if n == 0_u64 {
    return value^;
  }
  let spare = box_new::<u64>(value: n);
  let next = n - 1_u64;
  return musttail walk(value: value, n: next);
}
```

被拒：引用实参指向本次调用的 `spare`。

```whitefoot reject FN-10
fn walk(value: &u64, n: u64) -> r: u64 reads(value) {
  if n == 0_u64 {
    return value^;
  }
  let spare = box_new::<u64>(value: n);
  let next = n - 1_u64;
  return musttail walk(value: &spare.inner, n: next);
}
```

被拒：`spare` 要在转移前放掉，却还有一个引用 `seen` 指着它。

```whitefoot reject FN-10
fn walk(value: &u64, n: u64) -> r: u64 reads(value) {
  if n == 0_u64 {
    return value^;
  }
  let spare = box_new::<u64>(value: n);
  let seen = &spare.inner;
  let next = n - 1_u64;
  return musttail walk(value: value, n: next);
}
```

## 写窗口的部分，也要列出长度

页同理。效果行里 `reads(w.pages.len)` 与 `reads(w.len)` 是同一路径，重复列出会被拒。度量中只有窗口长度可列为写。

能过：

```whitefoot
fn drain(w: &Slots<u64, 4>) -> result: unit writes(w.filled), writes(w.len) {
  clear(window: w);
  return unit;
}
```

被拒：漏写长度。

```whitefoot reject EFF-1
fn drain(w: &Slots<u64, 4>) -> result: unit writes(w.filled) {
  clear(window: w);
  return unit;
}
```

## 绑定函数要兑现接口的保证

按一次调用检查，未写的位置保持原值。

能过：

```whitefoot
interface Keep {
  fn keep(slot: &u64) -> result: unit writes(slot) contract {
    ensures slot^ >= entry(slot)^;
  };
}

fn stay(slot: &u64) -> stayed: unit pure {
  return unit;
}

fn zero(slot: &u64) -> stayed: unit writes(slot) {
  set slot^ = 0_u64;
  return unit;
}

binding NoPromise : Keep {
  keep = stay;
}
```

被拒：改绑到会写却没保证值不减的 `zero`。

```whitefoot reject REL-6
interface Keep {
  fn keep(slot: &u64) -> result: unit writes(slot) contract {
    ensures slot^ >= entry(slot)^;
  };
}

fn stay(slot: &u64) -> stayed: unit pure {
  return unit;
}

fn zero(slot: &u64) -> stayed: unit writes(slot) {
  set slot^ = 0_u64;
  return unit;
}

binding NoPromise : Keep {
  keep = zero;
}
```

## 接口保证读的下标在绑定处也要有界

界可来自接口的要求或实现的保证。

能过：

```whitefoot
interface Size {
  fn size(a: &[Slots<u8, 4>], i: u64) -> r: u64 pure contract {
    requires i < a^.len;
    ensures r <= a^[i].len;
  };
}

fn zero(a: &[Slots<u8, 4>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding S : Size {
  size = zero;
}
```

被拒：零虽不大于任何长度，却未必有这一项。

```whitefoot reject REL-6
interface Size {
  fn size(a: &[Slots<u8, 4>], i: u64) -> r: u64 pure contract {
    ensures r <= a^[i].len;
  };
}

fn zero(a: &[Slots<u8, 4>], i: u64) -> r: u64 pure contract {
  ensures r == 0_u64;
} {
  return 0_u64;
}

binding S : Size {
  size = zero;
}
```

## 写效果先按参数再按路径排

同一参数按字节序。

能过：

```whitefoot
struct P {
  x: u8;
  y: u8;
}

fn set_both(b: &P, a: &P) -> r: unit writes(b.x), writes(b.y), writes(a.x) {
  set b^.x = 1_u8;
  set b^.y = 2_u8;
  set a^.x = 3_u8;
  return unit;
}
```

被拒：同一参数的字段逆序。

```whitefoot reject EFF-1
struct P {
  x: u8;
  y: u8;
}

fn set_both(b: &P, a: &P) -> r: unit writes(b.y), writes(b.x), writes(a.x) {
  set b^.x = 1_u8;
  set b^.y = 2_u8;
  set a^.x = 3_u8;
  return unit;
}
```

## 环形窗口的起点不能单列为写

改变起点时声明写整个窗口。

能过：

```whitefoot
fn reset(w: &Ring<u8, 4>) -> r: unit writes(w) {
  clear(window: w);
  return unit;
}
```

被拒：直接声明写起点。

```whitefoot reject EFF-1
fn reset(w: &Ring<u8, 4>) -> r: unit writes(w.head) {
  clear(window: w);
  return unit;
}
```

## 接受了也要看

- 写整窗会丢掉长度事实，即使实际没改长度。
- `pure` 不保证终止，结果没用到也不会删调用。
- `musttail` 只保证转移本身不增长栈，不包括计算实参和释放。未标记的调用没有这项保证。

## 怎样选

- 调用者要保留别处的事实，就写窄，如 `writes(p.count)`。
- 计数累加用循环，树和分治用递归，只靠参数传状态又要常数栈用 `musttail`。
