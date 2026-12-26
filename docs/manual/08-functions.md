# 8. 函数边界

调用者读到的一个函数，就是它的边界：参数的模式和类型、结果、效果行、契约。调用者只读边界，不读函数体；递归调用也一样。边界之外的东西，函数体怎么变都不改变任何调用的判决。

效果行写在结果后面，用 `reads(路径)` 和 `writes(路径)` 说函数读了、写了调用者哪一块存储，`pure` 是空行。路径从引用参数的名字起头，沿着字段、下标往下走，不写 `^`。

## 效果行要和函数体一模一样

写多了被拒，写少了也被拒。函数体读了什么、写了什么，行里就恰好写什么。

能过：

```whitefoot
fn peek(counter: &u64) -> result: u64 reads(counter) {
  return counter^;
}
```

被拒：函数体只读，行里却声明了写。

```whitefoot reject EFF-2
fn peek(counter: &u64) -> result: u64 writes(counter) {
  return counter^;
}
```

被拒：反过来，函数体读了，行里写 `pure`。

```whitefoot reject EFF-2
fn peek(counter: &u64) -> result: u64 pure {
  return counter^;
}
```

## 结果的名字不能和参数、定义、别的结果相同

结果的名字只给契约用。契约里一个名字只能指一样东西，所以结果不能和参数、契约里的 `define` 或同一个函数的另一个结果同名，也不能和这里看得见的常量同名，有没有 `ensures` 都一样。函数体看不见结果的名字，所以函数体里的 `let` 可以再用它。

能过：

```whitefoot
fn split(total: u64) -> (half: u64, rest: u64) pure {
  let half = total / 2_u64;
  let rest = total % 2_u64;
  return half, rest;
}
```

被拒：结果和参数都叫 `total`，契约里也没有 `ensures`。

```whitefoot reject FN-9
fn keep(total: u64) -> total: u64 pure {
  return total;
}
```

## 取一段的引用，行里要写读了段的长度

`&s^[i]` 要把这一段的长度记进引用，所以读了 `s[i].len`；`&s^.all` 读了 `s.len`。行里已经有 `writes(s[i])` 的，不用再写这个读。直接读写元素 `s^[i][j]` 不取引用，不读长度。

能过：

```whitefoot
fn ignore(run: &[u64]) -> result: unit pure {
  return unit;
}

fn touch(s: &Segments<u64>) -> result: unit reads(s.len) {
  ignore(run: &s^.all);
  return unit;
}
```

被拒：取了引用，行里却写 `pure`。

```whitefoot reject EFF-2
fn ignore(run: &[u64]) -> result: unit pure {
  return unit;
}

fn touch(s: &Segments<u64>) -> result: unit pure {
  ignore(run: &s^.all);
  return unit;
}
```

## 行里先写全部的读，再写全部的写，一条不能被另一条盖住

`writes(p.x)` 已经包括对 `p.x` 的读，旁边再写 `reads(p.x)` 就是把一件事说两遍。同一件事只有一种写法，所以被盖住的条目要删掉。

能过：

```whitefoot
struct Stats {
  count: u64;
  total: u64;
}

fn record(stats: &Stats) -> result: unit reads(stats.total), writes(stats.count) {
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

fn record(stats: &Stats) -> result: unit writes(stats.count), reads(stats.total) {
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

fn record(stats: &Stats) -> result: unit reads(stats.total), reads(stats.count), writes(stats.count) {
  let old = stats^.count;
  let extra = stats^.total;
  set stats^.count = old +wrap extra;
  return unit;
}
```

## 行里只写引用参数的路径，按值的参数没有条目

行说的是调用者的哪块存储会被碰到。按值传来的参数，调用处自己就看得见它被复制还是被移走，不用写进行里。

能过：

```whitefoot
struct Stats {
  count: u64;
}

fn bump(stats: &Stats, step: u64) -> result: unit writes(stats.count) {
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

fn bump(stats: &Stats, step: u64) -> result: unit reads(step), writes(stats.count) {
  let old = stats^.count;
  set stats^.count = old +wrap step;
  return unit;
}
```

## 两个实参碰到同一块存储，其中一个要写，这个调用被拒

调用时，把实参的路径代进被调函数的行，再两两比较。有写的一对，必须证明碰到的不是同一处；两个都只读的一对可以重叠。内置的 `swap` 是唯一可以两次传同一处的操作。递归调用同样只按被调函数的边界检查，实参一样不能重叠。

按键集（`KeySet`）取的条目引用，连同从中再取的引用，传进去也算读了那个键集：同一个调用里不能又写它或移走它，这个实参自己的写也算。`swap` 不受这一条限制。

能过：

```whitefoot
struct Cell {
  value: u64;
}

fn copy_across(source: &Cell, destination: &Cell) -> result: unit reads(source.value), writes(destination.value) {
  let v = source^.value;
  set destination^.value = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = Cell(value: 4_u64);
  let b = Cell(value: 0_u64);
  copy_across(source: &a, destination: &b);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：同一个 `a` 既读又写。

```whitefoot reject EFF-5
struct Cell {
  value: u64;
}

fn copy_across(source: &Cell, destination: &Cell) -> result: unit reads(source.value), writes(destination.value) {
  let v = source^.value;
  set destination^.value = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = Cell(value: 4_u64);
  let b = Cell(value: 0_u64);
  copy_across(source: &a, destination: &a);
  return std::process::exit_status(code: 0_u8);
}
```

## 同一个参数的两个条目，下标在调用处也要比

行里 `reads(values[i]), writes(values[j])` 是否重叠，要看 `i` 和 `j` 的值。调用处两个值一样，就是同一个元素，被拒；证明得出两个不同，才过。

能过：

```whitefoot
fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_within(values: &values, i: 1_u64, j: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：两个下标都是 1。

```whitefoot reject EFF-5
fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_within(values: &values, i: 1_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
```

## 契约里读到的地方，也算这个参数读了一次

`requires` 和 `ensures` 是擦掉的证明，不进行里，但比较实参时，契约读到的地方照样算一次读，要和别的实参的写错开。`swap` 不受这一条限制。范围引用参数的 `len` 在取引用时就定了，谁写都不会变，所以契约读它不算这样的读。

能过：

```whitefoot
struct Pair {
  marker: u64;
  value: u64;
}

fn helper(frame: &Pair, other: &Pair) -> result: unit writes(frame.marker), writes(other.value) contract {
  requires frame^.value == 0_u64;
} {
  set frame^.marker = 1_u64;
  set other^.value = 1_u64;
  return unit;
}

fn caller() -> result: unit pure {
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

fn helper(frame: &Pair, other: &Pair) -> result: unit writes(frame.marker), writes(other.value) contract {
  requires frame^.value == 0_u64;
} {
  set frame^.marker = 1_u64;
  set other^.value = 1_u64;
  return unit;
}

fn caller() -> result: unit pure {
  let first = Pair(marker: 0_u64, value: 0_u64);
  let second = Pair(marker: 0_u64, value: 0_u64);
  helper(frame: &first, other: &first);
  return unit;
}
```

## 把两个引用参数传下去时，对方契约读到的地方要写进自己的边界

函数体把自己的两个引用参数当作不重叠，是因为调用者比过它们；调用者只比效果行和契约里写到的地方。所以被调函数的契约读了一个参数下面的某处、又要写另一个参数时，那一处要写进自己的效果行或契约。补上被调函数的那条契约就行。范围引用参数的 `len` 不算这样的读（见上一条），不用写。

能过：

```whitefoot
fn note(p: &u64, q: &u64) -> result: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  set q^ = 10_u64;
  return unit;
}

fn outer(p: &u64, q: &u64) -> result: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  note(p: p, q: q);
  return unit;
}
```

被拒：`outer` 没有提到 `p`，它的调用者可以把同一处传给 `p` 和 `q`，`note` 写完 `q` 以后，还以为 `p^` 不超过 9。

```whitefoot reject EFF-5
fn note(p: &u64, q: &u64) -> result: unit writes(q) contract {
  requires p^ <= 9_u64;
} {
  set q^ = 10_u64;
  return unit;
}

fn outer(p: &u64, q: &u64) -> result: unit writes(q) {
  note(p: p, q: q);
  return unit;
}
```

## 当作函数实参的函数，契约只能谈形式签名写到的地方

经函数参数调用时，只按形式签名的效果行和契约比较实参。实际函数的契约可以更强，但它读到的每个地方，形式签名都要写到：在形式签名里补上那条契约，或从实际函数里去掉。

能过：

```whitefoot
fn bump(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
}>(x: &u64) -> result: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn use_it(x: &u64) -> result: unit writes(x) {
  apply::<fn bump>(x: x);
  return unit;
}
```

被拒：形式签名没有提到 `r`，`bump` 的契约却读了它。

```whitefoot reject FN-4
fn bump(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> result: unit writes(p)>(x: &u64) -> result: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn use_it(x: &u64) -> result: unit writes(x) {
  apply::<fn bump>(x: x);
  return unit;
}
```

## 移走的按值实参，也算对那个位置的一次访问

`move` 一个按值实参，就是对它所在位置的消耗。要是同一个调用的引用实参读的是这个所有者里的另一块，也算重叠，被拒。

能过：引用实参读 `pair.input`，移走的是另一个局部变量 `c`。

```whitefoot
struct Pair {
  input: Box<u64>;
  other: Box<u64>;
}

fn peek(input: &Box<u64>, consumed: Box<u64>) -> result: u64 reads(input) {
  return input^.inner;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = box_new::<u64>(value: 1_u64);
  let b = box_new::<u64>(value: 2_u64);
  let c = box_new::<u64>(value: 3_u64);
  let pair = Pair(input: move a, other: move b);
  let seen = peek(input: &pair.input, consumed: move c);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：移走的是 `pair.other`，这是在消耗 `pair` 整个所有者。

```whitefoot reject EFF-5
struct Pair {
  input: Box<u64>;
  other: Box<u64>;
}

fn peek(input: &Box<u64>, consumed: Box<u64>) -> result: u64 reads(input) {
  return input^.inner;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = box_new::<u64>(value: 1_u64);
  let b = box_new::<u64>(value: 2_u64);
  let c = box_new::<u64>(value: 3_u64);
  let pair = Pair(input: move a, other: move b);
  let seen = peek(input: &pair.input, consumed: move pair.other);
  return std::process::exit_status(code: 0_u8);
}
```

按值传并发表的条目 `m^[key]`，也读了 `key` 指的那段字节，所以同一个调用里别的实参不能移走或写那段字节。

能过：键指的是另一个局部变量。

```whitefoot
const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(seen: Option<u8>, old: Box<Array<u8, 2>>) -> result: unit pure {
  return unit;
}

fn turn(m: &ConcurrentHashMap<u8>) -> result: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let key = &names[0_u64..2_u64];
  keep(seen: m^[key], old: move w);
  return unit;
}
```

被拒：键指的是被移走的 `w` 里的字节。

```whitefoot reject EFF-5
const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(seen: Option<u8>, old: Box<Array<u8, 2>>) -> result: unit pure {
  return unit;
}

fn turn(m: &ConcurrentHashMap<u8>) -> result: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let key = &w.inner[0_u64..2_u64];
  keep(seen: m^[key], old: move w);
  return unit;
}
```

## `musttail` 的调用必须是 `return` 的整个表达式，并且直接调自己

标了 `musttail` 的调用保证不增长栈地转移到本函数开头。所以它后面不能再有任何事：不能先放进变量，也不能调别的函数（互相递归也不行）。

能过：

```whitefoot
fn count_down(n: u64) -> result: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  return musttail count_down(n: next);
}

fn step(n: u64) -> result: u64 pure {
  return count_down(n: n);
}
```

被拒：结果先放进变量，调用后面还有 `return again`。

```whitefoot reject FN-10
fn count_down(n: u64) -> result: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  let again = musttail count_down(n: next);
  return again;
}

fn step(n: u64) -> result: u64 pure {
  return count_down(n: n);
}
```

被拒：调的是 `step`，不是自己。

```whitefoot reject FN-10
fn count_down(n: u64) -> result: u64 pure {
  if n == 0_u64 {
    return 0_u64;
  }
  let next = n - 1_u64;
  return musttail step(n: next);
}

fn step(n: u64) -> result: u64 pure {
  return count_down(n: n);
}
```

## `musttail` 的引用实参不能指向本次调用自己的存储，要先放掉的东西不能被引用住

转移会丢掉本次调用的存储，所以引用实参只能是传进来的引用参数，它若是按键集（`KeySet`）取的条目引用，那个键集也得来自传进来的引用参数；转移前还要放掉本次调用拥有的值（比如 `Box`），这时不能还有活着的引用指着它。

能过：

```whitefoot
fn walk(value: &u64, n: u64) -> result: u64 reads(value) {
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
fn walk(value: &u64, n: u64) -> result: u64 reads(value) {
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
fn walk(value: &u64, n: u64) -> result: u64 reads(value) {
  if n == 0_u64 {
    return value^;
  }
  let spare = box_new::<u64>(value: n);
  let seen = &spare.inner;
  let next = n - 1_u64;
  return musttail walk(value: value, n: next);
}
```

## 接受了也要看

- 静默（调用者丢事实）：行写得宽，调用者就丢掉被写路径上的事实。写整个窗口，调用者关于它长度的事实也被丢掉，即使被调函数没有改长度。
- 静默（不保证会停）：`pure` 只说没有状态效果，不说会停。没用到结果的 `pure` 调用也不会被删。
- 静默（栈）：`musttail` 只保证转移本身不增长栈。算实参、放东西用的栈不在保证里，它也不证明会停。没标 `musttail` 的调用不带任何保证；合格的自调用今天可能也被换成跳转，不要依赖。

## 怎样选

- 行写窄还是写整个参数：调用者靠着被写路径旁边的事实（别的字段、长度）时，写窄，如 `writes(p.count)`、`writes(v[j])`；调用者什么都不靠，写整个参数更省事。
- 递归、循环还是 `musttail`：状态是计数和累加，写计数循环；结构本身递归（树、分治），写递归；要常数栈、又把状态放在参数里传，写 `musttail`，并按上面两条把调用和实参摆对。
