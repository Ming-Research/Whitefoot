# 5. 所有权

每个值只有一个所有者。类型按能不能复制、能不能丢分三种：

- 能复制：整数、浮点、`Bool`，以及所有字段都能复制且没声明 `nocopy` 或 `nodrop` 的 struct 和 enum。直接用，用多少次都行。
- 不能复制、能丢：例如 `Box<u64>`，或所有字段都能丢的 `nocopy` struct。只能交出去一次，没交出去的，离开作用域时编译器替你释放。
- 不能复制、也不能丢：声明了 `nodrop` 的类型，以及直接或间接拥有这种值的类型。标准库的文件、目录、连接都属于这一类。每条路上都要亲手消耗。

## 不能复制的值，写 `move` 才交得出去

传给按值收的参数、`return`、放进构造里，凡是所有权换手的地方都写 `move`。

能过：

```whitefoot
nocopy struct Parcel {
  value: u8;
}

fn pass(p: Parcel) -> result: Parcel pure {
  return move p;
}
```

被拒：少了 `move`。

```whitefoot reject OWN-16
nocopy struct Parcel {
  value: u8;
}

fn pass(p: Parcel) -> result: Parcel pure {
  return p;
}
```

被拒：反过来，给能复制的值写 `move`。一种意思只有一种写法。

```whitefoot reject OWN-16
fn demo() -> out: u8 pure {
  let flag = 1_u64 == 1_u64;
  let dup = move flag;
  return 0_u8;
}
```

## 移走以后，这个名字不能再用

值一交出去，原来的名字就死了，读它、再交一次都不行。要接着用这个名字，先用 `set` 给它整个换上新值。循环头的范围不变式（`invariant forall`）里读它，也算读。

能过：

```whitefoot
nocopy struct Ticket {
  number: u32;
}

fn redeem(ticket: Ticket) -> result: u32 pure {
  return ticket.number;
}

fn spend() -> result: u32 pure {
  let ticket = Ticket(number: 7_u32);
  let number = redeem(ticket: move ticket);
  return number;
}
```

被拒：同一张票交了两次。

```whitefoot reject OWN-17
nocopy struct Ticket {
  number: u32;
}

fn redeem(ticket: Ticket) -> result: u32 pure {
  return ticket.number;
}

fn twice(ticket: Ticket) -> result: u32 pure {
  let first = redeem(ticket: move ticket);
  let second = redeem(ticket: move ticket);
  return second;
}
```

## 分支汇合处，两边对一个名字的死活要一致

一个名字在某一点上是死是活，不能看走的是哪条路。一边移走了，另一边也要移走（或者两边都不动，汇合以后再移）。

能过：另一边用 `release` 把它交掉。

```whitefoot
fn measure(cell: Slots<u8, 4>) -> size: u64 pure {
  let n = cell.len;
  return n;
}

fn either(cell: Slots<u8, 4>, flag: u64) -> result: u64 pure {
  let taken = 7_u64;
  if flag == 1_u64 {
    set taken = measure(cell: move cell);
  } else {
    release::<Slots<u8, 4>>(value: move cell);
  }
  return taken;
}
```

被拒：只有一边移走。

```whitefoot reject LIV-1
fn measure(cell: Slots<u8, 4>) -> size: u64 pure {
  let n = cell.len;
  return n;
}

fn either(cell: Slots<u8, 4>, flag: u64) -> result: u64 pure {
  let taken = 7_u64;
  if flag == 1_u64 {
    set taken = measure(cell: move cell);
  }
  return taken;
}
```

## 循环里移走外面的值，回到循环头以前要放回去

循环体是普通的块，下一轮开始时外面的名字得和这一轮开始时一样活着。循环体里就算紧跟着 `break`，也照这条判。

能过：移走以后用 `set` 放回新值。

```whitefoot
fn measure(cell: Slots<u8, 4>) -> size: u64 pure {
  let n = cell.len;
  return n;
}

fn demo() -> out: u8 pure {
  let start = array_filled::<u8, 4>(value: 0_u8);
  let c = slots_from_array::<u8, 4>(values: start);
  for (i in 0_u64..2_u64) {
    let taken = measure(cell: move c);
    let values = array_filled::<u8, 4>(value: 0_u8);
    set c = slots_from_array::<u8, 4>(values: values);
  }
  return 0_u8;
}
```

被拒：移走了没放回，第二轮开始时 `c` 是死的。

```whitefoot reject OWN-11
fn measure(cell: Slots<u8, 4>) -> size: u64 pure {
  let n = cell.len;
  return n;
}

fn demo() -> out: u8 pure {
  let start = array_filled::<u8, 4>(value: 0_u8);
  let c = slots_from_array::<u8, 4>(values: start);
  for (i in 0_u64..2_u64) {
    let taken = measure(cell: move c);
  }
  return 0_u8;
}
```

## 不能丢的值，每条路上都要交出去

声明了 `nodrop` 的值只有两条出路：整个 `move` 给别人，或者整个拆开。用 `let` 拆开 struct，用 `match move` 拆开 enum。拆的时候 `..` 盖不住不能丢的字段。

能过：

```whitefoot
nodrop struct Lease {
  slot: u8;
}

fn demo() -> out: u8 pure {
  let lease = Lease(slot: 3_u8);
  let Lease(slot: slot) = move lease;
  return slot;
}
```

被拒：到 `return` 时 `lease` 还活着。

```whitefoot reject PROV-6
nodrop struct Lease {
  slot: u8;
}

fn demo() -> out: u8 pure {
  let lease = Lease(slot: 3_u8);
  return 0_u8;
}
```

## 不能从声明了 `nodrop` 的值里单独移出字段

单独移出字段会结束整个所有者，如果包住它的任何一层声明了 `nodrop`，就要先整体拆开那一层，已知分支的 enum 也一样。仍可直接读可复制的字段，也可从普通包装里移出唯一不能丢的字段。

能过：整体拆开 `guard`，取出 `value`。

```whitefoot
nodrop struct Guard {
  value: Box<u64>;
}

fn demo() -> out: u8 pure {
  let page = box_new::<u64>(value: 1_u64);
  let guard = Guard(value: move page);
  let Guard(value: taken) = move guard;
  return 0_u8;
}
```

被拒：`move guard.value` 越过了 `Guard` 自己的 `nodrop` 声明。

```whitefoot reject PROV-7
nodrop struct Guard {
  value: Box<u64>;
}

fn demo() -> out: u8 pure {
  let page = box_new::<u64>(value: 1_u64);
  let guard = Guard(value: move page);
  let taken = move guard.value;
  return 0_u8;
}
```

没有哪一层声明 `nodrop` 时，已知分支的 enum 可以直接移出一个载荷。整个变量随之失效，同一分支里其他能丢的载荷和空出来的 Box 外壳自动释放；剩下的载荷不能丢时，要用 `match move` 整体拆开。

能过：移出 `cell` 的载荷，`cell` 从此失效。

```whitefoot
fn take(cell: Option<Box<u64>>) -> result: u64 pure {
  match &cell {
    Some(..) => {
      let taken = move cell.Some.value;
      return taken.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}
```

## 盖掉旧值：能丢的自动释放，不能丢的不许盖

`set` 盖掉一个还活着的值时，旧值能丢就由编译器释放；旧值不能丢就被拒，先把旧值交出去再 `set`。

能过：

```whitefoot
nocopy struct Cell {
  value: i32;
}

fn demo() -> out: u8 pure {
  let left = Cell(value: 1_i32);
  let right = Cell(value: 2_i32);
  set left = move right;
  return 0_u8;
}
```

被拒：`first` 里的旧 `Token` 不能丢。

```whitefoot reject WIN-4
nodrop struct Token {
  value: u64;
}

fn demo() -> out: u8 pure {
  let first = Token(value: 1_u64);
  let second = Token(value: 2_u64);
  set first = move second;
  let Token(value: v) = move first;
  return 0_u8;
}
```

## 不能从槽里把元素移走

数组和窗口的槽不留洞。要拿走元素，用移动边界的窗口操作（`take_back`、`remove_at`），或者用 `swap` 和另一个位置互换。

能过：`swap` 换出来，两个名字都还活着。

```whitefoot
fn demo() -> out: u8 pure {
  let a = box_new::<u64>(value: 1_u64);
  let b = box_new::<u64>(value: 2_u64);
  swap(first: &a, second: &b);
  return 0_u8;
}
```

被拒：`move r[0_u64]`。

```whitefoot reject WIN-3
fn demo() -> out: u8 pure {
  let r = slots_new::<Box<u64>, 2>();
  let cell = box_new::<u64>(value: 4_u64);
  place_back(window: &r, value: move cell);
  let taken = move r[0_u64];
  return 0_u8;
}
```

## `swap` 交换不能复制的值

可复制的值可以先读取，再分别写回。

能过：

```whitefoot
fn exchange() -> result: unit pure {
  let a = box_new::<u64>(value: 1_u64);
  let b = box_new::<u64>(value: 2_u64);
  swap(first: &a, second: &b);
  return unit;
}
```

被拒：改为交换两个盒子里面能复制的整数。

```whitefoot reject OP-11
fn exchange() -> result: unit pure {
  let a = box_new::<u64>(value: 1_u64);
  let b = box_new::<u64>(value: 2_u64);
  swap(first: &a.inner, second: &b.inner);
  return unit;
}
```

## 就地更新的调用不能替换目标所在的外层值

如果被调用的函数会替换整个对象，先计算结果，再对新对象的字段赋值。

能过：

```whitefoot
struct Counter {
  value: u64;
}

fn recomputed(current: u64, holder: &Box<Counter>) -> result: u64 writes(holder) {
  set holder^.inner = Counter(value: 0_u64);
  return current;
}

fn update(cell: &Box<Counter>) -> result: unit writes(cell) {
  let old = cell^.inner.value;
  let value = recomputed(current: old, holder: cell);
  set cell^.inner.value = value;
  return unit;
}
```

被拒：把调用直接放到就地更新里，而它会重写目标的外层。

```whitefoot reject OP-12
struct Counter {
  value: u64;
}

fn recomputed(current: u64, holder: &Box<Counter>) -> result: u64 writes(holder) {
  set holder^.inner = Counter(value: 0_u64);
  return current;
}

fn update(cell: &Box<Counter>) -> result: unit writes(cell) {
  set cell^.inner.value = recomputed(current: cell^.inner.value, holder: cell);
  return unit;
}
```

## 复制运行时长度的数组要逐个复制元素

另建盒子再填。原盒里的数组不能整体取出。

能过：

```whitefoot
fn copy_all(b: &Box<Array<u8>>) -> r: Box<Array<u8>> reads(b) {
  let n = b^.inner.len;
  let c = box_array_filled::<u8>(count: n, value: 0_u8);
  for (i in 0_u64..n) {
    set c.inner[i] = b^.inner[i];
  }
  return move c;
}
```

被拒：把数组当作能复制的值。

```whitefoot reject OWN-16
fn copy_all(b: &Box<Array<u8>>) -> r: Box<Array<u8>> reads(b) {
  let n = b^.inner.len;
  let c = box_array_filled::<u8>(count: n, value: 0_u8);
  set c.inner = b^.inner;
  return move c;
}
```

## 交换不要求先证明元素的不变式

`swap` 直接对调两个位置。交还容器时仍要满足元素的不变式。

能过：

```whitefoot
struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

fn turn<T>(part: &Slots<T, 4>, left: u64, right: u64) -> result: unit writes(part) contract {
  requires left < part^.len;
  requires right < part^.len;
} {
  swap(first: &part^[left], second: &part^[right]);
  return unit;
}

fn use_it(w: &Slots<Sealed, 4>, left: u64, right: u64) -> result: unit writes(w) contract {
  requires left < w^.len;
  requires right < w^.len;
} {
  turn::<Sealed>(part: w, left: left, right: right);
  return unit;
}
```

被拒：交换前仍要证明下标在界内。

```whitefoot reject OP-4
struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

fn turn<T>(part: &Slots<T, 4>, left: u64, right: u64) -> result: unit writes(part) contract {
  requires right < part^.len;
} {
  swap(first: &part^[left], second: &part^[right]);
  return unit;
}

fn use_it(w: &Slots<Sealed, 4>, left: u64, right: u64) -> result: unit writes(w) contract {
  requires left < w^.len;
  requires right < w^.len;
} {
  turn::<Sealed>(part: w, left: left, right: right);
  return unit;
}
```

## 装箱后仍能证明内容满足不变式

装箱、冻结、填满数组以及数组与窗口之间的转换，保留放入的值。

能过：

```whitefoot
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn pack(x: Id) -> r: Box<Id> pure {
  let b = box_new::<Id>(value: x);
  let n = b.inner.n;
  return move b;
}
```

被拒：把字段改到界外再交出盒子。

```whitefoot reject REL-6
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn pack(x: Id) -> r: Box<Id> pure {
  let b = box_new::<Id>(value: x);
  set b.inner.n = 4_u8;
  return move b;
}
```

## 区间带来的不变式也算调用处的读

即使函数体没读元素，另一个参数也不能写要交接的元素。

能过：

```whitefoot
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn touch(part: &[Id], other: &Id) -> r: unit writes(other) {
  set other^.n = 1_u8;
  return unit;
}

fn send(a: &Array<Id, 3>) -> r: unit writes(a) {
  touch(part: &a^[0_u64..2_u64], other: &a^[2_u64]);
  return unit;
}
```

被拒：第二个实参落在第一个里面。

```whitefoot reject EFF-5
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn touch(part: &[Id], other: &Id) -> r: unit writes(other) {
  set other^.n = 1_u8;
  return unit;
}

fn send(a: &Array<Id, 3>) -> r: unit writes(a) {
  touch(part: &a^[0_u64..2_u64], other: &a^[1_u64]);
  return unit;
}
```

## 删元素后要重新取引用

`take_back` 和 `remove_at` 都会使原引用失效，哪怕原下标仍有值。

能过：

```whitefoot
fn first(w: &Slots<u8, 3>) -> r: u8 writes(w) contract {
  requires 2_u64 <= w^.len;
} {
  let p = &w^[0_u64];
  set w^[1_u64] = 0_u8;
  return p^;
}
```

被拒：取走末项后用旧引用。

```whitefoot reject REF-2
fn first(w: &Slots<u8, 3>) -> r: u8 writes(w) contract {
  requires 2_u64 <= w^.len;
} {
  let p = &w^[0_u64];
  let last = take_back(window: w);
  return p^;
}
```

被拒：移除第二项后用旧引用。

```whitefoot reject REF-2
fn first(w: &Slots<u8, 3>) -> r: u8 writes(w) contract {
  requires 2_u64 <= w^.len;
} {
  let p = &w^[0_u64];
  let last = remove_at(window: w, index: 1_u64);
  return p^;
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

## 接受了也要看

- 静默（慢、占栈）：释放要走遍整个值。链表、树这样自己套自己的类型，释放的深度跟着值走，把遍历改成循环也不会让释放变浅。用 `whitefootc --stack-ledger` 看释放链。
- 静默（读数偏大）：`return` 的表达式先算，函数里的值后释放。在返回表达式里读堆用量，读到的是释放以前的数。

## 怎样选

- 要改一个不能复制的值里的一部分：能就地 `set` 字段就 `set`；要整个换掉用 `swap`；只有确实要换所有者时才 `move` 出去再拆。
- 一个值要活得比一次借用长、又不想搬来搬去：把它放进窗口，传下标，不传值（见第 6 章）。
- 资源要保证关掉：把类型声明成 `nodrop`，忘了关的程序过不了编译；不要靠约定。
