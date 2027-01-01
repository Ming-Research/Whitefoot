# 3. 类型和泛型

`struct` 把几个字段放在一起，`enum` 在几个变体里选一个。两者都是按名字区分的类型：字段一样的两个 struct 是两个类型。能不能复制、能不能丢由字段和声明决定，`move` 怎么写见第 5 章。

## 构造要按声明的顺序，把每个字段都带着名字写出来

字段不能少，不能多，不能换位置，名字不能拼错。

能过：

```whitefoot
struct Window {
  width: u64;
  height: u64;
}

fn tall() -> result: u64 pure {
  let w = Window(width: 3_u64, height: 2_u64);
  return w.height;
}
```

被拒：两个字段换了位置。

```whitefoot reject GRAM-8
struct Window {
  width: u64;
  height: u64;
}

fn tall() -> result: u64 pure {
  let w = Window(height: 2_u64, width: 3_u64);
  return w.height;
}
```

## 枚举的变体写 `枚举名::变体(...)`，没有载荷也要写括号

变体属于它的枚举，写在枚举名后面。变体声明里没有的字段，构造里也不能写。

能过：

```whitefoot
enum Light {
  Off();
  On(level: u8);
}

fn dim() -> result: Light pure {
  return Light::On(level: 3_u8);
}
```

被拒：`Off` 没有载荷，却写了字段。

```whitefoot reject GRAM-8
enum Light {
  Off();
  On(level: u8);
}

fn dim() -> result: Light pure {
  return Light::Off(level: 3_u8);
}
```

## 泛型类型的类型实参紧跟在类型名后面，不用 `::`

构造泛型类型时，实参直接写在名字后面。函数调用才用 `::<...>`，两种写法不能混。

能过：

```whitefoot
struct Pair<T> {
  left: T;
  right: T;
}

fn pair() -> result: Pair<u8> pure {
  return Pair<u8>(left: 1_u8, right: 2_u8);
}
```

被拒：构造里用了函数调用的 `::`。

```whitefoot reject TYPE-5
struct Pair<T> {
  left: T;
  right: T;
}

fn pair() -> result: Pair<u8> pure {
  return Pair::<u8>(left: 1_u8, right: 2_u8);
}
```

被拒：泛型类型的构造省了实参。

```whitefoot reject TYPE-5
struct Pair<T> {
  left: T;
  right: T;
}

fn pair() -> result: Pair<u8> pure {
  return Pair(left: 1_u8, right: 2_u8);
}
```

## 字段都能复制的类型才能复制，放进 `Box` 就不行

不写 `nocopy` 也一样：只要有一个字段不能复制，整个类型就不能复制，裸用两次要被拒。

能过：两个字段都是整数。

```whitefoot
struct Pair {
  left: u8;
  right: u8;
}

fn twice(p: Pair) -> result: u8 pure {
  let a = p;
  let b = p;
  return b.left;
}
```

被拒：其中一个字段是 `Box<u8>`。

```whitefoot reject OWN-16
struct Pair {
  left: u8;
  right: Box<u8>;
}

fn twice(p: Pair) -> result: u8 pure {
  let a = p;
  let b = p;
  return 0_u8;
}
```

## `==` 只给相等类型：字段都是整数的 struct 可以，带浮点字段或 `nocopy` 的不行

浮点本身不是相等类型，有浮点字段的 struct 也不是；声明了 `nocopy` 的类型也不是。

能过：

```whitefoot
struct Point {
  x: u32;
  y: u32;
}

fn same(a: Point, b: Point) -> result: Bool pure {
  return a == b;
}
```

被拒：多了一个浮点字段。

```whitefoot reject OP-7
struct Point {
  x: u32;
  y: f64;
}

fn same(a: Point, b: Point) -> result: Bool pure {
  return a == b;
}
```

被拒：声明了 `nocopy`。

```whitefoot reject OP-7
nocopy struct Point {
  x: u32;
  y: u32;
}

fn same(a: Point, b: Point) -> result: Bool pure {
  return a == b;
}
```

## `len` 这样的度量不能赋值，要用改它的窗口操作

窗口的 `len`、`cap` 是只读字段（`readonly`），在声明它的模块以外不能赋值，标准库的窗口更是处处不能。要改长度，放元素或取元素。

能过：

```whitefoot
fn demo() -> out: unit pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 1_u64);
  let n = r.len;
  return unit;
}
```

被拒：直接写 `len`。

```whitefoot reject TYPE-2
fn demo() -> out: unit pure {
  let r = slots_new::<u64, 4>();
  set r.len = 2_u64;
  let n = r.len;
  return unit;
}
```

## 调用泛型函数，类型实参要全部写出来，不多不少

没有推断：每个类型参数都在 `::<...>` 里写明。

能过：

```whitefoot
fn pick<T: drop>(value: T) -> result: T pure {
  return move value;
}

fn call() -> result: u8 pure {
  return pick::<u8>(value: 1_u8);
}
```

被拒：没写实参。

```whitefoot reject FN-2
fn pick<T: drop>(value: T) -> result: T pure {
  return move value;
}

fn call() -> result: u8 pure {
  return pick(value: 1_u8);
}
```

被拒：多写了一个。

```whitefoot reject FN-2
fn pick<T: drop>(value: T) -> result: T pure {
  return move value;
}

fn call() -> result: u8 pure {
  return pick::<u8, u8>(value: 1_u8);
}
```

## `T: copy` 的实参要能复制

`copy` 允许反复按值用。`Array<u8, 4>` 能复制，`Array<u8>` 即使经引用传入也不满足这个界，见[存储](04-storage.md)。

能过：

```whitefoot
fn twice<T: copy>(value: T) -> (first: T, second: T) pure {
  return value, value;
}

fn pair() -> result: u8 pure {
  let payload = 3_u8;
  let (a, b) = twice::<u8>(value: payload);
  return a;
}
```

被拒：实参是 `Box<u8>`。

```whitefoot reject FN-2
fn twice<T: copy>(value: T) -> (first: T, second: T) pure {
  return value, value;
}

fn pair() -> result: u8 pure {
  let payload = box_new::<u8>(value: 3_u8);
  let (a, b) = twice::<Box<u8>>(value: move payload);
  return 0_u8;
}
```

## `T: drop` 的实参要能丢，`nodrop` 的类型不行

没有界的参数什么本事都没有。`drop` 让函数体可以让值走到作用域尽头。

能过：`nocopy` 的类型能丢。

```whitefoot
nocopy struct Lease {
  slot: u8;
}

fn discard<T: drop>(value: T) -> result: unit pure {
  return unit;
}

fn end() -> result: unit pure {
  let lease = Lease(slot: 3_u8);
  return discard::<Lease>(value: move lease);
}
```

被拒：`Lease` 声明成 `nodrop`。

```whitefoot reject FN-2
nodrop struct Lease {
  slot: u8;
}

fn discard<T: drop>(value: T) -> result: unit pure {
  return unit;
}

fn end() -> result: unit pure {
  let lease = Lease(slot: 3_u8);
  return discard::<Lease>(value: move lease);
}
```

## `T: Eq` 的实参要是相等类型

`Eq` 让函数体能用 `==`，同时带来复制。浮点和带浮点字段的类型不是相等类型。

能过：

```whitefoot
struct Pair {
  x: u32;
  y: u32;
}

fn same<T: Eq>(left: T, right: T) -> result: Bool pure {
  return left == right;
}

fn check(a: Pair) -> result: Bool pure {
  return same::<Pair>(left: a, right: a);
}
```

被拒：`Pair` 里有浮点字段。

```whitefoot reject FN-2
struct Pair {
  x: u32;
  y: f64;
}

fn same<T: Eq>(left: T, right: T) -> result: Bool pure {
  return left == right;
}

fn check(a: Pair) -> result: Bool pure {
  return same::<Pair>(left: a, right: a);
}
```

## 泛型递归：每个实参要么原位转发，要么是不含参数的封闭项

递归只能原位转发或传不含调用者参数的类型，接口签名也算。不递归也有限制：到达同一声明的实参组数至多是沿途含调用者参数的不同泛型调用数的 16 倍。

能过：`i32` 是封闭项。

```whitefoot
fn poly<T: drop>(x: T) -> result: T pure {
  let y = poly::<i32>(x: 0_i32);
  return move x;
}
```

被拒：两个参数互换了位置。

```whitefoot reject FN-6
fn permute<A: drop, B: drop>() -> result: unit pure {
  return permute::<B, A>();
}
```

## 接口列出要提供的函数，`binding` 按声明顺序逐个选出实现

`binding` 对接口的每个函数写一条，顺序和接口一致，不少、不多。

能过：

```whitefoot
interface Pair {
  fn first() -> result: i32 pure;
  fn second() -> result: i32 pure;
}

binding Both : Pair {
  first = make_first;
  second = make_second;
}

fn make_first() -> result: i32 pure {
  return 1_i32;
}

fn make_second() -> result: i32 pure {
  return 2_i32;
}
```

被拒：两条换了顺序。

```whitefoot reject FN-3
interface Pair {
  fn first() -> result: i32 pure;
  fn second() -> result: i32 pure;
}

binding Both : Pair {
  second = make_second;
  first = make_first;
}

fn make_first() -> result: i32 pure {
  return 1_i32;
}

fn make_second() -> result: i32 pure {
  return 2_i32;
}
```

被拒：漏了一条。

```whitefoot reject FN-3
interface Pair {
  fn first() -> result: i32 pure;
  fn second() -> result: i32 pure;
}

binding Both : Pair {
  first = make_first;
}

fn make_first() -> result: i32 pure {
  return 1_i32;
}

fn make_second() -> result: i32 pure {
  return 2_i32;
}
```

## 泛型函数用接口，要在尖括号里写 `interface`，调用处传 `binding` 的名字

头里写 `<interface Source>` 才把接口带进来；没有 `interface`，`Source` 被当成一个新的类型参数，和同名的接口撞名。调用时传的是 `binding`，不是接口、不是别的函数。

能过：

```whitefoot
interface Source {
  fn value() -> result: u8 pure;
}

fn one() -> result: u8 pure {
  return 1_u8;
}

binding OneSource : Source {
  value = one;
}

fn read<interface Source>() -> result: u8 pure {
  return Source::value();
}

fn go() -> result: u8 pure {
  return read::<OneSource>();
}
```

被拒：头里漏了 `interface`。

```whitefoot reject TYPE-6
interface Source {
  fn value() -> result: u8 pure;
}

fn one() -> result: u8 pure {
  return 1_u8;
}

binding OneSource : Source {
  value = one;
}

fn read<Source>() -> result: u8 pure {
  return Source::value();
}

fn go() -> result: u8 pure {
  return read::<OneSource>();
}
```

## 常量表是只读的：能读元素、字段和长度，不能写，也不能 `move`

`const` 是整个程序一份的静态数据。

能过：

```whitefoot
const table: Array<u8, 4> =[10_u8, 20_u8, 30_u8, 40_u8];

fn third() -> result: u8 pure {
  return table[2_u64];
}
```

被拒：给常量赋值。

```whitefoot reject CONST-2
const answer: i32 = 1_i32;

fn change() -> result: unit pure {
  set answer = 2_i32;
  return unit;
}
```

被拒：`move` 一个常量。

```whitefoot reject OWN-1
const pattern: Array<u8, 5> = "abcde";

fn copied() -> result: Array<u8, 5> pure {
  let t = move pattern;
  return t;
}
```

## 整个读一个常量，类型要能复制

能复制的常量整个读出来是一份拷贝。`nocopy` 的 struct 常量只能读它的字段。

能过：

```whitefoot
struct Window {
  width: u64;
  height: u64;
}

const frame: Window = Window(width: 3_u64, height: 2_u64);

fn whole() -> result: u64 pure {
  let w = frame;
  return w.width;
}
```

被拒：`Window` 声明成 `nocopy`。

```whitefoot reject OWN-16
nocopy struct Window {
  width: u64;
  height: u64;
}

const frame: Window = Window(width: 3_u64, height: 2_u64);

fn whole() -> result: u64 pure {
  let w = frame;
  return w.width;
}
```

## 常量实参的类型要和参数的类型完全相同

`u8` 的常量参数转给 `u64` 的参数也不行，哪怕每个 `u8` 的值都放得进 `u64`。

能过：

```whitefoot
fn echo<const n: u64>() -> r: u64 pure {
  return n;
}

fn forward<const m: u64>() -> r: u64 pure {
  return echo::<m>();
}
```

被拒：`m` 是 `u8`。

```whitefoot reject CONST-1
fn echo<const n: u64>() -> r: u64 pure {
  return n;
}

fn forward<const m: u8>() -> r: u64 pure {
  return echo::<m>();
}
```

## `opaque` 要写在 `nodrop` 前面

两种修饰都需要时按这一顺序写。

能过：

```whitefoot
opaque nodrop struct Ticket {
  serial: u64;
}
```

被拒：把两个修饰词调换了。

```whitefoot reject GRAM-2
nodrop opaque struct Ticket {
  serial: u64;
}
```

## 返回类型要和交出的值相同

交出 `Box` 的内容时，要写出内容字段。

能过：

```whitefoot
fn read(holder: Box<i32>) -> result: i32 pure {
  return holder.inner;
}
```

被拒：函数声明返回整数，实际交出的是整个 `Box`。

```whitefoot reject FN-1
fn read(holder: Box<i32>) -> result: i32 pure {
  return move holder;
}
```

## 一个接口成员的名字要指向唯一的函数

同一作用域中，接口名和成员名应能一起指出唯一的成员。

能过：

```whitefoot
interface Reader<T: copy> {
  fn read(value: T) -> result: u64 pure;
}

fn select<interface Reader<A>>(first: A) -> result: u64 pure {
  return Reader::read(value: first);
}
```

被拒：又声明了一份同名接口参数，成员名因此有两个候选。

```whitefoot reject FN-5
interface Reader<T: copy> {
  fn read(value: T) -> result: u64 pure;
}

fn select<interface Reader<A>, interface Reader<B>>(first: A, second: B) -> result: u64 pure {
  return Reader::read(value: first);
}
```

## 递归字段要隔一层盒子或共享句柄

长度为零的数组也算直接包含。

能过：

```whitefoot
struct Node {
  next: Box<Node>;
}
```

被拒：字段直接包含自身。

```whitefoot reject TYPE-2
struct Node {
  next: Node;
}
```

被拒：元素又是自身。

```whitefoot reject TYPE-2
struct Node {
  next: Array<Node, 0>;
}
```

## 枚举常量的所有变体都要能放进常量

即使只构造一个变体，也检查其他变体的载荷。

能过：

```whitefoot
enum Item {
  Code(n: u8);
  Data(x: u8);
}

const item: Item = Item::Code(n: 3_u8);

fn get() -> r: u8 pure {
  match item {
    Code(n: v) => {
      return v;
    }
    Data(x: d) => {
      return 0_u8;
    }
  }
}
```

被拒：另一个变体带窗口。

```whitefoot reject CONST-2
enum Item {
  Code(n: u8);
  Data(x: Slots<u8, 2>);
}

const item: Item = Item::Code(n: 3_u8);

fn get() -> r: u8 pure {
  match item {
    Code(n: v) => {
      return v;
    }
    Data(x: d) => {
      return 0_u8;
    }
  }
}
```

## 长数组整体相等，不逐个给出元素相等

每个整数和变体标签各算一部分，所有变体的载荷都计入。数组超过 512 部分或实例不能确定部分数时，按整体算一部分。例如 `Array<Option<u8>, 257>` 有 257 个标签和 257 个整数，按整体比较。一次相等比较超过 4096 部分就超出推导上限。

能过：

```whitefoot
fn check(a: &Array<u8, 4097>, b: &Array<u8, 4097>) -> r: unit pure contract {
  requires a^ == b^;
} {
  invariant same: a^ == b^;
  return unit;
}
```

被拒：从整体相等推出首元素相等。

```whitefoot reject REL-6
fn check(a: &Array<u8, 4097>, b: &Array<u8, 4097>) -> r: unit pure contract {
  requires a^ == b^;
} {
  invariant same: a^[0_u64] == b^[0_u64];
  return unit;
}
```

## 构造常量也检查整个区间

有一个元素不满足就不行。不变式括号里的名字是值本身，直接写 `v.cells[k]`；写 `v^.cells[k]` 按 TYPE-7 被拒。

能过：

```whitefoot
struct Row {
  cells: Array<u8, 2>;
  invariant(v): forall low(k in 0_u64..2_u64): v.cells[k] < 4_u8;
}

const a: Row = Row(cells:[1_u8, 3_u8]);
```

被拒：第二个元素超界。

```whitefoot reject REL-6
struct Row {
  cells: Array<u8, 2>;
  invariant(v): forall low(k in 0_u64..2_u64): v.cells[k] < 4_u8;
}

const a: Row = Row(cells:[1_u8, 4_u8]);
```

## 接受了也要看

- 泛型按实参组合展开，组合多时检查构建时间和产物大小。
- 静默（逻辑错）：`binding` 不证明任何规律。哈希是否和相等一致、顺序是否传递，编译器都不管，要自己测。
- 静默（占栈）：能复制的大常量表，裸用一次就复制一份进栈帧；用 `&table` 或区间借用，用 `whitefootc --stack-ledger` 看。
- 静默（逻辑错）：选 `const` 不免去下标的证明，查表仍要证明下标小于长度。
- 静默（逻辑错）：`readonly` 只说字段不能被赋值，不说值不变；`len` 随窗口操作变，声明它的模块自己的操作也能改它。

## 怎样选

- 界取函数体用到的最小本事：函数体只 `move` 值就不写界，要丢写 `drop`，要重复用写 `copy`，要 `==` 写 `Eq`。界越大，能传的实参越少。
- 行为在编译期就定了：用 `interface` 和 `binding`，或者把函数当实参；要到运行时才选，用 `enum` 加 `match`（第 2 章）。
- 固定的查表、消息和记录：写成 `const`，不要启动时造一个数组再填。
- 要存一个值又不让它被复制：给类型声明 `nocopy`；要保证一定被亲手收尾：声明 `nodrop`（第 5 章）。
