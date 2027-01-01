# 4. 存储

存储形状有五种，各带自己的只读度量（measure）：

- `Array`：槽永远是满的，只有 `len`（槽数）。
- `Slots`：前缀窗口，前 `len` 个槽有值，度量是 `len` 和 `cap`。
- `Ring`：环形窗口，度量是 `len`、`cap` 和 `head`（起点，至多等于容量，容量为零时也为零）。
- `Segments`：一整块元素按段计数，外层 `len` 是段数，每一段有自己的 `len`。
- `Paged`：元素按页存放的窗口，度量是 `len` 和 `cap`。

前三种可内联（`Slots<u8, 4>`）或在堆上运行时定容量（`Slots<u8>`）。`Segments` 和 `Paged` 只有堆上形式。

`Box<T>` 不是形状：它是装单个值的堆单元，没有度量，内容是字段 `inner`。运行时容量的形式、`Segments` 和 `Paged` 只能住在 `Box` 里。

## 数组的槽永远是满的，窗口操作用不到它

`Array` 没有“已填”和“空闲”之分，所以没有 `place_back`、`clear` 这类移动边界的操作；写一个元素用 `set`。

能过：`clear` 清的是窗口。

```whitefoot
fn show() -> result: unit pure {
  let a = array_filled::<u8, 4>(value: 0_u8);
  set a[1_u64] = 7_u8;
  let w = slots_new::<u8, 4>();
  place_back(window: &w, value: a[1_u64]);
  clear(window: &w);
  return unit;
}
```

被拒：`clear` 清数组。

```whitefoot reject OP-10
fn show() -> result: unit pure {
  let a = array_filled::<u8, 4>(value: 0_u8);
  set a[1_u64] = 7_u8;
  let w = slots_new::<u8, 4>();
  place_back(window: &w, value: a[1_u64]);
  clear(window: &a);
  return unit;
}
```

## 窗口的下标要小于 `len`，不是 `cap`

`cap` 以内、`len` 以外的槽里什么也没有，读它被拒。

能过：

```whitefoot
fn show() -> result: unit pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 11_u64);
  let seen = r[0_u64];
  return unit;
}
```

被拒：`r[2]` 在 `cap` 以内，却不在 `len` 以内。

```whitefoot reject OP-4
fn show() -> result: unit pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 11_u64);
  let seen = r[2_u64];
  return unit;
}
```

直接在区间后写下标时，用的是这段区间的长度，见[区间端点和相对下标](06-references.md#区间端点和相对下标)。

## 参数传进来的下标，要先证明它小于长度

函数拿到的下标没有来历，编译器不替你猜。在函数头写 `requires`，调用者就要在调用处证明它；也可以在函数里用 `if` 先比较。

能过：

```whitefoot
fn get(b: &[i32], i: u64) -> result: i32 reads(b) contract {
  requires i < b^.len;
} {
  return b^[i];
}
```

被拒：没有 `requires`，`i < b^.len` 没有来历。

```whitefoot reject OP-4
fn get(b: &[i32], i: u64) -> result: i32 reads(b) {
  return b^[i];
}
```

无符号整数若证明了 `1 <= d` 和 `n < 4*d`，`q = n / d` 可索引长度为 4 的数组。用 `k = q / 2_u64` 索引长度为 2 的数组时，第一轮证 `k <= 1`，其前提让第二轮证 `q <= 3`。每条事实两轮合计最多取 256 个不同实例。再除一次若需第三轮，要另给中间界。

## 计数循环的上界不能超过长度

计数循环的变量取遍区间里每个值，每个值都要是合法下标。循环体永远走不到下一次迭代时也一样：变量不会因此被当成第一个值，只对第一个值证得出的下标会被拒。改法是要求 `count` 不超过长度，或者用 `if k < data^.len` 围住读取。

能过：

```whitefoot
fn scan(data: Array<u8, 8>) -> result: u8 pure {
  let total = 0_u8;
  for (i in 0_u64..8_u64) {
    let byte = data[i];
    set total = total +wrap byte;
  }
  return total;
}
```

被拒：区间到 9，数组只有 8 个槽。

```whitefoot reject OP-4
fn scan(data: Array<u8, 8>) -> result: u8 pure {
  let total = 0_u8;
  for (i in 0_u64..9_u64) {
    let byte = data[i];
    set total = total +wrap byte;
  }
  return total;
}
```

能过：循环体停在死循环里，`count` 不超过长度。

```whitefoot
fn first(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires count <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    loop @spin {
      let idle = v;
    }
  }
  return 0_u64;
}
```

被拒：只知道至少有一个元素，`k` 却可以是区间里任何一个值。

```whitefoot reject OP-4
fn first(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    loop @spin {
      let idle = v;
    }
  }
  return 0_u64;
}
```

## 往窗口放元素以前，要证明有空槽

`place_back` 要求 `len < cap`，`take_back` 要求 `len > 0`。编译器从前面的 `place_back` 数出长度，数不出来就要你自己证明。

能过：两个槽，放两个。

```whitefoot
fn show() -> result: unit pure {
  let r = slots_new::<u64, 2>();
  place_back(window: &r, value: 1_u64);
  place_back(window: &r, value: 2_u64);
  return unit;
}
```

被拒：放第三个时已经满了。

```whitefoot reject REL-6
fn show() -> result: unit pure {
  let r = slots_new::<u64, 2>();
  place_back(window: &r, value: 1_u64);
  place_back(window: &r, value: 2_u64);
  place_back(window: &r, value: 3_u64);
  return unit;
}
```

## 窗口操作只给几种指定的形状

十一个窗口操作各有自己的形状：`place_back`、`take_back`、`clear` 给 `Slots`、`Ring` 和 `Paged`；`insert_at`、`remove_at`、`append`、`split_off` 只给 `Slots` 和 `Ring`；`place_front`、`take_front` 只给 `Ring`；`grow` 只给 `Box<Slots<T>>`，`grow_paged` 只给 `Box<Paged<T>>`。

能过：`Paged` 末尾放一个。

```whitefoot
fn show() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 2_u64);
  place_back(window: &p.inner, value: 1_u64);
  return unit;
}
```

被拒：`Paged` 不能在中间插入。

```whitefoot reject OP-10
fn show() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 2_u64);
  insert_at(window: &p.inner, index: 0_u64, value: 1_u64);
  return unit;
}
```

## 运行时容量的形式只住在 `Box` 里

`Slots<T>`、`Segments<T>`、`Paged<T>` 这样没有写容量的形式，只能是 `Box` 的内容：用 `heap.inner` 读写它，不能当参数类型，也不能把 `inner` 整个移出来。

能过：

```whitefoot
fn show() -> result: unit pure {
  let heap = box_slots_new::<u8>(capacity: 4_u64);
  place_back(window: &heap.inner, value: 9_u8);
  let first = heap.inner[0_u64];
  return unit;
}
```

被拒：把内容移出 `Box`。

```whitefoot reject TYPE-9
fn show() -> result: unit pure {
  let heap = box_slots_new::<u8>(capacity: 4_u64);
  place_back(window: &heap.inner, value: 9_u8);
  let n = move heap.inner;
  return unit;
}
```

被拒：参数的类型写成裸的 `Segments`，要写 `&Box<Segments<u64>>`。

```whitefoot reject TYPE-9
fn count(segments: Segments<u64>) -> result: u64 pure {
  return 0_u64;
}
```

## `grow` 的新容量不能比旧的小

`grow` 搬动整块元素，只给 `Box` 里的 `Slots`，新容量要不小于旧容量。

能过：

```whitefoot
fn show() -> result: unit pure {
  let heap = box_slots_new::<u8>(capacity: 4_u64);
  grow(cell: &heap, capacity: 8_u64);
  place_back(window: &heap.inner, value: 1_u8);
  return unit;
}
```

被拒：新容量 2 比旧容量 4 小。

```whitefoot reject REL-6
fn show() -> result: unit pure {
  let heap = box_slots_new::<u8>(capacity: 4_u64);
  grow(cell: &heap, capacity: 2_u64);
  place_back(window: &heap.inner, value: 1_u8);
  return unit;
}
```

## `Segments` 的外层 `len` 是段数，段里的下标要用这一段自己的 `len`

`values^.inner.len` 数的是段，`values^.inner[item].len` 数的才是这一段的元素。

能过：

```whitefoot
fn element(values: &Box<Segments<u64>>, item: u64, slot: u64) -> result: u64 reads(values) {
  if item < values^.inner.len {
    if slot < values^.inner[item].len {
      let value = values^.inner[item][slot];
      return value;
    }
  }
  return 0_u64;
}
```

被拒：拿段数去界定段里的下标。

```whitefoot reject OP-4
fn element(values: &Box<Segments<u64>>, item: u64, slot: u64) -> result: u64 reads(values) {
  if item < values^.inner.len {
    if slot < values^.inner.len {
      let value = values^.inner[item][slot];
      return value;
    }
  }
  return 0_u64;
}
```

## 存储变了以后，指进它的引用要重新取

增长、`take_back`、`remove_at`、`clear` 和 `Ring` 的队头操作都会让指进窗口的引用失效；在末尾 `place_back` 不会。要用，就在变了以后再取。

能过：增长以后再取。

```whitefoot
fn show() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 1_u64);
  place_back(window: &p.inner, value: 3_u64);
  grow_paged(cell: &p, capacity: 1_u64);
  let selected = &p.inner[0_u64];
  let seen = selected^;
  return unit;
}
```

被拒：增长以前取的引用，增长以后再读。

```whitefoot reject REF-2
fn show() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 1_u64);
  place_back(window: &p.inner, value: 3_u64);
  let selected = &p.inner[0_u64];
  grow_paged(cell: &p, capacity: 1_u64);
  let seen = selected^;
  return unit;
}
```

## 元素不能丢的窗口，先取光再 `free_empty`

装着 `nodrop` 元素的窗口自己也不能丢。要先把元素一个个取出来、各自交掉，证明长度是零，再用 `free_empty` 收掉整个窗口。

能过：

```whitefoot
nodrop struct Token {
  value: u64;
}

fn show() -> result: unit pure {
  let b = box_slots_new::<Token>(capacity: 2_u64);
  let t = Token(value: 1_u64);
  place_back(window: &b.inner, value: move t);
  let back = take_back(window: &b.inner);
  let Token(value: v) = move back;
  free_empty(window: move b);
  return unit;
}
```

被拒：窗口里还有一个，长度没有证明是零。

```whitefoot reject REL-6
nodrop struct Token {
  value: u64;
}

fn show() -> result: unit pure {
  let b = box_slots_new::<Token>(capacity: 2_u64);
  let t = Token(value: 1_u64);
  place_back(window: &b.inner, value: move t);
  free_empty(window: move b);
  return unit;
}
```

## 声明了 `no_heap` 就不能分配堆

程序第一行写 `program no_heap;`，就只能用内联形式；`Box`、运行时容量的形式和所有分配堆的操作都被拒。

能过：

```whitefoot
program no_heap;

fn main() -> status: std::process::ExitStatus pure {
  let w = slots_new::<u8, 4>();
  place_back(window: &w, value: 1_u8);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：`box_new` 分配堆。

```whitefoot reject PROG-5
program no_heap;

fn main() -> status: std::process::ExitStatus pure {
  let w = slots_new::<u8, 4>();
  place_back(window: &w, value: 1_u8);
  let b = box_new::<u64>(value: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
```

## `free_empty` 只用于窗口

空的 `Slots` 或 `Ring` 可以用 `free_empty` 交出去。

能过：

```whitefoot
nocopy struct Frame {
  count: u64;
}

fn discard() -> result: unit pure {
  let frame = slots_new::<u64, 4>();
  free_empty(window: move frame);
  return unit;
}
```

被拒：实参换成了普通结构体。

```whitefoot reject OP-14
nocopy struct Frame {
  count: u64;
}

fn discard() -> result: unit pure {
  let frame = Frame(count: 4_u64);
  free_empty(window: move frame);
  return unit;
}
```

## 窗口的下一格用窗口操作填入

`next` 用来描述效果行中的访问范围。用 `place_back` 填入下一格。

能过：

```whitefoot
fn fill() -> result: unit pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 5_u64);
  return unit;
}
```

被拒：把效果行里的部分当作赋值目标。

```whitefoot reject TYPE-10
fn fill() -> result: unit pure {
  let r = slots_new::<u64, 4>();
  set r.next = 5_u64;
  return unit;
}
```

## 字段存拥有的存储，不能存 `Run`

`Run` 是区间引用所指的形状。结构体可以拥有装分页存储的 `Box`。

能过：

```whitefoot
struct Stored {
  run: Box<Paged<u64>>;
}
```

被拒：把字段改成了运行时区间引用所指的形状。

```whitefoot reject TYPE-8
struct Stored {
  run: Run<u64>;
}
```

## 引用记录的长度能读，不能取引用

直接读取 `len` 得到长度值。

能过：

```whitefoot
fn length_of(bytes: &[u8]) -> result: u64 reads(bytes.len) {
  return bytes^.len;
}
```

被拒：先对长度取引用再读。

```whitefoot reject MSR-1
fn length_of(bytes: &[u8]) -> result: u64 reads(bytes.len) {
  let n = &bytes^.len;
  return n^;
}
```

## 运行时长度的数组不能满足复制界

即使只传引用，类型实参仍须满足界。

能过：

```whitefoot
fn look<T>(a: &T) -> r: unit pure {
  return unit;
}

fn test(b: &Box<Array<u8>>) -> r: unit pure {
  look::<Array<u8>>(a: &b^.inner);
  return unit;
}
```

被拒：要求数组能整体复制。

```whitefoot reject FN-2
fn look<T: copy>(a: &T) -> r: unit pure {
  return unit;
}

fn test(b: &Box<Array<u8>>) -> r: unit pure {
  look::<Array<u8>>(a: &b^.inner);
  return unit;
}
```

## 非空才有第零页

页数不超过长度。要读后续页，先查页数；装了 512 个元素也未必有两页。

能过：

```whitefoot
fn probe() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 512_u64);
  for (
    i in 0_u64..512_u64,
    invariant filled: p.inner.len == i
  ) {
    place_back(window: &p.inner, value: i);
  }
  let first = &p.inner.pages[0_u64];
  return unit;
}
```

被拒：不能由元素个数推算页边界。

```whitefoot reject OP-4
fn probe() -> result: unit pure {
  let p = box_paged_new::<u64>(capacity: 512_u64);
  for (
    i in 0_u64..512_u64,
    invariant filled: p.inner.len == i
  ) {
    place_back(window: &p.inner, value: i);
  }
  let first = &p.inner.pages[1_u64];
  return unit;
}
```

## 带不变式的分页元素按区间交接

`&Run<T>` 对应原位置。用页号取一页，无法从原下标推出页内元素的不变式。

能过：

```whitefoot
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn need(p: &Run<Id>) -> r: unit pure {
  return unit;
}

fn send(a: &Paged<Id>) -> r: unit reads(a.len) contract {
  requires 0_u64 < a^.len;
} {
  let n = a^.len;
  need(p: &a^[0_u64..1_u64]);
  return unit;
}
```

被拒：改传一页。

```whitefoot reject REL-6
struct Id {
  n: u8;
  invariant low(v): v.n < 4_u8;
}

fn need(p: &[Id]) -> r: unit pure {
  return unit;
}

fn send(a: &Paged<Id>) -> r: unit reads(a.len) contract {
  requires 0_u64 < a^.len;
} {
  let n = a^.len;
  need(p: &a^.pages[0_u64]);
  return unit;
}
```

## 接受了也要看

- 静默（占栈）：固定容量的窗口把整个容量内联在栈帧或所有者里，`Slots<u8, 65536>` 就占 64 KiB；接受不证明栈够用，用 `whitefootc --stack-ledger` 看。
- 下标仍在界内，元素却可能因 `take_back`、`remove_at`、`insert_at` 换过。用代际数识别过期句柄。
- 静默（慢）：`insert_at` 和 `remove_at` 每次都搬动后面所有已填的槽，在中间反复做是平方级。

## 怎样选

- 长度不变用 `Array`；长度会变、有上限用 `Slots`；两头进出用 `Ring`；每一项的输出长度先数出来再填，用 `Segments`，一整块、不为每项各分配一次。
- 批量数据按字段各放一个窗口，用同一个下标，不要放一个装着整条记录的窗口，除非每次访问都要用到整条记录。
- `Slots` 和 `Paged`：`Slots` 增长时已填的元素整体换一块（块在 1024 字节以上时可能原地扩，更小就复制），换来一段连续的 `&[T]`；`Paged` 增长时已满的页不动，但首页不到一整页时会被换掉并复制，合计最多一页减一个元素，换来的代价是只有 `place_back`、`take_back`、`clear`，跨页的一段只能是 `&Run<T>`，选出的单页才是 `&[T]`。两种增长以后引用都要重新取。
- 下标的界，写 `requires` 还是写 `if`：函数头的 `requires` 让每个调用者都证明一次，之后不用再比较；`if` 只在这一处有用。
- 要把元素拿出来：见《所有权》“不能从槽里把元素移走”。要 Vector、Deque、Slab 这类现成的容器，先看标准库（第 14 章）。
