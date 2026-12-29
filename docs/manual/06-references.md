# 6. 引用和区间

引用是一条路径的名字：从一个局部变量、参数或常量出发，经过字段、下标、区间或枚举载荷。它不是存储，也没有自己的地址，所以：

- 引用只当局部名字和调用实参用，不能返回，不能放进任何值。
- 引用不带“可写”“独占”之类的标记；能不能通过它写，看被调函数的效果行。
- 它指着的东西一被移走、释放，或路径的前缀被整个写掉，它就失效，再用被拒。要用就重新取。

`&x[lo..hi]` 取出一段连续元素的引用，类型写成 `&[T]`，叫区间。区间也是引用，上面几条都适用。

## 引用背后的值，要写 `^` 才读得到

`p^` 是引用指着的值，`p^.field`、`p^[i]`、`p^.len` 接着往下写。引用变量本身不会被当成值读。

能过：

```whitefoot
fn takes(value: i32) -> result: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = 1_i32;
  let p = &a;
  takes(value: p^);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：把引用本身当成值传。

```whitefoot reject TYPE-7
fn takes(value: i32) -> result: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = 1_i32;
  let p = &a;
  takes(value: p);
  return std::process::exit_status(code: 0_u8);
}
```

## 引用只是路径的名字，不能再对引用取引用

`let q = p;` 让 `q` 成为同一条路径的别名，`set p = &b;` 把 `p` 改指别处，`set p^ = v;` 才是往它指着的地方写值。引用不是存储，所以 `&p` 没有意义。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let a = 5_u64;
  let b = 6_u64;
  let p = &a;
  let q = p;
  set p = &b;
  set p^ = 7_u64;
  let seen = q^;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：对引用变量再取 `&`。

```whitefoot reject REF-1
fn main() -> status: std::process::ExitStatus pure {
  let a = 5_u64;
  let b = 6_u64;
  let p = &a;
  let q = &p;
  set p = &b;
  set p^ = 7_u64;
  let seen = q^;
  return std::process::exit_status(code: 0_u8);
}
```

## 区间的两端要证明 `lo <= hi <= 长度`

`&x[lo..hi]` 形成时，编译器要证出 `lo <= hi` 和 `hi <= x.len`。区间的 `len` 就是 `hi - lo`。两个方向各有一个被拒的例子。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  let view = &values[1_u64..4_u64];
  let n = view^.len;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：上端 5 超过长度 4。

```whitefoot reject REF-4
fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  let view = &values[1_u64..5_u64];
  let n = view^.len;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：两端倒过来。

```whitefoot reject REF-4
fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  let view = &values[3_u64..2_u64];
  let n = view^.len;
  return std::process::exit_status(code: 0_u8);
}
```

## 数组本身的引用不是区间，形参要 `&[T]` 就传区间

`&a` 是整个数组的引用；形参写成 `&[T]` 时，传 `&a[0_u64..n]`，端点是 `u64`。

能过：

```whitefoot
fn fill(bytes: &[u8]) -> result: unit writes(bytes) {
  let length = bytes^.len;
  for (i in 0_u64..length) {
    set bytes^[i] = 65_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let bytes = array_filled::<u8, 3>(value: 0_u8);
  fill(bytes: &bytes[0_u64..3_u64]);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：直接传 `&bytes`。

```whitefoot reject TYPE-5
fn fill(bytes: &[u8]) -> result: unit writes(bytes) {
  let length = bytes^.len;
  for (i in 0_u64..length) {
    set bytes^[i] = 65_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let bytes = array_filled::<u8, 3>(value: 0_u8);
  fill(bytes: &bytes);
  return std::process::exit_status(code: 0_u8);
}
```

## `Ring` 不能取区间

环形窗口回绕以后是两段，而区间只有一个 `len`。`Array` 和 `Slots` 可以。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 1_u64);
  place_back(window: &r, value: 2_u64);
  let part = &r[0_u64..2_u64];
  let n = part^.len;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：同样的写法落在 `Ring` 上。

```whitefoot reject REF-4
fn main() -> status: std::process::ExitStatus pure {
  let r = ring_new::<u64, 4>();
  place_back(window: &r, value: 1_u64);
  place_back(window: &r, value: 2_u64);
  let part = &r[0_u64..2_u64];
  let n = part^.len;
  return std::process::exit_status(code: 0_u8);
}
```

## 取枚举的载荷，要在选中那个变体的分支里

`cell^.Some.value` 只在编译器知道 `cell^` 当前是 `Some` 的地方可写，也就是 `match` 的 `Some` 分支里。

能过：

```whitefoot
fn first(cell: &Option<u64>) -> result: u64 reads(cell) {
  match &cell^ {
    None() => {
      return 0_u64;
    }
    Some(value: inner) => {
      let direct = cell^.Some.value;
      return direct;
    }
  }
}
```

被拒：在 `None` 分支里取 `Some` 的载荷。

```whitefoot reject REF-1
fn first(cell: &Option<u64>) -> result: u64 reads(cell) {
  match &cell^ {
    None() => {
      let direct = cell^.Some.value;
      return direct;
    }
    Some(value: inner) => {
      return 0_u64;
    }
  }
}
```

## 已经取到的载荷引用，出了分支还能用；枚举被换掉，或选出它的键集被写，才失效

“当前是哪个变体”只在分支里成立，可已经取到的载荷引用指着的位置没变，出了 `match` 照样有效。整个枚举（或包着它的所有者）被写掉，它才失效；枚举若是并发表里由键集（`KeySet`）选出的条目，写那个键集也让它失效。

能过：先读，再替换枚举。

```whitefoot
fn drain(cell: &Option<u64>) -> result: u64 writes(cell) {
  let fallback = 0_u64;
  let selected = &fallback;
  match cell^ {
    Some(value: payload) => {
      set selected = &payload^;
    }
    None() => {
    }
  }
  let seen = selected^;
  set cell^ = None<u64>();
  return seen;
}
```

被拒：先替换枚举，再读载荷引用。

```whitefoot reject REF-2
fn drain(cell: &Option<u64>) -> result: u64 writes(cell) {
  let fallback = 0_u64;
  let selected = &fallback;
  match cell^ {
    Some(value: payload) => {
      set selected = &payload^;
    }
    None() => {
    }
  }
  set cell^ = None<u64>();
  let seen = selected^;
  return seen;
}
```

## 写引用路径的前缀，引用失效；只写它指着的内容，不失效

引用指着 `a[1]`，整个 `a` 被写，路径的前缀变了，引用失效；写 `a[1]` 本身只是改内容，引用照旧。范围条款的端点、条件和结论，或 `use` 的步骤经失效的引用读内容，同样被拒。

键集不在路径上，但写它也让引用失效：从并发表按键集取的条目引用 `&m^[keys^]`，以及从中再取的任何引用，在 `keys` 被写、移走或释放后都不能用。要先写键集，再取引用。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u64, 4>(value: 0_u64);
  let p = &a[1_u64];
  set a[1_u64] = 8_u64;
  let seen = p^;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：整个 `a` 被换掉。

```whitefoot reject REF-2
fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u64, 4>(value: 0_u64);
  let p = &a[1_u64];
  set a = array_filled::<u64, 4>(value: 5_u64);
  let seen = p^;
  return std::process::exit_status(code: 0_u8);
}
```

同一个元素换一种写法，还是同一个元素：`Segments` 的 `s.all` 把各段的元素接成一段，经它取的 `&all^[0].value` 和 `s^[0][0]` 指着同一个元素时，写整个 `s^[0][0]` 也让它失效。编译器证明不了两者不同，就按可能相同处理。经同一个 `all` 可以对元素做窗口操作，如 `take_back(window: &all^[0])`。

从同一个 `s` 两次取 `let a = &s^.all;` 和 `let b = &s^.all;`，要分别证明下标在各自的长度内。证明后，`a^[0]` 和 `b^[1]` 可以交给同一个函数修改，写前者也不影响指向后者的引用。`a^[0]` 和 `b^[0]` 是同一个元素，不能同时交给两个会修改它的参数。用 `match` 确认了前者的变体，在该分支内也能经后者读这个变体的字段，替换元素后要重新匹配。

能过：先读，再换掉整个元素。

```whitefoot
struct Cell {
  value: u64;
}

fn probe(s: &Segments<Cell>) -> result: u64 writes(s) {
  if s^.len == 0_u64 {
    return 0_u64;
  }
  if s^[0_u64].len == 0_u64 {
    return 0_u64;
  }
  let all = &s^.all;
  if all^.len == 0_u64 {
    return 0_u64;
  }
  let kept = &all^[0_u64].value;
  let seen = kept^;
  set s^[0_u64][0_u64] = Cell(value: 5_u64);
  return seen;
}
```

被拒：先换掉整个元素，再读。

```whitefoot reject REF-2
struct Cell {
  value: u64;
}

fn probe(s: &Segments<Cell>) -> result: u64 writes(s) {
  if s^.len == 0_u64 {
    return 0_u64;
  }
  if s^[0_u64].len == 0_u64 {
    return 0_u64;
  }
  let all = &s^.all;
  if all^.len == 0_u64 {
    return 0_u64;
  }
  let kept = &all^[0_u64].value;
  set s^[0_u64][0_u64] = Cell(value: 5_u64);
  let seen = kept^;
  return seen;
}
```

## 并发表按键集取的条目，只有同一次取出来的才能靠下标分开

一个键集里的键互不相同，所以同一个 `&m^[keys^]` 下，下标不同就是不同的条目：换掉 `[1]`，从 `[0]` 取的载荷引用还能用。分两次取就不行：两个键集可能含同一个键，位置却不同，所以不管下标是多少，都算可能是同一个条目。同一个键集取两次，也按两次算。要同时用几个位置，就只取一次，再起别名。

能过：`other` 是 `entries` 的别名，是同一次取出来的。

```whitefoot
fn keep(m: &ConcurrentHashMap<Box<u64>>, keys: &KeySet) -> result: u64 reads(keys), writes(m) {
  let entries = &m^[keys^];
  let other = entries;
  if 1_u64 < entries^.len {
    match entries^[0_u64] {
      Some(value: kept) => {
        set other^[1_u64] = None<Box<u64>>();
        return kept^.inner;
      }
      None() => {
        return 0_u64;
      }
    }
  }
  return 0_u64;
}
```

被拒：`other` 是另取的一次。

```whitefoot reject REF-2
fn keep(m: &ConcurrentHashMap<Box<u64>>, keys: &KeySet) -> result: u64 reads(keys), writes(m) {
  let entries = &m^[keys^];
  let other = &m^[keys^];
  if 1_u64 < entries^.len {
    match entries^[0_u64] {
      Some(value: kept) => {
        set other^[1_u64] = None<Box<u64>>();
        return kept^.inner;
      }
      None() => {
        return 0_u64;
      }
    }
  }
  return 0_u64;
}
```

## 所有者移走以后，老引用不会跟着搬家

`let w = move v;` 之后，从 `v` 取的引用全部失效，不会改指 `w`；要用，从 `w` 重新取。

能过：移走以前读完。

```whitefoot
nocopy struct Owner {
  values: Array<u64, 4>;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 6_u64);
  let v = Owner(values: values);
  let p = &v.values[1_u64];
  let seen = p^;
  let w = move v;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：移走以后再读。

```whitefoot reject REF-2
nocopy struct Owner {
  values: Array<u64, 4>;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 6_u64);
  let v = Owner(values: values);
  let p = &v.values[1_u64];
  let w = move v;
  let seen = p^;
  return std::process::exit_status(code: 0_u8);
}
```

## 原地更新取走目标以后，后面的实参不能再用指向它的引用

`set w = f(move w, …);` 先取走 `w`，再求后面的实参。指向 `w` 或它里面的引用这时已经失效，在后面的实参里读它、传它、拿它当并发表的键（`m^[key]`），都被拒。在后面的实参里新写 `&w.…` 去指里面，也被拒；取走的是 `v[i]` 时，后面写 `&v[j]` 要能证明 `i != j`；`&names[0_u64..v[j].len]` 的下标和区间端点从 `v[j]` 里读值，也一样。更新完成后，指向 `w` 本身的引用又有效，读到新值；指进它里面的不再有效。

能过：更新以前先把值读出来。

```whitefoot
fn keep(old: Box<u64>, seen: u64) -> result: Box<u64> pure {
  return move old;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = box_new::<u64>(value: 6_u64);
  let r = &w.inner;
  let seen = r^;
  set w = keep(old: move w, seen: seen);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：在后面的实参里才读。

```whitefoot reject REF-2
fn keep(old: Box<u64>, seen: u64) -> result: Box<u64> pure {
  return move old;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = box_new::<u64>(value: 6_u64);
  let r = &w.inner;
  set w = keep(old: move w, seen: r^);
  return std::process::exit_status(code: 0_u8);
}
```

## 缩短窗口以后，指进窗口的元素引用和区间都失效

`take_back`、`remove_at`、`clear` 之后，原先指进这个窗口的所有元素引用和区间都不能用了，连仍然有值的槽也一样，要用就重新取。`place_back` 只往后追加，不影响它们。指向窗口本身的引用不受影响。

自己写的函数取出元素时，看它的 `ensures`：证明了调用后的长度仍大于引用的下标（区间则是不小于终点），引用就还能用，否则失效。窗口是直接指名的，还是经区间、页、段取得的，都一样；但实参和引用要经同一条路径指到窗口，如都经 `part^[0]` 或 `part^[i]`，而且取引用以后没有改写过下标变量 `i`。

能过：追加以后读老引用。

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 1_u64);
  let first = &r[0_u64];
  place_back(window: &r, value: 2_u64);
  let seen = first^;
  return std::process::exit_status(code: 0_u8);
}
```

被拒：`clear` 以后读。

```whitefoot reject REF-2
fn main() -> status: std::process::ExitStatus pure {
  let r = slots_new::<u64, 4>();
  place_back(window: &r, value: 1_u64);
  let first = &r[0_u64];
  clear(window: &r);
  let seen = first^;
  return std::process::exit_status(code: 0_u8);
}
```

## 引用不能返回，要返回值或下标，让调用方自己取引用

找东西的函数把找到的值（或下标，界写在 `contract` 里）交出去，调用方拿着下标自己写 `&x[i]`。

能过：

```whitefoot
fn head(values: &[u64]) -> result: u64 reads(values) contract {
  requires values^.len > 0_u64;
} {
  let first = values^[0_u64];
  return first;
}
```

被拒：返回引用。

```whitefoot reject REF-3
fn head(values: &[u64]) -> result: u64 reads(values) contract {
  requires values^.len > 0_u64;
} {
  return &values^[0_u64];
}
```

## 引用不能放进值里

结构的字段、数组和窗口的元素、`Box` 的内容、泛型的类型实参，都只装有自己的值，不装引用。需要存一个位置，就存下标。

能过：

```whitefoot
struct Marker<T: drop> {
}

fn make() -> result: unit pure {
  let marker = Marker<u8>();
  return unit;
}
```

被拒：类型实参是区间引用。

```whitefoot reject GRAM-3
struct Marker<T: drop> {
}

fn make() -> result: unit pure {
  let marker = Marker<&[u8]>();
  return unit;
}
```

## 接受了也要看

- 静默（逻辑错）：路径里的下标在形成引用时就算定了。之后改那个变量，引用不会跟着走：`let p = &a[i]; set i = 3_u64;` 以后 `p` 仍指原来的 `a[i]`。
- 静默（逻辑错）：区间的长度在形成时定下，窗口后来变长，它不变，也不会自动包含新追加的元素。
- 静默（逻辑错）：返回的下标即使元素被移走、槽被换了新值也仍在界内，它指的是现在占着那个位置的值，编译器不会报。

## 怎样选

- 要把“找到了哪里”交给调用方：返回下标，界写进 `ensures`，调用方自己取引用；不要想着返回引用。
- 要长期记住一个位置、元素又会被换掉：存下标，再配一个代际数，比对以后才用；不要存引用（存不进去）。
- 一个区间要同时读、另一个要写：两段是否分开由调用处的实参检查决定，见第 8 章。
