# 12. 并发

## 在证明里提到 `spawn` 的结果不会让调用提前汇合

绑定式 `spawn` 在同块的首条引用结果或可能离开该块的执行语句入口汇合，否则在块末释放前汇合。独立语句式在启动函数退出时汇合。汇合后才能用结果和启动时实参的 `ensures`。局部证明在下一条语句或块末的汇合后验证。

能过：

```whitefoot
fn worker() -> out: u8 pure waits contract {
  ensures out >= 3_u8;
} {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: pending >= 3_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
```

被拒：证明跟着 `let other` 验证，早于 `let seen` 入口的汇合。

```whitefoot reject REL-5
fn worker() -> out: u8 pure waits contract {
  ensures out >= 3_u8;
} {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: pending >= 3_u8;
  let other = 1_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
```

## 守卫成立后，块才能使用它证明的条件

`atomic` 的 `when` 条件为真才进入块。要取出首元素，就在守卫里证明窗口非空。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure waits {
  let empty = ring_new::<u64, 4>();
  let queue = shared_new::<Ring<u64, 4>>(value: move empty);
  let got = 0_u64;
  atomic items = &queue when items^.len > 0_u64 {
    set got = take_front(window: items);
  }
  let code = cvt.wrap::<u64, u8>(got);
  return std::process::exit_status(code: code);
}
```

被拒：省掉了守卫，取首元素时无法证明窗口非空。

```whitefoot reject REL-6
fn main() -> status: std::process::ExitStatus pure waits {
  let empty = ring_new::<u64, 4>();
  let queue = shared_new::<Ring<u64, 4>>(value: move empty);
  let got = 0_u64;
  atomic items = &queue {
    set got = take_front(window: items);
  }
  let code = cvt.wrap::<u64, u8>(got);
  return std::process::exit_status(code: code);
}
```

## 守卫只能调用 `repeatable` 函数

守卫会反复算，它调用的函数在参数和所读数据不变时，结果必须不变。`repeatable` 写在效果行后面，和 `waits` 只能写一个。这种函数只能调用同类函数，可以递归，可以读写已有的数据；不能分配或释放堆存储、动共享句柄、写并发表的整个条目，也不能碰 `DecisionCell`。

能过：

```whitefoot
fn some(count: &u64) -> result: Bool reads(count) repeatable {
  return count^ > 0_u64;
}

fn take(state: Shared<u64>) -> result: unit pure waits {
  atomic count = &state when some(count: count) {
    set count^ = 0_u64;
  }
  return unit;
}
```

被拒：`some` 没有声明。

```whitefoot reject SHARE-2
fn some(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

fn take(state: Shared<u64>) -> result: unit pure waits {
  atomic count = &state when some(count: count) {
    set count^ = 0_u64;
  }
  return unit;
}
```

被拒：`some` 自己分配。

```whitefoot reject REP-1
fn some() -> result: Bool pure repeatable {
  let buffer = box_slots_new::<u8>(capacity: 8_u64);
  return buffer.inner.len > 0_u64;
}
```

被拒：接口成员要求 `repeatable`，`some` 没有声明。函数形参也一样；没要求时也可以声明。

```whitefoot reject FN-4
interface Check {
  fn test() -> result: Bool pure repeatable;
}

fn some() -> result: Bool pure {
  return True();
}

binding Some : Check {
  test = some;
}
```

## 冻结对象的内容不能藏着可修改的共享状态

`Frozen` 的内容可以在多个上下文中直接只读访问。内容里的共享句柄会让其他上下文还能改它指向的状态，因此这种内容类型被拒。

能过：

```whitefoot
struct MutablePart {
  state: u8;
}

fn pass(part: Frozen<MutablePart>) -> result: Frozen<MutablePart> pure {
  return move part;
}
```

被拒：字段换成了可修改共享对象的句柄。

```whitefoot reject SHARE-1
struct MutablePart {
  state: Shared<u8>;
}

fn pass(part: Frozen<MutablePart>) -> result: Frozen<MutablePart> pure {
  return move part;
}
```

## 等待调用要写在声明为 `waits` 的函数里

`waits` 写在效果行后面。调用等待函数的函数也要写。

能过：

```whitefoot
fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn caller() -> out: u8 pure waits {
  return worker();
}
```

被拒：`caller` 少写了 `waits`。

```whitefoot reject WAIT-1
fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn caller() -> out: u8 pure {
  return worker();
}
```

## `spawn` 的绑定不用解构式

普通等待调用可用解构取出多个结果。被启动的调用用一个名字等到汇合后取值，或作为独立语句启动。

能过：

```whitefoot
fn halves() -> (low: u8, high: u8) pure waits {
  return 3_u8, 4_u8;
}

fn total() -> sum: u8 pure waits {
  let (low, high) = halves();
  return low +wrap high;
}
```

被拒：在解构式里用了 `spawn`。

```whitefoot reject WAIT-3
fn halves() -> (low: u8, high: u8) pure waits {
  return 3_u8, 4_u8;
}

fn total() -> sum: u8 pure waits {
  let (low, high) = spawn halves();
  return low +wrap high;
}
```

## `atomic` 点名共享对象，在块里按键找并发表的条目

并发表可以是共享字段。用字节区间取单键，按[引用](06-references.md)取多键。传给辅助函数时，核对它的[效果行](08-functions.md)和[契约](09-contracts.md)，用已有事实[证明](10-proof.md)调用条件。

能过：

```whitefoot
struct Store {
  values: ConcurrentHashMap<u8>;
}

fn put(store: Shared<Store>, key: &[u8]) -> result: unit reads(key) waits {
  atomic s = &store {
    set s^.values[key] = Some<u8>(value: 1_u8);
  }
  return unit;
}
```

被拒：把键写进了 `atomic` 的目标。

```whitefoot reject SHARE-2
struct Store {
  values: ConcurrentHashMap<u8>;
}

fn put(store: Shared<Store>, key: &[u8]) -> result: unit reads(key) waits {
  atomic s = &store[key] {
    set s^.values[key] = Some<u8>(value: 1_u8);
  }
  return unit;
}
```

## 通过共享句柄能读取消状态，不能直接写它

在声明模块外，用 `Shared<CancelState>` 也只能读状态。原先接受的直接赋值现在被拒，换名、整值替换、交换、移走或让函数代写也一样。要触发取消，在 `atomic` 外对取消源调用 `std::time::cancel_fire`。

能过：

```whitefoot
fn check_shared(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    let seen = s^.fired;
  }
  return unit;
}
```

被拒：把读取改成给同一字段赋值。

```whitefoot reject SHARE-2
fn check_shared(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    set s^.fired = True();
  }
  return unit;
}
```

## 关闭共享句柄要移交它，只有最后一个句柄能取回状态

`shared_close` 消耗句柄。还有别的句柄时返回 `None`，正在访问对象的 `atomic` 也算一个。关闭最后一个时返回 `Some`，里面的值归调用者。关闭取消状态不会触发取消。

能过：若入口收到唯一的句柄，两次关闭依次得到 `None` 和 `Some`。

```whitefoot
alias CancelState = std::time::CancelState;

fn check_shared(h: Shared<CancelState>) -> (a: Option<CancelState>, b: Option<CancelState>) pure waits {
  let other = shared_share::<CancelState>(shared: &h);
  let first = shared_close::<CancelState>(shared: move other);
  let second = shared_close::<CancelState>(shared: move h);
  return move first, move second;
}
```

被拒：第二次关闭时少了 `move`，共享句柄不能复制。

```whitefoot reject OWN-16
alias CancelState = std::time::CancelState;

fn check_shared(h: Shared<CancelState>) -> (a: Option<CancelState>, b: Option<CancelState>) pure waits {
  let other = shared_share::<CancelState>(shared: &h);
  let first = shared_close::<CancelState>(shared: move other);
  let second = shared_close::<CancelState>(shared: h);
  return move first, move second;
}
```

## 同一键再读，能用上次读出的事实

在一次 `atomic` 中把表交给下面的函数。键看字节内容，修改键外的字节，除数仍非零。这里靠字面位置分开，只靠推导或命名常量分开时不能沿用。跨两次 `atomic`，条目可能已变。

能过：

```whitefoot
fn f(m: &ConcurrentHashMap<u64>, b: &Array<u8, 2>) -> r: u64 reads(m), writes(b) {
  match m^[&b^[0_u64..1_u64]] {
    Some(value: first) => {
      if first^ == 2_u64 {
        set b^[1_u64] = 7_u8;
        match m^[&b^[0_u64..1_u64]] {
          Some(value: found) => {
            return 10_u64 / found^;
          }
          None() => {
          }
        }
      }
    }
    None() => {
    }
  }
  return 0_u64;
}
```

被拒：键的字节被写过，第二个除数可能为零。

```whitefoot reject OP-17
fn f(m: &ConcurrentHashMap<u64>, b: &Array<u8, 2>) -> r: u64 reads(m), writes(b) {
  match m^[&b^[0_u64..1_u64]] {
    Some(value: first) => {
      if first^ == 2_u64 {
        set b^[0_u64] = 7_u8;
        match m^[&b^[0_u64..1_u64]] {
          Some(value: found) => {
            return 10_u64 / found^;
          }
          None() => {
          }
        }
      }
    }
    None() => {
    }
  }
  return 0_u64;
}
```

## 写进条目的值也会让判断多余

按同一键读回条目时可以用写入的值。

能过：

```whitefoot
fn put(m: &ConcurrentHashMap<u64>, k: &[u8], n: u64) -> r: u8 reads(k), writes(m) {
  set m^[k] = Some<u64>(value: n);
  match m^[k] {
    Some(value: seen) => {
      if seen^ != 3_u64 {
        return 1_u8;
      }
    }
    None() => {
    }
  }
  return 0_u8;
}
```

被拒：已经知道写入的是 3。

```whitefoot reject OP-5
fn put(m: &ConcurrentHashMap<u64>, k: &[u8], n: u64) -> r: u8 reads(k), writes(m) {
  set m^[k] = Some<u64>(value: 3_u64);
  match m^[k] {
    Some(value: seen) => {
      if seen^ != 3_u64 {
        return 1_u8;
      }
    }
    None() => {
    }
  }
  return 0_u8;
}
```

## 必须关闭的状态不能含有自己的句柄

沿字段、载荷、元素、盒子和其他句柄的状态间接绕回来也不行。泛型既看声明也看实例。

能过：

```whitefoot
struct Ledger {
  count: u64;
}

struct Chain<U> {
  item: U;
  next: Option<Shared<Chain<U>>>;
}

fn keep(chain: Chain<Ledger>) -> result: Chain<Ledger> pure {
  return move chain;
}
```

被拒：这个实例要显式关闭，环会阻止最后一次关闭。

```whitefoot reject SHARE-1
nodrop struct Ledger {
  count: u64;
}

struct Chain<U> {
  item: U;
  next: Option<Shared<Chain<U>>>;
}

fn keep(chain: Chain<Ledger>) -> result: Chain<Ledger> pure {
  return move chain;
}
```

## 最后关闭取回的状态带有不变式

`Some` 交出完整状态，可直接用它的界。`None` 没有状态可读。

能过：

```whitefoot
struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn close_and_read(cell: Shared<Index>, table: &Array<u64, 16>) -> result: u64 reads(table) waits {
  match shared_close::<Index>(shared: move cell) {
    Some(value: index) => {
      let at = index.value;
      let got = table^[at];
      return got;
    }
    None() => {
      return 0_u64;
    }
  }
}
```

被拒：上界允许下标等于表长。

```whitefoot reject OP-4
struct Index {
  value: u64;
  invariant bounded(index): index.value <= 16_u64;
}

fn close_and_read(cell: Shared<Index>, table: &Array<u64, 16>) -> result: u64 reads(table) waits {
  match shared_close::<Index>(shared: move cell) {
    Some(value: index) => {
      let at = index.value;
      let got = table^[at];
      return got;
    }
    None() => {
      return 0_u64;
    }
  }
}
```

## 刚冻结时知道存入的值，收到冻结句柄时不能假定内部不变式

只读保证内容不变。交接 `Frozen<T>` 不交接 `T` 的不变式。

能过：

```whitefoot
struct Index {
  n: u64;
  invariant small(v): v.n < 4_u64;
}

fn look(it: &Index) -> r: unit pure {
  return unit;
}

fn probe(old: &Frozen<Index>, v: Index) -> r: unit reads(old) {
  let fresh = frozen_new::<Index>(value: v);
  let n = old^.inner.n;
  look(it: &fresh.inner);
  return unit;
}
```

被拒：只凭传入的句柄，无法证明调用所需的不变式。

```whitefoot reject REL-6
struct Index {
  n: u64;
  invariant small(v): v.n < 4_u64;
}

fn look(it: &Index) -> r: unit pure {
  return unit;
}

fn probe(old: &Frozen<Index>, v: Index) -> r: unit reads(old) {
  let fresh = frozen_new::<Index>(value: v);
  let n = old^.inner.n;
  look(it: &old^.inner);
  return unit;
}
```

## 守卫可以读表，不能扫描来收集键

`map_count` 可重复读取。`map_scan` 把键添进 `KeySet`，返回的游标为零才结束；`count` 是提示。`map_scan_within` 还限制保留的字节数。`map_clear` 清空全表。

能过：

```whitefoot
fn ready(t: &ConcurrentHashMap<u8>) -> r: Bool reads(t) repeatable {
  let n = map_count::<u8>(map: t);
  return n != 0_u64;
}

fn drain(t: Shared<ConcurrentHashMap<u8>>) -> r: unit pure waits {
  atomic m = &t when ready(t: m) {
    map_clear::<u8>(map: m);
  }
  return unit;
}
```

被拒：守卫调用的函数没声明可以重复求值。

```whitefoot reject SHARE-2
fn ready(t: &ConcurrentHashMap<u8>) -> r: Bool reads(t) {
  let n = map_count::<u8>(map: t);
  return n != 0_u64;
}

fn drain(t: Shared<ConcurrentHashMap<u8>>) -> r: unit pure waits {
  atomic m = &t when ready(t: m) {
    map_clear::<u8>(map: m);
  }
  return unit;
}
```

## 一次原子操作中才可以这样复用读出的界

两次都用同一个键。另一个键即使也有值，也不一定有同一个值。

能过：

```whitefoot
fn get(t: Shared<ConcurrentHashMap<u64>>, b: &Array<u8, 2>) -> r: u64 reads(b) waits {
  atomic m = &t {
    match m^[&b^[0_u64..1_u64]] {
      Some(value: first) => {
        if first^ == 2_u64 {
          match m^[&b^[0_u64..1_u64]] {
            Some(value: found) => {
              return 10_u64 / found^;
            }
            None() => {
            }
          }
        }
      }
      None() => {
      }
    }
  }
  return 0_u64;
}
```

被拒：第二次换了键。

```whitefoot reject OP-17
fn get(t: Shared<ConcurrentHashMap<u64>>, b: &Array<u8, 2>) -> r: u64 reads(b) waits {
  atomic m = &t {
    match m^[&b^[0_u64..1_u64]] {
      Some(value: first) => {
        if first^ == 2_u64 {
          match m^[&b^[1_u64..2_u64]] {
            Some(value: found) => {
              return 10_u64 / found^;
            }
            None() => {
            }
          }
        }
      }
      None() => {
      }
    }
  }
  return 0_u64;
}
```

## 扫描会写收集到的键

从游标零开始，下一步传回上一步的返回值。扫描时别让旧的条目引用跨过键集写入。

能过：

```whitefoot
fn scan(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> r: u64 reads(m), writes(keys) {
  return map_scan::<u8>(map: m, cursor: 0_u64, count: 4_u64, keys: keys);
}
```

被拒：只声明读键集。

```whitefoot reject EFF-2
fn scan(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> r: u64 reads(m), reads(keys) {
  return map_scan::<u8>(map: m, cursor: 0_u64, count: 4_u64, keys: keys);
}
```

## 接受了也要看

- 最后一个句柄结束才回收对象。可丢弃的状态能持有自身的句柄，或与其他对象的句柄成环。环未断开，环内对象就一直占用存储。
- 守卫可能一直等。确认其他上下文会让守卫成立，并检查它们是否也在等待。

## 怎样选

多个上下文只需读取同一份数据时，用 `Frozen`。需要把条件判断和共享状态修改连在一起时，用带守卫的 `atomic`。
