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

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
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

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

## 等待调用要写在声明为 `waits` 的函数里

`waits` 写在效果行后面。调用等待函数的函数也要写。

能过：

```whitefoot
fn reset(state: Shared<u8>) -> result: unit pure waits {
  atomic value = &state {
    set value^ = 0_u8;
  }
  return unit;
}

fn start(state: Shared<u8>) -> result: unit pure waits {
  reset(state: move state);
  return unit;
}
```

被拒：`start` 少写了 `waits`。

```whitefoot reject WAIT-1
fn reset(state: Shared<u8>) -> result: unit pure waits {
  atomic value = &state {
    set value^ = 0_u8;
  }
  return unit;
}

fn start(state: Shared<u8>) -> result: unit pure {
  reset(state: move state);
  return unit;
}
```

## `spawn` 的绑定不用解构式

普通等待调用可用解构取出多个结果。被启动的调用用一个名字等到汇合后取值，或作为独立语句启动。

能过：

```whitefoot
fn halves(total: Shared<u8>) -> (low: u8, high: u8) pure waits {
  let seen = 0_u8;
  atomic value = &total {
    set seen = value^;
  }
  return seen, seen +wrap 1_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let total = shared_new::<u8>(value: 3_u8);
  let (low, high) = halves(total: move total);
  let sum = low +wrap high;
  return std::process::exit_status(code: sum);
}
```

被拒：在解构式里用了 `spawn`。

```whitefoot reject WAIT-3
fn halves(total: Shared<u8>) -> (low: u8, high: u8) pure waits {
  let seen = 0_u8;
  atomic value = &total {
    set seen = value^;
  }
  return seen, seen +wrap 1_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let total = shared_new::<u8>(value: 3_u8);
  let (low, high) = spawn halves(total: move total);
  let sum = low +wrap high;
  return std::process::exit_status(code: sum);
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

## 接受了也要看

- 最后一个句柄结束才回收对象。可丢弃的状态能持有自身的句柄，或与其他对象的句柄成环。环未断开，环内对象就一直占用存储。
- 守卫可能一直等。确认其他上下文会让守卫成立，并检查它们是否也在等待。

## 怎样选

多个上下文只需读取同一份数据时，用 `Frozen`。需要把条件判断和共享状态修改连在一起时，用带守卫的 `atomic`。
