# 12. 并发

## 在证明里提到 `spawn` 的结果不会让调用提前汇合

只有执行代码决定在哪儿等被启动的调用结束（汇合），汇合完成后才能用它的结果和它对启动时实参的 `ensures`。连续的局部证明紧贴下一条执行语句，在这条语句入口的汇合完成后按顺序验证，写在块尾的则在块尾汇合后、释放局部值前验证。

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

被拒：多了一条 `let other`，证明跟着它验证，这时还没到 `let seen` 入口的汇合点。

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

## 守卫只能调用声明了 `repeatable` 的函数

守卫会被反复计算，算几次看不出来，所以它调用的函数必须保证：参数和读到的数据不变，结果就不变。这个保证写在签名里，放在效果行后面。只读数据但没写 `repeatable` 的函数也被拒；参数的类型里有没有钟或 `DecisionCell`，不影响判定。

能过：

```whitefoot
fn enough(count: &u64, goal: u64) -> result: Bool reads(count) repeatable {
  return count^ >= goal;
}

fn take(state: Shared<u64>) -> result: unit pure waits {
  atomic count = &state when enough(count: count, goal: 3_u64) {
    set count^ = 0_u64;
  }
  return unit;
}
```

被拒：`enough` 没有声明。

```whitefoot reject SHARE-2
fn enough(count: &u64, goal: u64) -> result: Bool reads(count) {
  return count^ >= goal;
}

fn take(state: Shared<u64>) -> result: unit pure waits {
  atomic count = &state when enough(count: count, goal: 3_u64) {
    set count^ = 0_u64;
  }
  return unit;
}
```

## `repeatable` 函数里不能分配、释放，也不能问宿主

函数体里每个调用都要是 `repeatable` 函数。它可以算局部变量、读写已有的数据，也可以递归；不能分配或释放堆上的存储，不能建立或结束共享对象的句柄，不能写并发表的整个条目，不能调用宿主函数，也不能碰 `DecisionCell`。`waits` 和 `repeatable` 只能写一个。

能过：读已有的盒子。

```whitefoot
fn is_empty(buffer: &Box<Slots<u8>>) -> result: Bool reads(buffer) repeatable {
  return buffer^.inner.len == 0_u64;
}
```

被拒：自己分配一个。

```whitefoot reject REP-1
fn is_empty() -> result: Bool pure repeatable {
  let buffer = box_slots_new::<u8>(capacity: 8_u64);
  return buffer.inner.len == 0_u64;
}
```

## 接口要求 `repeatable`，绑定的函数就要声明它

反过来可以：接口没有要求，绑定的函数声明了也行，但守卫不能通过这样的接口成员调用。

能过：

```whitefoot
interface Check {
  fn ready(count: &u64) -> result: Bool reads(count) repeatable;
}

fn positive(count: &u64) -> result: Bool reads(count) repeatable {
  return count^ > 0_u64;
}

binding Positive : Check {
  ready = positive;
}
```

被拒：`positive` 没有声明。

```whitefoot reject FN-4
interface Check {
  fn ready(count: &u64) -> result: Bool reads(count) repeatable;
}

fn positive(count: &u64) -> result: Bool reads(count) {
  return count^ > 0_u64;
}

binding Positive : Check {
  ready = positive;
}
```
