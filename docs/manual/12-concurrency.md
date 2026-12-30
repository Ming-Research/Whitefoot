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

## 通过共享句柄能读取消状态，不能直接写它

在声明模块外，即使只点名一个 `Shared<CancelState>`，也只能读它的状态。以前能通过的直接赋值现在会被拒绝。换个名字、替换整个状态、交换、移走或让函数代写也一样。要触发取消，在 `atomic` 外对取消源调用 `std::time::cancel_fire`。

能过：通过共享句柄读取公开字段 `fired`。

```whitefoot
fn main(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    let seen = s^.fired;
  }
  return unit;
}
```

被拒：把读取改成给同一字段赋值。

```whitefoot reject SHARE-2
fn main(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    set s^.fired = True();
  }
  return unit;
}
```

## 关闭共享句柄要移交它，只有最后一个句柄能取回状态

`shared_close` 消耗一个 `Shared<T>`。还有别的句柄时返回 `None`，正在访问对象的 `atomic` 也算一个句柄。关闭最后一个句柄时返回 `Some`，里面的值归调用者，对象的共享期已经结束。

能过：假如入口收到的是唯一的句柄，下面先分出一个句柄，关掉它得到 `None`，再关闭原来的句柄，取回取消状态。关闭本身不会触发取消。

```whitefoot
alias CancelState = std::time::CancelState;

fn main(h: Shared<CancelState>) -> (a: Option<CancelState>, b: Option<CancelState>) pure waits {
  let other = shared_share::<CancelState>(shared: &h);
  let first = shared_close::<CancelState>(shared: move other);
  let second = shared_close::<CancelState>(shared: move h);
  return move first, move second;
}
```

被拒：第二次关闭时少了 `move`，共享句柄不能复制。

```whitefoot reject OWN-16
alias CancelState = std::time::CancelState;

fn main(h: Shared<CancelState>) -> (a: Option<CancelState>, b: Option<CancelState>) pure waits {
  let other = shared_share::<CancelState>(shared: &h);
  let first = shared_close::<CancelState>(shared: move other);
  let second = shared_close::<CancelState>(shared: h);
  return move first, move second;
}
```
