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

```whitefoot reject INV-1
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
