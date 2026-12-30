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

`waits` 写在效果行后面。调用一个等待函数的函数可以等待，也要在自己的签名上写出。

能过：

```whitefoot
fn close_it(factory: &std::io::HandleFactory, directory: std::fs::DirectoryRead) -> result: unit writes(factory) waits {
  std::fs::close_directory(factory: factory, directory: move directory);
  return unit;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: factory, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &factory, directory: move cwd_write);
  close_it(factory: &factory, directory: move cwd);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：调用者的签名少写了 `waits`。

```whitefoot reject WAIT-1
fn close_it(factory: &std::io::HandleFactory, directory: std::fs::DirectoryRead) -> result: unit writes(factory) waits {
  std::fs::close_directory(factory: factory, directory: move directory);
  return unit;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure {
  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: factory, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &factory, directory: move cwd_write);
  close_it(factory: &factory, directory: move cwd);
  return std::process::exit_status(code: 0_u8);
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

## 接受了也要看

- 共享对象在最后一个句柄结束时才回收。如果对象持有自己的句柄，或几个对象通过句柄互相持有，环内的对象会一直占用存储，直到程序主动断开环。状态可以丢弃时，编译器允许这样的结构。
- 守卫可能一直等。确认其他上下文会让守卫成立，并检查它们是否也在等待。

## 怎样选

多个上下文只需读取同一份数据时，用 `Frozen`。需要把条件判断和共享状态修改连在一起时，用带守卫的 `atomic`。
