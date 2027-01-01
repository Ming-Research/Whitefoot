# 14. 宿主和标准库

宿主（程序跑在其上的操作系统）给程序的东西，都是标准库模块里声明的普通类型和普通函数，和别的值同一套规则：没关的句柄不能丢（见第 5 章），会等的调用要写 `waits`（见第 12 章），调用的前提要证明出来（见第 9 章）。这一章只写判定的事实属于宿主或标准库的边界，和类型管不住、要自己当心的用法。函数的签名不抄在这里，读 `lib/std/**/module.wfm`。

入口 `main` 接一个 `Inputs`：参数、标准输入输出、句柄工厂、钟、停止信号、当前目录的读半和写半、可选的宿主路径权限，都是它的字段。拆开它，用到的取出来，目录的两半亲手关掉（为什么必须关，见第 5 章“不能丢的值，每条路上都要交出去”）。

```whitefoot
fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  return std::process::exit_status(code: 0_u8);
}
```

## `exit_now` 不替你关资源

`exit_now` 立刻结束整个程序，不跑任何收尾。所以持有的不能丢的句柄，要在它之前自己关掉，不然和普通的 `return` 一样被拒。

能过：先关监听器，再退出。

```whitefoot
fn quit(factory: &std::io::HandleFactory, stops: &std::process::StopSignals, exit: &std::process::ProcessExit) -> result: unit reads(stops), writes(factory), writes(exit) waits {
  match std::process::stop_listen(factory: factory, stops: stops) {
    Ok(value: listener) => {
      std::process::close_stop_listener(factory: factory, listener: move listener);
      let failed = std::process::exit_status(code: 1_u8);
      std::process::exit_now(exit: exit, status: move failed);
      return unit;
    }
    Err(error: problem) => {
      return unit;
    }
  }
}
```

被拒：没关就退出，监听器还活着。

```whitefoot reject PROV-6
fn quit(factory: &std::io::HandleFactory, stops: &std::process::StopSignals, exit: &std::process::ProcessExit) -> result: unit reads(stops), writes(factory), writes(exit) waits {
  match std::process::stop_listen(factory: factory, stops: stops) {
    Ok(value: listener) => {
      let failed = std::process::exit_status(code: 1_u8);
      std::process::exit_now(exit: exit, status: move failed);
      return unit;
    }
    Err(error: problem) => {
      return unit;
    }
  }
}
```

## 读半和写半是两种类型，要写就得拿写半

目录的读半 `DirectoryRead` 和写半 `DirectoryWrite` 不能互相代替，只拿到读半的函数写不了它下面的文件。钟、内存表、句柄工厂也各是自己的类型，传错就是类型不符。

能过：追加写拿写半。

```whitefoot
fn append_log(factory: &std::io::HandleFactory, root: &std::fs::DirectoryWrite, name: &[u8]) -> result: Result<std::fs::WriteFile, std::io::IoError> reads(root), reads(name), writes(factory) waits {
  return std::fs::open_append(factory: factory, root: root, name: name, start: 0_u64, end: name^.len);
}
```

被拒：只给了读半。

```whitefoot reject TYPE-5
fn append_log(factory: &std::io::HandleFactory, root: &std::fs::DirectoryRead, name: &[u8]) -> result: Result<std::fs::WriteFile, std::io::IoError> reads(root), reads(name), writes(factory) waits {
  return std::fs::open_append(factory: factory, root: root, name: name, start: 0_u64, end: name^.len);
}
```

## 时刻只能从钟读出来，读钟要写钟

`Instant` 是不透明的，没有构造器，只能从读钟、或在已有的时刻上加时长得到。读钟本身会写那只钟，保证同一只钟上后读的不早于先读的，所以效果行要写 `writes`。

能过：

```whitefoot
fn stamp(clock: &std::time::Clock) -> result: std::time::Instant writes(clock) {
  return std::time::now(clock: clock);
}
```

被拒：效果行只写了 `reads`。

```whitefoot reject EFF-2
fn stamp(clock: &std::time::Clock) -> result: std::time::Instant reads(clock) {
  return std::time::now(clock: clock);
}
```

被拒：自己造一个时刻。

```whitefoot reject TYPE-2
fn stamp(clock: &std::time::Clock) -> result: std::time::Instant writes(clock) {
  let seen = std::time::now(clock: clock);
  return std::time::Instant(ticks: 0_u64);
}
```

## 守卫不能读会自己变的宿主值

钟、内存表、句柄工厂由宿主改，程序的写唤不醒等它们的守卫。宿主函数里只有 `std::time::instant_reached` 和 `std::time::nanoseconds_from` 是 `repeatable`；别的值先在语句外取。

能过：守卫读共享状态本身。

```whitefoot
fn wait_heap(state: Shared<Bool>, meter: std::process::MemoryMeter) -> result: unit pure waits {
  atomic g = &state when g^ {
    set g^ = False();
  }
  return unit;
}
```

被拒：守卫通过 `over` 读内存表。`over` 声明了 `repeatable` 也会被拒。

```whitefoot reject SHARE-2
fn over(meter: &std::process::MemoryMeter, limit: u64) -> result: Bool reads(meter) {
  let own = std::process::meter_share(meter: meter);
  let kept = std::process::heap_in_use(meter: &own);
  return kept > limit;
}

fn wait_heap(state: Shared<Bool>, meter: std::process::MemoryMeter) -> result: unit pure waits {
  atomic g = &state when over(meter: &meter, limit: 1048576_u64) {
    set g^ = False();
  }
  return unit;
}
```

## 守卫可以同时等数据和取消，但普通的共享对象只能点名一个

要等一个期限，就让另一个上下文到点触发取消源，守卫读取消状态的 `fired`。一个 `atomic` 最多点名一个普通的共享对象，旁边可以再点名几个取消状态，它们只能读，点了名的都要用到。

`cancel_source` 建立的状态初始为假，读到真就能确定它已触发，并看见首次触发前完成的共享更新。初始就为真的对象没有这项保证，它可能由入口传入，或用[取回并改过的值](12-concurrency.md)新建。

能过：等到有活，或者被取消。

```whitefoot
fn wait_work(ready: Shared<Bool>, watch: std::time::CancelWatch) -> result: unit pure waits {
  let stop = std::time::cancel_state(watch: &watch);
  atomic work = &ready, state = &stop when bor(work^, state^.fired) {
    set work^ = False();
  }
  return unit;
}
```

被拒：第二个也是普通的共享对象。

```whitefoot reject SHARE-2
fn wait_work(ready: Shared<Bool>, stop: Shared<Bool>) -> result: unit pure waits {
  atomic work = &ready, state = &stop when bor(work^, state^) {
    set work^ = False();
  }
  return unit;
}
```

被拒：把第二个普通对象换成只读句柄，仍有两个普通对象。

```whitefoot reject SHARE-2
fn wait_work(ready: Shared<Bool>, stop: SharedRead<Bool>) -> result: unit pure waits {
  atomic work = &ready, state = &stop when bor(work^, state^) {
    set work^ = False();
  }
  return unit;
}
```

## 按宿主路径开文件，要的是 `HostPaths`，不是它的 `Option`

`Inputs` 的 `host_paths` 是 `Option<HostPaths>`：有文件系统的宿主给 `Some`，别的宿主给 `None`。`open_host_*` 要的是拿出来的那个 `HostPaths`，先 `match` 再传。

能过：

```whitefoot
fn open_it(factory: &std::io::HandleFactory, paths: &std::fs::HostPaths, base: &std::fs::DirectoryRead, path: &std::text::HostString) -> result: Result<std::fs::ReadFile, std::io::IoError> reads(paths), reads(base), reads(path), writes(factory) waits {
  return std::fs::open_host_read(factory: factory, paths: paths, base: base, path: path);
}
```

被拒：把 `Option` 直接传进去。

```whitefoot reject TYPE-5
fn open_it(factory: &std::io::HandleFactory, paths: &Option<std::fs::HostPaths>, base: &std::fs::DirectoryRead, path: &std::text::HostString) -> result: Result<std::fs::ReadFile, std::io::IoError> reads(paths), reads(base), reads(path), writes(factory) waits {
  return std::fs::open_host_read(factory: factory, paths: paths, base: base, path: path);
}
```

## 触发取消只读取消源这个参数

`cancel_fire` 改变的是共享状态。两个只读源参数可以传同一个源。

能过：

```whitefoot
fn stop_all(source: &std::time::CancelSource) -> result: unit reads(source) waits {
  std::time::cancel_fire(source: source);
  return unit;
}
```

被拒：把源本身写进了写效果。

```whitefoot reject EFF-2
fn stop_all(source: &std::time::CancelSource) -> result: unit writes(source) waits {
  std::time::cancel_fire(source: source);
  return unit;
}
```

## 取消状态只能读出字段，点名的状态必须用到

读出 `Bool` 可以带出块。第二个普通对象即使只给读权限也不能加进来。

能过：

```whitefoot
fn check(ready: Shared<Bool>, stop: SharedRead<std::time::CancelState>) -> r: Bool pure waits {
  let done = False();
  atomic work = &ready, state = &stop {
    set done = state^.fired;
    set work^ = False();
  }
  return done;
}
```

被拒：把整个状态复制出来。

```whitefoot reject OWN-16
fn check(ready: Shared<Bool>, stop: SharedRead<std::time::CancelState>) -> r: Bool pure waits {
  let done = False();
  atomic work = &ready, state = &stop {
    let c = state^;
    set work^ = False();
  }
  return done;
}
```

被拒：没有使用第二个绑定。

```whitefoot reject SHARE-2
fn check(ready: Shared<Bool>, stop: SharedRead<std::time::CancelState>) -> r: Bool pure waits {
  let done = False();
  atomic work = &ready, state = &stop {
    set work^ = False();
  }
  return done;
}
```

被拒：直接改了取消标记。

```whitefoot reject SHARE-2
fn check(ready: Shared<Bool>, stop: SharedRead<std::time::CancelState>) -> r: Bool pure waits {
  let done = False();
  atomic work = &ready, state = &stop {
    set state^.fired = True();
    set work^ = False();
  }
  return done;
}
```

## 接受了也要看

- 静默（少传）：`write_once`、`read_next`、`send_once`、`receive_next`、`append_once`、`read_at` 一次只做一次宿主传输，返回的 `next` 只保证落在 `start` 和 `end` 之间，可以等于 `start`。实际传了 `next - start` 字节。要传满就自己循环，下一轮从 `next` 接着。读短时缓冲只有 `start` 到 `next` 是新数据，后面还是旧的。
- 静默（重试出错）：期限到或被取消，只表示这一次调用什么都没传。前几轮可能已经传出一段前缀，从头重试会重复。
- 静默（读不到结果）：关闭函数返回 `Result`，丢掉它编译器不拦，关闭失败就被当成成功。两个半都要关时，先把两个都关完再看结果；第一个失败就提前返回，第二个还没关，会被拒。
- 静默（以为拦住了）：触发取消源，不表示被取消的宿主调用已经返回、子上下文已经汇合、清理已经做完。文件系统函数没有期限和取消参数。
- 静默（路径出根）：只有 `open_host_*` 用宿主自己的方式查路径，会跟着链接走、会解析 `..`，可以走出给定的目录。`open_read` 一级一级往下查，`relative_path` 拒绝 `..`，遇到链接就失败；按名字开的函数要求名字是单独一个不是 `.` 或 `..` 的分量，否则运行时返回 `InvalidPath`。类型管不住这个，只能看返回值。
- 静默（顺序）：`directory_next` 按宿主枚举的顺序写记录，不含 `.` 和 `..`，规范不另给顺序。名字是字节，不是文本。
- 静默（以为落盘）：`sync_file` 和 `sync_directory` 只把东西交给宿主的持久化机制，宿主出故障后留下什么不在规范里。
- `local_offset_seconds` 可能返回 `None`。`TcpConnection` 是普通结构，收的半和发的半可以来自不同的连接，类型不检查。

## 怎样选

- 要传满一段：写一个循环的小函数，把它放在自己的模块里，别每处调用都重写；只要“尽力传”就直接用一次的版本。
- 要给一个请求定期限：算一次绝对的 `Instant`，每一轮重试都用它；每轮重新用 `instant_after` 算，总时间会越拖越长。期限是程序自己给的界，取消是另一个上下文的请求，两种都要时都传。
- 只需要读的函数，只给它 `DirectoryRead`：写半留在能写的那几个函数手里。
- 容器（`std::collections` 下的向量、双端队列、slab、哈希表、有序表、优先队列）：每个的 `module.wfm` 里，契约写明了前提和容量上限。哈希表不保证遍历顺序和稳定的下标；优先队列里相同优先级没有顺序承诺，位置也不是稳定的身份。选之前先读它。
