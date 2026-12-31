# 9. 契约

## 条件要写出 `Bool` 持有的变体

`requires` 是调用者要证明的关系，`ensures` 是函数交回时要证明的关系。用 `is True` 或 `is False` 把布尔值写成关系。

能过：

```whitefoot
fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag is True;
} {
  return unit;
}
```

被拒：只写了布尔值。

```whitefoot reject REL-5
fn guarded(flag: Bool) -> result: unit pure contract {
  requires flag;
} {
  return unit;
}
```

## `entry` 只能在后置条件中读取调用入口的值

`entry` 在后置条件中读取已写引用参数所指位置的旧值。函数体可以在写入前先读一次。

能过：

```whitefoot
fn update(buf: &Array<u64, 4>) -> result: u64 writes(buf) contract {
  ensures result == entry(buf^[0_u64]);
} {
  let first = buf^[0_u64];
  set buf^[0_u64] = 1_u64;
  return first;
}
```

被拒：在函数体里写了 `entry`。

```whitefoot reject REL-5
fn update(buf: &Array<u64, 4>) -> result: u64 writes(buf) contract {
  ensures result == entry(buf^[0_u64]);
} {
  let first = entry(buf^[0_u64]);
  set buf^[0_u64] = 1_u64;
  return first;
}
```

## 前置条件直接读入口的参数

`requires` 里的普通参数读取已经发生在入口。

能过：

```whitefoot
fn update(cell: &Array<u64, 1>) -> result: unit writes(cell) contract {
  requires forall preserved(k in 0_u64..cell^.len): cell^[k] == 0_u64;
} {
  set cell^[0_u64] = 9_u64;
  return unit;
}
```

被拒：又在区间端点上写了 `entry`。

```whitefoot reject REL-5
fn update(cell: &Array<u64, 1>) -> result: unit writes(cell) contract {
  requires forall preserved(k in 0_u64..entry(cell)^.len): cell^[k] == 0_u64;
} {
  set cell^[0_u64] = 9_u64;
  return unit;
}
```

## 构造的常量要满足类型不变式

结构体声明的不变式约束交到别处的值，常量也要在构造时证明它。

能过：

```whitefoot
struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}

const it: Below<u8> = Below<u8>(value: 1_u8, v: 9_u64);
```

被拒：只把字段改成了超出不变式的值。

```whitefoot reject REL-6
struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}

const it: Below<u8> = Below<u8>(value: 1_u8, v: 99_u64);
```

## 类型携带的不变式路径有上限

不变式的路径数最多是通向它的不同步骤数的 16 倍。步骤指字段、载荷或下标，按类型实例分别计。

能过：

```whitefoot
struct Leaf {
  value: u64;
  invariant small(x): x.value <= 9_u64;
}

struct Triple<T> {
  a: T;
  b: T;
  c: T;
}

fn keep(t: &Triple<Triple<Triple<Triple<Leaf>>>>) -> result: unit pure {
  return unit;
}
```

被拒：5 层有 243 条路径，超过 16×15=240（4 层 81 条，上限 192）。

```whitefoot reject INV-2
struct Leaf {
  value: u64;
  invariant small(x): x.value <= 9_u64;
}

struct Triple<T> {
  a: T;
  b: T;
  c: T;
}

fn keep(t: &Triple<Triple<Triple<Triple<Triple<Leaf>>>>>) -> result: unit pure {
  return unit;
}
```

## 发布给调用者的后置条件要能同时成立

调用者同时取得这些保证，所以它们不能矛盾。

能过：

```whitefoot
fn measure(taken: Slots<u8, 4>) -> measured: u64 pure contract {
  ensures measured <= taken.len;
  ensures taken.len >= measured;
} {
  return 0_u64;
}
```

被拒：第二条保证与第一条矛盾。

```whitefoot reject CALL-6
fn measure(taken: Slots<u8, 4>) -> measured: u64 pure contract {
  ensures measured <= taken.len;
  ensures taken.len < measured;
} {
  return 0_u64;
}
```

## 契约可起别名，不能执行赋值

`define` 给关系或值起一个只在契约中用的名字。

能过：

```whitefoot
fn mutable_clause(x: i32) -> result: i32 pure contract {
  define candidate = x;
  define permitted = candidate == x;
  requires permitted;
} {
  return x;
}
```

被拒：在契约里加了赋值语句。

```whitefoot reject REL-1
fn mutable_clause(x: i32) -> result: i32 pure contract {
  define candidate = x;
  set candidate = candidate +wrap 1_i32;
  define permitted = candidate == x;
  requires permitted;
} {
  return x;
}
```

## 接受了也要看

用行为测试核对契约没写出的结果。

## 怎样选

只约束一个结构体的字段关系时写类型不变式。牵涉调用者另给的值时，写进函数契约。
