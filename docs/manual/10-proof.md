# 10. 证明

## 区间事实的 `use` 按声明给出实参

局部不变式可用 `use` 把区间事实实例化到需要的下标。这个实例把取出的 `t` 限在第二张表的下标范围内。

能过：

```whitefoot
fn probe(targets: &Array<u64, 4>, table: &Array<u64, 4>, i: u64) -> result: unit reads(targets), reads(table) contract {
  requires i < 4_u64;
  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;
} {
  let t = targets^[i];
  invariant bounded: t < 4_u64 {
    use valid(i);
  }
  let v = table^[t];
  return unit;
}
```

被拒：事实只声明一个下标，步骤却给了两个。

```whitefoot reject PRF-2
fn probe(targets: &Array<u64, 4>, table: &Array<u64, 4>, i: u64) -> result: unit reads(targets), reads(table) contract {
  requires i < 4_u64;
  requires forall valid(j in 0_u64..4_u64): targets^[j] < 4_u64;
} {
  let t = targets^[i];
  invariant bounded: t < 4_u64 {
    use valid(i, i);
  }
  let v = table^[t];
  return unit;
}
```

## 自动事实已经证明的目标不用写证书

函数体入口有 `requires` 给出的事实。局部证明的目标若已由基本事实证明，直接写关系。

能过：

```whitefoot
fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit;
  return unit;
}
```

被拒：把入口已有的关系又写进了证书。

```whitefoot reject PRF-1
fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit {
    use (value <= limit);
  }
  return unit;
}
```

## 循环头的不变式在第一次和每次回到头部时成立

初值证第一次，循环体和计数器的更新证下一次。

能过：

```whitefoot
fn count(limit: u64) -> result: u64 pure {
  let count = 0_u64;
  for (
    i in 0_u64..limit,
    invariant so_far: count == i
  ) {
    set count = count +wrap 1_u64;
  }
  return count;
}
```

被拒：计数器走一步，`count` 却走两步。

```whitefoot reject REL-6
fn count(limit: u64) -> result: u64 pure {
  let count = 0_u64;
  for (
    i in 0_u64..limit,
    invariant so_far: count == i
  ) {
    set count = count +wrap 2_u64;
  }
  return count;
}
```

## 经引用写入后，写不到的位置仍保留原来的事实

`x` 指向 `a` 或 `b`，写入不会改变 `mark`。若引用指向整个数组，循环后写第一个元素也不改变第二个元素。

能过：

```whitefoot
struct Row {
  a: u64;
  b: u64;
  mark: u32;
}

fn edit(r: &Row, n: u64) -> done: unit writes(r) contract {
  requires r^.mark == 7_u32;
  requires r^.a == 2_u64;
} {
  let x = &r^.a;
  for (i in 0_u64..n) {
    set x = &r^.b;
  }
  set x^ = 5_u64;
  invariant kept: r^.mark == 7_u32;
  return unit;
}
```

被拒：循环可能一次也没执行，这时写到的就是 `a`。

```whitefoot reject REL-6
struct Row {
  a: u64;
  b: u64;
  mark: u32;
}

fn edit(r: &Row, n: u64) -> done: unit writes(r) contract {
  requires r^.mark == 7_u32;
  requires r^.a == 2_u64;
} {
  let x = &r^.a;
  for (i in 0_u64..n) {
    set x = &r^.b;
  }
  set x^ = 5_u64;
  invariant kept: r^.a == 2_u64;
  return unit;
}
```

## 接受了也要看

证明只约束写出的目标。一个下标在范围内，仍可能指向程序没想读的元素。

## 怎样选

先用类型、分支和调用带来的事实。跨迭代保留的关系写在循环头，局部仍需显式实例的事实在用到的地方写 `use`。
