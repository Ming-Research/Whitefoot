# 10. 证明

## 区间事实的 `use` 按声明给出实参

局部不变式可用 `use` 把区间事实实例化到需要的下标。这个实例把取出的 `t` 限在第二张表的下标范围内。

能过：

```whitefoot
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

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

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

被拒：事实只声明一个下标，步骤却给了两个。

```whitefoot reject PRF-2
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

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

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

## 自动事实已经证明的目标不用写证书

函数体入口有 `requires` 给出的事实。局部证明的目标若已由基本事实证明，直接写关系。

能过：

```whitefoot
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit;
  return unit;
}

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

被拒：把入口已有的关系又写进了证书。

```whitefoot reject PRF-1
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn retain(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  invariant upper_bound: value <= limit {
    use (value <= limit);
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  return exit_status(code: 0_u8);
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

## 接受了也要看

证明只约束写出的目标。一个下标在范围内，仍可能指向程序没想读的元素。

## 怎样选

先用类型、分支和调用带来的事实。跨迭代保留的关系写在循环头，局部仍需显式实例的事实在用到的地方写 `use`。
