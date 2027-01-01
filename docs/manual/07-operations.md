# 7. 运算和转换

数值有八种整数（`i8` 到 `i64`、`u8` 到 `u64`）和两种浮点（`f32`、`f64`）。每种运算只有运算表里列出的那些名字，一个意思一个写法，没有重载，没有隐式转换。

- 整数的 `+ - * / %`、`ineg`、`iabs`、`ishl`、`ishr`，还有 `cvt`，裸写都是精确运算：编译器要先证明结果装得下、除数不为零、移位量小于位宽，才接受，接受后不加任何检查。
- 要溢出时有确定的结果，就在名字后面写模式：`wrap` 取模，`checked` 返回 `Result`，`sat` 钳到类型的范围，`defined` 只问一句“精确运算行不行”，得到一个 `Bool`。
- 位运算、移位、旋转、浮点运算都是调用，操作数按位置写。

## 裸的 `+`、`-`、`*` 只在证明了结果装得下的地方能写

在 `if` 的真分支里，条件就是已知的事实。想知道加法会不会溢出，先用 `+defined` 问。

能过：

```whitefoot
fn add(a: u8, b: u8) -> result: u8 pure {
  if a +defined b {
    let sum = a + b;
    return sum;
  }
  return a;
}
```

被拒：没有任何事实说明 `a + b` 装得下。

```whitefoot reject OP-17
fn add(a: u8, b: u8) -> result: u8 pure {
  let sum = a + b;
  return sum;
}
```

被拒：把 `+defined` 的结果算出来不够，要放进 `if` 的条件里，真分支才有这个事实。

```whitefoot reject OP-17
fn add(a: u8, b: u8) -> result: u8 pure {
  let fits = a +defined b;
  let sum = a + b;
  return sum;
}
```

## `/` 和 `%` 要证明除数不是零

有符号类型还要排除最小值除以 `-1`。事实可以来自调用方：函数头里写 `requires`，每个调用处都得证明它。

能过：

```whitefoot
fn share(total: u64, count: u64) -> result: u64 pure contract {
  requires count != 0_u64;
} {
  let each = total / count;
  return each;
}
```

被拒：去掉 `requires`。

```whitefoot reject OP-17
fn share(total: u64, count: u64) -> result: u64 pure {
  let each = total / count;
  return each;
}
```

被拒：除法和取余没有 `wrap` 模式，因为除数为零时没有取模的商。

```whitefoot reject OP-7
fn share(total: i32, count: i32) -> result: i32 pure {
  let each = idiv.wrap::<i32>(total, count);
  return each;
}
```

## 要溢出时有确定的结果，就写模式

四种模式的结果不同，编译器不替你选。`wrap` 对 2 的位宽次方取模，`sat` 钳到最大或最小值，`checked` 返回 `Result`，溢出时是 `Err`。

能过：250 加 10，取模得 4，钳位得 255，两者再取模相加是 259 对 256 的余数，也就是 3。

```whitefoot run exit=3
fn main() -> status: std::process::ExitStatus pure {
  let a = 250_u8;
  let b = 10_u8;
  let wrapped = a +wrap b;
  let clamped = a +sat b;
  let code = wrapped +wrap clamped;
  return std::process::exit_status(code: code);
}
```

`/checked` 在 `Ok(value: k)` 分支给出精确除法的商界。例如无符号整数满足 `n < 4*d` 时，`k` 小于 4，可直接作长度为 4 的数组的下标。

能过：`checked` 的结果用 `match` 取，溢出的那一支自己决定怎么办。

```whitefoot
fn add(a: u8, b: u8) -> result: u8 pure {
  match a +checked b {
    Ok(value: sum) => {
      return sum;
    }
    Err(error: overflow) => {
      return 0_u8;
    }
  }
}
```

模式只给有意义的类型。`ineg` 和 `iabs` 只给有符号整数，无符号的取负没有意义。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let y = ineg.wrap(1_i8);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：`1_u8` 是无符号的。

```whitefoot reject OP-7
fn main() -> status: std::process::ExitStatus pure {
  let y = ineg.wrap(1_u8);
  return std::process::exit_status(code: 0_u8);
}
```

## 精确移位要证明移位量小于位宽

精确的 `ishl`、`ishr` 的条件只有一个：移位量小于位宽。左移可能丢掉高位，这不算溢出。

能过：

```whitefoot
fn shift(x: u32, k: u32) -> result: u32 pure {
  if k < 32_u32 {
    let y = ishl(x, k);
    return y;
  }
  return x;
}
```

被拒：`k` 没有界。

```whitefoot reject OP-17
fn shift(x: u32, k: u32) -> result: u32 pure {
  let y = ishl(x, k);
  return y;
}
```

## 位运算和布尔运算都写成调用

`iand`、`ior`、`ixor`、`inot`、旋转和计数运算对每个值都有定义，不用证明，也没有 `checked` 模式。布尔运算是 `band`、`bor`、`bxor`、`bnot`。没有 `&`、`|`、`&&`。

能过：

```whitefoot
fn mix(a: u32, n: u32) -> result: u32 pure {
  let r = irotl(a, n);
  let m = ixor(r, a);
  return m;
}
```

被拒：旋转总有定义，没有 `irotl.checked`。

```whitefoot reject OP-7
fn mix(a: u32, n: u32) -> result: u32 pure {
  let r = irotl.checked(a, n);
  let m = ixor(r, a);
  return m;
}
```

被拒：中缀的 `&` 不是运算。

```whitefoot reject GRAM-5
fn mix(a: u32, b: u32) -> result: u32 pure {
  let m = a & b;
  return m;
}
```

## 两个操作数的类型必须一样

运算不会按期望的结果类型把操作数拓宽。先用 `cvt` 把窄的拓宽。

能过：

```whitefoot
fn total(a: u32, b: u16) -> result: u32 pure {
  let wide = cvt::<u16, u32>(b);
  let sum = a +wrap wide;
  return sum;
}
```

被拒：`u32` 和 `u16` 直接相加。

```whitefoot reject TYPE-5
fn total(a: u32, b: u16) -> result: u32 pure {
  let sum = a +wrap b;
  return sum;
}
```

## 浮点：会舍入的运算写 `.strict`，比较写 `feq` 一族

加减乘除、开方、融合乘加这些要舍入的运算带 `.strict`，它们不重排、不融合。取负、取绝对值、取整、取最小最大不舍入，写成不带后缀的名字。

能过：

```whitefoot
fn scale(x: f64, k: f64) -> result: f64 pure {
  let y = fmul.strict(x, k);
  return y;
}
```

被拒：少了 `.strict`。

```whitefoot reject OP-7
fn scale(x: f64, k: f64) -> result: f64 pure {
  let y = fmul(x, k);
  return y;
}
```

被拒：反过来，`fneg` 不舍入，不能写 `.strict`。

```whitefoot reject OP-7
fn flip(x: f64) -> result: f64 pure {
  let y = fneg.strict(x);
  return y;
}
```

浮点不是可比较相等的类型，`==` 对它没有定义。比较用 `feq`、`flt`、`fle`、`fgt`、`fge` 和 `fne`。

能过：

```whitefoot
fn same(a: f64, b: f64) -> result: Bool pure {
  let r = feq(a, b);
  return r;
}
```

被拒：

```whitefoot reject OP-7
fn same(a: f64, b: f64) -> result: Bool pure {
  let r = a == b;
  return r;
}
```

## 裸的 `cvt` 只在证明了值能原样放进去的地方能写

整数拓宽总能写。缩窄、整数转浮点、浮点转整数要先证明这个值能精确表示：窄类型放得下，整数不超过浮点的有效位（`f32` 是 2 的 24 次方），浮点转整数还要是整数值。事实可以来自调用方的 `requires`。

能过：

```whitefoot
fn byte(v: u32) -> result: u8 pure contract {
  requires v <= 255_u32;
} {
  return cvt::<u32, u8>(v);
}
```

被拒：没有任何事实说明 `v` 放得进 `u8`。

```whitefoot reject OP-17
fn byte(v: u32) -> result: u8 pure {
  return cvt::<u32, u8>(v);
}
```

常量也一样，要放得进目标类型。16777216 是 2 的 24 次方，`f32` 能精确表示；16777217 不能。

能过：

```whitefoot
fn main() -> status: std::process::ExitStatus pure {
  let exact = cvt::<u32, f32>(16777216_u32);
  return std::process::exit_status(code: 0_u8);
}
```

被拒：

```whitefoot reject OP-17
fn main() -> status: std::process::ExitStatus pure {
  let exact = cvt::<u32, f32>(16777217_u32);
  return std::process::exit_status(code: 0_u8);
}
```

## `cvt.defined` 的守卫要护住同一个值、同一对类型

`cvt.defined` 问“这个值能不能原样转过去”。它的真分支才有这个事实，而且只对同一个值、同一对类型成立。

能过：

```whitefoot
fn narrow(v: u32) -> result: u8 pure {
  if cvt.defined::<u32, u8>(v) {
    return cvt::<u32, u8>(v);
  }
  return 0_u8;
}
```

被拒：转换写在假分支。

```whitefoot reject OP-17
fn narrow(v: u32) -> result: u8 pure {
  if cvt.defined::<u32, u8>(v) {
    return 0_u8;
  }
  return cvt::<u32, u8>(v);
}
```

被拒：守卫问的是另一个目标类型。

```whitefoot reject OP-17
fn narrow(v: u32) -> result: u8 pure {
  if cvt.defined::<u32, u16>(v) {
    return cvt::<u32, u8>(v);
  }
  return 0_u8;
}
```

## 要丢信息，就换一种说法

`cvt.checked` 对任何数值类型对都能写，返回 `Result<目标, NarrowError>`，放不下是 `Err`。`cvt.wrap` 只给整数对，取目标类型的低位。`cvt.nearest` 只给浮点目标，舍入到最近，平局取偶数。

能过：`cvt.checked` 的结果用 `match` 取，放不下的那一支自己决定怎么办。

```whitefoot
fn narrow(v: u32) -> result: u8 pure {
  match cvt.checked::<u32, u8>(v) {
    Ok(value: byte) => {
      return byte;
    }
    Err(error: failure) => {
      return 255_u8;
    }
  }
}
```

能过：浮点转整数要先舍入成整数值，再 `cvt.checked`；NaN、无穷和放不下的值是 `Err`。

```whitefoot
fn round_to_int(x: f64) -> result: i32 pure {
  let r = froundeven(x);
  match cvt.checked::<f64, i32>(r) {
    Ok(value: n) => {
      return n;
    }
    Err(error: failure) => {
      return 0_i32;
    }
  }
}
```

能过：

```whitefoot
fn low(v: i64) -> result: i32 pure {
  return cvt.wrap::<i64, i32>(v);
}
```

被拒：浮点没有“低位”。

```whitefoot reject OP-7
fn low(v: f64) -> result: i32 pure {
  return cvt.wrap::<f64, i32>(v);
}
```

能过：

```whitefoot
fn ratio(v: u64) -> result: f64 pure {
  return cvt.nearest::<u64, f64>(v);
}
```

被拒：整数目标要自己决定怎样处理小数和越界，没有舍入转换。

```whitefoot reject OP-7
fn ratio(v: f64) -> result: i32 pure {
  return cvt.nearest::<f64, i32>(v);
}
```

## 要保留位而不是值，写 `reinterpret`

`reinterpret` 只给位宽相同的类型对：同宽的有符号和无符号整数，以及 `i32` 或 `u32` 与 `f32`、`i64` 或 `u64` 与 `f64`。整数之间、整数变浮点，位不变。浮点变整数读到值的位；每种浮点类型只有一个 NaN，它总是读成 `f32` 的 0x7FC00000 或 `f64` 的 0x7FF8000000000000，写进去的别的 NaN 位读不回来，要保留就用整数存。`cvt` 保留的是值。

能过：

```whitefoot
fn bits(v: i8) -> result: u8 pure {
  return reinterpret::<i8, u8>(v);
}
```

被拒：位宽不同。

```whitefoot reject OP-7
fn bits(v: i8) -> result: u16 pure {
  return reinterpret::<i8, u16>(v);
}
```

## 取余的运算符不带 `wrap`

无符号数除数非零时可用 `%`，需要表达失败时用 `%checked`。

能过：

```whitefoot
fn remainder() -> result: u32 pure {
  return 8_u32 % 3_u32;
}
```

被拒：给取余写了不存在的环绕形式。

```whitefoot reject GRAM-1
fn remainder() -> result: u32 pure {
  return 8_u32 %wrap 3_u32;
}
```

## 常量参数可以作证明里的乘数

`n * (x + 1_u64)` 能展开成 `n * x + n`。两个多项和相乘不展开，两个运行时值的乘积也不能当作仿射式。

能过：

```whitefoot
fn scale<const n: u64>(x: u64) -> r: u64 pure contract {
  requires n * x <= 100_u64;
} {
  let y = n * x;
  return y;
}
```

被拒：只给了一个因子的上界。

```whitefoot reject OP-17
fn scale<const n: u64>(x: u64) -> r: u64 pure contract {
  requires x <= 100_u64;
} {
  let y = n * x;
  return y;
}
```

## 环形窗口只取元素引用也读了元素

行里要列出这次读，写同一元素已包含读。

能过：

```whitefoot
fn probe(r: &Ring<u64, 4>, i: u64) -> result: unit reads(r[i]) contract {
  requires i < r^.len;
} {
  let e = &r^[i];
  return unit;
}
```

被拒：没有声明读。

```whitefoot reject EFF-2
fn probe(r: &Ring<u64, 4>, i: u64) -> result: unit pure contract {
  requires i < r^.len;
} {
  let e = &r^[i];
  return unit;
}
```

## 分支选出的两个区间保留共同的长度下界

分支选哪一个都成立的界，汇合后可以相加。

能过：

```whitefoot
fn f(ys: &[u64], ps: &[u64], qs: &[u64], c: Bool, d: Bool) -> r: unit pure contract {
  requires ys^.len <= ps^.len;
  requires ys^.len <= qs^.len;
} {
  let a = ys;
  if c {
    set a = ps;
  } else {
    set a = qs;
  }
  let b = ys;
  if d {
    set b = ps;
  } else {
    set b = qs;
  }
  invariant both: ys^.len + ys^.len <= a^.len + b^.len;
  return unit;
}
```

被拒：少了一个候选区间的下界。

```whitefoot reject REL-6
fn f(ys: &[u64], ps: &[u64], qs: &[u64], c: Bool, d: Bool) -> r: unit pure contract {
  requires ys^.len <= ps^.len;
} {
  let a = ys;
  if c {
    set a = ps;
  } else {
    set a = qs;
  }
  let b = ys;
  if d {
    set b = ps;
  } else {
    set b = qs;
  }
  invariant both: ys^.len + ys^.len <= a^.len + b^.len;
  return unit;
}
```

## 乘积调换因子仍是原值

基本事实能认出同一精确乘积，不能再测试它们是否相等。

能过：

```whitefoot
fn test(a: u64, b: u64) -> r: Bool pure contract {
  requires a < 100_u64;
  requires b < 100_u64;
} {
  let x = a * b;
  let y = b * b;
  if x == y {
    return True();
  }
  return False();
}
```

被拒：两个结果必定相同。

```whitefoot reject OP-5
fn test(a: u64, b: u64) -> r: Bool pure contract {
  requires a < 100_u64;
  requires b < 100_u64;
} {
  let x = a * b;
  let y = b * a;
  if x == y {
    return True();
  }
  return False();
}
```

## 接受了也要看

- 静默（结果变了）：`+wrap`、`-wrap`、`*wrap`、`cvt.wrap` 取模，不报错。拿它们去消掉精确运算的拒绝，会让溢出悄悄变成取模，而不是证明它不会发生。`iabs.wrap` 对最小值仍给最小值。
- 静默（结果变了）：`+sat` 钳位；`ishl.wrap`、`ishr.wrap` 把移位量对位宽取模，`ishl.wrap(x, 32_u32)` 等于没移；精确 `ishl` 会丢掉高位。
- 静默（精度）：`cvt.nearest` 舍入到最近，不报精度损失，也不留任何关于输入的事实。`cvt.checked` 对有小数部分的浮点给 `Err`，不舍入；要四舍五入成整数，先 `froundeven` 再 `cvt.checked`。
- 静默（浮点的边角）：`fcopysign` 的第二个参数是 NaN 时算正；`fmin`、`fmax` 遇到 NaN 给 NaN；`feq(x, x)` 对 NaN 为假，`fne` 为真；`frem` 的余数跟被除数同号，不是 IEEE 的余数。
- 静默（只算不证）：算出 `+defined` 或 `cvt.defined` 的 `Bool` 本身什么也不证明，只有放进 `if` 的条件里，真分支才有。

## 怎样选

- 能证明结果装得下，就用精确运算：它不带分支。预期会失败的输入用 `checked`；算法本来就是模运算（哈希、环形下标）才用 `wrap`；要钳位用 `sat`。
- 值的范围已知，就把它写进 `requires`，让调用方证明，函数里直接用精确运算和裸 `cvt`，不要在每处都加 `checked`。
- 转换：值必须原样过去，用 `cvt` 加证明；放不下是一种正常结果，用 `cvt.checked`；要低位，用 `cvt.wrap`；要舍入，用 `cvt.nearest`。
- 要位模式，用 `reinterpret`；要数值，用 `cvt`。例如 `cvt::<i8, u8>` 要先证明值不是负的。
