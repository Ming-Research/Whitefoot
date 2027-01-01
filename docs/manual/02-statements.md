# 2. 语句和表达式

函数体是一串语句：`let`、`set`、`if`、`for`、`loop`、`match`、`return`。每条语句里的表达式只做一步；要得到一个值，就先 `let` 绑一个名字。类型和模式都不写，由右边的表达式定。

## 一个表达式只做一步

中缀运算只有两个操作数，调用的实参和构造的字段也只能是名字或字面量。没有括号、优先级和连写；中间结果先 `let` 起个名字。

能过：

```whitefoot
fn total(a: u32, b: u32, c: u32) -> result: u32 pure {
  let first = a +wrap b;
  let second = first +wrap c;
  return second;
}
```

被拒：连写两个运算。

```whitefoot reject GRAM-9
fn total(a: u32, b: u32, c: u32) -> result: u32 pure {
  return a +wrap b +wrap c;
}
```

被拒：把一个调用直接放进另一个调用的实参。

```whitefoot reject GRAM-9
fn twice(x: u32) -> result: u32 pure {
  let r = x +wrap x;
  return r;
}

fn quad(x: u32) -> result: u32 pure {
  let r = twice(x: twice(x: x));
  return r;
}
```

## `let` 只造新名字，`set` 只改已有的名字

`let` 绑定一个当前没有的名字，同名的 `let`、参数、别名都不行。要改一个已有的值，用 `set`。

能过：

```whitefoot
fn add(total: u64, n: u64) -> result: u64 pure {
  let sum = total;
  set sum = sum +wrap n;
  return sum;
}
```

被拒：用 `let` 重绑已有的名字。

```whitefoot reject TYPE-6
fn add(total: u64, n: u64) -> result: u64 pure {
  let sum = total;
  let sum = sum +wrap n;
  return sum;
}
```

被拒：`set` 一个没有声明过的名字，它不会顺手造出新名字。

```whitefoot reject TYPE-5
fn add(total: u64, n: u64) -> result: u64 pure {
  set sum = total +wrap n;
  return total;
}
```

## `if` 只收 `Bool`，没有 `else` 就是空的另一边

条件是 `Bool`，不带括号。`Bool` 不能用 `match`。另一边什么都不做就不写 `else`；空的 `else {}` 不行，`else` 里只放一个 `if` 要写成 `else if`。

能过：

```whitefoot
fn clamp(x: u64) -> result: u64 pure {
  if x < 8_u64 {
    return x;
  } else if x < 16_u64 {
    return 8_u64;
  } else {
    return 0_u64;
  }
}
```

被拒：`match` 一个 `Bool`。

```whitefoot reject GRAM-6
fn pick(flag: Bool) -> result: u64 pure {
  match flag {
    True() => {
      return 1_u64;
    }
    False() => {
      return 0_u64;
    }
  }
}
```

被拒：空的 `else`。

```whitefoot reject GRAM-6
fn clamp(x: u64) -> result: u64 pure {
  if x < 8_u64 {
    return x;
  } else {
  }
  return 8_u64;
}
```

被拒：`else` 里只有一个 `if`，该写 `else if`。

```whitefoot reject GRAM-6
fn clamp(x: u64) -> result: u64 pure {
  if x < 8_u64 {
    return x;
  } else {
    if x < 16_u64 {
      return 8_u64;
    }
  }
  return 0_u64;
}
```

## 取值的 `if`：每个分支恰好 `give` 一次

`let 名字 = if …` 的每个分支以一个 `give` 结尾，或者 `return`、`break`、`continue` 离开。右边必须有 `else`；各个 `give` 的类型要相同。`match` 也能这样取值，规则一样。

能过：

```whitefoot
fn weight(count: u64) -> result: u64 pure {
  let chosen = if count < 4_u64 {
    give 8_u64;
  } else {
    give 0_u64;
  }
  return chosen;
}
```

被拒：一个分支没有交值就走到了尽头。

```whitefoot reject GIVE-1
fn weight(count: u64) -> result: u64 pure {
  let chosen = if count < 4_u64 {
    give 8_u64;
  } else {
    let other = 0_u64;
  }
  return chosen;
}
```

被拒：两个分支交出的类型不同。

```whitefoot reject GIVE-2
fn weight(count: u64) -> result: u64 pure {
  let chosen = if count < 4_u64 {
    give 8_u64;
  } else {
    give 0_u8;
  }
  return 1_u64;
}
```

被拒：语句里的 `match` 不产生值，不能 `give`。

```whitefoot reject GIVE-1
fn pick(code: u8) -> result: u8 pure {
  match code {
    0_u8 => {
      give 1_u8;
    }
    else => {
      return 0_u8;
    }
  }
  return 2_u8;
}
```

## 语句的 `if` 不重复已经知晓结果的判断

基本事实决定条件时，被拒。此例可直接写成立的分支。`--delete-redundant` 删除能直接删的判断，列出因此不可达、要自己删除的语句。列为已决定却不能直接删的，先保留求值和作用域：条件里的调用先绑定，重名先改名，取值分支改成末尾一次 `give`。在原块末显式 `release` 盒子或句柄、提到启动结果让它汇合。若删除会推迟先前启动的调用汇合，在判断所在语句前提到结果。

能过：

```whitefoot
fn classify(x: u64) -> result: u64 pure contract {
  requires x < 8_u64;
} {
  if x < 3_u64 {
    return 1_u64;
  }
  return 2_u64;
}
```

被拒：入口已知 `x < 8_u64`，把条件换成 `x < 9_u64` 后一定走第一边。

```whitefoot reject OP-5
fn classify(x: u64) -> result: u64 pure contract {
  requires x < 8_u64;
} {
  if x < 9_u64 {
    return 1_u64;
  }
  return 2_u64;
}
```

## 取值的 `if` 也要求结果未定

此例的条件若已知，可直接用对应分支的值。

能过：

```whitefoot
fn classify(x: u64) -> result: u64 pure contract {
  requires x < 8_u64;
} {
  let got = if x < 3_u64 {
    give 1_u64;
  } else {
    give 2_u64;
  }
  return got;
}
```

被拒：入口已知 `x < 8_u64`，这个条件总是成立。

```whitefoot reject OP-5
fn classify(x: u64) -> result: u64 pure contract {
  requires x < 8_u64;
} {
  let got = if x < 9_u64 {
    give 1_u64;
  } else {
    give 2_u64;
  }
  return got;
}
```

## `for` 走半开区间，它的计数名只能由编译器改

`for (i in 低..高)` 的两端是任意的 `u64` 值，元素和字段也行，各算一次，访问 `低` 到 `高 - 1`；`低` 不小于 `高` 就一圈也不跑。`i` 是 `u64`，循环体里不能 `set` 它。

能过：

```whitefoot
fn sum(n: u64) -> result: u64 pure {
  let total = 0_u64;
  for (i in 0_u64..n) {
    set total = total +wrap i;
  }
  return total;
}
```

被拒：`set` 计数名。

```whitefoot reject SET-1
fn sum(n: u64) -> result: u64 pure {
  let total = 0_u64;
  for (i in 0_u64..n) {
    set i = 1_u64;
  }
  return total;
}
```

## `loop` 靠 `break` 出去，没有 `break` 的 `loop` 后面不能再有语句

`loop` 没有隐含的更新，用 `break;` 离开、`continue;` 回到下一轮；循环可以取名，`break @名字;` 和 `continue @名字;` 指向取了名的外层循环。只有 `break` 能让控制流走到循环后面，所以没有 `break` 的循环后面再写语句，那条语句永远到不了。

能过：

```whitefoot
fn halvings(start: u64) -> result: u64 pure {
  let value = start;
  let steps = 0_u64;
  loop @halve {
    if value <= 1_u64 {
      break @halve;
    }
    set value = value / 2_u64;
    set steps = steps +wrap 1_u64;
  }
  return steps;
}
```

被拒：没有 `break` 的 `loop` 后面还有 `return`。

```whitefoot reject FN-11
fn first() -> result: u64 pure {
  loop {
    return 1_u64;
  }
  return 2_u64;
}
```

被拒：有 `break`，但 `loop` 后面没有交代函数怎么结束。

```whitefoot reject FN-11
fn spin(n: u64) -> result: u64 pure {
  loop {
    if n < 1_u64 {
      break;
    }
    return 1_u64;
  }
}
```

## `continue` 和 `break` 只能指向包着它的循环

不带标签的 `continue;` 回到最里层循环的下一轮，`continue @名字;` 回到取了这个名字的外层循环；计数循环的计数名在回去时更新一次。`break @名字;` 同理。

能过：

```whitefoot
fn count(n: u64) -> result: u64 pure {
  let hits = 0_u64;
  for @outer (i in 0_u64..n) {
    for (j in 0_u64..n) {
      set hits = hits +wrap 1_u64;
      continue @outer;
    }
  }
  return hits;
}
```

被拒：标签没有哪个包着它的循环叫这个名字。

```whitefoot reject TYPE-6
fn count(n: u64) -> result: u64 pure {
  let hits = 0_u64;
  for (i in 0_u64..n) {
    set hits = hits +wrap 1_u64;
    continue @outer;
  }
  return hits;
}
```

## 枚举的 `match` 要列出每个变体，没有通配

每个变体恰好出现一次。变体名不带类型名，字段写成 `声明的字段名: 新名字`，顺序和声明一致。

能过：

```whitefoot
enum Light {
  Red();
  Green();
}

fn wait(light: Light) -> result: u64 pure {
  let seconds = match light {
    Red() => {
      give 30_u64;
    }
    Green() => {
      give 0_u64;
    }
  }
  return seconds;
}
```

被拒：漏了 `Green()`。

```whitefoot reject ERR-2
enum Light {
  Red();
  Green();
}

fn wait(light: Light) -> result: u64 pure {
  let seconds = match light {
    Red() => {
      give 30_u64;
    }
  }
  return seconds;
}
```

## 整数的 `match`：列不全就要 `else`，列全了就不能有

每个值一个分支，不能重复，不能写范围或并列。只列了一部分，最后必须有一个 `else`；把整个类型的值都列了，`else` 反而多余。

能过：

```whitefoot
fn digit(code: u8) -> result: u8 pure {
  match code {
    48_u8 => {
      return 0_u8;
    }
    49_u8 => {
      return 1_u8;
    }
    else => {
      return 255_u8;
    }
  }
}
```

被拒：没有 `else`。

```whitefoot reject ERR-2
fn digit(code: u8) -> result: u8 pure {
  match code {
    48_u8 => {
      return 0_u8;
    }
  }
  return 255_u8;
}
```

被拒：同一个值写了两次，字符字面量 `'0'_u8` 和 `48_u8` 是同一个值。

```whitefoot reject GRAM-14
fn digit(code: u8) -> result: u8 pure {
  match code {
    '0'_u8 => {
      return 0_u8;
    }
    48_u8 => {
      return 1_u8;
    }
    else => {
      return 255_u8;
    }
  }
}
```

## 失败是值：用 `match` 取出 `Result`

会失败的运算返回 `Result` 或 `Option`，调用的人自己决定怎么办；没有异常，也没有 panic。`Ok` 和 `Err` 的字段名是 `value` 和 `error`。

能过：

```whitefoot
fn double(x: u8) -> result: u8 pure {
  let sum = x +checked x;
  let value = match sum {
    Ok(value: n) => {
      give n;
    }
    Err(error: e) => {
      return 255_u8;
    }
  }
  return value;
}
```

被拒：字段名写错。

```whitefoot reject GRAM-8
fn double(x: u8) -> result: u8 pure {
  let sum = x +checked x;
  let value = match sum {
    Ok(val: n) => {
      give n;
    }
    Err(error: e) => {
      return 255_u8;
    }
  }
  return value;
}
```

## `propagate` 把失败原样往外传，错误类型必须一样

`let 名字 = propagate 表达式;` 成功时绑定 `Ok` 里的值，失败时函数直接返回同一个 `Err`。当前函数的返回类型要是 `Result`，错误类型和被传的一模一样，不做转换。

能过：

```whitefoot
fn double(x: u8) -> result: Result<u8, Overflow> pure {
  let sum = x +checked x;
  let value = propagate sum;
  return Ok<u8, Overflow>(value: value);
}
```

被拒：函数的错误类型是另一种。

```whitefoot reject ERR-3
fn double(x: u8) -> result: Result<u8, DivError> pure {
  let sum = x +checked x;
  let value = propagate sum;
  return Ok<u8, DivError>(value: value);
}
```

## 整数分支的标签与被匹配的值同型

整数标签不从被匹配的类型自动转换。

能过：

```whitefoot
fn selected(value: u64) -> result: unit pure {
  match value {
    1_u64 => {
      return unit;
    }
    else => {
      return unit;
    }
  }
}
```

被拒：匹配的是 `u64`，标签却是 `u8`。

```whitefoot reject GRAM-12
fn selected(value: u64) -> result: unit pure {
  match value {
    1_u8 => {
      return unit;
    }
    else => {
      return unit;
    }
  }
}
```

## 常量表的元素值也会决定条件

复制、赋值、窗口操作和已知值的运算都会留下事实。`band`、`bor` 只要一边足以决定结果就不能再测；记录、枚举和定长数组的相等也要看各部分。

能过：

```whitefoot
const table: Array<u8, 3> =[10_u8, 20_u8, 30_u8];

fn give_back(n: u8) -> r: u8 pure {
  return n;
}

fn test() -> r: u8 pure {
  let v = give_back(n: table[2_u64]);
  if v == 30_u8 {
    return 1_u8;
  }
  return 0_u8;
}
```

被拒：直接读常量，已知是 30。前例的函数没有保证。

```whitefoot reject OP-5
const table: Array<u8, 3> =[10_u8, 20_u8, 30_u8];

fn give_back(n: u8) -> r: u8 pure {
  return n;
}

fn test() -> r: u8 pure {
  let v = table[2_u64];
  if v == 30_u8 {
    return 1_u8;
  }
  return 0_u8;
}
```

## 写另一个固定位置，原位置仍是原值

判断多余用的基本事实比完整推导少。两个字面下标不同就能保留原值；需要用前置条件推导时仍可写判断。

能过：

```whitefoot
fn test(a: &Array<u8, 4>, i: u64) -> r: u8 writes(a) contract {
  requires 2_u64 <= i;
  requires i < 4_u64;
} {
  let old = a^[1_u64];
  set a^[i] = 7_u8;
  if a^[1_u64] == old {
    return 1_u8;
  }
  return 0_u8;
}
```

被拒：两个位置直接分开，比较必定成立。

```whitefoot reject OP-5
fn test(a: &Array<u8, 4>, i: u64) -> r: u8 writes(a) contract {
  requires 2_u64 <= i;
  requires i < 4_u64;
} {
  let old = a^[1_u64];
  set a^[2_u64] = 7_u8;
  if a^[1_u64] == old {
    return 1_u8;
  }
  return 0_u8;
}
```

## 只要一边定了结果，就不能再分支

`band`、`bor` 的结果可以存下或返回。

能过：

```whitefoot
fn both(p: Bool, q: Bool) -> r: Bool pure {
  let ok = band(p, q);
  let enabled = p;
  if band(ok, enabled) {
    return True();
  }
  return ok;
}
```

被拒：第二个操作数使判断必假。

```whitefoot reject OP-5
fn both(p: Bool, q: Bool) -> r: Bool pure {
  let ok = band(p, q);
  let enabled = False();
  if band(ok, enabled) {
    return True();
  }
  return ok;
}
```

## 计数范围的端点可以取自元素

进入循环前要能证明端点里的下标有界。

能过：

```whitefoot
fn count(d: &[u64], i: u64) -> r: unit reads(d) contract {
  requires i < d^.len;
} {
  for (k in 0_u64..d^[i]) {
    let n = k;
  }
  return unit;
}
```

被拒：没有端点下标的界。

```whitefoot reject OP-4
fn count(d: &[u64], i: u64) -> r: unit reads(d) {
  for (k in 0_u64..d^[i]) {
    let n = k;
  }
  return unit;
}
```

## 接受了也要看

- 静默（会不会停）：编译器不检查 `loop` 会停。没有 `break` 也没有 `return` 的 `loop` 照样被接受，程序会一直转。
- 静默（提前返回）：`propagate` 的失败路径会提前离开函数，那条路径上还活着的值按正常离开作用域的规则释放。

## 怎样选

- 一个失败只需要往外传：用 `propagate`。要换成别的错误、重试，或者失败时还得把手上的资源收掉，就自己 `match`。
- 按一个整数分派：用一个整数 `match`，别写一串 `if x == …`。长链里每个测试都带着前面所有“不等于”的事实，检查的工作量随长度平方增长。
- 前面已经证明了的条件不要再测，多余的测试会被拒（见[证明](10-proof.md)）。
