# 1. 程序的样子

一个源文件是一串顶层项目：先是别名，再是声明，项目之间空一行。构建从 `main` 开始。本章讲一个文件能怎么写；里面的语句在第 2 章。

## 排版只有一种：缩进和空行都由编译器定死

换行只用 LF，每层大括号缩进两个空格，不用制表符，行尾没有空格。顶层项目之间恰好空一行，只有连续的别名之间不空行。编译器只判断，不替你改；要改成这一种排版，运行 `whitefootc --format`。编译器判为多余（`disposition: redundant`）的测试、证明步骤或效果项，可以让 `whitefootc --delete-redundant` 直接从源码里删掉。

能过：

```whitefoot
fn keep(x: u8) -> result: u8 pure {
  return x;
}

fn other(x: u8) -> result: u8 pure {
  return x;
}
```

被拒：缩进成了四格。

```whitefoot reject FORM-2
fn keep(x: u8) -> result: u8 pure {
    return x;
}

fn other(x: u8) -> result: u8 pure {
  return x;
}
```

被拒：用制表符缩进。

```whitefoot reject FORM-8
fn keep(x: u8) -> result: u8 pure {
	return x;
}

fn other(x: u8) -> result: u8 pure {
  return x;
}
```

被拒：两个函数之间少了空行。

```whitefoot reject FORM-2
fn keep(x: u8) -> result: u8 pure {
  return x;
}
fn other(x: u8) -> result: u8 pure {
  return x;
}
```

## 没有注释，说明写在 `doc` 里

`doc` 是声明的一个字段，写在函数体的开头。检查器只看它的字符是否合法，不看内容。

能过：

```whitefoot
fn keep(x: u8) -> result: u8 pure {
  doc "Returns its argument.";
  return x;
}
```

被拒：`//` 开头的注释。

```whitefoot reject FORM-4
fn keep(x: u8) -> result: u8 pure {
  // Returns its argument.
  return x;
}
```

## 函数头要写全：结果名和效果行都不能省

头的样子是 `fn 名字(参数) -> 结果名: 类型 效果行`；没有效果就写 `pure`。

能过：

```whitefoot
fn keep(x: u8) -> result: u8 pure {
  return x;
}
```

被拒：没有结果名。

```whitefoot reject FORM-3
fn keep(x: u8) -> u8 pure {
  return x;
}
```

被拒：没有效果行。

```whitefoot reject GRAM-3
fn keep(x: u8) -> result: u8 {
  return x;
}
```

## 参数写 `名字: 类型`，结果前不写 `own`

结果一律是自己拥有的值，所以不写 `own`；写了就是多一种写法，被拒。引用参数写成 `名字: &类型`，见第 6 章。

能过：

```whitefoot
fn identity(value: u64) -> result: u64 pure {
  return value;
}
```

被拒：结果前写了 `own`。

```whitefoot reject GRAM-3
fn identity(value: u64) -> result: own u64 pure {
  return value;
}
```

## 结果的名字不能和参数、定义、别的结果相同

结果的名字只给契约用。契约里一个名字只能指一样东西，所以结果不能和参数、契约里的 `define` 或同一个函数的另一个结果同名，也不能和这里看得见的常量同名，有没有 `ensures` 都一样。函数体看不见结果的名字，所以函数体里的 `let` 可以再用它。

能过：

```whitefoot
fn split(total: u64) -> (half: u64, rest: u64) pure {
  let half = total / 2_u64;
  let rest = total % 2_u64;
  return half, rest;
}
```

被拒：结果和参数都叫 `total`，契约里也没有 `ensures`。

```whitefoot reject TYPE-6
fn keep(total: u64) -> total: u64 pure {
  return total;
}
```

## `main` 是普通函数，退出码是它返回的状态

源码包可以没有 `main`。有的话，`main` 不能带泛型参数，只能无参或按值接收一个 `std::process::Inputs`，必须返回一个 `std::process::ExitStatus`。参数名和结果名自己定。收 `Inputs` 时，里面的目录句柄不能丢，每条路上都要亲手关掉。

能过：返回状态 7。

```whitefoot run exit=7
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 7_u8);
}
```

被拒：入口不能借用 `Inputs`。

```whitefoot reject PROG-3
fn main(inputs: &std::process::Inputs) -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 7_u8);
}
```

被拒：返回 `unit` 没有给出退出状态。要报告成功，显式返回 `std::process::exit_status(code: 0_u8)`。

```whitefoot reject PROG-3
fn main() -> status: unit pure {
  return unit;
}
```

能过：收 `Inputs`，把两个目录句柄都关掉。

```whitefoot
alias ExitStatus = std::process::ExitStatus;
alias Inputs = std::process::Inputs;
alias close_directory = std::fs::close_directory;
alias exit_status = std::process::exit_status;

fn main(inputs: Inputs) -> status: ExitStatus pure waits {
  let Inputs(args: args, drivers: unused_driver_count, cwd: cwd_directory, stdout: out, stderr: err, handles: factory, stdin: input, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &factory, directory: move cwd_write);
  close_directory(factory: &factory, directory: move cwd);
  return exit_status(code: 0_u8);
}
```

被拒：没关可写的那个句柄。

```whitefoot reject PROV-6
alias ExitStatus = std::process::ExitStatus;
alias Inputs = std::process::Inputs;
alias close_directory = std::fs::close_directory;
alias exit_status = std::process::exit_status;

fn main(inputs: Inputs) -> status: ExitStatus pure waits {
  let Inputs(args: args, drivers: unused_driver_count, cwd: cwd_directory, stdout: out, stderr: err, handles: factory, stdin: input, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  close_directory(factory: &factory, directory: move cwd);
  return exit_status(code: 0_u8);
}
```

## 别名只能写在文件最前面

别名把一条完整路径绑给一个短名字，只在这个文件里有效，不带来依赖。小写别名绑模块、函数、常量，大写别名绑类型。

能过：

```whitefoot
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn main() -> status: ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

被拒：一个别名挪到了函数后面。

```whitefoot reject MOD-12
alias ExitStatus = std::process::ExitStatus;

fn main() -> status: ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}

alias exit_status = std::process::exit_status;
```

## 名字有固定的形状

值、函数、字段的名字只用小写字母、数字和 `_`，以小写字母开头，所以 `myValue` 不是名字；类型名以大写字母开头，只用字母和数字，不带 `_`。

能过：

```whitefoot
fn keep(flag_1: u8) -> result: u8 pure {
  return flag_1;
}
```

被拒：函数名以大写字母开头。

```whitefoot reject FORM-3
fn Keep(flag_1: u8) -> result: u8 pure {
  return flag_1;
}
```

## 保留字不能当名字

语法词在哪里都不能当名字。运算名和模式词不能当函数、常量、参数、结果、`let`、`for`、`atomic`、`define`、字段的名字，当循环不变式的名字是可以的。

能过：

```whitefoot
fn keep(flag: u8) -> result: u8 pure {
  return flag;
}
```

能过：运算名和模式词可以当循环不变式的名字。

```whitefoot
fn probe(limit: u64) -> result: unit pure {
  invariant checked: limit <= limit;
  return unit;
}
```

被拒：`not` 是语法词。

```whitefoot reject FORM-3
fn keep(not: u8) -> result: u8 pure {
  return not;
}
```

保留字表，由门禁对着编译器和规范核对：

```text
grammar: alias apart atomic band binding bnot bor break bxor const continue contract copy define doc drop else ensures entry enum f32 f64 fn for forall give i16 i32 i64 i8 if in interface invariant is let loop match move musttail no_heap nocopy nodrop not opaque package pkg program propagate public pure readonly reads repeatable requires return set spawn std struct times u16 u32 u64 u8 unchanged unit use waits when writes
operations: band bnot bor bxor cvt fabs fceil fcopysign feq ffloor fge fgt finf fle flt fmax fmin fnan fne fneg frem froundeven ftrunc iabs iand ibswap iclz ictz imax imin imulhi ineg inot ior ipopcount irotl irotr ishl ishr ixor reinterpret
modes: checked defined nearest sat strict wrap
```

## 整数字面量带后缀、十进制、不带前导零、不越界

后缀写出类型，如 `255_u8`；十进制，不带前导零。

能过：

```whitefoot
fn top() -> result: u8 pure {
  return 255_u8;
}
```

被拒：没有后缀。

```whitefoot reject FORM-5
fn top() -> result: u8 pure {
  return 255;
}
```

被拒：有前导零。

```whitefoot reject FORM-7
fn top() -> result: u8 pure {
  return 0255_u8;
}
```

被拒：超出 `u8` 的范围。

```whitefoot reject FORM-7
fn top() -> result: u8 pure {
  return 256_u8;
}
```

## 浮点字面量只有一种写法

舍入到同一个浮点值的写法中，只认字节数最少的，一样短就认字典序最小的。比如 500 写成 `5.0e2_f64`。

能过：

```whitefoot
fn size() -> result: f64 pure {
  return 10000000000000001.1_f64;
}
```

被拒：下面的写法与上面的一样长，舍入到同一个值，但小数点前的最后一位是 `2`，排在 `1` 之后。

```whitefoot reject FORM-7
fn size() -> result: f64 pure {
  return 10000000000000002.0_f64;
}
```

## 字符字面量是整数，`u8` 字符只能是 ASCII

`'a'_u8` 就是 97。引号里，可打印的 ASCII 直接写（`\` 和定界的引号除外）；`\\`、转义的引号、`\n`、`\t`、`\r` 各用自己的转义；其余的值才写小写、不带前导零的 `\u{H}`。非 ASCII 字符要用 `u32`。

能过：

```whitefoot
fn letters() -> result: u32 pure {
  let ascii = 'a'_u8;
  let newline = '\n'_u8;
  let wide = '\u{e9}'_u32;
  return wide;
}
```

被拒：`u8` 装不下 U+00E9。

```whitefoot reject FORM-7
fn letters() -> result: u32 pure {
  let ascii = 'a'_u8;
  let newline = '\n'_u8;
  let wide = '\u{e9}'_u8;
  return wide;
}
```

## 字符串不是表达式

源码里的字符串只出现在 `doc`、常量的值和包的位置，不能当表达式用。

能过：

```whitefoot
const text: Array<u8, 2> = "hi";

fn size() -> result: u8 pure {
  return 2_u8;
}
```

被拒：把字符串放在 `let` 右边。

```whitefoot reject GRAM-4
const text: Array<u8, 2> = "hi";

fn size() -> result: u8 pure {
  let other = "hi";
  return 2_u8;
}
```

## 程序声明放在函数以前

`program no_heap;` 在程序的源文件开头声明。

能过：

```whitefoot
program no_heap;

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
```

被拒：把声明搬到函数后面。

```whitefoot reject PROG-4
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}

program no_heap;
```

## 函数声明前不写 `service`

能过：

```whitefoot
fn start() -> result: u64 pure {
  return 0_u64;
}
```

被拒：加了语言没有定义的 `service`。

```whitefoot reject FORM-1
service fn start() -> result: u64 pure {
  return 0_u64;
}
```

## 入口的 `no_heap` 管到被调用的函数

从入口能叫到的函数也受这条限制，即使入口自己不分配。

能过：

```whitefoot part=modules.wfg
pkg: [std::process];

entry small = pkg::main;
```

```whitefoot part=main.wf
alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn boxed() -> result: u8 pure {
  let cell = box_new::<u8>(value: 1_u8);
  return 0_u8;
}

fn main() -> status: ExitStatus pure {
  let code = boxed();
  return exit_status(code: code);
}
```

```whitefoot part=module.wfm
alias ExitStatus = std::process::ExitStatus;

public fn main() -> status: ExitStatus pure doc "Runs the program.";
```

被拒：给这个入口加了 `no_heap`，它仍会调用分配盒子的函数。

```whitefoot part=modules.wfg over=previous reject MOD-17
pkg: [std::process];

entry small = pkg::main {
  no_heap;
}
```

## 接受了也要看

- 静默（说错了没人发现）：`doc` 的文字不被检查，说错了照样接受。

## 怎样选

- 一个字节值写 `97_u8` 还是 `'a'_u8`：两种都能过。是文本（分隔符、字母）就写字符，是算术或位掩码就写数字。
- 要说明一个函数：写 `doc`，不要写注释；写完用 `whitefootc --format` 排版。
