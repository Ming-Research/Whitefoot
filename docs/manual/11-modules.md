# 11. 模块和包

一个源文件就是一个模块，叫 `pkg`。大一点的程序是一张模块图：一份 `modules.wfg` 列出每个模块和它能用的模块，每个模块一个目录，`module.wfm` 写公开的签名，同目录的 `.wf` 写实现，同一模块的 `.wf` 共用一份声明表。包是一个带 `modules.wfg` 的目录，别的程序用 `package 名字 = "相对路径";` 绑定它。

- 声明和字段默认私有，只有 `module.wfm` 里写了 `public` 的，别的模块才用得到。
- 别的模块的名字写完整路径，以 `pkg`、`std`、绑定的包名或别名开头；别名写在文件开头，只在本文件里有效。
- 标准库随编译器带，不用绑定。每个模块的公开签名在 `lib/std/**/module.wfm`，`lib/std/modules.wfg` 列出全部模块。单文件程序直接写 `std::process::ExitStatus` 这样的路径；模块程序还要在用它的模块的图行里列出 `std::process`。

下面前六条是单文件的例子；后面的模块程序由几个围栏合成，每个围栏标出自己是哪个文件。被拒的那组只写被换掉的文件，其余都取自前面最近那个能过的程序。

## 单文件程序里不写 `public`

`public` 只能写在 `module.wfm` 里。单文件程序没有 `module.wfm`，里面的声明和字段都是私有的。

能过：

```whitefoot
enum Signal {
  Level(value: u8);
  Quiet();
}
```

被拒：字段前写了 `public`。

```whitefoot reject MOD-6
enum Signal {
  Level(public value: u8);
  Quiet();
}
```

## 别名只能写在文件开头

别名要排在所有别的声明之前（堆声明除外）。

能过：

```whitefoot
alias exit_status = std::process::exit_status;

fn finish() -> status: std::process::ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

被拒：别名挪到了函数后面。

```whitefoot reject MOD-12
fn finish() -> status: std::process::ExitStatus pure {
  return exit_status(code: 0_u8);
}

alias exit_status = std::process::exit_status;
```

## 别名要指向一个存在的名字

别名绑定一个完整路径，路径上的名字要存在，大小写要和别名一致，别的模块的名字还要是公开的。没人用的别名也照样检查。

能过：

```whitefoot
alias exit_status = std::process::exit_status;

fn finish() -> status: std::process::ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

被拒：标准库里没有 `exit_code`。

```whitefoot reject MOD-4
alias exit_status = std::process::exit_code;

fn finish() -> status: std::process::ExitStatus pure {
  return exit_status(code: 0_u8);
}
```

## 别的模块的私有字段读不了，要走它公开的函数

字段不写 `public` 就只有本模块读得到，标准库的 `Instant` 的 `ticks` 就是这样。

能过：

```whitefoot
alias Instant = std::time::Instant;
alias nanoseconds_from = std::time::nanoseconds_from;

fn gap(first: Instant, second: Instant) -> result: u64 pure {
  return nanoseconds_from(earlier: first, later: second);
}
```

被拒：直接读 `ticks`。

```whitefoot reject MOD-5
alias Instant = std::time::Instant;
alias nanoseconds_from = std::time::nanoseconds_from;

fn gap(first: Instant, second: Instant) -> result: u64 pure {
  return first.ticks;
}
```

## 别的模块的常量不能写成路径，要先起别名

值的位置只能写一个名字。要用别的模块的常量，先在开头给它起别名。

能过：

```whitefoot
alias limit = pkg::width;

const width: u8 = 8_u8;

fn read() -> result: u8 pure {
  let value = limit;
  return value;
}
```

被拒：值的位置写了路径。

```whitefoot reject MOD-13
alias limit = pkg::width;

const width: u8 = 8_u8;

fn read() -> result: u8 pure {
  let value = pkg::width;
  return value;
}
```

## 一个模块里函数和常量不能同名

同一个模块的声明共用一张表，函数、常量、类型的名字不能重复，不管写在哪个文件、哪个位置。

能过：

```whitefoot
const width: u8 = 8_u8;

fn height() -> result: u8 pure {
  return 4_u8;
}
```

被拒：函数也叫 `width`。

```whitefoot reject TYPE-6
const width: u8 = 8_u8;

fn width() -> result: u8 pure {
  return 4_u8;
}
```

## 模块图里的依赖只能指向更早的行

每一行登记一个模块，方括号里列它用的模块，写的是 `pkg::` 开头的路径，每个都要是前面已经登记的行。这样图不会成环。下面是后几条共用的能过的程序：`pkg::app` 用 `pkg::data`，入口 `run` 是 `pkg::app` 里公开的 `report`。

能过：

```whitefoot part=modules.wfg
pkg::data: [];
pkg::app: [pkg::data];

entry run = pkg::app::report;
```

```whitefoot part=data/module.wfm
public fn answer() -> result: u8 pure doc "The answer.";
```

```whitefoot part=data/answer.wf
fn answer() -> result: u8 pure {
  return 3_u8;
}
```

```whitefoot part=app/module.wfm
public fn report() -> result: u8 pure doc "Reports the answer.";
```

```whitefoot part=app/report.wf
fn report() -> result: u8 pure {
  let value = pkg::data::answer();
  return value;
}
```

被拒：`pkg::app` 排在它依赖的 `pkg::data` 前面，只换图这一个文件。

```whitefoot part=modules.wfg over=previous reject MOD-1
pkg::app: [pkg::data];
pkg::data: [];

entry run = pkg::app::report;
```

## 用别的模块，要在图里它那一行列出来

图里每一行的方括号就是这个模块的权限：只有列出的模块能点名，没列的不行，父子目录和间接依赖都不算。

能过：上面那个程序。

被拒：`pkg::app` 的行没列 `pkg::data`。

```whitefoot part=modules.wfg over=previous reject MOD-5
pkg::data: [];
pkg::app: [];

entry run = pkg::app::report;
```

## 别的模块里没写 `public` 的声明看不见

接口里没写 `public` 的函数、类型、常量只有本模块能用。

能过：上面那个程序。

被拒：`answer` 在 `pkg::data` 的接口里没有 `public`。

```whitefoot part=data/module.wfm over=previous reject MOD-5
fn answer() -> result: u8 pure doc "The answer.";
```

## 实现要原样重复接口里的函数头

实现里的参数、结果、效果和契约要和接口里的声明一模一样，只是不写 `public`。接口写在 `module.wfm`，调用的人只读它。
下面这些名字可以和接口里的不同，在实现里前后一致即可：类型、常量和函数类型参数名，逐元素条款（`forall`）的变量名，`when` 绑定的名字，`define` 名；参数名、结果名和逐元素条款自己的名字必须相同。

能过：上面那个程序。

被拒：实现返回 `u16`，接口写的是 `u8`。

```whitefoot part=data/answer.wf over=previous reject MOD-15
fn answer() -> result: u16 pure {
  return 3_u16;
}
```

## 接口里只写声明，不写函数体

`module.wfm` 里的函数只有签名和 `doc`，函数体写在 `.wf` 里。

能过：上面那个程序。

被拒：接口里写了函数体。

```whitefoot part=data/module.wfm over=previous reject MOD-7
public fn answer() -> result: u8 pure {
  return 3_u8;
}
```

## 接口里声明的函数，拼成程序时都要有实现

接口里声明了、还没写实现的函数，这个模块单独检查能过，别的模块照声明的边界用它。但拼成一个程序时，程序里每个声明了的函数都要有实现，不管有没有人调用它。

能过：上面那个程序。

被拒：`pkg::data` 的接口多声明了 `later`，没有人调用它，也没有实现。

```whitefoot part=data/module.wfm over=previous reject MOD-8
public fn answer() -> result: u8 pure doc "The answer.";

public fn later() -> result: u8 pure doc "Not written yet.";
```

## 入口只能点名公开的函数

图里的 `entry` 一行点名一个模块里公开的、不带泛型的函数。

能过：上面那个程序。

被拒：`report` 在接口里没有 `public`。

```whitefoot part=app/module.wfm over=previous reject MOD-9
fn report() -> result: u8 pure doc "Reports the answer.";
```

## 用别的包，要在图里用相对路径绑定

`package 名字 = "位置";` 写在图的开头，位置是用 `/` 隔开的若干段，每段是 `..` 或一个普通名字，从这份图所在的目录算起。绑定的名字只在这份图所属的包里有效，写在依赖里指向那个包的根模块。下面 `app` 绑定同级的 `lib`，用它的 `answer`。

能过：

```whitefoot part=app/modules.wfg root=app
package lib = "../lib";

pkg::client: [lib];
```

```whitefoot part=app/client/module.wfm
public fn report() -> result: u8 pure doc "Reports the answer.";
```

```whitefoot part=app/client/report.wf
fn report() -> result: u8 pure {
  let value = lib::answer();
  return value;
}
```

```whitefoot part=lib/modules.wfg
pkg: [];
```

```whitefoot part=lib/module.wfm
public fn answer() -> result: u8 pure doc "The answer.";
```

```whitefoot part=lib/answer.wf
fn answer() -> result: u8 pure {
  return 3_u8;
}
```

被拒：位置写成 `./lib`，`.` 不是一段合法的名字。

```whitefoot part=app/modules.wfg over=previous reject MOD-11
package lib = "./lib";

pkg::client: [lib];
```

## 接受了也要看

- 静默（单独能过）：接口里声明了、还没写实现的函数，不影响这个模块单独检查，也不影响别的模块用它；报错要等到拼成程序时才来，所以只检查模块的时候看不出这个缺口。
- 静默（检查范围大）：绑定了的包，它图里登记的每个模块都跟着你的程序一起检查；包里有错，错在你这边显出来，哪怕入口没用到那个模块。
- 静默（检查了没人用的）：没人用的别名和没人调的函数照样检查，写错了就被拒。

## 怎样选

- 拆模块只在要一份独立的、完整的接口时才拆（新开一个带 `module.wfm` 的目录）；只是文件太长，就在同一个目录里多放 `.wf`，它们共用一份声明表。
- 图里的依赖只列真用到的。每一条都是一份权限，也是改动时会牵动的范围。
- 要复用的库做成包，用相对路径绑定；标准库只放随编译器带的东西，不放第三方库。
- 跨模块要用的常量先在文件开头起别名，再用别名。
