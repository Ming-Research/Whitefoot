"""Rewrite the compiler's LLVM text so that a NaN takes fixed bits.

usage: fix_nan.py results|readers IN OUT

`results` follows each float operation that can make a NaN with a test and a
select of the canonical quiet NaN. `readers` leaves those alone and fixes the
bits where a program reads them: a float's bits as an integer, and the sign
operand of copysign. It prints how many operations it changed. Only the
temporary workflow of #1780 runs it.
"""
import re
import sys

mode, source, target = sys.argv[1:]
NAN = "0x7FF8000000000000"
MAKES = re.compile(
    r"^\s*(%\S+) = (?:(?:f(?:add|sub|mul|div|rem)) (double|float) "
    r"|call (double|float) @llvm\.(?:sqrt|fma|minimum|maximum|floor|ceil|trunc|roundeven)\.)")
BITS = re.compile(r"^(\s*)(%\S+) = bitcast (double|float) (\S+) to (i64|i32)\s*$")
SIGN = re.compile(r"^(\s*%\S+ = call (double|float) @llvm\.copysign\.f\d+\(\S+ \S+, \S+ )(\S+)\)\s*$")
out, changed = [], 0
for line in open(source).read().split("\n"):
    k = changed
    if mode == "results" and (m := MAKES.match(line)):
        name, ty = m[1], m[2] or m[3]
        raw = f"%fixnan.raw.{k}"
        out += [line.replace(name + " =", raw + " =", 1),
                f"  %fixnan.is.{k} = fcmp uno {ty} {raw}, {raw}",
                f"  {name} = select i1 %fixnan.is.{k}, {ty} {NAN}, {ty} {raw}"]
        changed += 1
    elif mode == "readers" and (m := BITS.match(line)):
        fixed = 0x7FF8000000000000 if m[5] == "i64" else 0x7FC00000
        out += [f"  %fixnan.raw.{k} = bitcast {m[3]} {m[4]} to {m[5]}",
                f"  %fixnan.is.{k} = fcmp uno {m[3]} {m[4]}, {m[4]}",
                f"  {m[2]} = select i1 %fixnan.is.{k}, {m[5]} {fixed}, {m[5]} %fixnan.raw.{k}"]
        changed += 1
    elif mode == "readers" and (m := SIGN.match(line)):
        out += [f"  %fixnan.is.{k} = fcmp uno {m[2]} {m[3]}, {m[3]}",
                f"  %fixnan.sign.{k} = select i1 %fixnan.is.{k}, {m[2]} 0.0, {m[2]} {m[3]}",
                f"{m[1]}%fixnan.sign.{k})"]
        changed += 1
    else:
        out.append(line)
open(target, "w").write("\n".join(out))
print(changed)
