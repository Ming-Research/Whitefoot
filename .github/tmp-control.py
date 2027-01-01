"""TEMPORARY: make one named wrong variant of the library, driver or oracle."""
import pathlib, sys
R, D, X = ("tests/programs/extended_float/reference.py", "tests/programs/extended_float/driver.wf", "lib/std/float_text/extended.wf")
def sub(path, old, new, count=1):
    p = pathlib.Path(path); s = p.read_text(); assert s.count(old) == count, (path, old, s.count(old))
    p.write_text(s.replace(old, new))
v = sys.argv[1]
if v == "capacity-800":
    p = pathlib.Path(X); s = p.read_text(); i = s.index("fn extended_read_decimal("); j = s.index("fn extended_read(")
    p.write_text(s[:i] + s[i:j].replace("::<11520>", "::<800>") + s[j:])
elif v == "oracle-ties-up":
    sub(R, "if 2 * rest > denominator or (2 * rest == denominator and quotient % 2):", "if 2 * rest >= denominator:")
elif v == "missing-reply":
    sub(R, "file.writelines(pair[column] + '\\n' for pair in pairs)", "file.writelines(pair[column] + '\\n' for pair in pairs[column:])")
elif v == "missing-family":
    sub(R, "    'special': special,\n", "")
elif v == "wrong-reply":
    sub(D, "  let is_ceiling = opcode == 67_u8;", "  let is_ceiling = opcode == 68_u8;")
elif v == "f64-timeout":
    sub(D, "alias read_next =", "alias f64_read = std::float_text::f64_read;\nalias read_next =")
    sub(D, "  match accepted(line: line, start: 1_u64, end: end) {\n    None() => {\n      return put_word(out: out, at: 0_u64, word: &word_refused",
        """  match f64_read(input: line, start: 1_u64, end: end) {
    Ok(value: rough) => {
      let scaled = fmul.strict(rough, 1.0e3_f64);
      match cvt.checked::<f64, i64>(scaled) {
        Ok(value: exact) => {
          let given = Some<i64>(value: exact);
          return put_integer(out: out, value: given);
        }
        Err(error: unused_fraction) => {
        }
      }
    }
    Err(error: unused_text) => {
    }
  }
  match accepted(line: line, start: 1_u64, end: end) {\n    None() => {\n      return put_word(out: out, at: 0_u64, word: &word_refused""")
elif v == "f64-no-sticky":
    sub("lib/std/float_text/read.wf", "let below = bor(low_nonzero, binary.beyond);", "let below = low_nonzero;")
elif v == "library-ties-up":
    sub("lib/std/extended/arithmetic.wf", "  return bor(below, odd);", "  return bor(True(), odd);") if False else sub("lib/std/extended/arithmetic.wf", "let odd = odd_bit == 1_u64;", "let odd = odd_bit <= 1_u64;")
elif v == "small-window-writes":
    sub(X, "  if available < total {\n", "  if available < total {\n    if 0_u64 < available {\n      set window^[0_u64] = 48_u8;\n    }\n")
else:
    raise SystemExit(v)
