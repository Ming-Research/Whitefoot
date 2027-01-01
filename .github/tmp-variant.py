"""TEMPORARY: makes one wrong variant of the library."""
import sys
L = 'lib/std/'
V = {
    'low-word': (L + 'extended/arithmetic.wf', 'let below = bor(low_nonzero, sticky);', 'let below = band(low_nonzero, sticky);'),
    'far-add': (L + 'extended/arithmetic.wf', 'give True();', 'give False();'),
    'f64-half-least': (L + 'float_text/read.wf', 'kept: 0_u64, dropped: binary.high', 'kept: 1_u64, dropped: binary.high'),
    'hex-tail': (L + 'float_text/extended.wf', 'set beyond = True();', 'set beyond = False();'),
    'truncated': (L + 'float_text/read.wf', 'bor(remains, decimal^.truncated)', 'band(remains, decimal^.truncated)'),
    'first-place': (L + 'float_text/extended.wf', 'if reach < 0_i64 {', 'if reach < 1_i64 {'),
}
path, old, new = V[sys.argv[1]]
text = open(path).read()
assert text.count(old) == 1, text.count(old)
open(path, 'w').write(text.replace(old, new))
