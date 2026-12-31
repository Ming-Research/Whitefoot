"""Definition-level oracle for the std::float_text operations.

Computes each result directly from its definition with exact rational
arithmetic (no digit-generation algorithm), so it is independent of the
library under test. Standard library only; run with `python3 -I`.

    python3 -I reference.py check N SEED   # compare with Python's own
                                           # correctly rounded repr and %g
    python3 -I reference.py cases          # print the named writer cases
    python3 -I reference.py selfcheck      # exact rounding landmarks
    python3 -I reference.py generate DIR [SCALE]
                                           # write the request and expected
                                           # reply files of every family

`generate` writes FAMILY.in and FAMILY.out into DIR: one request per line for
driver.wf and the reply line it must print. The line formats are those of
driver.wf's handle_line.
"""
import functools
import math
import os
import random
import re
import struct
import sys
from fractions import Fraction as F


def bits(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def decode(d):
    """Sign bit, integer significand m and exponent e with |d| = m * 2^e."""
    b = bits(d)
    biased = (b >> 52) & 2047
    fraction = b & ((1 << 52) - 1)
    if biased == 0:
        return b >> 63, fraction, -1074
    return b >> 63, fraction | (1 << 52), biased - 1075


@functools.lru_cache(maxsize=64)
def interval(d):
    """Exact value x of finite nonzero |d| and its rounding interval.

    Returns (x, low, high, inclusive): the reals v > 0 that round to |d| under
    round-to-nearest-ties-to-even are low < v < high, with both ends included
    exactly when the significand is even. The largest finite value's upper
    neighbour is the candidate 2^1024, as in OP-6.
    """
    _, m, e = decode(d)
    x = F(m) * F(2) ** e
    if m == (1 << 52) and e > -1074:
        low = x - F(2) ** (e - 2)
    else:
        low = x - F(2) ** (e - 1)
    high = x + F(2) ** (e - 1)
    return x, low, high, m % 2 == 0


def inside(v, low, high, inclusive):
    return low <= v <= high if inclusive else low < v < high


@functools.lru_cache(maxsize=None)
def power10(k):
    return F(10) ** k


@functools.lru_cache(maxsize=64)
def floor_log10(v):
    k = len(str(v.numerator)) - len(str(v.denominator))
    while power10(k) > v:
        k -= 1
    while power10(k + 1) <= v:
        k += 1
    return k


@functools.lru_cache(maxsize=None)
def shortest(d):
    """(c, n, q) for finite nonzero d: least n, then nearest, then even c."""
    x, low, high, inclusive = interval(d)
    k = floor_log10(x)
    # The three denominators are powers of two, so the largest is common.
    common = max(value.denominator for value in (x, low, high))
    for n in range(1, 18):
        # Over one denominator, x, low, high and 10^(k - n) are integers.
        unit = power10(k - n)
        exact = x.numerator * (common // x.denominator) * unit.denominator
        least = low.numerator * (common // low.denominator) * unit.denominator
        most = high.numerator * (common // high.denominator) * unit.denominator
        step = unit.numerator * common
        best = None
        for q in (k - n, k - n + 1, k - n + 2):
            first = max(-(-least // step), 10 ** (n - 1))
            last = min(most // step, 10 ** n - 1)
            for c in range(first, last + 1):
                v = c * step
                if inside(v, least, most, inclusive):
                    key = (abs(v - exact), c % 2)
                    if best is None or key < best[0]:
                        best = (key, c, q)
            step *= 10
        if best:
            return best[1], n, best[2]
    raise AssertionError('no 17-digit candidate')


@functools.lru_cache(maxsize=None)
def significant(d, p):
    """(c, p, q) for finite nonzero d rounded to p significant digits."""
    x = interval(d)[0]
    q = floor_log10(x) - p + 1
    unit = power10(q)
    # x / 10^q as one integer quotient; doubling the remainder finds the half.
    divisor = x.denominator * unit.numerator
    c, rest = divmod(x.numerator * unit.denominator, divisor)
    if 2 * rest > divisor or (2 * rest == divisor and c % 2 == 1):
        c += 1
    if c == 10 ** p:
        c //= 10
        q += 1
    return c, p, q


def general(negative, c, count, q, precision):
    """The proposed general layout: C's %.Pg layout of (-1)^negative c 10^q."""
    sign = '-' if negative else ''
    if c == 0:
        return sign + '0'
    digits = str(c).rjust(count, '0')
    lead = q + count - 1
    digits = digits.rstrip('0')
    if -4 <= lead < precision:
        if lead >= 0:
            whole = digits[:lead + 1].ljust(lead + 1, '0')
            part = digits[lead + 1:]
        else:
            whole = '0'
            part = '0' * (-lead - 1) + digits
        return sign + whole + ('.' + part if part else '')
    rest = '.' + digits[1:] if len(digits) > 1 else ''
    mark = '-' if lead < 0 else '+'
    return sign + digits[0] + rest + 'e' + mark + '%02d' % abs(lead)


def shortest_text(d):
    negative = bits(d) >> 63
    if d == 0:
        return general(negative, 0, 1, 0, 17)
    c, n, q = shortest(d)
    return general(negative, c, n, q, 17)


def significant_text(d, p):
    negative = bits(d) >> 63
    if d == 0:
        return general(negative, 0, 1, 0, p)
    c, n, q = significant(d, p)
    return general(negative, c, n, q, p)


def random_double(rng):
    while True:
        b = rng.getrandbits(64)
        if (b >> 52) & 2047 != 2047 and b & ~(1 << 63):
            return struct.unpack('<d', struct.pack('<Q', b))[0]


def check(count, seed):
    rng = random.Random(seed)
    failures = 0
    for _ in range(count):
        d = random_double(rng)
        if shortest_text(d) != general(*shortest_from_repr(d)):
            failures += 1
            print('shortest', d.hex())
        for p in (1, 6, 14, 17):
            if significant_text(d, p) != '%.*g' % (p, d):
                failures += 1
                print('significant', p, d.hex())
        for text in (repr(d), '%.*g' % (17, d)):
            if read_expected(text) != 'ok ' + hex16(bits(float(text))):
                failures += 1
                print('read', text)
    print('inputs', count, 'failures', failures)
    return failures


def shortest_from_repr(d):
    """Python's repr digits (David Gay's shortest) as (negative, c, n, q, 17)."""
    if d == 0:
        return bits(d) >> 63, 0, 1, 0, 17
    text = repr(abs(d))
    mantissa, _, exponent = text.partition('e')
    whole, _, part = mantissa.partition('.')
    part = '' if part == '0' else part
    digits = (whole + part).lstrip('0')
    q = (int(exponent) if exponent else 0) - len(part)
    trimmed = digits.rstrip('0')
    q += len(digits) - len(trimmed)
    return bits(d) >> 63, int(trimmed), len(trimmed), q, 17


CASES = [
    ('0.1', 0.1), ('0.1 + 0.2', 0.1 + 0.2), ('1/3', 1 / 3), ('1e17', 1e17),
    ('1e16', 1e16), ('-0.0', -0.0), ('0.0', 0.0),
    ('smallest subnormal', 5e-324), ('largest subnormal', 2.225073858507201e-308),
    ('smallest normal', 2.0 ** -1022), ('largest finite', 1.7976931348623157e308),
    ('2^53 - 1', 2.0 ** 53 - 1), ('2^53', 2.0 ** 53), ('2^53 + 2', 2.0 ** 53 + 2),
    ('2^62', 2.0 ** 62), ('2^62 + 1024', 2.0 ** 62 + 1024),
    ('2^63', 2.0 ** 63), ('1e23', 1e23), ('9.66e21', 9.66e21),
    ('1e-5', 1e-5), ('1e-7', 1e-7), ('123456789012345', 123456789012345.0),
    ('99999999999999.5', 99999999999999.5),
]

DECIMAL = re.compile(
    r'([+-]?)(?:([0-9]+)(?:\.([0-9]*))?|\.([0-9]+))(?:[eE]([+-]?[0-9]+))?')

FRACTION_MASK = (1 << 52) - 1


def double_of(pattern):
    return struct.unpack('<d', struct.pack('<Q', pattern))[0]


def hex16(pattern):
    return '%016x' % pattern


def finite_pattern(pattern):
    return ((pattern >> 52) & 2047) != 2047


def digits_of(match):
    """The integer and fraction digits of a DECIMAL match, and its exponent."""
    whole = match.group(2) or ''
    fraction = match.group(3) or match.group(4) or ''
    exponent = int(match.group(5)) if match.group(5) else 0
    return whole, fraction, exponent


def round_binary64(value):
    """Positive exact rational -> ('kind', unsigned binary64 bits).

    Select the binary binade by exact integer comparisons, quantize at its
    53-bit spacing (or the subnormal spacing 2^-1074), and round the integer
    quotient to nearest, ties to even. The 2^1024 candidate becomes infinity.
    No host floating-point conversion participates in the answer.
    """
    numerator, denominator = value.numerator, value.denominator
    exponent = numerator.bit_length() - denominator.bit_length()
    if exponent >= 0:
        if numerator < denominator << exponent:
            exponent -= 1
    elif numerator << -exponent < denominator:
        exponent -= 1
    spacing = max(exponent - 52, -1074)
    if spacing < 0:
        numerator <<= -spacing
    else:
        denominator <<= spacing
    coefficient, remainder = divmod(numerator, denominator)
    twice = 2 * remainder
    if twice > denominator or (twice == denominator and coefficient % 2):
        coefficient += 1
    if coefficient == 0:
        return 'underflow', 0
    if coefficient == 1 << 53:
        coefficient >>= 1
        spacing += 1
    leading = spacing + 52
    if leading >= 1024:
        return 'overflow', 0x7ff0000000000000
    if coefficient < 1 << 52:
        return 'ok', coefficient
    return 'ok', ((leading + 1023) << 52) | (coefficient - (1 << 52))


def read_result(text):
    """Decimal syntax -> class and signed bits, entirely from exact integers."""
    match = DECIMAL.fullmatch(text)
    if match is None:
        return 'syntax', None
    whole, fraction, exponent = digits_of(match)
    sign = (1 << 63) if match.group(1) == '-' else 0
    significand = int(whole + fraction)
    if significand == 0:
        return 'ok', sign
    scale = exponent - len(fraction)
    size = len(str(significand)) + scale
    if size - 1 >= 309:
        return 'overflow', sign | 0x7ff0000000000000
    if size <= -324:
        return 'underflow', sign
    value = significand * power10(scale)
    kind, pattern = round_binary64(value)
    return kind, sign | pattern


def read_expected(text):
    """The reply for R<text>, including the exact ties-even binary64 value."""
    kind, pattern = read_result(text)
    if kind == 'syntax':
        return 'syntax'
    return kind + ' ' + hex16(pattern)


def selfcheck():
    """Independent bit patterns protect rounding and nonfinite classification."""
    for sign in (0, 1 << 63):
        infinity = sign | 0x7ff0000000000000
        for payload in (0, 1, 1 << 51):
            pattern = infinity | payload
            expected = 'nan' if payload else ('-inf' if sign else 'inf')
            for reply in (shortest_reply(pattern), significant_reply(pattern, 14)):
                if reply != expected:
                    raise SystemExit(f'{pattern:016x}: expected {expected}, got {reply}')
    if window_reply(bits(1.0), 0) != 'small 0000000000000001':
        raise SystemExit('window replies must include the full required length')
    landmarks = [
        ('0', 'ok 0000000000000000'),
        ('-0e99999999999999999999', 'ok 8000000000000000'),
        ('0.1', 'ok 3fb999999999999a'),
        ('9007199254740993', 'ok 4340000000000000'),
        ('9007199254740995', 'ok 4340000000000002'),
        ('9007199254740993.' + '0' * 1000 + '1', 'ok 4340000000000001'),
        ('2.4703282292062327e-324', 'underflow 0000000000000000'),
        ('2.4703282292062328e-324', 'ok 0000000000000001'),
        ('-1e-400', 'underflow 8000000000000000'),
        ('1.7976931348623158e308', 'ok 7fefffffffffffff'),
        ('1.7976931348623159e308', 'overflow 7ff0000000000000'),
        ('-1e400', 'overflow fff0000000000000'),
        ('1e+', 'syntax'),
    ]
    for text, expected in landmarks:
        actual = read_expected(text)
        if actual != expected:
            raise SystemExit('read oracle landmark %r: expected %s, got %s' %
                             (text[:60], expected, actual))
    for pattern in (0, 1, 2, 0x000fffffffffffff, 0x3ff0000000000000,
                    0x3ff0000000000001, 0x7fefffffffffffff):
        tie = pattern if pattern % 2 == 0 else pattern + 1
        kind = 'overflow' if tie == 0x7ff0000000000000 else (
            'underflow' if tie == 0 else 'ok')
        actual = read_expected(midpoint_text(pattern))
        expected = kind + ' ' + hex16(tie)
        if actual != expected:
            raise SystemExit('read oracle midpoint %s: expected %s, got %s' %
                             (hex16(pattern), expected, actual))


def nonfinite_text(pattern):
    sign = '-' if pattern >> 63 else ''
    return sign + 'inf' if (pattern & FRACTION_MASK) == 0 else 'nan'


def shortest_reply(pattern):
    if not finite_pattern(pattern):
        return nonfinite_text(pattern)
    value = double_of(pattern)
    digits = (0, 1, 0) if value == 0 else shortest(value)
    return general(pattern >> 63, *digits, 17) + tuple_suffix(pattern, digits)


def significant_reply(pattern, precision):
    if not finite_pattern(pattern):
        return nonfinite_text(pattern)
    value = double_of(pattern)
    digits = (0, 1, 0) if value == 0 else significant(value, precision)
    return general(pattern >> 63, *digits, precision) + tuple_suffix(pattern, digits)


def tuple_suffix(pattern, digits):
    """The complete public FloatDigits value, not hidden by layout trimming."""
    coefficient, count, exponent = digits
    fields = (pattern >> 63, coefficient, count, exponent & ((1 << 64) - 1))
    return '|' + ' '.join(hex16(field) for field in fields)


def window_reply(pattern, capacity):
    text = shortest_text(double_of(pattern))
    if len(text) <= capacity:
        return text
    return 'small ' + hex16(len(text))


def read_pair(text):
    reply = read_expected(text)
    # Python also accepts whitespace, underscores and nonfinite names.
    # The module accepts only decimal tokens consuming the entire window.
    expected = 'syntax'
    if text.isascii() and text.strip() == text and set(text) <= set('0123456789eE+-.'):
        try:
            value = float(text)
        except ValueError:
            pass
        else:
            mantissa = text.lower().partition('e')[0]
            if math.isinf(value):
                kind = 'overflow'
            elif value == 0 and any(c in '123456789' for c in mantissa):
                kind = 'underflow'
            else:
                kind = 'ok'
            expected = f'{kind} {bits(value):016x}'
    if reply != expected:
        raise SystemExit(f'read {text!r}: expected {expected}, got {reply}')
    return 'R' + text, reply


def shortest_pair(pattern):
    return 'S' + hex16(pattern), shortest_reply(pattern)


def significant_pair(pattern, precision):
    return ('G%02d' % precision + hex16(pattern),
            significant_reply(pattern, precision))


def window_pair(pattern, capacity):
    return ('W%02d' % capacity + hex16(pattern),
            window_reply(pattern, capacity))


def midpoint_text(pattern):
    """The exact decimal text of the midpoint between a positive finite
    double and its successor."""
    _, significand, exponent = decode(double_of(pattern))
    numerator = 2 * significand + 1
    exponent -= 1
    if exponent >= 0:
        return str(numerator * 2 ** exponent)
    places = -exponent
    digits = str(numerator * 5 ** places).rjust(places + 1, '0')
    return digits[:-places] + '.' + digits[-places:]


def named_reads():
    texts = [
        '9007199254740993', '9007199254740995',
        '9007199254740993.' + '0' * 1000 + '1', '9007199254740993.' + '0' * 1000,
        '2.4703282292062327e-324', '2.4703282292062328e-324', '-1e-400',
        '1.7976931348623158e308', '1.7976931348623159e308', '-1e400',
        '0e99999999999999999999', '-0e-99999999999999999999',
        '1e99999999999999999999', '-1e-99999999999999999999',
        '-0', '1.', '.5', '+.5e-3',
        '0.1000000000000000055511151231257827021181583404541015625',
        '', '.', '+', 'e5', '1e', '1e+', '1.2.3', ' 1', '1 ', '0x10', 'inf',
        'nan', '-', '+-1', '1e5.5', '1.e5', '.e5', '--1', '1e-', '1ee5',
        '0', '0.0', '-0.0', '+0', '1e22', '1e23', '3e22', '123456789012345',
        '1234567890123456789012', '5e-324', '1e-5', '+1', '1E5', '1e+5',
        '00012.5000', '0.000000000000000000000000000001e30',
        '123456789012345678901234567890e-20', '1e308', '1e309',
        '4.9406564584124654e-324', '2.2250738585072011e-308',
        '2.2250738585072014e-308', '0.' + '0' * 400 + '1e400',
        '999999999999999e22', '999999999999999e-22',
        '9999999999999999e22', '999999999999999e23',
        '100000000000000e-22', '100000000000000e-23',
        '1' + '0' * 2000 + 'e-2000',
        '-1' + '0' * 2000 + 'e-2000',
        '0.' + '0' * 2000 + '1e2001',
        '-0.' + '0' * 2000 + '1e2001',
    ]
    for exponent in ('9999999999', '10000000000',
                     '99999999999999999999', '100000000000000000000',
                     '100000000000000000001'):
        for sign in ('', '-'):
            texts.extend((sign + '1e' + exponent, sign + '1e-' + exponent,
                          sign + '0e' + exponent, sign + '0e-' + exponent))
    # A 17-digit mantissa exceeds the fast path's limit. Exercise both
    # normalization directions at every selected depth and across the cap.
    for depth in range(1, 21):
        for point in (-depth, depth):
            texts.append(f'12345678901234567e{point - 17}')
    pairs = [read_pair(text) for text in texts]
    for name, d in CASES:
        if math.isinf(d) or d != d:
            continue
        pair = read_pair(shortest_text(d))
        if pair[1] != 'ok ' + hex16(bits(d)):
            raise SystemExit('the shortest text of %s does not read back' % name)
        pairs.append(pair)
    return pairs


def named_writes():
    patterns = [bits(d) for _, d in CASES]
    patterns += [0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
                 0xfff8000000000000, 0x7ff0000000000001, 0xfff0000000000001,
                 bits(-1.5), bits(-1e300), bits(1e300)]
    pairs = []
    for pattern in patterns:
        pairs.append(shortest_pair(pattern))
        pairs.append(significant_pair(pattern, 17))
        pairs.append(significant_pair(pattern, 14))
    for value, precision in [
            (2.5, 1), (0.125, 2), (0.375, 2), (0.5, 1), (1.5, 1), (9.5, 1),
            (-2.5, 1), (-0.125, 2), (-0.375, 2), (-99.5, 2),
            (99.5, 2), (0.000123456, 3), (123456789.0, 3), (1e-4, 1),
            (1e-5, 1), (0.0001234, 2), (100.0, 1), (100000.0, 6),
            (1000000.0, 6), (1e16, 17), (1e17, 17), (123456789012345678.0, 17),
            (0.0, 1), (-0.0, 17), (1e300, 1), (5e-324, 1), (1.7976931348623157e308, 1)]:
        pairs.append(significant_pair(bits(value), precision))
    for precision in range(1, 18):
        if precision not in (1, 6, 14, 17):
            pairs.append(significant_pair(bits(1 / 3), precision))
    for value, capacities in [
            (-2.2250738585072014e-308, (0, 1, 23, 24, 25, 60)),
            (1.0, (0, 1, 2, 3, 4)), (0.1, (2, 3, 4)), (-1e23, (4, 5, 6)),
            (0.0, (0, 1, 2)), (-0.0, (1, 2, 3))]:
        for capacity in capacities:
            pairs.append(window_pair(bits(value), capacity))
    return pairs


def sweep_random(count):
    rng = random.Random(1)
    pairs = []
    for _ in range(count):
        d = random_double(rng)
        pattern = bits(d)
        short = shortest_pair(pattern)
        pairs.append(short)
        for precision in (1, 6, 14, 17):
            pairs.append(significant_pair(pattern, precision))
        for text in (short[1].partition('|')[0], '%.17g' % d):
            pair = read_pair(text)
            if pair[1] != 'ok ' + hex16(pattern):
                raise SystemExit('%r does not read back to %s' % (text, d.hex()))
            pairs.append(pair)
    return pairs


def sweep_decimal_reads():
    return [read_pair('%de%d' % (m, e))
            for m in range(1, 1000) for e in range(-30, 31)]


def sweep_decimal_writes():
    pairs = []
    for m in range(1, 1000):
        for e in range(-30, 31):
            kind, pattern = read_result('%de%d' % (m, e))
            if kind != 'ok':
                raise SystemExit('the decimal grid must contain finite nonzero values')
            pairs.append(shortest_pair(pattern))
            pairs.append(significant_pair(pattern, 14))
    return pairs


def sweep_powers():
    pairs = []
    for k in range(-1074, 1024):
        pattern = bits(math.ldexp(1.0, k))
        for neighbour in (pattern - 1, pattern, pattern + 1):
            if finite_pattern(neighbour):
                pairs.append(shortest_pair(neighbour))
                pairs.append(significant_pair(neighbour, 17))
    return pairs


def sweep_midpoints(random_count):
    rng = random.Random(2)
    patterns = [
        0x0000000000000001, 0x0000000000000002, 0x0000000000000003,
        0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000,
        0x3fefffffffffffff, 0x433fffffffffffff, 0x4340000000000000,
        0x4340000000000001, 0x7fefffffffffffff, bits(0.1), bits(1e23),
        bits(1e22), bits(5e-324 * 1024.0)]
    patterns += [bits(random_double(rng)) & ~(1 << 63)
                 for _ in range(random_count)]
    pairs = []
    for pattern in patterns:
        text = midpoint_text(pattern)
        point = '' if '.' in text else '.'
        pairs.append(read_pair(text))
        pairs.append(read_pair(text + point + '0' * 1000))
        pairs.append(read_pair(text + point + '0' * 1000 + '1'))
        pairs.append(read_pair('-' + text))
    return pairs


def check_writers(families):
    """Cross-check the actual writer inputs, including values used only by G or W."""
    writers = {}
    for _, pairs in families:
        for request, reply in pairs:
            if request.startswith('R'):
                continue
            pattern = int(request[-16:], 16)
            if finite_pattern(pattern):
                writers.setdefault(pattern, {})[request[:-16]] = reply
    for pattern, replies in writers.items():
        value = double_of(pattern)
        sign, coefficient, count, exponent, _ = shortest_from_repr(value)
        expected = (sign, coefficient, count, exponent % (1 << 64))
        shortest_line = replies['S'] if 'S' in replies else shortest_reply(pattern)
        fields = shortest_line.partition('|')[2].split()
        actual = tuple(int(field, 16) for field in fields)
        if actual != expected:
            raise SystemExit(f'shortest {pattern:016x}: repr {value!r}, got {actual}')
        for precision in (1, 6, 14, 17):
            expected = format(value, f'.{precision}g')
            key = f'G{precision:02d}'
            actual = (replies[key].partition('|')[0] if key in replies
                      else significant_text(value, precision))
            if actual != expected:
                raise SystemExit(f'{pattern:016x} precision {precision}: expected {expected}, got {actual}')


def generate(directory, scale):
    os.makedirs(directory, exist_ok=True)
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    families = [
        ('named_read', named_reads()),
        ('named_write', named_writes()),
        ('sweep_random', sweep_random(10000 * scale)),
        ('sweep_decimal_reads', sweep_decimal_reads()),
        ('sweep_decimal_writes', sweep_decimal_writes()),
        ('sweep_powers', sweep_powers()),
        ('sweep_midpoints', sweep_midpoints(100 * scale)),
    ]
    grid = 999 * 61
    sizes = {
        'sweep_random': 7 * 10000 * scale,
        'sweep_decimal_reads': grid,
        'sweep_decimal_writes': 2 * grid,
        'sweep_powers': 2 * 3 * (1024 + 1074),
        'sweep_midpoints': 4 * (15 + 100 * scale),
    }
    if len(CASES) != 23:
        raise SystemExit('incomplete named float cases')
    for name, pairs in families:
        if name in sizes and len(pairs) != sizes[name]:
            raise SystemExit(f'{name}: expected {sizes[name]} requests, got {len(pairs)}')
    check_writers(families)
    for name, pairs in families:
        with open(os.path.join(directory, name + '.in'), 'w',
                  newline='\n') as requests, \
                open(os.path.join(directory, name + '.out'), 'w',
                     newline='\n') as replies:
            for request, reply in pairs:
                if len(request) >= 4000 or '\n' in request:
                    raise SystemExit('a request of %s is too long' % name)
                requests.write(request + '\n')
                replies.write(reply + '\n')


if __name__ == '__main__':
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    if sys.argv[1] == 'check':
        sys.exit(1 if check(int(sys.argv[2]), int(sys.argv[3])) else 0)
    if sys.argv[1] == 'selfcheck':
        selfcheck()
        sys.exit(0)
    if sys.argv[1] == 'generate':
        generate(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1)
        sys.exit(0)
    for name, d in CASES:
        print('|', name, '|', d.hex(), '|', shortest_text(d), '|',
              significant_text(d, 17), '|', significant_text(d, 14), '|')
