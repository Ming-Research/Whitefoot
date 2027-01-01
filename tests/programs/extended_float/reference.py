"""Definition-level oracle for std::extended and its text in std::float_text.

Every expected reply is computed from the definition of the x87 80-bit
format with exact rational arithmetic: a result is the exact value rounded
once to the nearest multiple of its spacing, ties to even. Nothing here
follows the library's algorithms. Standard library only; run with
`python3 -I`.

    python3 -I reference.py selfcheck      # landmarks not computed here
    python3 -I reference.py generate DIR [FAMILY...]
                                           # write the request and expected
                                           # reply files of the families
                                           # named, or of every family

`generate` writes FAMILY.in and FAMILY.out into DIR: one request per line for
driver.wf, and for long_double.c, and the reply line it must print. The line
formats are those of driver.wf's handle_line.
"""
import os
import random
import re
import sys
from fractions import Fraction as F

sys.set_int_max_str_digits(0)

LEADING = 1 << 63
ALL_ONES = (1 << 64) - 1


class Value:
    """A number of the format: sign, exponent field and significand."""

    def __init__(self, sign, field, significand):
        self.sign, self.field, self.significand = sign, field, significand

    def is_nan(self):
        return self.field == 32767 and self.significand != LEADING

    def is_infinite(self):
        return self.field == 32767 and self.significand == LEADING

    def magnitude(self):
        return F(self.significand) * power2(max(self.field, 1) - 16446)

    def exact(self):
        return -self.magnitude() if self.sign else self.magnitude()

    def words(self):
        if self.is_nan():
            return 'nan'
        return '%04x %016x' % (self.sign << 15 | self.field, self.significand)

    def text(self):
        """Text that denotes exactly this number and needs no rounding."""
        sign = '-' if self.sign else ''
        if self.is_nan():
            return 'nan'
        if self.is_infinite():
            return sign + 'inf'
        return '%s0x%xp%d' % (sign, self.significand, max(self.field, 1) - 16446)


def power2(k):
    return F(1 << k) if k >= 0 else F(1, 1 << -k)


def nearest(numerator, denominator):
    """The integer nearest to a nonnegative quotient, ties to even."""
    quotient, rest = divmod(numerator, denominator)
    if 2 * rest > denominator or (2 * rest == denominator and quotient % 2):
        quotient += 1
    return quotient


def infinity(sign):
    return Value(sign, 32767, LEADING)


def zero(sign):
    return Value(sign, 0, 0)


def undefined():
    return Value(0, 32767, 3 << 62)


def rounded(sign, magnitude):
    """The number nearest to a positive rational, infinity from 2^16384 on."""
    n, d = magnitude.numerator, magnitude.denominator
    top = n.bit_length() - d.bit_length()
    if (n << -top if top < 0 else n) < (d << top if top > 0 else d):
        top -= 1
    # 2^top <= magnitude < 2^(top + 1), and the significand has 64 bits.
    spacing = max(top - 63, -16445)
    if spacing < 0:
        significand = nearest(n << -spacing, d)
    else:
        significand = nearest(n, d << spacing)
    if significand == 1 << 64:
        significand, spacing = LEADING, spacing + 1
    if significand < LEADING:
        return Value(sign, 0, significand)
    field = spacing + 16446
    return infinity(sign) if field >= 32767 else Value(sign, field, significand)


def settle(value, zero_sign):
    """An exact rational as a number; a zero takes the sign given."""
    if value == 0:
        return zero(zero_sign)
    return rounded(1 if value < 0 else 0, abs(value))


def add(a, b):
    if a.is_nan() or b.is_nan():
        return undefined()
    if a.is_infinite() or b.is_infinite():
        if a.is_infinite() and b.is_infinite() and a.sign != b.sign:
            return undefined()
        return infinity(a.sign if a.is_infinite() else b.sign)
    both = a.sign and b.sign
    return settle(a.exact() + b.exact(), 1 if both else 0)


def subtract(a, b):
    return add(a, b if b.is_nan() else Value(1 - b.sign, b.field, b.significand))


def multiply(a, b):
    sign = a.sign ^ b.sign
    if a.is_nan() or b.is_nan():
        return undefined()
    if a.is_infinite() or b.is_infinite():
        if a.significand == 0 or b.significand == 0:
            return undefined()
        return infinity(sign)
    return settle(a.exact() * b.exact(), sign)


def divide(a, b):
    sign = a.sign ^ b.sign
    if a.is_nan() or b.is_nan() or (a.is_infinite() and b.is_infinite()):
        return undefined()
    if a.is_infinite():
        return infinity(sign)
    if b.is_infinite():
        return zero(sign)
    if b.significand == 0:
        return undefined() if a.significand == 0 else infinity(sign)
    return settle(a.exact() / b.exact(), sign)


def ceiling(a):
    if a.is_nan() or a.is_infinite():
        return a
    value = a.exact()
    return settle(F(-(-value.numerator // value.denominator)), a.sign)


def whole(a):
    """The integer toward zero as 64 bits, or None outside i64."""
    if a.is_nan() or a.is_infinite():
        return None
    value = a.magnitude()
    integer = value.numerator // value.denominator
    if a.sign:
        integer = -integer
    return integer if -(1 << 63) <= integer < 1 << 63 else None


def fixed(a, places):
    """C's %.{places}Lf text."""
    if a.is_nan():
        return 'nan'
    sign = '-' if a.sign else ''
    if a.is_infinite():
        return sign + 'inf'
    value = a.magnitude()
    digits = str(nearest(value.numerator * 10 ** places, value.denominator))
    digits = digits.rjust(places + 1, '0')
    cut = len(digits) - places
    return sign + digits[:cut] + ('.' + digits[cut:] if places else '')


DECIMAL = re.compile(r'([+-]?)([0-9]*)(?:\.([0-9]*))?(?:[eE]([+-]?[0-9]+))?')
HEXADECIMAL = re.compile(
    r'([+-]?)0[xX]([0-9a-fA-F]*)(?:\.([0-9a-fA-F]*))?(?:[pP]([+-]?[0-9]+))?')
WORD = re.compile(r'([+-]?)(inf|infinity|nan)', re.IGNORECASE)


def read(text):
    """The class of a text and the number it denotes, rounded once."""
    word = WORD.fullmatch(text)
    if word:
        if word.group(2).lower() == 'nan':
            return 'ok', undefined()
        return 'ok', infinity(1 if word.group(1) == '-' else 0)
    match, base, step, unit = HEXADECIMAL.fullmatch(text), 16, 4, 2
    if match is None:
        match, base, step, unit = DECIMAL.fullmatch(text), 10, 1, 10
    if match is None:
        return 'syntax', None
    front, back = match.group(2), match.group(3) or ''
    if not front + back:
        return 'syntax', None
    sign = 1 if match.group(1) == '-' else 0
    coefficient = int(front + back, base)
    if coefficient == 0:
        return 'ok', zero(sign)
    scale = int(match.group(4) or 0) - step * len(back)
    # The magnitude is at least base-unit^(size - 1) and below unit^size.
    size = scale + (len(str(coefficient)) if unit == 10 else coefficient.bit_length())
    if size > 20000:
        return 'overflow', infinity(sign)
    if size < -20000:
        return 'underflow', zero(sign)
    power = F(unit) ** scale
    value = rounded(sign, coefficient * power)
    if value.is_infinite():
        return 'overflow', value
    if value.significand == 0:
        return 'underflow', value
    return 'ok', value


def read_reply(text):
    kind, value = read(text)
    return kind if value is None else kind + ' ' + value.words()


def integer_reply(value):
    return 'none' if value is None else '%016x' % (value & ALL_ONES)


def accepted(text):
    """What Redis's string2ld gives: a number, or None where it refuses."""
    kind, value = read(text)
    return None if kind != 'ok' or value.is_nan() else value


def timeout_reply(text):
    value = accepted(text)
    if value is None:
        return 'refused'
    return integer_reply(whole(ceiling(multiply(value, exactly(1000)))))


def increment_reply(left, right):
    a, b = accepted(left), accepted(right)
    return 'refused' if a is None or b is None else fixed(add(a, b), 17)


def exactly(integer):
    return settle(F(integer), 0)


OPERATIONS = {'+': add, '-': subtract, '*': multiply, '/': divide}


def operation(name, a, b):
    return '%s%s %s' % (name, a.text(), b.text()), OPERATIONS[name](a, b).words()


def reading(text):
    return 'R' + text, read_reply(text)


def ceiled(a):
    return 'C' + a.text(), ceiling(a).words()


def converted(a):
    return 'I' + a.text(), integer_reply(whole(a))


def given(integer):
    return 'N%016x' % (integer & ALL_ONES), exactly(integer).words()


def writing(a, places):
    return 'F%d %s' % (places, a.text()), fixed(a, places)


def window(a, places, capacity):
    text = fixed(a, places)
    reply = text if len(text) <= capacity else 'small %016x' % len(text)
    return 'W%d %d %s' % (places, capacity, a.text()), reply


def timeout(text):
    return 'T' + text, timeout_reply(text)


def increment(left, right):
    return 'J%s %s' % (left, right), increment_reply(left, right)


def redis():
    """Every number the incr, hash, list and zset suites of Redis 7.2.16 give
    INCRBYFLOAT, HINCRBYFLOAT and the blocking timeouts, the last as text."""
    forty_first = repr(1 / 41)
    for left, right in [
            ('0', '1'), ('1', '0.25'), ('1.5', '1.5'), ('17179869184', '1.5'),
            ('17179869184', '17179869184'), ('0', '+inf'), ('1', '-1.1'),
            ('0', forty_first), (forty_first, '-' + forty_first),
            ('0', '2.5'), ('2.5', '3.5'), ('1', '2.5'), ('100', '2.5'),
            ('17179869184', '1'), ('0', '0.000005'), ('0', '0.0000005'),
            ('0', '1.23'), ('1.23', '0.77'), ('2', '-0.1'), ('1', '1.0'),
            ('nan', '1'), ('-inf', '1'), ('inf', '1')]:
        yield increment(left, right)
    # "No negative zero" adds the second number to what the first add stored.
    stored = increment(forty_first, '0')[1]
    yield increment(stored, '-' + forty_first)
    for text in ['    11', '11    ', ' 11 ', ' 11', '11 ', '1\0', '1\x002', '1\0 2']:
        yield reading(text)
    for text in ['-1', '0', '0.001', '0.01', '0.1', '1', '2', '3', '5', '10',
                 '0x7FFFFFFFFFFFFF']:
        yield timeout(text)


def timeouts():
    for thousandths in range(1, 3000):
        yield timeout('%d.%03d' % divmod(thousandths, 1000))
    for text in ['0.00100000000000000001', '9223372036854775.807',
                 '9223372036854775.806', '9223372036854775.8069',
                 '9223372036854775.808', '-9223372036854775.808',
                 '-9223372036854775.809', '9007199254740.993', '3e-4951', '1e-5000',
                 '1e5000', '1e4931', 'nan', 'inf', '-inf', '-0.0001', '-0', 'x', '1 ']:
        yield timeout(text)


SYNTAX = [
    '', '+', '-', '.', '+.', '0x', '0X.', '0xp1', '-0x', '1e', '1e+', '.e1', '1p3',
    '0x1p', '0x1p-', '0x1e5', '0x1g', 'infi', 'infinit', 'infinityx', 'in', 'nan(1)', 'nanx',
    '+nan', '-nan', 'NaN', 'nan', 'INF', '-Infinity', '+iNf', 'inf', '-inf', 'jnf', 'oan',
    '1_0', '1 ', ' 1', '\t1', '1\0', '1..2', '0x1..2', '00x1', '+-1', '--1', '1e5.0', 'x1',
    '0x1.8p-16445', '0x1p-16446', '0x1.0001p-16446', '0x1p+99999999999999999999999',
    '0x1p-99999999999999999999999', '0x0p99999', '-0x0.0p-9', '-0', '+0.0', '-.0e5', '1.',
    '.5', '0x.8', '0x8.', '1E3', '1e-3', '0e99999999999999999999', '0XABCDEFabcdef.fP-3',
    '1' + '0' * 5000, '0.' + '0' * 5000 + '1', '1' + '0' * 6000 + 'e-6000',
    '0.' + '0' * 6000 + '1e6000', '0x' + '0' * 50 + '1', '0x1' + '0' * 5000,
    '0x1' + '0' * 5000 + 'p-20000', '0x0.' + '0' * 5000 + '1p20000',
    '1e18446744073709551616', '1e-18446744073709551616', '340282366920938463463374607431768211456',
]


def boundary_text(field, significand, change):
    """Decimal text of the midpoint above a number, or of a neighbour of that
    midpoint one unit away in a further digit."""
    coefficient, scale = 2 * significand + 1, max(field, 1) - 16447
    if scale >= 0:
        digits, ten = coefficient << scale, 0
    else:
        digits, ten = coefficient * 5 ** -scale, scale
    if change:
        digits, ten = digits * 10 + change, ten - 1
    return digits, ten


EDGES = [
    (0, 0), (0, 1), (0, 2), (0, LEADING - 2), (0, LEADING - 1), (1, LEADING),
    (1, ALL_ONES - 1), (1, ALL_ONES), (2, LEADING), (16383, LEADING), (16383, LEADING + 1),
    (16382, ALL_ONES), (16445, ALL_ONES), (16446, LEADING), (16446, ALL_ONES),
    (16447, LEADING), (32765, ALL_ONES), (32766, LEADING), (32766, ALL_ONES - 1),
    (32766, ALL_ONES),
]


def reads():
    for text in SYNTAX:
        yield reading(text)
    for field, significand in EDGES:
        for change in (-1, 0, 1):
            digits, ten = boundary_text(field, significand, change)
            for sign in ('', '-'):
                yield reading('%s%de%d' % (sign, digits, ten))
        digits, ten = boundary_text(field, significand, 0)
        yield reading('%d%s1e%d' % (digits, '0' * 3000, ten - 3001))
        yield reading(fixed_point(digits, ten))
    rng = random.Random(151)
    for _ in range(60):
        field = rng.randrange(15000, 17800)
        significand = LEADING | rng.getrandbits(63)
        for change in (-1, 0, 1):
            yield reading('%de%d' % boundary_text(field, significand, change))
    for _ in range(600):
        digits = str(rng.getrandbits(rng.randrange(1, 130)))
        cut = rng.randrange(len(digits) + 1)
        exponent = rng.choice([rng.randrange(-30, 31), rng.randrange(-4990, 4950)])
        yield reading('%s%s.%se%d' % (rng.choice(['', '-', '+']), digits[:cut], digits[cut:],
                                      exponent))
    for _ in range(600):
        digits = '%x' % rng.getrandbits(rng.choice([63, 64, 65, 66, 100, 128, 132, 200]))
        if rng.randrange(2):
            # A tail of one bit after 64 kept ones: a tie, or just above one.
            digits = '%x' % ((LEADING | rng.getrandbits(63)) << 1 | 1)
            digits += '0' * rng.choice([0, 1, 20]) + rng.choice(['', '0', '1'])
        cut = rng.randrange(len(digits) + 1)
        exponent = rng.choice([rng.randrange(-80, 81), rng.randrange(-16700, -16300),
                               rng.randrange(16100, 16500)])
        yield reading('0x%s.%sp%d' % (digits[:cut], digits[cut:], exponent))


def fixed_point(digits, ten):
    text = str(digits)
    if ten >= 0:
        return text + '0' * ten
    text = text.rjust(1 - ten, '0')
    return text[:ten] + '.' + text[ten:]


MAGNITUDES = [(0, 0), (32767, LEADING), (0, 1), (0, LEADING - 1), (1, LEADING),
              (16383, LEADING), (32766, ALL_ONES)]


def special_values():
    return [Value(sign, *magnitude) for magnitude in MAGNITUDES for sign in (0, 1)] + [
        undefined()]


def special():
    for name in OPERATIONS:
        for a in special_values():
            for b in special_values():
                yield operation(name, a, b)
    for a in special_values():
        yield ceiled(a)
        yield converted(a)
        for places in (0, 17):
            yield writing(a, places)


def random_value(rng, field):
    shape = rng.randrange(4)
    if shape == 0:
        significand = rng.getrandbits(64)
    elif shape == 1:
        significand = rng.getrandbits(8) << rng.randrange(57)
    elif shape == 2:
        significand = ALL_ONES ^ rng.getrandbits(8)
    else:
        significand = ALL_ONES << rng.randrange(64) & ALL_ONES
    if field == 0:
        significand &= LEADING - 1
    else:
        significand |= LEADING
    return Value(rng.randrange(2), field, significand)


def arithmetic():
    rng = random.Random(80)
    for name in OPERATIONS:
        for _ in range(700):
            field = rng.randrange(200, 32500)
            near = random_value(rng, field)
            yield operation(name, near, random_value(rng, field + rng.randrange(-3, 4)))
            yield operation(name, near, random_value(rng, field + rng.randrange(-140, 141)))
        for _ in range(500):
            yield operation(name, random_value(rng, rng.randrange(32767)),
                            random_value(rng, rng.randrange(32767)))
            small = random_value(rng, rng.randrange(0, 70))
            yield operation(name, small, random_value(rng, rng.randrange(0, 70)))
            yield operation(name, small, random_value(rng, 16383 + rng.randrange(-70, 71)))
            # Results on either side of the least normal and greatest finite.
            field = rng.randrange(1, 32766)
            other = {'*': 16383 - field, '/': field + 16383}.get(name, field)
            edge = other + rng.choice([-66, -64, -63, -2, -1, 0, 1, 2])
            if name == '*' and rng.randrange(2):
                edge = 49149 - field + rng.randrange(-2, 3)
            yield operation(name, random_value(rng, field),
                            random_value(rng, min(max(edge, 0), 32766)))
        for _ in range(200):
            # Exact cancellation, and differences far below both operands.
            a = random_value(rng, rng.randrange(1, 32766))
            b = Value(rng.randrange(2), a.field, a.significand ^ rng.choice([0, 0, 1, 2, 5]))
            yield operation(name, a, b)


def integers():
    rng = random.Random(64)
    values = [0, 1, -1, (1 << 63) - 1, -(1 << 63), (1 << 63) - 2, 1 - (1 << 63), 10, -1000]
    for bit in (31, 32, 47, 48, 52, 53, 54, 55, 56, 57, 60, 61, 62):
        for change in (-1, 0, 1):
            values += [(1 << bit) + change, -(1 << bit) - change]
    values += [rng.getrandbits(rng.randrange(1, 64)) for _ in range(200)]
    for value in values:
        yield given(value)
    near = [settle(F(value), 0) for value in values]
    near += [Value(sign, field, significand) for sign in (0, 1) for field, significand in [
        (16446, LEADING), (16446, LEADING + 1), (16446, ALL_ONES), (16447, LEADING),
        (16445, ALL_ONES), (16445, ALL_ONES - 1), (16445, LEADING), (16445, LEADING + 1),
        (16382, LEADING), (16382, ALL_ONES), (16383, LEADING + 1), (16383, ALL_ONES),
        (16384, LEADING), (16384, LEADING - 1 | LEADING), (32766, LEADING)]]
    near += [random_value(rng, rng.randrange(16380, 16450)) for _ in range(500)]
    for a in near:
        yield ceiled(a)
        yield converted(a)


def decimal_value(text):
    return read(text)[1]


def writes():
    rng = random.Random(17)
    ties = ['0.5', '1.5', '2.5', '-0.5', '-1.5', '0.25', '0.75', '9.5', '99.5', '999.5', '-9.5',
            '0.05', '0.95', '9.95', '0x1p-1', '0.499999999999999999', '0.50000000000000000001',
            '0x1p-18', '0x3p-18', '-0x1p-18', '1e-17', '4e-18', '5e-18', '6e-18', '1e-30',
            '99999999999999999.5', '9999999999999999.99999', '0', '-0', '1', '-1', '1.9', '0.1',
            '17179869185.5', '123456789', '1e4932', '-1.18973149535723176502e4932']
    values = [decimal_value(text) for text in ties]
    values += [random_value(rng, rng.randrange(16290, 16520)) for _ in range(300)]
    for a in values:
        for places in (0, 1, 2, 17):
            yield writing(a, places)
        yield writing(a, rng.randrange(3, 70))
    for a in [Value(0, 0, 1), Value(1, 0, LEADING - 1), Value(0, 1, ALL_ONES),
              Value(1, 32766, ALL_ONES), exactly(1), decimal_value('0.1'), undefined(),
              infinity(1)]:
        for places in (16444, 16445):
            yield writing(a, places)
    for _ in range(20):
        yield writing(random_value(rng, rng.randrange(0, 32767)), rng.randrange(16446))


def windows():
    for text in ['0', '-0', '1', '-1', '0.5', '9.5', '99.5', '-99.95', '123.456', '1e40', '1e-9',
                 'nan', 'inf', '-inf', '1e4932']:
        a = decimal_value(text)
        for places in (0, 1, 17):
            length = len(fixed(a, places))
            if a.field == 32767:
                yield 'W%d 0 %s' % (places, a.text()), fixed(a, places)
                continue
            for capacity in {0, length - 1, length, length + 1}:
                if capacity <= 60:
                    yield window(a, places, capacity)
            if length > 60:
                yield window(a, places, 60)


def rounding():
    """extended_round itself, whose low word and sticky note the other
    families reach only through an operation, and the signed zero and infinity."""
    for sign in '+-':
        yield 'Z' + sign, zero(sign == '-').words()
        yield 'Y' + sign, infinity(sign == '-').words()
    count = 0
    for exponent in (-6 * 10 ** 9, -20000, -65, -64, -63, -62, -31, -1, 0, 1, 2, 16383,
                     32765, 32766, 32767, 6 * 10 ** 9):
        for high in (LEADING, LEADING + 1, 3 << 62, LEADING | 1 << 31, LEADING | 3 << 31,
                     ALL_ONES - 1, ALL_ONES):
            for low in (0, 1, LEADING - 1, LEADING, LEADING + 1, ALL_ONES):
                for sticky in (0, 1):
                    count += 1
                    yield wide(count % 2, exponent, high, low, sticky)


def wide(sign, exponent, high, low, sticky):
    # The note stands for any nonzero amount under the last bit of low.
    magnitude = F((high << 64 | low) * 16 + sticky, 1 << 68)
    if exponent > 40000:
        value = infinity(sign)
    elif exponent < -1000:
        value = zero(sign)
    else:
        value = rounded(sign, magnitude * power2(exponent - 16446))
    request = 'B%s%016x%016x%d %d' % ('+-'[sign], high, low, sticky, exponent)
    return request, value.words()


def corners():
    """Places where an operation changes its path, each met on purpose."""
    # Every distance between two operands, past the 128 bits they align in.
    count = 0
    for distance in range(132):
        for larger in (LEADING, LEADING + 1, ALL_ONES - 1, ALL_ONES):
            for smaller in (LEADING, LEADING + 1, ALL_ONES):
                count += 1
                field = (32766, 16400, distance + 1)[count % 3]
                a = Value(count // 3 % 2, field, larger)
                b = Value(count // 6 % 2, field - distance, smaller)
                if count % 2:
                    a, b = b, a
                yield operation('+', a, b)
                yield operation('-', a, b)
    # Subnormal results a hair from a tie, whose 64-bit rounding is the tie:
    # (1 + 2^-p)(1 + 2^-q), (1 + 2^-p)(1 - 2^-q) and n / (1 +- 2^-q), and
    # exact ties, all counted in the least spacing.
    for p in range(33, 63, 3):
        for q in (p - 2, p - 1, 66 - p):
            for factor in (1 + F(1, 1 << q), 1 - F(1, 1 << q)):
                for unit in (p - 2, p - 1, p):
                    a = settle((1 + F(1, 1 << p)) * power2(unit - 8000), 0)
                    b = settle(factor * power2(-8445), 0)
                    yield operation('*', a, b)
        for n in (1, 3, 5, 7):
            for divisor in (1 + F(1, 1 << p), 1 - F(1, 1 << p)):
                for unit in (p - 2, p - 1, p, p + 1):
                    yield operation('/', settle(n * power2(unit - 8000), 0),
                                    settle(-divisor * power2(8445), 0))
    for n in (1, 2, 3, 5, 7, ALL_ONES, ALL_ONES - 2, LEADING + 1):
        for down in (1, 2, 63, 64, 65, 66):
            yield operation('*', settle(F(n) * power2(-8000), 0),
                            settle(-power2(-8445 - down), 0))
            yield operation('/', settle(F(n) * power2(-8000), 1),
                            settle(power2(8445 + down), 0))
    # A product of 65 bits, 2^64 + 1, about the least number: just above half of
    # it where the powers add up to -16510.
    for power in range(-8227, -8221):
        yield operation('*', settle(274177 * power2(power), 0),
                        settle(67280421310721 * power2(-8285), 1))
    # Quotients of neighbours, and products next to the greatest number.
    for a in (LEADING, LEADING + 1, ALL_ONES - 1, ALL_ONES):
        for b in (LEADING, LEADING + 1, ALL_ONES - 1, ALL_ONES):
            for field in (16382, 16383, 16384):
                top = Value(0, 32766, a)
                yield operation('/', top, Value(1, field, b))
                yield operation('*', top, Value(1, field, b))
    # Each place the binary point can have inside a significand.
    for field in range(16381, 16449):
        unit = 1 << min(max(16446 - field, 0), 63)
        for significand in (LEADING, LEADING | unit, LEADING | unit - 1, LEADING | unit >> 1,
                            ALL_ONES ^ unit - 1, ALL_ONES):
            for sign in (0, 1):
                yield ceiled(Value(sign, field, significand))
                yield converted(Value(sign, field, significand))


def text_corners():
    """Places where reading or writing changes its path, each met on purpose."""
    # A single nonzero digit on each side of the 11,520 the library holds
    # decides against the even neighbour of a midpoint.
    for field, significand in [(0, 0), (0, LEADING - 2), (1, LEADING), (16383, LEADING),
                               (32766, ALL_ONES - 1)]:
        digits, ten = boundary_text(field, significand, 0)
        held = len(str(digits))
        for total in (11519, 11520, 11521, 11522, 11539, 11540):
            zeros = total - held - 1
            yield reading('%d%s1e%d' % (digits, '0' * zeros, ten - zeros - 1))
            yield reading('-%d%se%d' % (digits - 1, '9' * (zeros + 1), ten - zeros - 1))
    # Each step the decimal point can be away, and the ends of the range.
    for point in range(1, 62):
        yield reading('12345678901234567891e%d' % (point - 20))
        yield reading('.12345678901234567891e-%d' % point)
    for digit in range(1, 10):
        for exponent in [*range(-4955, -4946), *range(4929, 4936)]:
            yield reading('%de%d' % (digit, exponent))
            yield reading('.%d9e%d' % (digit, exponent))
    # A last hexadecimal digit on each side of the 32 that are held, after a
    # tie, with the point and leading zeros where they move the exponent.
    for kept in (LEADING, LEADING | 1, ALL_ONES):
        tie = '%x' % (kept << 1 | 1)
        for zeros in (0, 1, 13, 14, 15, 16, 17):
            for last in '01f':
                digits = tie + '0' * zeros + last
                for exponent in (0, -16500, 16310, -16384 - 4 * len(digits)):
                    yield reading('0x%sP%d' % (digits, exponent))
                    yield reading('-0x000.000%sp+%d' % (digits, abs(exponent)))
    for text in ['0x1p9999999999', '0x1p-10000000000', '0x1p18446744073709551616',
                 '0x.' + '0' * 4000 + '8p16001', '0x8' + '0' * 4000 + 'p-16003',
                 '0x1p' + '0' * 60 + '5', '0x1p-0', '0xe', '0xE+1', '0x1p1.', '0x.p1', '0x0.',
                 '0x1P', 'infinityinf', 'nan0', '-+inf', '0inf', '1inf', 'i', 'n', 'na']:
        yield reading(text)
    # Every ASCII byte where a digit, a sign, a mark or a letter may stand.
    for code in range(128):
        if code != 10:
            for form in ('%c', '%c1', '1%c', '0%c1', '0x%c', '0x1%c1', '1e%c1', '%cnf', 'na%c'):
                yield reading(form % code)
    # Exact ties at the last place but one, and where the first digit lies.
    for bit in range(1, 66):
        for n in (1, 3, 5, 7, 2 ** 64 - 1):
            value = settle(F(n, 1 << bit), n % 3 == 0)
            for places in (bit - 1, bit, bit + 1, bit * 3 // 10, bit * 3 // 10 + 1):
                yield writing(value, places)
    for significand in (1, 2, 3, 5, 27, 28, LEADING - 1):
        for places in range(4929, 4953):
            yield writing(Value(significand % 2, 0, significand), places)
    for power in range(1, 28):
        below = rounded(0, F(10) ** power)
        for a in (below, Value(1, below.field, below.significand - 1)):
            for places in (0, 1, 17):
                yield writing(a, places)


FAMILIES = {
    'arithmetic': arithmetic,
    'corners': corners,
    'integers': integers,
    'reads': reads,
    'redis': redis,
    'rounding': rounding,
    'special': special,
    'text_corners': text_corners,
    'timeouts': timeouts,
    'windows': windows,
    'writes': writes,
}


def generate(directory, names):
    for name in names or FAMILIES:
        pairs = list(FAMILIES[name]())
        for suffix, column in (('.in', 0), ('.out', 1)):
            with open(os.path.join(directory, name + suffix), 'w', newline='\n') as file:
                file.writelines(pair[column] + '\n' for pair in pairs)


def selfcheck():
    """Replies known without this file: fields and texts worked out by hand,
    and what an x86-64 Linux C program printed for `long double`."""
    one, least = Value(0, 16383, LEADING), Value(0, 0, 1)
    greatest = Value(0, 32766, ALL_ONES)
    landmarks = [
        (reading('1'), 'ok 3fff 8000000000000000'),
        (reading('-2.5'), 'ok c000 a000000000000000'),
        (reading('0.1'), 'ok 3ffb cccccccccccccccd'),
        (reading('0x1.8p1'), 'ok 4000 c000000000000000'),
        (reading('18446744073709551617'), 'ok 403f 8000000000000000'),
        (reading('18446744073709551619'), 'ok 403f 8000000000000002'),
        (reading('36893488147419103235'), 'ok 4040 8000000000000001'),
        (reading('36893488147419103238'), 'ok 4040 8000000000000002'),
        (reading('0x1p-16445'), 'ok 0000 0000000000000001'),
        (reading('0x1p-16446'), 'underflow 0000 0000000000000000'),
        (reading('-0x1p-16446'), 'underflow 8000 0000000000000000'),
        (reading('0x3p-16446'), 'ok 0000 0000000000000002'),
        (reading('0x1p-16382'), 'ok 0001 8000000000000000'),
        (reading('0x1.fffffffffffffffep16383'), 'ok 7ffe ffffffffffffffff'),
        (reading('0x1.ffffffffffffffffp16383'), 'overflow 7fff 8000000000000000'),
        (reading('1e'), 'syntax'),
        (timeout('0.253'), '%016x' % 254),
        (timeout('0.501'), '%016x' % 502),
        (timeout('2.003'), '%016x' % 2004),
        (timeout('0.00100000000000000001'), '%016x' % 2),
        (timeout('9223372036854775.807'), '7fffffffffffffff'),
        (timeout('9223372036854775.808'), 'none'),
        (timeout('3e-4951'), '%016x' % 1),
        (operation('/', zero(0), zero(1)), 'nan'),
        (operation('-', infinity(0), infinity(0)), 'nan'),
        (operation('*', zero(0), infinity(1)), 'nan'),
        (operation('/', infinity(0), infinity(1)), 'nan'),
        (operation('/', one, zero(1)), 'ffff 8000000000000000'),
        (operation('-', one, one), '0000 0000000000000000'),
        (operation('+', zero(1), zero(1)), '8000 0000000000000000'),
        (operation('+', greatest, greatest), '7fff 8000000000000000'),
        (operation('*', least, least), '0000 0000000000000000'),
        (operation('+', Value(0, 0, LEADING - 1), least), '0001 8000000000000000'),
        (ceiled(decimal_value('-0.5')), '8000 0000000000000000'),
        (converted(Value(1, 16446, LEADING)), '8000000000000000'),
        (converted(Value(0, 16446, LEADING)), 'none'),
        (writing(decimal_value('0.5'), 0), '0'),
        (writing(decimal_value('1.5'), 0), '2'),
        (writing(decimal_value('-0.25'), 1), '-0.2'),
        (writing(decimal_value('99.5'), 0), '100'),
        (window(one, 1, 2), 'small 0000000000000003'),
        (increment('1', '-1.1'), '-0.10000000000000000'),
    ]
    for (request, actual), expected in landmarks:
        if actual != expected:
            raise SystemExit('%r: expected %r, got %r' % (request, expected, actual))
    for places, expected in ((17, 4952), (16445, 21380)):
        if len(fixed(Value(1, 32766, ALL_ONES), places)) != expected:
            raise SystemExit('the longest text at %d places' % places)
    most = max(len(str(boundary_text(*edge, 0)[0])) for edge in EDGES)
    if most != 11515:
        raise SystemExit('the longest midpoint read has %d digits' % most)


def main(arguments):
    if arguments[:1] == ['selfcheck']:
        selfcheck()
    elif arguments[:1] == ['generate'] and len(arguments) >= 2:
        generate(arguments[1], arguments[2:])
    else:
        raise SystemExit(__doc__)


main(sys.argv[1:])
