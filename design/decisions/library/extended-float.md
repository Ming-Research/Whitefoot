# 80-bit extended numbers

The x87 80-bit extended format as a standard library type: where its operations are, and where they differ from C's `long double`.

### decision extended-arithmetic-is-apart-from-its-text
The format is a library type: `std::extended` holds it and its arithmetic, and `std::float_text` reads and writes its text with the decimal it keeps private.
- rejected: an agent proposed putting all of it in `std::float_text`; the architect rejected it for the owner, because arithmetic needs no decimal, so a program that only computes need not name the text module.
- rejected: an agent proposed one new module for arithmetic and text over a public decimal; the architect rejected it for the owner, because a private decimal can still change, and the rounding, zero, infinity and NaN made public instead only describe the format.

### decision extended-has-one-nan
Every NaN of `std::extended` is one value, given for the inputs for which x87 gives a NaN; every other result has x87's bits.
- rejected: an agent proposed keeping x87's NaN sign and payload; the architect rejected it for the owner, because binary64 has one NaN too, Redis refuses NaN there, and no known program needs them (data: `research/investigations/extended-float/DESIGN.md`).

### decision extended-text-is-read-in-strtold-forms
`extended_read` takes the decimal, hexadecimal, infinity and NaN texts of C's `strtold`, but no leading space and no NaN payload.
- rejected: an agent proposed reading decimal text alone; the plan took `strtold`'s forms, because Redis 7.2.16's own tests send the timeout `0x7FFFFFFFFFFFFF` and the increment `+inf` (data: `research/investigations/extended-float/DESIGN.md`).
