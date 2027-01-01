# Decimal text

Where the standard library's conversion between binary64 or 80-bit extended values and decimal text is implemented, and how it chooses decimal digits.

### decision decimal-conversion-is-checked-whitefoot
`std::float_text` converts binary64 and 80-bit extended values to and from decimal text over one private decimal, in checked Whitefoot code with no ported foreign code and no part in the C runtime.
- rejected: an agent proposed implementing the conversion in the C runtime; the architect rejected it for the owner, because it would add unverified code to every program for no capability Whitefoot lacks (data: `research/investigations/float-text/DESIGN.md`).
- rejected: an agent proposed calling the host C library's `strtod` and `snprintf`; the architect rejected it for the owner, because results could differ between hosts and C has no shortest-digits function (data: `research/investigations/float-text/DESIGN.md`).
- rejected: an agent proposed porting an existing implementation; the architect rejected it for the owner, because a licence such as BSD-3-Clause would make every binary distribution of a program using the module carry its notice (data: `research/investigations/float-text/DESIGN.md`).

### decision shortest-digits-follow-the-rounding-interval
`std::float_text` selects the fewest digits that round back to the input, then the nearest decimal and an even coefficient on a tie, leaving product formatting to callers.
- rejected: an agent proposed matching Redis 7.2's decimal output in the shortest operation; the architect rejected it for the owner, because a product's choice can take more digits than round-trip conversion needs (data: `research/investigations/float-text/DESIGN.md`).
