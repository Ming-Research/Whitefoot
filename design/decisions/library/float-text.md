# Decimal text

How the standard library chooses decimal digits for a binary64 value.

### decision shortest-digits-follow-the-rounding-interval
`std::float_text` selects the fewest digits that round back to the input, then the nearest decimal and an even coefficient on a tie, leaving product formatting to callers.
- rejected: an agent proposed matching Redis 7.2's decimal output in the shortest operation; the architect rejected it for the owner, because a product's choice can take more digits than round-trip conversion needs (data: `research/investigations/float-text/DESIGN.md`).
