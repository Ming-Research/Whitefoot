# Float values

What values a float type has, and what the float operations give at NaN, infinite and zero operands.

### decision a-float-type-has-one-nan
A float type has one NaN: arithmetic gains no instruction, `reinterpret` to an integer reads fixed bits for it, and `fcopysign` counts its sign as positive.
- rejected: an agent proposed replacing a NaN by a fixed one after each operation that may give it; the overseer rejected it for the owner, because an addition grows from 1 instruction to 8 on x86-64 and 5 on AArch64 (data: `research/investigations/float-nan-results/README.md`).
- rejected: an agent proposed leaving a NaN's bits to the machine, as an input of the execution; the overseer rejected it for the owner, because one accepted program could then give different results on different machines and under different optimizations.

### decision frem-is-total
`frem` is defined for every operand and follows C's `fmod`: NaN where an operand is NaN, the dividend is infinite or the divisor is zero.
- rejected: an agent proposed admitting `frem` only where a nonzero divisor and a finite dividend are proved; the overseer rejected it for the owner, because the checker derives no order between floats, so most programs could not prove it, and the other float operations stay total.
