# Compile time of large arrays held by value (item #1850)

Question: which emitted form makes clang's time grow with the length of an
array held by value, and does removing it stop the growth?

Method: `probe.sh` compiles the programs here with `@N@` replaced by each
length, times `clang -O2` (LLVM 22.1.8, hosted Linux runners) and counts
whole-value aggregate operations in the emitted LLVM. `box_field.wf` is the
reported program.

## Results (2026-12-23)

Before any change, runs 51346607522 and 51347891886 (two runner hosts):

| `box_field.wf` length | emitted IR lines | `clang -O2 -c` |
| ---: | ---: | ---: |
| 64 | 658 | 0.05 s |
| 1024 | 658 | 0.3 to 0.4 s |
| 4096 | 658 | 2.6 to 3.6 s |
| 16384 | 658 | 24.7 and 46.0 s |

The emitted text does not grow; clang's does: SROA expands `wf_make.body` to
8,211 lines at length 4096. The emitted whole-value operations on the struct
holding the array are a `store T zeroinitializer` before construction and a
`load T` followed by `extractvalue` to release one `Box` field. The other
programs (parameter, result, assignment, box, `Option`, loop) stayed under
0.2 s at 4096 although some hold whole-value loads that clang discards.

Trial change (commit c41f3066e, `prototype.patch`; run 51347891886): treat an
inline array longer than 16 elements as address-only, as a union-laid-out enum
already is, and clear such a value with `llvm.memset`. No probe program then
has a whole-value operation on such a value; `box_field.wf` compiles in under
0.05 s at 4096, 16384 and 100000, and every program runs and exits 0. The two
whole-value forms were removed together, so their separate shares of the time
are not measured. The trial did not run the test suites.
