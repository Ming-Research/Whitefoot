# Native build reproducibility

Does the invocation-specific runtime directory explain differences in the
linked image, including the machine code of function fragments? Compare
cold builds of the same source with one compiler and output basename on
Linux. Use lock_on_use from the differing controls in
[the type collection study](../type-collections-once/RESULTS.md).
Keep a copy of each staging directory. Repeat with its name held fixed,
then vary cache or source root separately. Compare emitted LLVM, staged
fragment texts, runtime and program objects, ThinLTO products, executable
and .text. Reject a directory-only explanation for any difference that
persists with the directory fixed. A change in emitted wait descriptions
must be accounted for independently of runtime C paths. No timing claim.
