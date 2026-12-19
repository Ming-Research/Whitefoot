# Measurement compiler cache

How a measurement gets the compiler of each side it times, the base's, the twin's and the candidate's: built once per commit and kept on the machine that measures.

### decision a-measured-compiler-is-built-once-per-commit
A compiler a measurement times is built once per commit and kept on the NUC under a key of the commit, any overlay, the LLVM major, the Rust toolchain, the host's clang and its architecture.
- replaced: A cold build of the merge-base compiler in every pull request run was on main; the owner changed it, because every pull request on one main commit built the same compiler, and it overran its budget on about one run in four (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed only raising the budgets of both compiler builds; the owner rejected it, because CI would get no faster, and the builds would reach the line again as the compiler grows.
- replaced: The merge-base build's target directory, restored from the shared Cargo cache by key prefix, was on main; the owner changed it, because the key must name the main commit and the toolchain, or a run could take another commit's build as its baseline.
- replaced: The merge-base compiler saved to GitHub's cache by each push to main, for a pull request on that commit, was on main; the owner changed it, because the comparison now runs on the NUC when an agent names it, with no pull-request trigger and no baseline saved by a push.
