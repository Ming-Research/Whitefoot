# What forming a reference through a Box loads

Question: can an accepted program reach storage through a reference parameter
that its effect row does not name, so that no caller compared it with a write
through another reference parameter (#1841)?

Measured on 2026-12-23 with the compiler of main 7c803c1f1:

| Program | Verdict | What ran |
| --- | --- | --- |
| `form_after_write.wf` | accepted | Its LLVM text loads a pointer from the `Inner` that the assignment released. Built from that text at `-O0` with AddressSanitizer it stops with `heap-use-after-free` in `wf_stale`. At `-O2` the load, whose result nothing uses, is deleted, and the program ends with 0. |
| `form_unnamed_box.wf` | accepted | The parallel ledger permits `pair(put, form)`, though `form` loads the pointer that `put` replaces. A later stage of the compiler kept the two in order in this program (`release/borrow conflict`). |
| `narrow_read.wf` | accepted | It reads `r^.a` after a write through `p`, which the caller pointed at `w.b`, and ends with 0. |
| `actual_require.wf` | accepted | The supplied function's requirement reads a place that the formal does not name. It ends with 0. |

The spelling with `reads(r.b)` added to `form_after_write.wf` is rejected at
[EFF-2]: the rules count no read for the formation, so the entry is extra.

The workflow that ran them is `.github/workflows/tmp-1841.yml` at commit
4dd7f705e (runs 51318186355, 51319068957 and 51319928784).
