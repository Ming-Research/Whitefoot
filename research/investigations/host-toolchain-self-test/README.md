# Host toolchain self-test

The `static` job in [run 50514635826](https://github.com/Ming-Research/Whitefoot/actions/runs/50514635826/job/155866277592) failed at `Makefile:197` with `self-test: the default install has not finished`. The same commit's [run 50514936767](https://github.com/Ming-Research/Whitefoot/actions/runs/50514936767/job/155867221294) printed `host-toolchain self-test: ok`. Both used `.github/host-toolchain.sh` from `b9ca94ed7`, whose script is byte-identical to the W1527 baseline `c1bf2ea6f`. The failing assertion inspected the default install's status after waiting for a different install. Neither start order nor the two sleep durations establish publication order. The logs do not identify where the installer was delayed.

Can the self-test preserve the asynchronous and clock assertions while finishing in at most half the baseline time? Compare `sh .github/host-toolchain.sh --self-test` from `c1bf2ea6f` and the candidate on the same hosted Linux runner, alternating order and timing that command alone. Use the median of three runs per revision and report every exit code and duration. A baseline failure is evidence of instability and stays in the record. Reject the change if the candidate ever fails, reports a median greater than half the baseline median, or passes the controls for a poll-count wait, a sanitizer wait that accepts late completion, or a default wait that uses the install-start deadline.

In [run 50554435608](https://github.com/Ming-Research/Whitefoot/actions/runs/50554435608/job/155990545048), the `ubuntu-24.04` job timed these runs in the order shown. Each command exited 0.

| Revision | Seconds |
| --- | ---: |
| Baseline | 6.572 |
| Candidate | 0.469 |
| Candidate | 0.469 |
| Baseline | 6.544 |
| Baseline | 6.546 |
| Candidate | 0.468 |

The median fell from 6.546 s to 0.469 s. The ten controls each exited 1 at the intended assertion. They cover a blocking start, an immediate or one-poll wait, elapsed time reported from the poll count, a deadline from install start for pending or completed default installs, missed sanitizer timeouts for pending or late completions, and rejected timely sanitizer completions at the deadline or with a late caller. The [macOS job](https://github.com/Ming-Research/Whitefoot/actions/runs/50554435608/job/155990544778) also passed the self-test.
