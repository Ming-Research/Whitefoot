# Completion

How the runtime carries a host operation to its completion: the record, the rings, the helper threads and the socket options.

### decision completion-record-lives-in-the-call
A completion record lives in the native activation of the linked call that submits it and is found by address, with no global slot pool, token or capacity wait.
- replaced: A fixed global pool of completion slots, with generation-checked tokens and a refusal the submitter looped on, was on main; the owner changed it, because the call already owns the request until it returns, and the pool only added refusals nothing could act on.

### decision ring-failure-after-acceptance-stops-the-process
A root ring that is absent or refused by the probe before the entry falls back to the blocking-helper adapter; a target failure after an operation is accepted stops the process.
- rejected: an agent proposed sending an operation to the adapter, or answering an `IoError`, when the target fails after accepting it; the owner rejected it, because the operation then belongs to the target, so a fallback would run it twice and ignoring the error would strand it.
- rejected: an agent proposed starting fewer drivers when a later ring cannot start; the owner rejected it, because the probe fixes the driver count before the entry receives it, so the program already holds that count.

### decision completion-record-stays-160-bytes
The native completion record is 160 bytes, and a request that needs more room stays on the helper adapter.
- rejected: an agent proposed a larger shared record, or a buffer owned by the accept beside it; the owner rejected it, because growing the common record for one operation would tax every pending request.

### decision no-helpers-beside-a-ready-ring
With a ready native ring and no helper count set, the helper pool stays empty until a second context starts or an operation with a deadline or a real cancellation watch reaches the adapter.
- rejected: an agent proposed starting or growing a helper pool beside a ready ring; the owner rejected it, because on the warm Linux many-file comparison the helper handoff cost more than the adapter work it moved (data: `research/investigations/io-model/RESULTS.md`).

### decision helpers-grow-to-eight-without-a-ring
Without a ready native ring and with no helper count set, helpers start at zero and grow on measured waits and queued demand, or for a peer-bound request, up to eight.
- replaced: One helper started for a program with no helper count was on main; the owner changed it, because one helper was the worst measured setting for a program with width, and starting empty avoids handoff for work that does not wait (data: `research/investigations/io-model/RESULTS.md`).
- rejected: an agent proposed a ceiling of the CPU count; the owner rejected it, because the three-CPU macOS comparisons showed useful I/O width beyond the CPU count (data: `research/investigations/io-model/RESULTS.md`).

### decision open-kind-read-by-fstat
The kind of a descriptor an open produced is read with one `fstat` on the reaping thread.
- rejected: an agent proposed a linked `IORING_OP_STATX` after the open; the owner rejected it, because two ring round trips cost more than the open they wrap, 152 ms against 116 ms on the eight-wide many-file program (data: `research/investigations/io-model/RESULTS.md`).

### decision every-tcp-socket-sets-nodelay
Every TCP socket the runtime creates or accepts sets `TCP_NODELAY`.
- replaced: The host's default packet policy was on main; the owner changed it, because under it io_uring ran about 1,562 requests a second with a 41 ms p99 at 64 peers and 64 KiB, and the option gave 11.8 to 15 times that (data: `research/investigations/io-model/SCHEDULER-FINDINGS.md`).

### decision posix-listeners-reuse-the-address
On a POSIX host every listening socket sets `SO_REUSEADDR` before its bind; on Windows a listening socket sets no address option.
- replaced: No address option on any host was on main; the owner changed it, because a POSIX bind refused a restarted server its port while the stopped server's connections waited out TIME_WAIT, a minute on Linux (data: `research/investigations/io-model/NETWORK.md`).
- rejected: an agent proposed `SO_REUSEADDR` on Windows too; the owner rejected it, because Winsock's option lets a socket bind a port another socket holds, and Windows needs no option for a restart.
- rejected: an agent proposed `SO_REUSEADDR` only when the program or its environment asks; the owner rejected it, because every server restarted on its port needs it, and a setting no source names would decide a bind's answer.

### decision rings-run-without-cooperative-task-work
Each io_uring ring is created without `IORING_SETUP_COOP_TASKRUN`.
- replaced: `IORING_SETUP_COOP_TASKRUN` on each ring was on main; the owner changed it, because the flag waits for the submitting thread to enter the kernel, and a driver's role can pass to a spare while that thread computes for seconds (data: `research/investigations/driver-handoff/DESIGN.md`).
