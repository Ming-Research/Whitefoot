# Firn's HSET and HGET across two compiler releases

Firn-wf reported that moving from release `wf-af7665be672d` to
`wf-63b7cbb03820` slowed `HSET` to 0.9478 and `HGET` to 0.9435 of their former
rate, with 5.6% and 6.2% more server CPU time a request and an unchanged number
of instructions (Firn-wf runs 45631892786 and 45644686875). The question here
is whether the release causes that loss, and in which part: the compiler or the
hash map library.

**Result.** The loss was not reproduced. In the report's configuration, two
server CPUs on one key, the new release was slightly faster than the old one on
the machine measured. The loss has been reported only on an i9-14900K. That
machine was switched off, so the comparison was not rerun there, and the cause
of the loss there is unknown. Nothing was changed in the compiler, the runtime
or the library.

## Arms

| Arm | Compiler and runtime | `lib/std/collections/hash_map` | Firn-wf |
|---|---|---|---|
| A | old | old | `5dcd0918ed68` |
| B | new | new | `5dcd0918ed68` |
| C | new | old | `5dcd0918ed68` |
| D | old | new | `5dcd0918ed68` |
| M | `5f13021c44f5` | `5f13021c44f5` | `97b419016c67` |

*Old* is commit `f59574942328` and *new* is `371665b08e0e`. The repository's
history was rewritten after the releases; these commits hold the trees of the
releases' commits except for the `design/skill` submodule. A to D build the
same Firn source, from which A and D drop two fields of the `Inputs` pattern in
`firn/server/server.wf` that the old compiler does not have. M is a later main
with a later Firn, so it changes the compiler and Firn's source together. Every
image is built with `--full-lto`.

The new hash map finds a key's home with one multiplication and a shift where
the old one divides. In a listing of the images (run 51119980342), the probe
loops of `hash_map_lookup` in A to D have the same instructions apart from
register names; only the home calculation differs.

## Workloads

- `hset` and `hget`: redis-benchmark against a Firn server, pipeline depth 16,
  3-byte values, random fields among 100,000 of the one key `myhash`. One
  redis-benchmark process with 3 connections runs on each client CPU, and the
  processes share the requests equally. Before the timed run, 1,600,000 untimed
  `HSET` requests fill the key and 800,000 untimed requests of the tested command
  warm the server. The timed run makes 5,000,000 requests on the NUC and
  3,000,000 on the Xeon. `hget` names its command explicitly, because
  `redis-benchmark -t` has no `hget` test.
- `map put` and `map lookup`: Firn-wf's
  `research/experiments/hash-map-release`, one thread that writes or looks up a
  present field 20,000,000 times in a `HashMap<Key, Bytes>`, less the time of a
  program that only builds the map.

## How the setup compares with the report's

The report's side was read from Firn-wf's Makefile, workflow, record and logs
(printed by run 51201581449). Its two ratios compare its image `head`, built with
the new release, with its image `cross`, built with the old one from the same
Firn and Halo sources.

| | Report (run 45631892786) | Here |
|---|---|---|
| Build flags | `--full-lto` | `--full-lto` |
| Pipeline depth, keys | 16, one key `myhash` | the same |
| Server CPUs | 2 | 2 in the runs that decide; 1 in the others |
| Client CPUs | 16, efficiency cores | 4 on the NUC, 2 on the Xeon |
| Client connections | not established | 3 a client CPU: 12 on the NUC, 6 on the Xeon |
| Length of a timed run | 5 seconds | 5,000,000 requests on the NUC, 3,000,000 on the Xeon |
| Processor | i9-14900K | i7-6770HQ (NUC), hosted Xeon 6975P-C |
| Firn-wf commit | `head` `b08522afd762`, `cross` `1dddd17c1408` | `5dcd0918ed68`; M: `97b419016c67` |

The report's profile puts most of its extra cycles in waiting for the key's
lock: 84 of 107 more cycles a request for `HSET`, 77 of 92 for `HGET`. The
number of client CPUs and connections is part of what loads that lock, so the
runs here do not repeat the report's load exactly. The report's
instruction counts cannot be compared with those here. They include a kernel
group and the lock's spinning, while the Xeon counts are of user mode with one
server CPU.

## Results

Intervals are 95%. Changes are relative to arm A.

### NUC, two server CPUs

Change in requests per second, in percent (runs 51203734528 and 51215863460, 6
to 12 rounds):

| Arm | `hset` | `hget` |
|---|---|---|
| B | +0.83 to +1.94 | +0.62 to +2.60 |
| C | -1.98 to +0.52 | -1.53 to -0.29 |
| D | +0.42 to +3.38 | +0.71 to +2.88 |

The criterion was committed before this measurement: the loss is reproduced if
B's interval lies wholly below A's. It lies above. Every interval of the twin, a
second copy of arm A, holds 1.

### NUC, one server CPU

Change in requests or map operations per second, in percent (run 51166037445, 6
rounds):

| Arm | `hset` | `hget` | map put | map lookup |
|---|---|---|---|---|
| B | -2.41 to +5.18 | +1.23 to +5.28 | +6.94 to +8.53 | +6.97 to +9.18 |
| C | -3.79 to +0.88 | -3.83 to +0.07 | -1.18 to +0.82 | -0.12 to +1.39 |
| D | -0.16 to +3.13 | -0.89 to +5.44 | +6.40 to +9.36 | +6.75 to +9.18 |
| M | +3.09 to +5.36 | -1.35 to +1.84 | - | - |

The NUC gave no hardware counters.

### Hosted Xeon 6975P-C, one server CPU

User-mode cycles a request or operation, as a ratio to A (run 51194264795, job
`run (2)`, 8 rounds):

| Arm | `hset` | `hget` | map put | map lookup |
|---|---|---|---|---|
| B | 0.9904 [0.9747, 1.0044] | 1.0028 [0.9763, 1.0373] | 0.9415 [0.9375, 0.9453] | 0.9537 [0.9522, 0.9552] |
| C | 0.9802 [0.9615, 0.9937] | 1.0060 [0.9845, 1.0311] | 0.9959 [0.9922, 0.9992] | 1.0032 [1.0013, 1.0057] |
| D | 0.9900 [0.9763, 1.0031] | 0.9919 [0.9736, 1.0123] | 0.9430 [0.9393, 0.9467] | 0.9578 [0.9548, 0.9615] |
| M | 0.9936 [0.9728, 1.0188] | 1.0204 [1.0020, 1.0395] | - | - |

The same job also ran the server with `GLIBC_TUNABLES=glibc.malloc.hugetlb=1`.
Each arm's table then held 22,528 of its 24,580 KiB in huge pages; by default it
held none.

| Arm | `hset` cycles | `hget` cycles | `hget` requests per second |
|---|---|---|---|
| B | 0.9973 [0.9747, 1.0186] | 1.0009 [0.9925, 1.0090] | 0.9914 [0.9864, 0.9967] |
| C | 1.0089 [0.9873, 1.0303] | 1.0198 [1.0093, 1.0315] | 0.9791 [0.9703, 0.9864] |
| D | 1.0072 [0.9928, 1.0222] | 1.0080 [0.9892, 1.0333] | 0.9918 [0.9768, 1.0038] |
| M | 1.0057 [0.9934, 1.0223] | 1.0213 [1.0127, 1.0302] | 0.9802 [0.9763, 0.9846] |

### Hosted EPYC 9V45

With one server CPU, two client CPUs and 4,000,000 requests a timed run, three
rounds of `hset` gave B at 1.008, 1.018 and 1.007 of A's rate (run
51149100837). That run's `hget` rows are invalid, because they asked
redis-benchmark for its missing `hget` test. The other jobs of run 51194264795
that began the arms, `run (1)` and `run (3)`, stopped after one Firn round:
their machines do not support `cycles:u`.

## What the results say

- The new hash map is a gain: 6% to 9% more map operations per second on the
  NUC and about 4% to 6% fewer cycles an operation on the Xeon, in B and D
  alike.
- The new compiler alone (C) may cost `HGET` about 1% to 2%: the NUC's two-CPU
  rate and the Xeon's huge-page rate and cycles agree in direction. With default
  pages the Xeon shows no difference. The effect is well below the reported
  loss, and on the NUC the new map more than offsets it.
- With huge pages on the Xeon, B's `hget` rate is 0.3% to 1.4% below A's, also
  well below the reported loss.
- Two explanations of the report were tried. *Less local homes*: a model of the
  test's keys gives the old and new homes 1.351 and 1.288 probes a key, 0.646 and
  0.655 page misses an operation (2,048 pages held) and 0.836 and 0.807 line
  misses (32,768 lines held). *Unequal use of huge pages*: the arms held equal
  amounts on the Xeon, and forcing huge pages did not produce the loss. Neither
  explanation was supported on the machines measured, and neither is excluded
  on the 14900K.

## Methods

- **NUC.** The arms alternate within a round. The intervals are the measurement
  engine's, for the median of the per-round ratios.
- **Xeon.** The intervals are percentiles 2.5 to 97.5 of 4,000 resamples of the
  mean of the 8 per-round log ratios. A ran once a round and is shared by the
  other arms. The job had no twin, so it does not show how far two copies of one
  image differ. No correction was made for the number of comparisons.
- **Key model.** A fully associative LRU cache under uniform random keys, in
  which an operation touches the first byte of each slot it probes. It has no
  prefetching, page walks or L3.
- **Criterion.** Only the two-CPU NUC measurement had a criterion committed
  before it (commit `2ec8ccd3a`). Every other run was exploratory.

## Limits

- The comparison was not rerun on the 14900K; run 51175476664 found no online
  runner there. The loss there rests on the two Firn-wf runs alone.
- The huge-page test ran on a machine that does not show the loss, and the key
  model covers only the first touch of a slot.
- M was not run with two server CPUs.
