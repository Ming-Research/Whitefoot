# compare-firn on the NUC: the two levels of depth 16, and two server CPUs

Readings of 2026-12-22 for item #1747, taken on the NUC (4 physical cores, CPUs
`n` and `n+4` siblings) with the `firn-test` image that the compiler of
5f13021c4 builds. They were exploratory: no rejection criterion was written
before them. Each is a temporary probe inside a `compare-firn` request, in the
`measure.yml` run named; the probe scripts are in the commits named.

## Where the measurement cannot run its default

Before the change these readings led to, `measure/compare-firn` asked `place`
for the server's CPUs and four client CPUs off the core of CPU 0. For two server
CPUs the NUC has two such client CPUs, so the default request failed after timing
the one-CPU pieces (run 50514543431, on item #159: "too few physical cores for 2
server CPUs"). The script now lets the client use CPU 0's core there and leaves
out what the client would bound (`measure/compare-firn`, its header).

## The two levels at depth 16, one server CPU

`set-d16-c1` reads either about 1.11 or about 1.20 million requests/s; the
server's CPU time per request is about 0.89 or 0.84 us.

| run (commit) | what ran | readings |
| --- | --- | --- |
| 51128675388 (7e78554df) | probe-driven runs, same server, no ASLR | all 60 low |
| 51149475760 (1f0145eb) | probe-driven runs with other processes waking | all 50 low (10 more, with a busy loop on the server core's sibling, read 0.68) |
| 51163186540 (8829b756) | the script itself, and probe-driven runs, 20 each, interleaved | both levels in every variant: low 11, 3, 2 (script, three variants), 3 and 7 (probe) of 20 |
| 51190626031 (10954428) | 3, 16 and 50 connections a client | 3 connections: 21 of 24 low; 16 and 50: no higher, wider spread |
| 51194741057 (6c0d6f93) | hardware counts of the server's threads | all 100 low; 3.11 GHz, 2842 cycles a request |
| 51197552142 (ab8588db) | the other cores held awake by idle-priority spinners | plain: all low at 3.12 GHz; spinners: 192,000 requests/s, so no test of anything |

Seen: the level changes from one run to the next with the same image and
script, and the share of low runs differs from one job to another, from a few in
twenty to all. In run 51190626031 the threads' context switches and the clients'
were alike on both levels.

Not found: the cause. A guess, not confirmed: the clock. The low readings were
taken at 3.11 GHz, the rate with all four cores active, and the same cycles at
about 3.35 GHz would give the high level; no high run was read with its clock.
The NUC's clock cannot be fixed without root.

## Two server CPUs: server on CPUs 1 and 2, clients on 3, 7, 0 and 4

Run 51149475760, two runs each, 3 to 50 connections a client. "server busy" is
server CPU time over wall time and two CPUs; "client busy" is the busiest
client's CPU time over its wall time.

| piece | server busy | client busy | requests/s |
| --- | --- | --- | --- |
| set-d1, get-d1 | 77 to 91 % | 98 to 100 % | 161,000 to 170,000 |
| mset-d1 | 95 to 98 % | 100 % | 157,000 to 169,000 |
| set-d16, get-d16 | 99 % | 99 to 100 % | 2.13 to 2.35 million |
| mset-d16 | 99 to 100 % | 51 to 67 % | 635,000 to 712,000 |

At depth 1 the server waits for the clients. At depth 16 the server is busy all
the time; for GET and SET the clients are too, so a faster server could not show
its whole gain there. In run 51128675388 the four clients of `mset-d16` with two
server CPUs ended 0.85 to 1.6 s apart.

## The readings of run 51163186540

`set-d16-c1`, thousands of requests/s. Each round ran the five variants one
after the other, left to right, each with its own server.

| variant | rounds 1 to 20 |
| --- | --- |
| script | 1122 1194 1171 1111 1107 1200 1110 1082 1199 1198 1112 1113 1194 1201 1105 1116 1117 1210 1205 1123 |
| script, no reply check | 1111 1118 1174 1189 1210 1205 1211 1215 1214 1168 1206 1203 1126 1201 1192 1183 1203 1192 1199 1178 |
| script, no log files | 1188 1203 1205 1215 1204 1187 1121 1197 1210 1204 1202 1196 1201 1224 1118 1205 1204 1207 1193 1203 |
| probe | 1207 1211 1203 1216 1191 1215 1129 1221 1214 1204 1200 1189 1204 1104 1211 1175 1202 1188 1128 1207 |
| probe, reply check | 1201 1191 1105 1122 1210 1128 1136 1195 1203 1120 1201 1210 1206 1130 1200 1206 1189 1207 1120 1212 |

## What five launches a reading gives

`measure/compare-firn` takes a depth-16 reading over five launches. The
criterion, set before the computation: over the readings above, the standard
deviation of the ratio of two readings with five launches each is at most 0.6
of that with one. It holds. 200,000 draws with replacement; a reading of five
launches is the harmonic mean of five rates.

| launches drawn | one launch | five launches | five over one |
| --- | --- | --- | --- |
| each alone, from the script's 20 | 5.42 % | 2.42 % | 0.45 |
| each alone, from all 100 | 4.71 % | 2.13 % | 0.45 |
| five runs in a row, from all 100 | 4.71 % | 2.27 % | 0.48 |

Launches are not independent: in the order they ran, a low run followed a low
one in 12 of 26 cases and a high one in 13 of 73. The last row keeps that
dependence, at the few seconds between the recorded runs; launches within one
reading are closer together and may depend on each other more.

## The final runs: the default request

Commit 3f0e083a1, measure.yml runs 51208754670, 51219037506 and 51222813180 on
the NUC, all sides built with the same compiler. All nine pieces were measured.
Medians over the candidate's rounds; "server busy" is `rps * us_per_request /
(CPUS * 1e6)` of those medians, and "change" is the 95 % interval of the ratio
candidate over base.

| piece | rounds | requests/s | server busy | client busy | change |
| --- | --- | --- | --- | --- | --- |
| mset-d1-c1 | 6 | 107,290 | 100 % | 79 % | -3.73 to -0.00 % (told lower) |
| set-d1-c1 | 24 | 139,099 | 99 % | 96 % | +0.45 to +2.48 % (told higher) |
| get-d1-c1 | 12 | 139,841 | 100 % | 97 % | -1.65 to +0.82 % |
| mset-d16-c1 | 24 | 324,825 | 99 % | 22 % | -1.64 to +0.86 % |
| set-d16-c1 | 24 | 1,165,122 | 97 % | 59 % | -1.13 to +0.54 % |
| get-d16-c1 | 12 | 1,150,870 | 98 % | 58 % | -2.28 to +1.13 % (not told apart) |
| mset-d16-c2 | 6 | 625,099 | 98 % | 51 % | -1.82 to +1.36 % |
| set-d16-c2 | 6 | 2,027,118 | 96 % | 99 % | -1.52 to +0.98 % |
| get-d16-c2 | 12 | 2,037,595 | 96 % | 99 % | -0.29 to +1.43 % |

No twin interval excluded 1. The two pieces told changed are at depth 1, which
one launch a reading measures as before; with the same compiler on both sides
they show noise. SET and GET at depth 1 on one server CPU also run with clients
near their limit (96 and 97 %), so a faster server may read small there too.

A request for `cpus=2 depths=16,1` (run 51208655863) and one for `cpus=2
depths=1` (run 51208573691) were refused before any build.

## Depth 1 on two server CPUs: is the server's CPU time per request usable? (#1831)

Question: with the clients busy 98 to 100 %, does `us_per_request` still tell a
change of the server's cost? The doubt is that the server sleeps for part of
the time, so a cheaper server sleeps and wakes more often and could give back
part of its gain in that cost.

Written 2026-12-23, before any reading. One image serves all three sides; the
candidate alone spins a given time by the clock on each received message, which
at depth 1 is one a request. Pieces `TEST-d1-c2-nNS` for get, set and mset with
NS 0, 300 and 1000; `get-d1-c1-n1000`, where the server is busy all the time;
and `get-d1-c2-k3`, whose candidate gets three client processes, not four, so
that only the arrival rate changes.

`us_per_request` is accepted as the reading for these pieces if all hold:

1. NS 0: the 95 % interval of candidate over base is at most 2 % to each side
   of its middle and reaches to within 1 % of 1, for each test.
2. NS 1000: the added cost read (candidate minus base) is 0.8 to 1.2 us, for
   each test.
3. NS 300: the candidate is told higher, for each test.

If 2 or 3 fails, the metric is refused and a cheaper client is tried. The c1
and k3 pieces explain the result and decide nothing.

### Result: refused

Commit 4333e5e4f, measure.yml runs 51307684073, 51311437609 and 51313296130 (6
to 24 rounds a piece). Criteria 1 and 3 hold, 2 fails. Mean added cost read
(candidate minus base), and the 95 % interval of candidate over base:

| piece | added | us_per_request, base | added cost read | us_per_request | rps |
| --- | --- | --- | --- | --- | --- |
| get-d1-c1 | 1 us | 7.02 | 1.18 us | +15.3 to +17.8 % | -14.9 to -13.3 % |
| get-d1-c2 | 1 us | 10.75 | 0.64 us | +5.1 to +6.8 % | -0.9 to -0.1 % |
| set-d1-c2 | 1 us | 10.90 | 0.56 us | +3.0 to +6.5 % | -0.8 to +0.1 % |
| mset-d1-c2 | 1 us | 12.12 | 0.39 us | +2.9 to +3.7 % | -2.3 to -0.2 % |
| get-d1-c2 | 0.3 us | 10.80 | 0.19 us | +1.4 to +2.1 % | -0.7 to +0.6 % |
| set-d1-c2 | 0.3 us | 10.86 | 0.16 us | +0.7 to +2.5 % | -1.1 to +0.7 % |
| mset-d1-c2 | 0.3 us | 12.18 | 0.11 us | +0.2 to +2.1 % | -1.5 to +1.6 % |
| get, set, mset-d1-c2 | 0 | | | -0.7 to +0.7, -0.7 to +0.9, -1.2 to +0.2 % | within 2 % |
| get-d1-c2, 3 clients for 4 | 0 | 10.85 | 1.65 us | +13.4 to +16.5 % | -26.1 to -24.8 % |

The metric has the right sign and little noise, but shows a third to two thirds
of a change, and it moved 15 % when only the arrival rate fell. The rate shows
nothing. So with redis-benchmark a slowdown that a busy server would show whole
can pass here as noise.

### A cheaper client

redis-benchmark is busy all the time at 40,000 requests/s a process, 25 us a
request on a logical CPU. `redis-load.c` sends the same requests with one send
and one recv each and an epoll_wait shared by the ready connections.

Written before its first reading. Pieces of 3, 16 and 48 connections a client
(`-gN`), the candidate again spinning 1 us on each message. The client is
accepted, at the fewest connections that do it, if for each test:

1. the base's server is busy at least 97 % of its two CPUs and its clients at
   most 90 % of theirs;
2. the added cost read is 0.8 to 1.3 us (it was 1.18 at one saturated CPU), and
   the rate falls by what that cost predicts, within 2 points;
3. with nothing added, the interval of rps is within 2 % of 1 (run after 1, 2).

First run, commit bec3bfab3, measure.yml runs 51315156423 and 51317739194 (6
rounds; the c1 piece 12). Medians of the base; intervals of candidate over base
and of twin over base.

| piece, 1 us added | server busy | client busy | requests/s | rps, candidate | rps, twin |
| --- | --- | --- | --- | --- | --- |
| get-d1-c2, 3 connections | 99 % | 85 % | 260,700 | -12.2 to -9.4 % | -1.6 to +2.3 % |
| get-d1-c2, 16 | 99 % | 93 % | 308,300 | -19.3 to -0.2 % | -16.0 to +9.0 % |
| get-d1-c2, 48 | 99 % | 93 % | 306,400 | -19.8 to -2.5 % | -10.7 to +20.7 % |
| set-d1-c2, 16 | 99 % | 98 % | 304,400 | -21.5 to -1.8 % | -11.2 to +13.4 % |
| mset-d1-c2, 16 | 100 % | 81 % | 235,000 | -18.9 to -9.0 % | -4.2 to +6.4 % |
| get-d1-c1, 16 | 100 % | 47 % | 149,800 | -22.4 to -18.3 % | -10.2 to +4.4 % |

Three connections a client, redis-benchmark's own number here, meet 1 and 2 for
GET, with 0.89 us read; more connections add noise and no use. Next, with three
connections: 0 and 0.3 us for each test, 1 us for SET and MSET, and 0 us on one
server CPU, where this client could replace redis-benchmark too. The 0.3 us
pieces must be told lower in rps for each test.

Second run, commit 73220da5e, measure.yml runs 51319170166, 51325268080,
51327427402 and 51329687172. All with redis-load, three connections a client.
"Added cost read" is the mean `us_per_request` of the candidate minus the
base's; "predicted" is the fall of the rate that the two medians of
`us_per_request` give for a busy server. The first row is the first run's.

| piece | added | rounds | added cost read | rps, medians (predicted) | rps, interval |
| --- | --- | --- | --- | --- | --- |
| get-d1-c2 | 1 us | 6 | 0.90 us | -10.2 % (-10.4) | -12.2 to -9.4 % |
| set-d1-c2 | 1 us | 6 | 0.94 us | -11.2 % (-11.2) | -13.2 to -8.4 % |
| mset-d1-c2 | 1 us | 6 | 0.86 us | -8.8 % (-8.6) | -13.8 to -0.6 % |
| get-d1-c2 | 0.3 us | 6 | 0.30 us | -3.5 % (-3.1) | -7.0 to -0.9 % |
| set-d1-c2 | 0.3 us | 6 | 0.32 us | -3.5 % (-3.9) | -6.9 to -1.3 % |
| mset-d1-c2 | 0.3 us | 6 | 0.40 us | -5.0 % (-4.8) | -6.3 to -1.0 % |
| get-d1-c2 | 0 | 24 | | | -1.1 to +1.4 % |
| mset-d1-c2 | 0 | 48 | | | -1.3 to +0.6 % |
| set-d1-c2 | 0 | 6, ended for time | | | -3.8 to +6.1 % |
| get-d1-c1 | 0 | 12 | | | -1.1 to +0.7 % |
| set-d1-c1 | 0 | 48 | | | -1.2 to +0.8 % |
| mset-d1-c1 | 0 | 12 | | | +0.6 to +4.9 % (told higher) |

On two server CPUs the server was busy 99 % and the busiest client 85 (GET), 86
(SET) and 68 % (MSET); on one, the clients 49, 48 and 39 %.

Criteria 1 and 2 hold for the three tests, and every 0.3 us piece was told
lower. Criterion 3 holds for GET and MSET. SET's own piece had 6 rounds before
the hour, shared by eleven pieces, was spent, so it is open. The 24 unchanged
pairs of the three `set-d1-c2` pieces (twin over base in each, and the candidate
of the 0 us piece) give -1.4 to +2.0 % around +0.5 %; that pooling was chosen
after the run, so it says only that a request of the three pieces alone should
settle it. One reading varies by 1.8 % (standard deviation).

`mset-d1-c1` was told higher with nothing changed, and so was `us_per_request`
of `mset-d1-c2`: a single verdict of a few percent from 6 to 12 rounds can be
chance, and is worth a second request before anything is built on it.

### Conclusion

At depth 1 on two server CPUs, compare `rps` under `redis-load` with three
connections a client; the server is then what bounds the rate. The readings are
not to be set beside redis-benchmark's: with nothing changed GET on one server
CPU reads 157,000 requests/s here and 142,000 there.

### The three pieces alone, with the client as it merged

`measure/compare-firn` with `depths=1 cpus=2`, commit 8efba99b5, measure.yml
runs 51356296498, 51358918026, 51360689141 and 51363038354. The compiler is the
base's, so this is the comparison of a version with itself. Since 73220da5e
`redis-load` compares a reply as its bytes arrive, so that a short wrong one
ends the run; a right reply takes the same system calls, and the added-cost
readings above were not repeated.

| piece | rounds | rps, interval | server busy | client busy |
| --- | --- | --- | --- | --- |
| get-d1-c2 | 24 | -1.85 to +0.53 % | 99 % | 85 % |
| set-d1-c2 | 48 | -1.13 to +1.10 % | 99 % | 85 % |
| mset-d1-c2 | 48 | -0.86 to +1.87 % | 99 % | 69 % |

Criteria 1 and 3 hold for all three, SET's open one included.
