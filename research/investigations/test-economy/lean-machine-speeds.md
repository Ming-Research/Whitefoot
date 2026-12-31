# Dividing a Lean build by the speed of its machines

What slowed the divided build of [run 52986134722](https://github.com/Ming-Research/Whitefoot/actions/runs/52986134722)
(main at `c5cdc67507`, eight machines), measured on December 31, 2026, and what
a division by measured speeds can gain.

## What the logs of that run show

The division estimated 905 s. The last module ended 1,601 s after the first.
Machines 0, 1, 5 and 7 were EPYC 7763, 3 and 4 were 9V74, 2 and 6 were 9V45.

**Handoff.** The time from Lake's line for a module on the machine that compiled
it to the line on each machine that took it:

| begun after | handoffs | median | 90th percentile |
| ---: | ---: | ---: | ---: |
| 0 s | 3,230 | 9.3 s | 13.6 s |
| 200 s | 3,756 | 9.4 s | 14.2 s |
| 400 s | 3,082 | 12.9 s | 20.4 s |
| 600 s | 2,247 | 17.2 s | 27.1 s |
| 800 s | 1,818 | 21.6 s | 32.1 s |
| 1,000 s | 1,653 | 23.5 s | 36.1 s |
| 1,200 s | 1,623 | 23.5 s | 43.2 s |
| 1,400 s | 361 | 34.7 s | 50.3 s |

An upload took 0.7 to 1.5 s and a download 0.3 to 1.6 s, medians of each machine.
The rest is the wait of a finished module for the machine's next piece. `pause`
of `exchange.mjs` lengthens it with the time gone by, so that a machine's room
of about 118 pieces would last 95 minutes. The machines sent 64 to 73 pieces.

**Work outside the division.** Each machine also compiles and links Lake's
`:c.o` and `:dynlib` of the modules it takes: about 1,300 to 1,480 s of its four
processors on a 7763, 560 to 800 s on the others. The division counts none of it.

## Whether a short sample tells a machine's speed

[Run 52992950670](https://github.com/Ming-Research/Whitefoot/actions/runs/52992950670):
twelve hosted machines each compiled four modules that import only Lean's
library (`ElementKeys`, `Value`, `Confluence`, `Fixtures/SoloMembers`), four
copies at once, and then built the model from nothing for 480 s. `real` is the
time of the 370 modules that all twelve finished, `sample` that of the first
round of the four files, each over the geometric mean of the twelve.

| processor | real | sample | sample took |
| --- | ---: | ---: | ---: |
| EPYC 7763 | 1.29 | 1.22 | 6.0 s |
| EPYC 7763 | 1.28 | 1.20 | 5.9 s |
| EPYC 7763 | 1.30 | 1.26 | 6.2 s |
| EPYC 9V74 | 1.20 | 1.17 | 5.7 s |
| EPYC 9V74 | 1.00 | 1.00 | 4.9 s |
| EPYC 9V74 | 1.00 | 1.01 | 5.0 s |
| EPYC 9V74 | 0.98 | 0.99 | 4.9 s |
| EPYC 9V74 | 0.95 | 0.95 | 4.7 s |
| EPYC 9V74 | 0.92 | 0.92 | 4.5 s |
| Xeon 6973P-C | 0.80 | 0.82 | 4.0 s |
| EPYC 9V45 | 0.76 | 0.82 | 4.0 s |
| EPYC 9V45 | 0.74 | 0.79 | 3.9 s |

The sample is within 8% of the real speed on all twelve. Machines with a 9V74
differ by 30% among themselves, which a table of processor names cannot tell.

## An artifact's name does not elect a machine

In the same run eight machines uploaded an artifact of one name at the same
second, twelve times. All 96 uploads succeeded. In the twelfth round one machine
read the content of machine 2 and others that of machine 7. So a name cannot
settle which of several machines decides.

## When the machines of a run start

Of 2,584 divided runs in the engine's records up to that day, a machine started
over 60 s after the first in 24 and over 300 s in 2. Machine 0 started over 60 s
after the first in 11 and over 300 s in none; its longest lag among the 25 runs
with the widest spread was 269 s.

A division picks its sample by a rule (heaviest first of the modules that import
only Lean's library, each at most 1.5 s, at most four and 4.5 s together). At
`c5cdc67507` that gives `Value`, `Confluence`, `Grammar` and `ElementKeys`, 4.3 s
by the kept times. Three of them were in the sample above. `Grammar` was not run
four at once there: its one time in the build of the model stands in for it, and
the sum then predicts the real speeds within 5%, in 4.2 to 6.9 s.

## Replays

These are forecasts, calibrated on run 52986134722. The replay runs a division
with four modules at once on each machine. The module times are those of that run
over 1.29 on a 7763, 1.0 on a 9V74 and 0.75 on a 9V45, times 1.17, which stands
for `:c.o`, `:dynlib` and the rest that the division leaves out: today's division
then ends after 1,607 s against the 1,601 s measured. The division reads the kept
times scaled so that machines taken as equal give the 905 s that run printed. A
module's time is off by 15% and a sample by 6% (one standard deviation). Eight
trials each, median and longest:

| machines | today | speeds, pieces as now | speeds, over 1.5 × estimate | speeds, by progress |
| --- | ---: | ---: | ---: | ---: |
| those of that run | 1,607 / 1,641 s | 1,310 / 1,445 s | 1,196 / 1,247 s | 1,183 / 1,195 s |
| six 7763, two 9V74 | 1,601 / 1,693 s | 1,631 / 1,665 s | 1,754 / 2,530 s | 1,418 / 1,518 s |
| eight 7763 | 1,609 / 1,705 s | 1,741 / 1,838 s | 2,043 / 2,761 s | 1,620 / 1,742 s |
| eight 9V45 | 966 / 1,049 s | 1,033 / 1,095 s | 963 / 1,015 s | 938 / 1,023 s |
| those of that run, a build three times as long | 5,193 / 5,379 s | 4,575 / 5,331 s | 4,308 / 5,708 s | 3,570 / 3,913 s |
| eight 7763, a build three times as long | 5,244 / 5,361 s | 5,771 / 6,307 s | 5,839 / 5,954 s | 4,900 / 5,350 s |

Spreading a machine's pieces over a multiple of the estimate runs out of pieces
where the build outlasts the estimate, and it does on slow machines, whose speeds
relative to each other do not show that all are slow. By progress, a machine
takes its own pace: with the part `d` of the seconds of its modules for others
given away after `t` seconds, it expects to need `(t + 0.1 E) / (d + 0.1)` seconds,
where `E` is the estimate. It spreads what is left of its pieces over 1.25 times
that, with a pause of 5 to 60 s, and pauses 5 s where every module left can have
a piece of its own.

`FlowRows` alone took 916 s on a 7763.
