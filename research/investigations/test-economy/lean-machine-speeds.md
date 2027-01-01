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

## Replays before the change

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
a piece of its own. It pauses 200 s as soon as what is left would only just last to
minute 95 that way, for a machine that makes most of its modules early. No machine
came to that in the replays below calibrated on two runs, four trials a mix.

Pieces by progress alone, with the build still divided as for equal machines, were
forecast by the same replay, median of eight trials:

| machines | today | pieces by progress only |
| --- | ---: | ---: |
| those of that run | 1,607 s | 1,570 s |
| six 7763, two 9V74 | 1,601 s | 1,523 s |
| eight 7763 | 1,609 s | 1,585 s |

That is about 30 s for the machines of that run. The replay calibrated after the
change, [below](#why-the-gain-is-smaller-than-forecast), gives this way more: 285 s
on the same machines, against 779 s with the speeds as well.

`FlowRows` alone took 916 s on a 7763.

## The change measured

The same commit, `c5cdc67507`, was built from nothing on December 31, 2026, at
the same time by the scripts of main at `56e1eb489a`
([run 52998463929](https://github.com/Ming-Research/Whitefoot/actions/runs/52998463929))
and by those that divide by speed
([run 52998463903](https://github.com/Ming-Research/Whitefoot/actions/runs/52998463903)).
Both passed every stage. GitHub gave them different machines.

| | before | after |
| --- | ---: | ---: |
| machines | two 7763, two 8370C, 8573C, 9V74, two 9V45 | two 7763, two 9V74, 6973P-C, three 9V45 |
| last module ended | 2,206 s | 2,056 s |
| jobs of the parts | 2,172 to 2,248 s | 2,057 to 2,112 s |
| modules made by the two 7763 | 491, 527 | 645, 610 |
| their estimated seconds at equal speed | 3,335, 4,040 | 2,698, 2,976 |
| pieces of a machine | 77 to 83 | 85 to 107 |

The modules that waited for one of the four places of a machine, looked at every
30 s from its first module to its last, median and most:

| before | modules made | waiting | after | modules made | waiting |
| --- | ---: | ---: | --- | ---: | ---: |
| 7763 | 491 | 53 / 84 | 7763 | 645 | 28 / 81 |
| 7763 | 527 | 58 / 87 | 7763 | 610 | 81 / 127 |
| 8370C | 487 | 0 / 9 | 9V74 | 454 | 0 / 3 |
| 8370C | 502 | 12 / 39 | 9V74 | 482 | 0 / 4 |
| 9V74 | 485 | 0 / 7 | 6973P-C | 426 | 0 / 0 |
| 8573C | 377 | 0 / 4 | 9V45 | 463 | 0 / 3 |
| 9V45 | 540 | 0 / 3 | 9V45 | 353 | 0 / 3 |
| 9V45 | 458 | 0 / 1 | 9V45 | 434 | 0 / 4 |

After the change only the two 7763 have a queue. It is not shorter as a whole: a
median of 28 and 81 against 53 and 58, though both had less work by the estimate.
[Why the gain is smaller than forecast](#why-the-gain-is-smaller-than-forecast)
says what the estimate leaves out.

The time from the end of a module to Lake's line for it on a machine that took
it, median and 90th percentile:

| begun after | before | after |
| ---: | ---: | ---: |
| 0 s | 10.6 / 15.7 s | 17.5 / 30.4 s |
| 200 s | 12.2 / 23.0 s | 19.1 / 41.5 s |
| 400 s | 14.4 / 21.6 s | 17.6 / 30.5 s |
| 600 s | 17.0 / 26.9 s | 15.3 / 27.1 s |
| 800 s | 21.6 / 32.6 s | 14.8 / 22.9 s |
| 1,000 s | 28.7 / 41.9 s | 15.2 / 24.3 s |
| 1,200 s | 29.2 / 46.4 s | 14.4 / 24.5 s |
| 1,400 s | 30.7 / 50.6 s | 13.2 / 23.6 s |
| 1,600 s | 34.1 / 59.1 s | 15.4 / 24.6 s |
| 1,800 s | 36.0 / 63.5 s | 8.5 / 21.1 s |
| 2,000 s | 47.1 / 67.8 s | 4.7 / 8.3 s |

It no longer grows. In the first 600 s it is longer than before, as the room is
now spread evenly over the build. With room for about 109 pieces in 2,050 s a
machine sends one every 19 s at best, so the median stays near 15 s. The aim had
been at most 15 s in every window, which 6 of the 11 windows miss. A smaller
spread than 1.25 gives no earlier end in the replays, and with 1.0 the pieces
run out and the build ends 300 to 700 s later.

**The sample** ([run 52998463962](https://github.com/Ming-Research/Whitefoot/actions/runs/52998463962)):
on twelve machines the rule's four modules took 4.7 to 6.7 s and told the time of
the 330 modules that all of them finished within 7%.

**The wait.** With nothing to restore a machine waited 8 to 17 s for the
division. Where it restored a kept build
([run 52998463925](https://github.com/Ming-Research/Whitefoot/actions/runs/52998463925),
36 to 68 s for the restore) it waited 0 to 1 s after that.

## Why the gain is smaller than forecast

This build is larger than that of run 52986134722, on which the forecasts were
calibrated: at equal speed it is estimated at 1,299 s, and that one at 905 s. The
chain of modules that ended last held 180 to 200 s of
compiling in both runs, and about 1,500 s in the queues of the 7763.

The division counts the compiling of modules only. Each machine also compiles
and links the C code of about 2,650 modules, its own and those it takes. On the
fast machines that took 1,400 to 1,500 s of processor time, about 0.55 s a module and nearly
as much as compiling its own modules. All eight machines do this
work alike, it runs beside the four compilations, and it weighs most on a slow
machine: the two 7763 of the second run used 78% and 95% of their processors, the
9V45 41% to 50%.

A replay of this build from nothing that runs this work beside the four
compilations, 0.95 estimated seconds a module, gives the queues of both runs and ends after 2,280 and 1,910 s against
the 2,206 and 2,056 s measured. With a module's time off by 15% and a sample by
5%, eight trials each, median and longest:

| machines | before | pieces by progress only | speeds and progress |
| --- | ---: | ---: | ---: |
| those of the run after | 2,501 / 2,663 s | 2,388 / 2,603 s | 1,857 / 1,900 s |
| those of the run before | 2,314 / 2,411 s | 2,250 / 2,281 s | 1,934 / 2,071 s |
| those of run 52986134722 | 2,627 / 2,723 s | 2,342 / 2,559 s | 1,848 / 1,869 s |
| six 7763, two 9V74 | 2,614 / 2,758 s | 2,335 / 2,553 s | 2,138 / 2,204 s |
| eight 7763 | 2,572 / 2,624 s | 2,337 / 2,547 s | 2,493 / 2,586 s |
| eight 9V45 | 1,668 / 1,696 s | 1,435 / 1,569 s | 1,522 / 1,584 s |

The replay favours the new way: it was 3% slower than the run before and 7% faster
than the run after. Scaled by these two ratios, which rest on one run a side, the
medians are:

| machines | before | speeds and progress | change |
| --- | ---: | ---: | ---: |
| those of the run after | 2,420 s | 2,000 s | -17% |
| those of the run before | 2,240 s | 2,080 s | -7% |
| those of run 52986134722 | 2,540 s | 1,990 s | -22% |
| six 7763, two 9V74 | 2,530 s | 2,300 s | -9% |
| eight 7763 | 2,490 s | 2,680 s | +8% |
| eight 9V45 | 1,610 s | 1,640 s | +2% |

So the division by speeds gains where the machines differ. Where all are equal it
gains nothing and may lose, up to 8% here on eight 7763.

Counting the C code in the division was tried in the same replay, one trial a mix.
With 0.5 s a module it ended 4% to 5% earlier on the machines of the two runs and about
2% later on eight equal ones and on six 7763 with two 9V74, so the division does not
count it. Doing that work once for all machines would remove about two fifths of
the processor time of a divided build.

## Deleting what was taken, and sixteen machines

Measured on January 1, 2027. In run 53190107279 (eight machines, 47,489 s of
work) the machines were estimated at about 1,740 s and took 1,801 to 2,459 s.
Each gave a piece about every 20 s for three quarters of the build. In the last
quarter five of the eight left 137 to 202 s between pieces on average, 382 s at
most, as `pause` kept room for the 155 minutes a part may take.

Since then a machine deletes each piece some minutes after the others could
take it (three in the runs below, five and a half in what merged, so that a machine
that missed one has been given up by then), and gives the next after 5 s, or 10 s on sixteen machines. One commit
that changes a definition every module sees was built three ways at the same
time, one run each. Its plan rebuilds 3,159 modules:

| exchange, machines | run | longest part | whole check | pieces | median gap |
| --- | --- | ---: | ---: | ---: | ---: |
| before, 8 | [53204834847](https://github.com/Ming-Research/Whitefoot/actions/runs/53204834847) | 1,152 s | 29.1 min | 668 | 10.4 s |
| deleting, 8 | [53204838031](https://github.com/Ming-Research/Whitefoot/actions/runs/53204838031) | 1,074 s | 31.7 min | 1,175 | 5.3 s |
| deleting, 16 | [53204840523](https://github.com/Ming-Research/Whitefoot/actions/runs/53204840523) | 718 s | 22.5 min | 775 | 10.3 s |

In the second run one machine ran out of memory in `Fixtures.PendingLaunches`,
and the job `proof` built that module again, which took about four minutes more.
This build was short enough that the old exchange had not yet slowed down much:
its last quarter had gaps of 8 s on average. So the table shows what sixteen
machines gain, and not what deleting gains on a build as long as the first.
No upload, deletion or look at the other machines failed.
