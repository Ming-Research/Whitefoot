# Making each Lean module on one machine of a divided build

## What was wrong

In [run 52905024602](https://github.com/Ming-Research/Whitefoot/actions/runs/52905024602)
eight machines each built all that their targets import. 2,050 distinct
modules had to be made and the machines made 5,866. The jobs of the parts
took 20 to 29 minutes and the whole run took 37.

The Lean seconds that the logs of that run give, the median where several
machines made a module, add up to 4.3 core hours for the modules the parts
make. The longest import chain is 1,066 s. No division can end sooner than
that chain.

## Two ways to share, worked out

Both plans below come from those seconds, on eight machines of four
processors, and are forecasts.

- **Waves.** Each machine builds a batch of modules, uploads it, and starts
  its next batch from what the others uploaded. With 12 s before and 8 s after
  a batch, the best of 14 batch lengths ended after 2,424 s. One long module
  keeps back every product of its batch.
- **One build that waits.** Each machine runs one `lake build` of its own
  modules. The program in Lean's place waits for a module that another machine
  makes and puts its files where Lake asked for them. A finished module goes
  out at once. With 15 s from the end of a module to its use elsewhere, the
  last module ends after 1,084 s.

The second plan was replayed with other module times than it was made for. With
each time off by up to 40%, and with machines that start up to 90 s apart, it
ended after 985 to 1,146 s at an exchange of 12 or 20 s. Twelve machines gain
nothing over eight, and six lose about a minute.

## What was tried on GitHub

Two small changes on December 31, 2026, with the modules dealt out in turn
over three machines, so that nearly every import comes from another machine:

- [A change that passes](https://github.com/Ming-Research/Whitefoot/actions/runs/52914202853),
  of 16 modules for the parts. Each was compiled on one machine and no module
  was compiled for another machine. An upload took 0.6 to 1.2 s, and finding
  and unpacking one 0.1 to 0.8 s after a look every 2 s. A machine uploads at
  most every 10 s, which is most of the wait. Lake ran with 2,104 or more
  threads and the stage used at most 534 MiB.
- [A proof that fails on one machine](https://github.com/Ming-Research/Whitefoot/actions/runs/52914211180).
  The other two reported the same error at the same place, left out what
  imports the module, and built the rest.

A complete large rebuild was not run for this. The first check that needs one
gives the measured time:

```sh
gh run view RUN --json jobs -q '.jobs[]|[.name,.startedAt,.completedAt]|@tsv'
```

The step `Say what was exchanged` of each part lists every exchange with its
size and seconds, and warns of modules compiled for a machine that was given up.
