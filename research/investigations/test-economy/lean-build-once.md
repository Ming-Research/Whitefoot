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

Small changes on December 31, 2026, with 16 modules dealt out in turn over
three machines, so that nearly every import comes from another machine:

- [A change that passes](https://github.com/Ming-Research/Whitefoot/actions/runs/52914202853).
  Each module was compiled on one machine, and the last job made none of the
  16 again. Lake ran with 2,116 threads, as a build of 2,000 modules does, and
  a part used at most 534 MiB. This run exchanged through the artifact service
  directly.
- [The same with GitHub's package](https://github.com/Ming-Research/Whitefoot/actions/runs/52915966824),
  as in the first version of the action. A machine uploaded at most every 10 s and looked every 2 s.
- [A proof that fails on one machine](https://github.com/Ming-Research/Whitefoot/actions/runs/52914211180).
  The other two reported the same error at the same place, left out what
  imports the module, and built the rest.
- [A machine switched off 20 s into its build](https://github.com/Ming-Research/Whitefoot/actions/runs/52915435889).
  The other two waited until 300 s had passed with no sign of it, compiled its
  four missing modules themselves, and passed after 308 and 317 s. Each warned
  `This machine compiled 4 modules of machine 1 itself: machine 1 was not heard
  of for 300 s.`
  The last job waits for every part to end. GitHub gave the lost job up 46
  minutes after it began, the last job then built its modules and passed, and the
  check failed after 53 minutes for the lost part. The last job waited so
  before this change too.
- [A run started again](https://github.com/Ming-Research/Whitefoot/actions/runs/52919740247).
  With all jobs again, the machines listed no artifact of the first attempt and
  exchanged anew. With one part again, it listed the 19 artifacts of the attempt
  before, took the others' seven pieces within 2 s and built its own modules.
  Since machines delete what was taken, such a part builds again what is gone.

The package lists at most 1,000 artifacts of a run, so a machine deletes what
the others have had three minutes to take (`.github/actions/proof-share/exchange.mjs`).

How the modules are now divided by the speeds of the machines, when a machine
uploads, and complete builds measured are in
[lean-machine-speeds.md](lean-machine-speeds.md). The times of another run's jobs:

```sh
gh run view RUN --json jobs -q '.jobs[]|[.name,.startedAt,.completedAt]|@tsv'
```

The step `Say what was exchanged` of each part lists every exchange with its
size and seconds, and warns of modules compiled for a machine that was given up.
