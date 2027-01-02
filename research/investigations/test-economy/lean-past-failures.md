# Compiling past a failed Lean module (2027-01-02)

After a red fast Lean check `.github/proof-past.sh` compiles what imports the failed
module, so that one check shows the errors of every layer. It stopped after 300 s.

## What the limit did

The last 170 red runs of `fast.yml` before 2027-01-02 00:55 UTC, from their logs: 141
went on past a failure and 28 of those reached the limit, 22 without one more error.
In 67 only files that the request named had failed; those took 89 minutes together,
and 9 showed more errors.

## Replays

The same commits with a limit of 1,800 s, and the time at which each module with
errors was found:

| Run replayed | Errors shown before | Replay | Took | Found |
| --- | ---: | --- | ---: | --- |
| 53222881721 | 0 | 53226488847 | 623 s | none more |
| 53222273207 | 0 | 53226492102 | 638 s | none more |
| 53224144487 | 0 | 53226495072 | 1,800 s, the limit | 1, at 175 s, and modules that only check axioms |
| 53222218860 | 36 | 53231059793, by the new rule | 403 s, to the end | 20 modules, from 3 s to 372 s, never 110 s apart |

A work's own workflow that compiled everything past its failures ran 79 minutes
(53217766800) and showed errors in more than ten modules.

## The rule

Where errors are found they come one soon after another, and where none came for
300 s none came later in these replays but those of axiom checks. So the step goes on
while errors are still found: it stops when no module more had one for 300 s, or after
1,800 s. Where nothing that was asked for imports a failed module, it does not start.
Building past failures on several machines was not tried: most checks it would speed
up show nothing more.
