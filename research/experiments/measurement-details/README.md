# Retrieving a successful measurement's research details

Can a work download the files a measurement selects while keeping the engine's
timing CSV on its existing path? Reject the change if a successful hosted
Firn slice does not yield both artifacts, if the downloaded step records omit
a side or fail to match the timed rows, or if collection changes the timing CSV.
Use one `firn-build` round with `cold-check` on a GitHub-hosted runner. Compare the
artifact contents with the earlier successful run and record the durations of
the added steps separately from the time of the measurement.

In [run 47936541530](https://github.com/Ming-Research/Whitefoot/actions/runs/47936541530),
the preparation and timing steps succeeded and the downloadable `measurement`
artifact contained only `measurement.csv`. The workflow uploaded that file, and
the harness displayed captured command output only on failure.

The [red static check](https://github.com/Ming-Research/Whitefoot/actions/runs/48996110820)
produced the three timing rows for the test's probe and failed at the missing
collector. The [hosted control job](https://github.com/Ming-Research/Whitefoot/actions/runs/49001863220/job/150720262232)
detected an omitted artifact, an included symlink, a changed timing CSV and
Firn writing its step records outside the publishable directory. The
[static check with the implementation](https://github.com/Ming-Research/Whitefoot/actions/runs/49002060168)
passed after removal of the temporary workflow.

The [filter controls](https://github.com/Ming-Research/Whitefoot/actions/runs/49005132551/job/150730821210)
ran both test versions. The extended test failed when a collector created
staging for an existing empty details directory or copied a hidden file. The
earlier test passed both controls. Both tests rejected a collector that changed
the base preparation count from 7 to 8 inside the existing `counts.tsv`.

## Hosted Firn slice

[Run 49001863220](https://github.com/Ming-Research/Whitefoot/actions/runs/49001863220)
used GitHub's Ubuntu 24.04 runner with four processors. It ran one round of
`cold-check` for Firn `97b419016c6759161e8b990f5812fba67166b579`, with candidate
`9721d35648991c567d0d88511c5e212f74a4091f` and base and twin
`77ac7933eab1cb18ade5a3e1352e15d11ba145b4`. The temporary workflow used the same
steps as the production workflow from preparation through both artifact uploads.

The work downloaded the `measurement` and `measurement-details` artifacts by
run ID using GitHub's artifact API. The former held `measurement.csv` with three
timing rows. The latter held `steps.tsv` with 25 rows and 1,563 bytes (SHA-256
`043626ad79c17b355aa2ebec8581e82e5d1c46e607de18e59da7f809922a5b99`). The round
and piece match on every timed row, and each compiler time matches CSV `wall`
to the TSV's millisecond precision.

| Side | Prepare rows | Timed rows | Compiler seconds in TSV | CSV `wall` rounded to milliseconds |
| --- | ---: | ---: | ---: | ---: |
| base | 8 | 3 | 31.518 | 31.518 |
| twin | 4 | 3 | 32.078 | 32.078 |
| candidate | 4 | 3 | 32.086 | 32.086 |

GitHub's [job record](https://github.com/Ming-Research/Whitefoot/actions/runs/49001863220/job/150720261907)
reports 97 seconds for the timing step. Staging began and ended in the same
recorded second and the details upload took one second at the record's
resolution. Both ran after timing. The compressed details artifact was 507
bytes. These are observed costs for this hosted slice.

## Failure controls

The hosted controls ran the production workflow steps over one harness round
with three sides and a fixed metric. Each row below compares the same input
before and after isolating details errors from the timing verdict.

| Injected condition | Earlier job | Revised job | Revised artifacts and warning |
| --- | --- | --- | --- |
| Unreadable file in the details directory | Failed with a timing CSV available | Passed | Valid timing CSV and staging warning |
| Staged path moved before the details upload | Failed with a timing CSV available | Passed | Valid timing CSV and upload warning |
| Nonnumeric timing metric | Failed | Failed | Timing error in the log |
| Ordinary success | Passed | Passed | Both artifacts |

Both revised CSVs from the details failure cases were downloaded and checked
for three rows for round 1, one per side, with the expected `wall` value. The
warning names the failed step, whose log records the underlying error.
[Earlier run](https://github.com/Ming-Research/Whitefoot/actions/runs/49003864856) ·
[Revised run](https://github.com/Ming-Research/Whitefoot/actions/runs/49004048456)

## Filename and job deadline controls

Run the same one-round probe on the old and revised workflows on GitHub-hosted
runners. Supply a valid details file alongside a filename containing a colon
in one job. The revision fails this control if the valid file cannot be
downloaded with its original name and contents or the rejected name gives no
warning. In a separate job, delay staging past the job deadline after timing
succeeds. Check whether the timing archive already exists and contains the
three timing rows. The deadline should still cancel the job.

[Hosted run 49007330304](https://github.com/Ming-Research/Whitefoot/actions/runs/49007330304)
ran both versions. The original upload action rejected `counts:legacy.tsv`
and published no details artifact. The revised collector warned and skipped
that file. The downloaded details ZIP held only `counts.tsv`, with all three
preparation records byte for byte. The extended regression rejected the
original file list and passed with the revised collector. With `dotglob`
enabled and only a hidden file present, the revised workflow skipped details
upload. The original attempted the upload and warned when the action found
no files.

Both deadline jobs timed one round and were cancelled in staging at the
one-minute job limit. The original skipped CSV upload. The revised workflow
uploaded the timing CSV before staging, and its downloaded ZIP contained all
three timing rows with the expected round, piece and metric. The engine
requires a finished slice to use its CSV for comparison, so the retained CSV
serves as evidence for a cancelled run.

## Bounding optional publication

Run one round per job on GitHub-hosted runners. Give the jobs a four-minute
deadline and retain the production one-minute step limits and completion
margin. Let one job reach the admission cutoff after publishing its CSV.
Delay staging in another job and delay a test-only Node action in the upload
step of a third job. A fourth job exercises the pinned upload action without
delays. Reject the change if a delayed optional step cancels a timing job, if
a stop or skip lacks a warning, or if the ordinary job loses either artifact.
Download and check the three timing rows from the jobs that skip or stop.

[Hosted run 49008213544](https://github.com/Ming-Research/Whitefoot/actions/runs/49008213544)
finished all four jobs successfully. The late job warned and skipped
publication. GitHub stopped the delayed staging and Node upload steps at
their respective step limits. Each logged a warning that identified the
failed step, then completed scratch cleanup. The ordinary job published both
artifacts through the pinned action.

The four downloaded timing archives each held three valid rows for round 1
and piece `sample`, one for each side with `wall=1`. The ordinary details
archive held the three expected preparation records in `counts.tsv`. The
delay controls exercise GitHub's job and step limits. The engine's separate
cumulative request budget still applies.

## Publication time and the next slice

The engine charges each job's elapsed time to the request. Its comparison
also subtracts the timed rows from that elapsed time to estimate the fixed
cost of the next slice. The example below holds all timing rows constant
and varies only the time to publish details.

Use one unresolved piece with the six rounds of the engine's `NEEDS_12`
fixture. Each round has three one-second runs. The budget is 65 seconds, and
the first slice takes 30 seconds before optional publication.

| Publication | First job elapsed | Time left | Estimated fixed cost | Estimated next slice | Fits |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 s | 30 s | 35 s | 12 s | 30 s | Yes |
| 4 s | 34 s | 31 s | 16 s | 34 s | No |

These figures follow from the [engine's comparison rule](https://github.com/Ming-Research/wf-agents/blob/60225564e9dc412ea52b4798e53ec00e2fa5b041/crates/carry_base/src/comparing.rs#L548).
Run through that rule, the first case is expected to schedule rounds 7
through 12 and the second to end unresolved after six rounds, both retaining
the original timing rows. That is arithmetic from the rule, not a run of the
engine. Publication is requested only by an opt-in, so an ordinary comparison
does not pay this cost.

## Publication by request

Run the same one-round fixture on GitHub-hosted runners with the publication
input omitted and with it set to `yes`. The fixture writes `counts.tsv` in
both cases. The default job must skip the publication clock, staging and
upload. The opted-in job must publish the known detail bytes. Both jobs must
publish the timing CSV with the expected three rows, piece, round and metric.
Reject the change if the default job performs publication work or the opted-in
job loses either artifact. Record staging and upload durations separately from
the timing rows, at the resolution GitHub reports.

[The control before the opt-in change](https://github.com/Ming-Research/Whitefoot/actions/runs/49010260624/job/150747450575)
failed because the default job ran all three publication steps. With the
opt-in change, the default job skipped all three steps and the opted-in job
completed them. Both jobs succeeded. Each downloaded timing CSV contained
one row per side for round 1 and piece `sample`, with `wall=1`. The opted-in
details archive contained only `counts.tsv`, with the 26 expected bytes.
The opted-in job's staging began and ended within the same recorded second.
The upload action took about 1.5 seconds from its first log line to the line
reporting its finished upload. Both steps followed the timing CSV upload.
[Hosted control](https://github.com/Ming-Research/Whitefoot/actions/runs/49010508117) ·
[Opted-in job](https://github.com/Ming-Research/Whitefoot/actions/runs/49010508117/job/150748247190)

## Engine and job deadlines

Use the same one-round fixture for both versions of the publication step. Keep
the GitHub job budget open while supplying an engine deadline two minutes away.
The revised job must finish with a warning and a valid timing archive. The old
step should upload the details despite the short engine budget. Also exercise
an ample budget, a GitHub job deadline that comes first, missing and malformed
engine inputs, the default request, and a stalled details upload. The ample
opt-in must publish the fixture's bytes. The other revised jobs must finish
successfully with the three expected timing rows and no details archive. The
workflow tests supply the deadline themselves. The engine's own dispatch is
checked on the production engine after this change merges: a six-minute
request downloads both artifacts and matches their rows and bytes, a
two-minute request warns, skips details and still counts its timing rows, and
a job that stalls after the timing upload is cancelled by the engine and
counts no row.

[Hosted run 49773109303](https://github.com/Ming-Research/Whitefoot/actions/runs/49773109303)
ran both versions with the same two minutes left before the supplied engine
deadline. The old step uploaded details. The revised step warned and skipped
publication. The job-first case also warned and skipped with time still left
on the engine clock. Missing, malformed and out-of-range inputs each produced
a warning. The default request skipped the publication steps. GitHub stopped
the delayed test upload action at its step timeout, and the job warned and
finished successfully. The requested case with ample time uploaded both
artifacts through the pinned action.

The [download job](https://github.com/Ming-Research/Whitefoot/actions/runs/49773109303/job/153337703971)
checked all nine timing CSVs for the expected three sides, round, piece and
metric. The only two details archives came from the old step and the requested
case with ample time. Both held only `counts.tsv` with the expected 26 bytes.
The hosted workflow supplied the deadline to test publication on both sides of
the cutoff.

## Retrieving subsequent slices

For an engine request, use its slice links or query `timed` for `run_id` by work,
measurement and `source = 'measure'`, ordered by request and slice. Download
`measurement-details` from each corresponding GitHub Actions run that provides
it. Each artifact is for one slice. Preserve the run ID with any extracted
evidence so its timing table can be found again.
