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

For an engine request, use its slice links or query `timed` for `run_id` by work,
measurement and `source = 'measure'`, ordered by request and slice. Download
`measurement-details` from each corresponding GitHub Actions run that provides
it. Each artifact is for one slice. Preserve the run ID with any extracted
evidence so its timing table can be found again.
