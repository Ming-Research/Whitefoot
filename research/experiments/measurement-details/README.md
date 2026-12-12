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
