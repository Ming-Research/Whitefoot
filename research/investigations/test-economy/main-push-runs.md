# Checks started by a push to main

What a push to main starts in `gate.yml`, `io-hosts.yml` and `sanitizers.yml`,
how much of it is the push of a merge the wf-agents engine made, and what
replaces it. This is a record of the counts that grounds the decision to skip
that push (`gate-runs-where-a-merge-is-decided`,
`io-hosts-and-sanitizers-check-what-a-change-touches`) and to check main every
night (`main-is-checked-whole-each-night`, now
`main-is-checked-whole-each-week`); it is not a measurement of cost in
processor time.

## What was counted

Each workflow's run list on GitHub, filtered to the event `push` and the
branch `main`, read from the list's page on the date of this record (the
number of results shown at the top, and the first page of runs). `gh` was not
logged in on the machine that wrote this, so the numbers come from the page and
not from the API; the figures below are the page's, and the recount command
below gives them from the API.

| Workflow | Runs from a push to main, all time | First page | Wall time of a run on the first page |
|---|---|---|---|
| `gate.yml` | 592 | 25 runs, 7 and 8 December 2026 | 5 min 55 s to 8 min 3 s; 23 passed, 2 failed |
| `io-hosts.yml` | 591 | first 10 runs read | 5 min 28 s to 8 min 8 s, all passed |
| `sanitizers.yml` | 209 | first 10 runs read | 5 min 10 s to 6 min 2 s, all passed |

The first page of the gate's list holds 25 runs, one for each main commit of
about a day and a half. Of the latest 60 commits on main's first-parent line
(`git rev-list --first-parent -60 <main>`), 58 are merge commits with two
parents whose tree is their second parent's tree, the form of the engine's
merge (the engine keeps a merge only on that condition); each of them ran the
three workflows a second time on a tree the engine had already checked by hand
with the same three. This is the share of pushes the change skips, up to the
condition on the merged pull request's branch (`work-*`) that git alone does
not show.

Not counted: the job minutes of a run (a run's wall time is its slowest job; a
gate run has the Linux jobs of the matrix, an I/O run has Linux and Windows
jobs, a sanitizer run several jobs), and the queue time before a run starts.

To recount, with `gh` logged in:

```
gh api --paginate "repos/Ming-Research/Whitefoot/actions/workflows/gate.yml/runs?event=push&branch=main&per_page=100" --jq '.workflow_runs[] | [.id, .created_at, .updated_at, .conclusion] | @tsv'
gh api "repos/Ming-Research/Whitefoot/actions/runs/<id>/timing" --jq .run_duration_ms
```

and the same for `io-hosts.yml` and `sanitizers.yml`; the timing call gives
the run's billable time for each runner type, which is the job minutes.

## What replaces it

- A push to main whose head is the engine's merge starts no check
  (`.github/gate-scope.sh`): the head has two parents, its tree is its second
  parent's tree, and the pull request merged by it comes from a `work-*`
  branch of this repository. Another push to main checks as before.
- `nightly.yml` calls the three workflows on main's head every night, so what
  the change-scope narrowing leaves unchecked in a merge (the I/O hosts and
  the sanitizers where the change touched no path they read) and each stage's
  time budget are checked once a day. The engine reads the workflow's runs
  (`[ci.nightly]` of `wf-agents.toml`).

## Time budgets after the change

`.github/recompute-time-budgets.py collect` reads a workflow's runs by its file
name (`--workflow gate.yml`), so the jobs of a nightly run, which belong to
`nightly.yml`'s run, are not collected into a budget sample. The samples come
from the runs the engine asks for by hand, which are on `main` as well, and
from the pushes to main that are not engine merges. Whether `collect --branch
main` reads the engine's runs is to be confirmed on the first recompute after
this change; a nightly run's budgets are held to the table as any other run's.
