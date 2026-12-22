# Gate result download in run 49792958523

On 2026-12-16 the engine checked commit
`6244e8d8ee4f31a4cbdd389420f63ac18f2dd5aa` in the same GitHub Actions run
twice. The engine's `timed` records for work 1421 record `again=0` and
`again=1` under `run/44/round/1`. The workflow dispatch's GitHub `head_sha`
was `0c096d2ce5a4e641fce9f4945de7febbdffda0d4`. The engine supplied the
checked commit as an input. Both attempts used the same merge and download
action revisions.

| Attempt | `Gate on both platforms` job | Artifact ID from merge | Download and verdict |
| --- | --- | --- | --- |
| [1](https://github.com/Ming-Research/Whitefoot/actions/runs/49792958523/attempts/1) | [153409241001](https://github.com/Ming-Research/Whitefoot/actions/runs/49792958523/job/153409241001) | `16997302161` | All 11 group jobs passed. Upload finalized at 12:15:18.342 UTC. At 12:15:18.672 the download reported `Artifact not found for name: test-results`, before selecting an ID or transferring bytes. The stage check then reported missing timing and budget files. |
| [2](https://github.com/Ming-Research/Whitefoot/actions/runs/49792958523/attempts/2) | [153409528863](https://github.com/Ming-Research/Whitefoot/actions/runs/49792958523/job/153409528863) | `16996806952` | The action downloaded `16997302161`, the artifact from attempt 1. The download and stage-file check passed. The job reported a green matrix. |

The [run artifact listing](https://api.github.com/repos/Ming-Research/Whitefoot/actions/runs/49792958523/artifacts?name=test-results)
reports both artifacts under the same name. Both ZIPs are 121,869 bytes and
have different SHA-256 digests. The GitHub download endpoint returned ZIPs for
both IDs when investigated. The second attempt's log also records the
first ZIP's digest after downloading it. These observations establish the
failure in the name lookup immediately after publication and the selection of
an earlier artifact on retry. The logs expose no internal GitHub reason for
the failed lookup. They establish no failure of the ZIP transfer or extraction
in attempt 1.

The merge action exposes the uploaded artifact's ID and digest. GitHub's
ZIP endpoint accepts the ID directly, and the workflow already has Actions
read permission. Fetching that ZIP with a bounded retry protects the existing
stage-file check from a delayed read and pairs the check with the upload by the
same job. The regression cases simulate a reader's responses. A hosted probe
can separately verify that the real merge output opens through the ZIP endpoint
under the workflow token. [Merge action outputs](https://github.com/actions/upload-artifact/blob/ea165f8d65b6e75b540449e92b4886f43607fa02/merge/action.yml) [GitHub artifact ZIP endpoint](https://docs.github.com/en/rest/actions/artifacts?apiVersion=2022-11-28#download-an-artifact)

The [static check before the fix](https://github.com/Ming-Research/Whitefoot/actions/runs/49796712499/job/153417984106)
ran on `5209345b504d400b7b34704d92e3d0c9e3437ab1` and exited with status 2.
Its new regression test failed at the workflow step check because the Gate
still downloaded the result by name. The [static check with the fix](https://github.com/Ming-Research/Whitefoot/actions/runs/49797923933/job/153422182449)
passed on `42b9ce2ecd8c9b85a3dae9c9dda234ae46b33905`. The test ran the
workflow's download script with simulated immediate success, a 404 followed
by success, persistent 404, a digest mismatch, and an invalid ZIP matching the
supplied digest. The permanent failures left no result directory.

The [hosted download probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49797922698/job/153422165029)
ran on the same commit. The merge action published artifact `16999465422`,
and the Gate script fetched it by ID on its first request and verified
SHA-256 `2fa35ffdc2f5f4c34e79b46af2fb9a4b851a7613d4b3c0ea9e981fa588bbc326`.
The Gate stage check passed and the probe compared both extracted CSVs with
the originals. The JUnit fixture was present and the separately published
batch receipt `16996824653` was retrieved and matched its own fixture. The
hosted probe verified real publication, retrieval and validation with the
workflow token. Recovery from a transient failure was demonstrated by the
simulated 404 case.

The [filename regression](https://github.com/Ming-Research/Whitefoot/actions/runs/49799398139/job/153427308044)
reproduced a `UnicodeDecodeError` on a ZIP whose digest matched and whose
filename contained invalid UTF-8. The [next static check](https://github.com/Ming-Research/Whitefoot/actions/runs/49799717602/job/153428400629)
passed with the artifact ID and decoding error in the diagnostic.

The [regression controls](https://github.com/Ming-Research/Whitefoot/actions/runs/49801094052/job/153433154977)
verified two more simulated responses. Removing timeout handling made a
timeout followed by a good response fail. Extracting directly into the
result directory made a CRC error in the last member leave partial results.
The production step recovered from the timeout and left no result directory
after the CRC failure.

## The other workflows that collect results (work 1635)

**The `download attempt N failed` lines in the static job.** The `static`
check's `repository-invariants` stage runs `python3 -B .github/junit.py
--self-test`. One of its tests runs the Gate's download script with a
simulated `gh` that answers 404, a wrong digest and a timeout, on the fixture
artifact ID `42`, and the script writes each retried attempt to stderr; the test
had redirected only stdout. Running the self-test alone printed eight such
lines, `test-results artifact 42: download attempt N failed: ...`, with the
test run passing. No real download failed. The test now captures stderr and
asserts the lines it expects.

**The `stages-*` collection.** `io-hosts.yml`, `proof.yml`, `sanitizers.yml`
and `map-sanitizers.yml` collected the stage files with `actions/download-artifact@v4`
and `pattern: stages-*`. At the commit that workflow pins, the action lists the
run's artifacts once, filters them by pattern and downloads what the list shows
(`src/download-artifact.ts`); it does not retry and does not fail on a short list.
The next step, `Check the stage files`, then failed the job for a missing file,
so an omission was loud. From GitHub's public API, in the last eight manual
runs of `proof.yml` and `io-hosts.yml` the last `stages-*` artifact was created 4
to 7 s before the `Test results` job started, against the 0.33 s of the Gate
failure above, and the engine's records of about 3,000 `Test results` jobs hold no
failure at a download step (the Gate's failed three times). A lagging listing in
these four workflows is therefore possible and not observed. The step now lists
the run's artifacts itself and judges the downloaded files with the same script
as before, listing again after waits of 5, 10, 20 and 40 s while a record is
missing.

The run's list orders artifacts by ID, not by creation. For run 49792958523,
the [hosted probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50750097287)
listed `test-results` artifact 16997302161 (created 12:15:18) before 16996806952
(created 12:15:49). `gh run download` keeps the first-listed artifact of a name
(`pkg/cmd/run/download/download.go` of v2.106.0, the version on the hosted
`ubuntu-24.04` image), so it would collect attempt 1's artifact, the earlier-attempt
selection recorded above for the lookup by name. An engine rerun leaves same-name `stages-*` artifacts of
both attempts in a run, so the step takes, for each name, the non-expired artifact
with the latest `created_at`, fetches it by ID and unzips it. It checks no digest;
the action it replaced only warned of a mismatch, and `unzip` checks each
member's CRC.

**`fast.yml`.** Its `results` job merged `junit-*` under `continue-on-error`
and did not check which jobs the merge took, so a lagging listing could drop a
job's results with no failed step. A merge cannot be repeated under one name, so
the job now waits, before merging, until the run lists `junit-<job>` for every
job that succeeded (up to the same 75 s), and fails if one never appears. A failed
job is not waited for: its report step may not have run (setup failed, or the job
was stopped for time) and its upload ignores an empty directory.

**Reruns and the `junit-*` merge in `gate.yml` and `fast.yml`.** An engine rerun
is another attempt of the same run, so a name that a job writes again has two
artifacts in the run. A hosted listing of every run started by hand (event
`workflow_dispatch`), probe run
[50790728366](https://github.com/Ming-Research/Whitefoot/actions/runs/50790728366),
found these runs with more than one attempt: `gate.yml` 41 of 909, `io-hosts.yml` 5
of 807, `sanitizers.yml` 6 of 762, none of the 635 of `proof.yml` and 606 of
`map-sanitizers.yml`, and none of the 1,000 newest of `fast.yml` (the listing stops
at 1,000 runs). Artifacts expire, so only 4 of those 52 reruns still hold any: Gate
runs 49806424723, 49800054813 and 49792958523, and Sanitizers run 47516071413. Each of
the four holds same-name artifacts, all `test-results`, and no same-name `junit-*` or
`stages-*`: in these reruns only the job that ends the run wrote its artifact again.
In two of the four pairs the higher artifact ID was created earlier (49806424723:
17004921616 at 13:27:45, 17003369533 at 13:28:19; 49792958523: 16997302161 at
12:15:18, 16996806952 at 12:15:49), in the other two later, so the ID says nothing
about the order of creation. `upload-artifact/merge@v4` takes the artifacts to merge
from `listArtifacts({latest: true})`, which keeps the highest ID of each name
(`filterLatest` in `@actions/artifact`'s `list-artifacts.ts`; the merge reads it in
`src/merge/merge-artifacts.ts`). A rerun that ran a group job (or one of fast.yml's
jobs) again would therefore leave two `junit-<job>` artifacts of which the merge may
take either one. The four runs that can still be read hold no such case, and the
other 48 cannot be read, so this says nothing about how often it happens.

**The merges of `gate.yml` and `fast.yml` (work 1651).** Both now choose by creation
time, as the four results jobs do. A step lists the run's artifacts, keeps for each
`junit-*` name the non-expired artifact with the latest `created_at`, fetches it by ID
and unzips it into one directory, listing again after waits of 5, 10, 20 and 40 s
while a listing or a fetch fails (a failed listing is kept apart from `jq`, since a
pipe takes the status of `jq` and would read it as an empty list); an
ordinary `upload-artifact@v4` then publishes the directory as `test-results`, and the
Gate's step that downloads it back and checks its digest is unchanged. A listing
that succeeds and holds no `junit-*` is not retried, as the merge listed once.
Not covered by that change: after a rerun, a new attempt's `junit-<job>` that the
listing did not show yet left the earlier attempt's artifact of that name as the
latest, and fast.yml's wait, which looked only for a name, passed on it.

## The artifacts of a job's latest attempt (work 1663)

**The rule.** A `junit-*` artifact is the result of its job in the run's latest
attempt only if it was created at or after that job's `started_at`. Both
workflows list the run's jobs with `jobs?filter=latest`, give each job its
artifact name (the job name without the commit suffix the Gate's job names carry,
and `<name> (<os>)` as `<name>-<os>`, the relation of the Gate's job-name and
artifact-name templates), and of the artifacts that qualify take the latest of
each name. A job whose result is required (the Gate with a green matrix: every
group job; fast.yml: the jobs whose `needs` result is `success`; the jobs
listing is not used for this, since it can show a finished job as not complete
for minutes) and has no such artifact is waited for with the listing waits of
5, 10, 20 and 40 s, and after the last one the step fails and names it. An
artifact that matches no job is waited for in the same way, since the jobs
listing can lag, and named after the last wait. A job that did not succeed has
its artifact taken if it is made since its start and is not waited for.

**What the jobs listing gives after a rerun.** For run 49792958523, attempt 2
(rerun of the failed `Gate on both platforms` job only), `jobs?filter=latest`
lists all 14 jobs with `run_attempt` 2 and new job IDs. The 13 jobs kept from
attempt 1 carry attempt 1's `started_at` and `completed_at`, which are before the
attempt's `created_at` of 12:15:34 (for example `unit 2 of 4`: started 12:09:57,
completed 12:14:20), and the rerun job has `started_at` 12:15:37, after it. An
artifact's `created_at` lies inside its job's window: in run 50809170818 the
artifact `junit-static` was created at 13:18:32, in the window 13:17:12 to
13:18:36 of the job `static`. So `created_at >= started_at` holds for the artifact
of a kept job, which is a valid result of that run, and fails for an artifact an
earlier attempt left under the name of a job that started again, with no
need to tell which jobs were rerun. The mapping was run over the jobs of run
49792958523 and a made-up artifact listing: the artifacts created before a
job's start were refused and the ones inside its window kept.

**Checked on GitHub.** On 2026-12-21 the artifacts of the three reruns of 2026-12-16
(Gate runs 49792958523, 49806424723 and 49800054813) had not expired. A temporary
workflow on a trial branch (run 50812245166, hosted jq 1.7, removed afterwards)
ran the step extracted from `gate.yml` (byte-identical to the one of `fast.yml`)
on the real listings:
- Over run 49792958523, the 11 group jobs kept from attempt 1 required with the
  commit suffix of the Gate's job names: exit 0, the artifact of every job
  collected (each job's `.xml` and its two timing CSVs), nothing missing.
- Over a run of its own where job `a` uploaded `junit-a` and `junit-b` and job
  `b` (`needs: a`, uploading nothing) started after both: with `a` required,
  exit 0 and only `junit-a` collected; with `a` and `b` required, five waits of
  0 to 40 s listing `b` as not made since its start, `::error::` naming `b`,
  exit 1 with `a` still collected and `b` in `results-missing`. `junit-b` is,
  like an earlier attempt's artifact under the name of a job that started
  again, older than the start of its job.

**Not reproduced.** An engine rerun that runs a group job again, with the
lag of its new artifact in the listing (no lag of a `stages-*` artifact was observed;
the 4 to 7 s above are the margin between the last upload and the start of the
results job), cannot be forced. `.github/junit.py` covers it with the jobs of run 49792958523's shape
(a kept job and a job that started again), where the step before this change
took the stale artifact of the job that started again at once and let fast.yml's
wait pass on its name (the static check of the commit that added only the
tests failed 13 test cases, among them the behavioural ones that find the stale
artifact collected or the stale name satisfying the wait).

## The stage artifacts of a job's latest attempt (work 1667)

**What was and was not seen.** `io-hosts.yml`, `proof.yml`, `sanitizers.yml` and
`map-sanitizers.yml` took, for each `stages-*` name, the non-expired artifact with
the latest `created_at`, whatever its attempt and with no comparison to its job's
`started_at` (read from the four workflows). The stage artifact is uploaded when
the job is not cancelled, so a failed job leaves one too; after an engine rerun of
that job, a new artifact that the run's list does not show yet leaves the earlier
attempt's as the latest, and the stage check passes on its files. That is what
`.github/junit.py` shows for the step before the change: with only the earlier
attempt's artifact listed, the step took it at once and exited 0. A lagging
listing of these four workflows was not observed on a real rerun (the 4 to 7 s
of the first section are a margin, not a lag), and reruns are rare there: of the
runs started by hand, `io-hosts.yml` had 5 of 807 with more than one attempt,
`sanitizers.yml` 6 of 762, `proof.yml` and `map-sanitizers.yml` none (listing of
work 1651). The cause is therefore established by reading the step and by the
test, not by a real rerun.

**The rule.** The same as the `junit-*` rule above: an artifact is its job's
result of the latest attempt only if it was created at or after the job's
`started_at` in `jobs?filter=latest`. A stage artifact holds one directory named
by its job (`junit.py stages` writes `<job>/...`), which is the job's name in that
listing, so the step reads each non-expired `stages-*` artifact in order of
creation, takes a directory whose artifact qualifies and lets a later one replace
an earlier one. It keeps no table from job names to artifact names, which differ
(`asan conformance 1 of 3` is the job, `stages-sanitizers-asan-conformance-1-3` the
artifact). A job without a start has no artifact that qualifies. The check of the
files, its waits of 5, 10, 20 and 40 s and every verdict are as before; a failed
listing of artifacts or jobs is waited out, not read as an empty one.

**Checked.** The new cases of `.github/junit.py` fail on the step before the
change (10 failures: a stale artifact taken at once, a late new one not awaited, a
directory of no job taken, a missing start taken, the failed jobs listing not
waited out) and pass after it. The names of the directories and of the jobs agree
for all four workflows by reading their `--job` and job names; the real jobs
confirm it in the full runs of the four workflows on the commit that merges.
