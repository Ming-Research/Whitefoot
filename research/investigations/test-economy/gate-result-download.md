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
Not covered: after a rerun, a new attempt's `junit-<job>` that the listing does not
show yet leaves the earlier attempt's artifact of that name as the latest, and
fast.yml's wait, which looks only for a name, passes on it. Telling the attempts
apart needs each job's start time against each artifact's creation time, and a rerun
of failed jobs keeps the earlier attempt's artifacts of the jobs that passed, so the
rule cannot be checked on the 4 readable reruns. The engine runs `gate.yml` and
`fast.yml` from main's file, so the new steps first ran on GitHub's artifacts in a
temporary workflow on a trial branch, which extracted the steps from `gate.yml` and
ran them over two uploaded `junit-*` artifacts and a `stages-*` one. Which
`test-results` artifact the engine reads after a rerun that left two is a question for
the engine, not for these workflows.
