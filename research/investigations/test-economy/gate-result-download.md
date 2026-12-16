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
still downloads the result by name. The simulated responses run once that
step reads its merge action's artifact ID and digest.
