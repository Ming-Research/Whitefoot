# Measurements

How the compiler's own build seconds and bytes are measured when an agent asks: the harness, the programs measured and the commits they are pinned to.

### decision measurement-harness-is-a-copy-kept-in-this-repository
The timing harness of the measurements is a copy of wf-agents' `ci/measure.py` that this repository keeps and changes, with the measurements' scripts under `.github/measure/`.
- rejected: an agent proposed the workflow fetching wf-agents' harness at run time; the owner rejected it, because the workflow would depend on the other repository's path and read access, and wf-agents' changes would alter the measurements here without review in this repository.

### decision compiler-build-is-measured-on-the-downstream-programs
The compiler's build seconds and bytes are measured on Firn's `firn-test` and Halo's end-to-end program at commits this repository pins; `apps/firn` only checks that the output is unchanged.
- rejected: the owner proposed measuring `apps/firn` alone; the owner rejected it, because it is enough only to check that the output is unchanged.
