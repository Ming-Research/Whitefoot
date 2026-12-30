# Reds of the full check that were visible before it

The question (item 850): of the five full checks of 2026-12-06 and 2026-12-07 that failed in `static` or `proof`,
whose change caused each, and could the author have seen the red before handing the work back? The sources are the
engine's `check` blocks of each work, git (commit dates are -0800) and the GitHub API; a "taken" or "landed" claim is
a `git merge-base --is-ancestor` result on the ids below. Five events support no wider conclusion than these five.

## The five reds

Each row gives the failing job and message, the commit that caused it, the last commit by which the work took main
before the checked commit, and the checked commit, which is a merge of main into the branch.

| Work | Failing stage and message | Causing commit | Checked commit | Window |
|---|---|---|---|---|
| W458 | `static`, the draft's form check: `spec/next/kernel-spec.md:1271: [REL-2] names construct '^'` | PR630 (13601ed37, landed 14:17) wrote REL-2's line naming the referent selection `^` (the line is in c7609eb0e at 1271 and in 13601ed37, not in its first parent); the construct-table row `psuffix: "^"`, written `^`, which makes `^` a construct a rule may not name, is in W458's branch (59868ffb7, in e44e7827e^) and in neither cd3952767 nor 13601ed37 on main's side | c7609eb0e, 14:25 | 8 min after PR630 landed; the branch's last main merge was PR629 (cd3952767, 14:02) |
| W489 | `proof`, `proof-coverage`: DIAG-1 to DIAG-5 and STOR-6 `has no entry` | PR635 (3d9020dc3, landed 00:01) defines `[DIAG-1]`..`[DIAG-5]` and `[STOR-6]` for the first time; the branch's own `proof/Whitefoot/coverage.txt` had no entry for them (fix d1680893d) | b6a37f407, 01:06 | about 1 h after PR635 landed |
| W763 | `proof`, coverage: MOD-17's hash `ac8bf43f6b80f14f` marked in `Whitefoot/Modules/Composition.lean:244,301` matches no line | 0d14b06e9 (the branch's own, 03:55) changed one line of MOD-17's block (`[FN-6]` to `[FN-2]`, spec line 643); PR667 (7dd55a23e, landed 11:49) brought the marks of the old text | 8618fa833, 12:43 | 6 h after the branch's last main merge (a32ce3f74, 06:42); PR667 landed 5 h after that merge and 1 h before the checked commit |
| W492 | `proof`, coverage: REF-3's hash `ce51afeccaa2e3b5` marked in `Whitefoot/References.lean:306` matches no line | the same 0d14b06e9 changed one line of REF-3's block (spec line 1363); it reached main in PR663 (2e83503dc, landed 14:32) | 0e40ec164, 14:42 | 10 min after PR663 landed (fix 0da77ab87) |
| W490 | `proof`, `proof-syntax`: `fn8-neg-requires-partial-op` expected REL-5 and nine `waiting: prf1-... is no case of the overlay` | PR661 (1ad7131bc, landed 13:18) wrote the T3 ledger: nine `prf1-*` ids marked `removed` (each of them is a line of `waiting.txt` on W490's branch), and a line for `fn8-neg-requires-partial-op` with target REL-5, where W490's judgment is REL-1 (fix d937baa80 drops the nine lines of `waiting.txt` and sets that ledger line's target to REL-1) | cf397e3b5, 17:02 | the branch took PR661 at 9faf4352f (13:21), 3 h 41 min before the checked commit |

Ancestor checks (`git merge-base --is-ancestor CAUSE COMMIT`), `^1` the branch and `^2` main: 13601ed37 is in
c7609eb0e^2 and not in c7609eb0e^1; 3d9020dc3 is in b6a37f407^2 and not in b6a37f407^1; 7dd55a23e is in 8618fa833
and not in a32ce3f74; 2e83503dc is in 0e40ec164^2 and not in 0e40ec164^1; 1ad7131bc is in 9faf4352f^2 and not in
9faf4352f^1. 0d14b06e9 is in 42100f310 (W763's branch tip, the first parent of 8618fa833) and in 2e83503dc, and in
neither 7dd55a23e nor a32ce3f74.

## Two kinds of red

- Four of the five (W458, W489, W763, W492) are two works writing at once. Whichever merges second meets the other's
  change only when the full check merges main into its branch; the first could not have seen it, because the second's
  tables were not on main. A named check on the branch before its last merge of main cannot show it; a named check
  after the merge could, with a window from minutes to five hours in which main moved.
- W490 is a named check that did not run the commit's own stages. W490 took the cause in at 13:21 and named `proof` on
  later commits; the last, on cf397e3b5 at 17:02 (run 47959154084), passed. The full check's `proof.yml` then failed on
  the same cf397e3b5. A request of `proof` on cf397e3b5 made for this record (run 48002709212) fails with the full check's
  message. The cause: the fast workflow's `proof` job ran `proof-check.sh` as main held it, and main's at 6b04c6994
  has no `proof-syntax` stage (`git show 6b04c6994:.github/proof-check.sh | grep -c proof-syntax` prints 0) while
  cf397e3b5's has one (prints 1); W490 had added the stage. `proof.yml` runs the commit's own script.

## What was changed

1. `.github/workflows/fast.yml`, job `proof`: takes `proof-check.sh` and `proof-summary.pl` from the checked commit
   when it has them, and from main only when it has none (a commit older than the scripts).
2. No repository rule. That a work names `static` and `proof` on its head after its last merge of main, and when the
   full check starts them, is left to the engine's precheck item (see "Proposals for the engine"), not written into
   `AGENTS.md`.

With change 1 the red of W490 shows in a named `proof`; who names it on which commit is the engine's item. Change 1
does not touch the other four reds, which are windows between two works' merges: a target of fewer than 5% real reds
needs a check on the commit the full check will run, before the six full workflows start, which the engine does and
this repository does not. Every one of the five reds was visible on its checked commit (W490's only with change 1).

## Check of change 1

`fast.yml` is read from main, so a change to it takes effect for other works only after it merges. The check has two
parts, and the second waits for the merge.

- Before the change. The commit 466e9ab4c, a child of the work's base a1a6f7afd, adds one stage `"proof-probe false"`
  to `proof-check.sh`, which exits 1. A request of `proof` on it, made while main's `fast.yml` took main's scripts,
  passed (run 48016833599): the red was missing, as it was for W490.
- The changed step. The step's text from `fast.yml` at a1a6f7afd and from this head was run in a scratch repository
  whose main commit holds the check's two scripts and whose head is a commit that adds `proof-probe`: the old step
  leaves the probe's stage out of the copy (0 matches of `proof-probe`), the new step copies the probe's script (1
  match), and a head that holds neither script gets main's two scripts (`cmp` equal). That a stage which exits 1 makes
  the script exit 1 and list `proof-probe 1` in `stages` is `proof-check.sh`'s own behaviour, which this work does not
  change; it was not run again.
- After the merge. A request of `proof` on 466e9ab4c, with the merged `fast.yml`, is expected to fail on
  `proof-probe`; that is the check that the job itself, not the step alone, runs the commit's script.

## Proposals for the engine (outside this repository)

Item 884 in wf-agents takes up the first two; it depends on item 844, which has the checks run on the commit that
will land.

- Before starting the six full workflows, merge main into the branch, run `static` and `proof` through the fast
  workflow on that commit, and start the full workflows only when both pass; a red returns to the agent as a fix
  request. It reads the commit that would be merged, costs one request of 2 to 3 minutes on GitHub's machines, and
  saves the 8 to 9 minutes of full-check time each red used.
- In the full check, cancel the other workflows when `static` or `proof` fails: W489's red job took 28 s while 36
  other checks ran 8 to 9 minutes.
- Re-checking every open work whenever main moves is only a possible later refinement of the first.
