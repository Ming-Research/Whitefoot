#!/usr/bin/env bash
# Put the files the parts of a divided Lean build made over the build directory
# chosen for the join. The job that judges the check runs it, in
# proof.yml and in fast.yml, from the root of the checked commit:
#
#   PARTS     the parts' numbers, a JSON list; part N is the job `Lean part (N)`
#             and its artifact is `proof-part-N`, which holds `part.tar.zst`
#   BEGAN     a time before any part made a file, in seconds since 1970
#   PLANNED   `classify` over a restored directory, `cold` over none
#   START     `chosen` where the restored build, or none, is the one the parts
#             were divided for, otherwise `other`
#   FAST_FALLBACK  1 for a fast join over a replacement main directory
#   GH_TOKEN  reads the run's jobs and artifacts
#   FAILED    fast matrix failure (true/false), unset for formal checks.
#             Fast jobs report the combined verdict in the failed output.
#
# It reads $RUNNER_TEMP/proof-start.pl, the workflow's own proof-sources.pl.
#
# The run's list can lag an upload, so it is read again after a wait until it
# has an artifact made since the start of its job for every part that passed; a
# part whose job is not listed or not listed as ended is waited for too. A
# failed part's artifact is taken where it is listed, and waited for where the
# job's step `Upload what this machine made` passed. The modules of one that
# never appears are built by the job that runs this. The plan is what the
# restored build leaves to rebuild, so that the record written after the files
# are in place leaves out the modules no part finished (`partial` of
# proof-sources.pl). Where every part passed from the start they were divided
# for, only the last machine's own are left (`joined`).
#
# It leaves in $RUNNER_TEMP:
#
#   parts/N        what part N uploaded
#   parts.txt      `N CONCLUSION ARTIFACT UPLOADED` for each part, as last listed;
#                  UPLOADED is `yes` where that step passed
#   parts-missing  the numbers of the parts waited for and not found, one a line
#   parts-finished how many modules of the plan the parts finished together
#
# With FAILED nothing is built. `lake --no-build build` says which modules of the
# joined directory are out of date, and `failed` of proof-sources.pl records the
# others. It then also leaves:
#
#   parts-left     `from lake` or `from times: WHY`, then each module that is not
#                  built with its reason, a line each
#   proof-logs/    what `keep` of proof-sources.pl reads of a failed build
set -e
cat > "$RUNNER_TEMP/parts.jq" <<'JQ'
[$artifacts[][].artifacts[] | select(.expired | not)] as $made
| [$jobs[][].jobs[]] as $ran
| $parts[] as $part
| ([$ran[] | select(.name == "Lean part (\($part))")][0]) as $job
| ([$made[] | select($job != null and .name == "proof-part-\($part)" and .created_at >= $job.started_at)]
    | max_by(.created_at)) as $artifact
| "\($part) \($job.conclusion // "unknown") \($artifact.id // "-") \(
    if any($job.steps[]?; .name == "Upload what this machine made" and .conclusion == "success") then "yes" else "no" end)"
JQ
run=repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID
mkdir -p "$RUNNER_TEMP/parts"
# `fetch PART ARTIFACT` leaves parts/PART whole or not at all.
fetch() {
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$2/zip" > "$RUNNER_TEMP/part-$1.zip" < /dev/null &&
    unzip -q "$RUNNER_TEMP/part-$1.zip" -d "$RUNNER_TEMP/part-files-$1" &&
    mv "$RUNNER_TEMP/part-files-$1" "$RUNNER_TEMP/parts/$1" ||
    echo "The products of part $1 could not be fetched."
  rm -rf "$RUNNER_TEMP/part-$1.zip" "$RUNNER_TEMP/part-files-$1"
}
for delay in 0 5 10 20 40; do
  sleep "$delay"
  waited=
  gh api --paginate --slurp "$run/artifacts?per_page=100" > "$RUNNER_TEMP/part-artifacts.json" &&
    gh api --paginate --slurp "$run/jobs?filter=latest&per_page=100" > "$RUNNER_TEMP/part-jobs.json" &&
    jq -nr --argjson parts "$PARTS" --slurpfile artifacts "$RUNNER_TEMP/part-artifacts.json" \
      --slurpfile jobs "$RUNNER_TEMP/part-jobs.json" -f "$RUNNER_TEMP/parts.jq" > "$RUNNER_TEMP/parts.txt" ||
    { waited=all; echo "The run could not be listed after a wait of $delay s."; continue; }
  # The products are fetched at once: one after another, six
  # of 1.4 GB together took 63 to 139 s (lean-split-fast.md).
  while read -r part conclusion id uploaded; do
    [ -d "$RUNNER_TEMP/parts/$part" ] || [ "$id" = - ] || fetch "$part" "$id" &
  done < "$RUNNER_TEMP/parts.txt"
  wait
  while read -r part conclusion id uploaded; do
    [ ! -d "$RUNNER_TEMP/parts/$part" ] || continue
    case $conclusion:$uploaded in success:* | unknown:* | *:yes) waited="$waited $part" ;; esac
  done < "$RUNNER_TEMP/parts.txt"
  [ -n "$waited" ] || break
  echo "After a wait of $delay s these parts are not here:$waited"
done
# Listing the run failed after the last wait: no part's absence is known, so
# each one not unpacked is said.
if [ "$waited" = all ]; then
  waited=$(jq -nr --argjson parts "$PARTS" '$parts[]' | while read -r part; do [ -d "$RUNNER_TEMP/parts/$part" ] || printf ' %s' "$part"; done)
fi
# A part that was never listed ended in a way that is not known.
jq -nr --argjson parts "$PARTS" '$parts[]' | while read -r part; do
  grep -q "^$part " "$RUNNER_TEMP/parts.txt" || echo "$part unknown - no"
done > "$RUNNER_TEMP/parts-unlisted"
cat "$RUNNER_TEMP/parts-unlisted" >> "$RUNNER_TEMP/parts.txt"
printf '%s\n' $waited | sed '/^$/d' > "$RUNNER_TEMP/parts-missing"
# Fast checks require every job and its products even if the matrix passed.
# Decide before invoking Lake so the report and build use the same verdict.
if [ -n "${FAILED:-}" ]; then
  if [ -n "$waited" ] || grep -qv ' success ' "$RUNNER_TEMP/parts.txt"; then
    FAILED=true
  fi
  echo "failed=$FAILED" >> "$GITHUB_OUTPUT"
fi
without='built here'
[ "${FAILED:-}" != true ] || without='not checked'
[ -z "$waited" ] || echo "::warning::The products of these parts were not found, so their modules are $without: $waited"
echo "The products were fetched after $SECONDS s."
perl "$RUNNER_TEMP/proof-start.pl" "$PLANNED" "$RUNNER_TEMP/parts.plan"
# On a fast fallback, retain the paths tar actually writes. An empty
# overlay is different from a join that can use the original timestamps.
if [ "${FAST_FALLBACK:-}" = 1 ]; then export WHITEFOOT_JOIN_LISTS=0; fi
for part in "$RUNNER_TEMP"/parts/*/; do
  [ -d "$part" ] || continue
  if [ "${FAST_FALLBACK:-}" = 1 ]; then
    WHITEFOOT_JOIN_LISTS=$((WHITEFOOT_JOIN_LISTS + 1))
    LC_ALL=C tar --quoting-style=escape -xvf "$part/part.tar.zst" -I zstd -C proof > "$RUNNER_TEMP/extracted-$WHITEFOOT_JOIN_LISTS"
  else
    tar -xf "$part/part.tar.zst" -I zstd -C proof
  fi
done
if [ -n "${WHITEFOOT_PROOF_FILES:-}" ]; then
  # No last build follows a named request. Count only actual traces over
  # the full plan, even when every machine passed.
  left=$(perl "$RUNNER_TEMP/proof-start.pl" partial "$BEGAN" "$BEGAN" "$RUNNER_TEMP/parts.plan" /dev/null)
elif [ "${FAILED:-}" = true ]; then
  # Without --wfail, so that a warning Lake kept does not hide its answer: it
  # exits 3 where something is out of date.
  answer=$RUNNER_TEMP/up-to-date.log
  asked=0
  ( cd proof && timeout 300 lake --no-build build ) > "$answer" 2>&1 || asked=$?
  why=
  case $asked in
  0) ;;
  3) grep -q '^✖ \[' "$answer" || why='lake said that something is out of date and named nothing' ;;
  124) why='lake was stopped at its time limit' ;;
  *) why="lake ended with $asked" ;;
  esac
  if [ -n "$why" ]; then
    tail -n 20 "$answer"
    echo "::warning::Lake did not say which modules are out of date ($why), so only those whose files show that they were made count as finished."
    answer=-
  fi
  left=$(perl "$RUNNER_TEMP/proof-start.pl" failed "$BEGAN" "$RUNNER_TEMP/parts.plan" "$answer" "$RUNNER_TEMP/parts")
  { echo "from ${why:+times: }${why:-lake}"; printf '%s\n' "$left" | sed 1d; } > "$RUNNER_TEMP/parts-left"
fi
if [ -n "${WHITEFOOT_PROOF_FILES:-}" ] || [ "${FAILED:-}" = true ]; then
  read -r modules seconds finished roots <<< "${left%%$'\n'*}"
  logs=$RUNNER_TEMP/proof-logs
  mkdir -p "$logs"
  if [ -n "${WHITEFOOT_PROOF_FILES:-}" ]; then
    echo "proof-build-parts $([ "$FAILED" = true ] && echo 1 || echo 0)" > "$logs/stages"
    echo files > "$logs/build-class"
  else
    echo 'proof-build-parts 1' > "$logs/stages"
    echo wide > "$logs/build-class"
  fi
  echo "$seconds" > "$logs/unfinished"
  echo "$finished" > "$logs/finished"
  echo "$roots" > "$logs/unfinished-roots"
elif [ "$START" = chosen ] && [ -z "$waited" ] && ! grep -qv ' success ' "$RUNNER_TEMP/parts.txt"; then
  left=$(perl "$RUNNER_TEMP/proof-start.pl" joined "$RUNNER_TEMP/parts.plan")
else
  # The log would tell a failed module from one a build was stopped in, which
  # only the lines after the first say.
  left=$(perl "$RUNNER_TEMP/proof-start.pl" partial "$BEGAN" "$BEGAN" "$RUNNER_TEMP/parts.plan" /dev/null)
fi
read -r modules seconds finished _ <<< "${left%%$'\n'*}"
echo "$finished" > "$RUNNER_TEMP/parts-finished"
echo "Modules left, and their seconds: $modules $seconds. The parts finished $finished. The products were in place after $SECONDS s."
echo "WHITEFOOT_PROOF_CACHE=restored" >> "$GITHUB_ENV"
