#!/usr/bin/env bash
# Put the files the parts of a divided Lean build made over the build directory
# that every part started from. The job that judges the check runs it, in
# proof.yml and in fast.yml, from the root of the checked commit:
#
#   PARTS     the parts' numbers, a JSON list; part N is the job `Lean part (N)`
#             and its artifact is `proof-part-N`, which holds `part.tar.zst`
#   BEGAN     a time before any part made a file, in seconds since 1970
#   PLANNED   `classify` over a restored directory, `cold` over none
#   GH_TOKEN  reads the run's jobs and artifacts
#
# It reads $RUNNER_TEMP/proof-start.pl, the workflow's own proof-sources.pl.
#
# The run's list can lag an upload, so it is read again after a wait until it
# has an artifact made since the start of its job for every part that passed; a
# part whose job is not listed or not listed as ended is waited for too. A
# failed part's artifact is taken where it is listed. The modules of one that
# never appears are built by the job that runs this. The plan is what the
# restored build leaves to rebuild, so that the record written after the files
# are in place leaves out the modules no part finished (`partial` of
# proof-sources.pl).
#
# It leaves in $RUNNER_TEMP:
#
#   parts/N        what part N uploaded
#   parts.txt      `N CONCLUSION ARTIFACT` for each part, as last listed
#   parts-missing  the numbers of the parts waited for and not found, one a line
set -e
cat > "$RUNNER_TEMP/parts.jq" <<'JQ'
[$artifacts[][].artifacts[] | select(.expired | not)] as $made
| [$jobs[][].jobs[]] as $ran
| $parts[] as $part
| ([$ran[] | select(.name == "Lean part (\($part))")][0]) as $job
| ([$made[] | select($job != null and .name == "proof-part-\($part)" and .created_at >= $job.started_at)]
    | max_by(.created_at)) as $artifact
| "\($part) \($job.conclusion // "unknown") \($artifact.id // "-")"
JQ
run=repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID
mkdir -p "$RUNNER_TEMP/parts"
for delay in 0 5 10 20 40; do
  sleep "$delay"
  waited=
  gh api --paginate --slurp "$run/artifacts?per_page=100" > "$RUNNER_TEMP/part-artifacts.json" &&
    gh api --paginate --slurp "$run/jobs?filter=latest&per_page=100" > "$RUNNER_TEMP/part-jobs.json" &&
    jq -nr --argjson parts "$PARTS" --slurpfile artifacts "$RUNNER_TEMP/part-artifacts.json" \
      --slurpfile jobs "$RUNNER_TEMP/part-jobs.json" -f "$RUNNER_TEMP/parts.jq" > "$RUNNER_TEMP/parts.txt" ||
    { waited=all; echo "The run could not be listed after a wait of $delay s."; continue; }
  while read -r part conclusion id; do
    [ ! -d "$RUNNER_TEMP/parts/$part" ] || continue
    if [ "$id" != - ]; then
      gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$RUNNER_TEMP/part.zip" < /dev/null &&
        unzip -q "$RUNNER_TEMP/part.zip" -d "$RUNNER_TEMP/part-files" &&
        mv "$RUNNER_TEMP/part-files" "$RUNNER_TEMP/parts/$part" && continue
      rm -rf "$RUNNER_TEMP/part-files"
    fi
    case $conclusion in success | unknown) waited="$waited $part" ;; esac
  done < "$RUNNER_TEMP/parts.txt"
  [ -n "$waited" ] || break
  echo "After a wait of $delay s these parts are not here:$waited"
done
# Listing the run failed after the last wait: no part's absence is known, so
# each one not unpacked is said.
if [ "$waited" = all ]; then
  waited=$(jq -nr --argjson parts "$PARTS" '$parts[]' | while read -r part; do [ -d "$RUNNER_TEMP/parts/$part" ] || printf ' %s' "$part"; done)
fi
printf '%s\n' $waited | sed '/^$/d' > "$RUNNER_TEMP/parts-missing"
[ -z "$waited" ] || echo "::warning::The products of these parts were not found, so their modules are built here: $waited"
perl "$RUNNER_TEMP/proof-start.pl" "$PLANNED" "$RUNNER_TEMP/parts.plan"
for part in "$RUNNER_TEMP"/parts/*/; do
  [ -d "$part" ] || continue
  tar -xf "$part/part.tar.zst" -I zstd -C proof
done
# The log would tell a failed module from one a build was stopped in, which only
# the lines after the first say.
left=$(perl "$RUNNER_TEMP/proof-start.pl" partial "$BEGAN" "$BEGAN" "$RUNNER_TEMP/parts.plan" /dev/null)
read -r modules seconds _ <<< "${left%%$'\n'*}"
echo "Modules left, and their seconds: $modules $seconds"
echo "WHITEFOOT_PROOF_CACHE=restored" >> "$GITHUB_ENV"
