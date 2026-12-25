#!/usr/bin/env bash
# The steps of .github/workflows/lean-14900k-trial.yml, which compares the time
# the Lean check takes on the 14900K and on a hosted runner:
#
#   lean-trial.sh check "COMMIT ..."        refuse a list that is not 2 to 7
#                                           commits of origin/main, each a
#                                           descendant of the one before (a
#                                           comparison run takes 7)
#   lean-trial.sh run "COMMIT ..." OUTDIR   check each commit's Lean models in
#                                           turn, the first from nothing, each
#                                           later one on the build before it
#   lean-trial.sh probe                     what the machine's installation
#                                           promises a job, without building
#
# The workflow copies this file aside before `run`, which checks out commits
# that may not hold it. `run` checks each commit with that commit's own
# .github/proof-check.sh, writes OUTDIR/report.tsv (one line a stage) and
# fails after the last commit where a check failed or a figure is missing.
set -u
set -o pipefail

die() { echo "lean-trial: $*" >&2; exit 1; }

check_commits() {
    local -a commits
    read -r -d '' -a commits <<< "$1" || true
    local count=${#commits[@]} previous= commit
    [ "$count" -ge 2 ] && [ "$count" -le 7 ] || die "give 2 to 7 commits (a comparison run takes 7), not $count"
    local seen=' '
    for commit in "${commits[@]}"; do
        [[ $commit =~ ^[0-9a-f]{40}$ ]] || die "'$commit' is not a full commit id of 40 hex digits"
        [[ $seen != *" $commit "* ]] || die "$commit is listed twice"
        seen="$seen$commit "
        git merge-base --is-ancestor "$commit" refs/remotes/origin/main 2> /dev/null \
            || die "$commit is not in the history of origin/main"
        [ -z "$previous" ] || git merge-base --is-ancestor "$previous" "$commit" \
            || die "$commit does not descend from $previous: list the commits oldest first"
        previous=$commit
    done
    echo "lean-trial: $count commits of origin/main, oldest first"
}

run_commits() {
    check_commits "$1"
    local out=$2 index=0 commit failed=0
    local -a commits
    read -r -d '' -a commits <<< "$1" || true
    mkdir -p "$out"
    local report=$out/report.tsv
    printf 'index\tcommit\tstart\twall_s\trebuild\tstage\texit\tstage_s\tpeak_mib\tcpu\n' > "$report"
    rm -rf proof/.lake proof/whitefoot-times
    for commit in "${commits[@]}"; do
        index=$((index + 1))
        git checkout --quiet --force --detach "$commit" || die "could not check out $commit"
        local logs=$out/$index start=cold
        local -a settings=(WHITEFOOT_PROOF_BUILD_TIMEOUT=5400)
        if [ "$index" -gt 1 ]; then
            start=incremental
            settings+=(WHITEFOOT_PROOF_CACHE=restored)
        fi
        mkdir -p "$logs"
        echo "lean-trial: commit $index of ${#commits[@]}, $commit, $start"
        local began ended status=0
        began=$(date +%s)
        env -u WHITEFOOT_PROOF_CACHE "${settings[@]}" bash .github/proof-check.sh "$logs" 2>&1 | tee "$logs.out" || status=$?
        ended=$(date +%s)
        [ "$status" -eq 0 ] || failed=1
        local cpu rebuild label code seconds peak stages=0
        cpu=$(sed -n 's/^model name[[:space:]]*: //p' "$logs.out" | head -n 1)
        rebuild=$(sed -n 's/^proof-check: \([0-9]* of [0-9]*\) modules to rebuild.*/\1/p' "$logs.out" | head -n 1)
        [ "$start" = cold ] && rebuild=all
        [ -n "$cpu" ] || { echo "lean-trial: no processor model for $commit" >&2; failed=1; }
        while read -r label code; do
            stages=$((stages + 1))
            seconds=$(sed -n "s/^== END $label: \([0-9.]*\) s, exit .*/\1/p" "$logs/$label.log" | tail -n 1)
            peak=$(sed -n "s/^proof-check: $label used at most \([0-9]*\) MiB.*/\1/p; s/^proof-check: $label reached its memory limit of \([0-9]*\) MiB.*/\1/p" "$logs/$label.log" | tail -n 1)
            [ -n "$seconds" ] || { echo "lean-trial: no time for $label of $commit" >&2; failed=1; }
            [ -n "$peak" ] || { echo "lean-trial: no memory peak for $label of $commit" >&2; failed=1; }
            printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$index" "$commit" "$start" "$((ended - began))" \
                "${rebuild:-unknown}" "$label" "$code" "${seconds:-missing}" "${peak:-missing}" "${cpu:-missing}" >> "$report"
        done < "$logs/stages"
        [ "$stages" -eq 6 ] || { echo "lean-trial: $stages stages of 6 are recorded for $commit" >&2; failed=1; }
    done
    echo "lean-trial: the report"
    cat "$report"
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
        { echo '```'; cat "$report"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
    fi
    [ "$failed" -eq 0 ] || die "a check failed or a figure is missing; see above"
}

# Whether a TCP connection to HOST PORT gets any answer. A refused connection
# is an answer: the packet reached the host.
reaches() {
    python3 -I - "$1" "$2" <<'PY'
import socket, sys
try:
    socket.create_connection((sys.argv[1], int(sys.argv[2])), timeout=3).close()
except ConnectionRefusedError:
    sys.exit(0)
except OSError:
    sys.exit(1)
PY
}

resolves() {
    python3 -I -c 'import socket, sys; socket.getaddrinfo(sys.argv[1], None)' "$1" 2> /dev/null
}

probe() {
    local failed=0 wait_minutes=${PROBE_WAIT_MINUTES:-0}
    bad() { echo "probe: FAILED: $*"; failed=1; }
    [[ $wait_minutes =~ ^[0-9]{1,2}$ ]] && [ $((10#$wait_minutes)) -le 60 ] \
        || die "the wait is a whole number of minutes, at most 60"

    local tool
    for tool in git curl perl python3 zstd jq gh tar; do
        command -v "$tool" > /dev/null || bad "no $tool"
    done
    sudo -n true 2> /dev/null || bad "sudo asks for a password or is missing"
    [ "$(stat -fc %T /sys/fs/cgroup 2> /dev/null)" = cgroup2fs ] \
        && grep -qw memory /sys/fs/cgroup/cgroup.subtree_control 2> /dev/null \
        || bad "no cgroup v2 memory controller"
    grep -m 1 'model name' /proc/cpuinfo
    echo "probe: $(nproc) processors, $(awk '/^MemTotal:/ { printf "%d", $2 / 1024 }' /proc/meminfo) MiB of memory"

    # A file a job leaves must be gone for the next job.
    local marker
    for marker in "$HOME/.whitefoot-lean-trial-marker" /var/lib/whitefoot-lean-trial-marker; do
        [ ! -e "$marker" ] || bad "an earlier job's file is still there: ${marker##*/}"
    done
    touch "$HOME/.whitefoot-lean-trial-marker" || bad "could not leave a file in the home directory"
    sudo -n touch /var/lib/whitefoot-lean-trial-marker || bad "could not leave a file in /var/lib"

    # The public network is reachable; the host and the local network are not.
    # The log of a public repository is public, so no address is printed.
    reaches github.com 443 || bad "github.com:443 is not reachable"
    local -a addresses=()
    local gateway=${PROBE_GATEWAY:-$(ip route show default | awk '{ print $3; exit }')}
    if [ -n "$gateway" ]; then
        echo "::add-mask::$gateway"
    else
        bad "no default gateway was found"
    fi
    local extra=
    if [ -n "${GITHUB_EVENT_PATH:-}" ]; then
        extra=$(jq -r '.inputs.probe_addresses // ""' "$GITHUB_EVENT_PATH") || bad "the run's inputs could not be read"
    fi
    read -r -d '' -a addresses <<< "${extra//,/ }" || true
    local address port index=0 open
    for address in ${addresses[@]+"${addresses[@]}"}; do
        echo "::add-mask::$address"
    done
    for address in $gateway ${addresses[@]+"${addresses[@]}"}; do
        if ! resolves "$address"; then
            bad "local address $index does not resolve, so it was not checked"
        else
            open=
            for port in 22 80 443 445 3389; do
                ! reaches "$address" "$port" || open="$open $port"
            done
            if [ -n "$open" ]; then
                bad "local address $index answers on port$open"
            else
                echo "probe: local address $index answers on no port tried"
            fi
        fi
        index=$((index + 1))
    done

    if [ $((10#$wait_minutes)) -gt 0 ]; then
        echo "probe: waiting $wait_minutes minutes"
        sleep $((10#$wait_minutes * 60))
    fi
    [ "$failed" -eq 0 ] || die "the machine does not keep what its installation promises"
    echo "probe: passed (address 0 is the default gateway)"
}

case "${1:-}" in
check) [ $# -eq 2 ] || die "usage: lean-trial.sh check COMMITS"; check_commits "$2" ;;
run) [ $# -eq 3 ] || die "usage: lean-trial.sh run COMMITS OUTDIR"; run_commits "$2" "$3" ;;
probe) probe ;;
*) die "usage: lean-trial.sh check COMMITS | run COMMITS OUTDIR | probe" ;;
esac
