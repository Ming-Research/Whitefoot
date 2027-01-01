#!/bin/sh
# Match changed paths to the checks that read them. For the sanitizers, the
# I/O hosts, the Lean model and the concurrent map's sanitizers, print
# `needed=` and `why=` lines for $GITHUB_OUTPUT. The hosted workflows and the
# build machine's check of a batch (.github/direct-check) both decide by it.
# io-hosts-windows.yml and map-sanitizers-macos.yml take the column of their
# Linux twin.
#
# A batch dispatch reads the change from its verified manifest base to HEAD,
# including when the batch tail is already on main. An ordinary branch run
# reads the change from the merge base of origin/main and HEAD. Each checks
# only if its change touches a path the workflow's jobs read. An ordinary run of a revision on main
# checks it whole, including the weekly run on main's head and each main push
# selected by .github/gate-scope.sh.
#
# The gate column selects all groups by default. An explicit static or corpus
# entry identifies a path read by static alone or by static and corpus.
# The table below names what each workflow's jobs read. An entry names a file
# or a directory and everything under it. A changed path takes the row of the
# longest entry that is the path itself or a directory above it, and counts
# where that row says `read` for the workflow. A path that no row names counts
# as read, and the reason names it.
# The diff lists a renamed file at both its names, so that moving a file out
# of what the jobs read counts as touching it.
#
# Usage, in a clone of the revision that has origin/main and the history of
# both, as a CI checkout with fetch-depth 0 has:
#   change-scope.sh WORKFLOW                 decide for HEAD
#   change-scope.sh --decide WORKFLOW BASE   decide for the changed paths on
#                                            standard input, one a line, from
#                                            BASE
#   change-scope.sh --gate-groups            union for the gate from stdin
#   change-scope.sh --rows                   the table, without its comments
# WORKFLOW is a column of the table: sanitizers, io-hosts, proof or
# map-sanitizers.
#
# The script prints the changed paths it counted, each with its row, on
# standard error. .github/test-change-scope.sh exercises it and holds the
# table to what the jobs read.
set -eu
LC_ALL=C
export LC_ALL

rows() {
    awk '{ sub(/[[:space:]]*#.*/, "") }
    NF {
        if (!header++) { print $0, "gate"; next }
        print $0 ($6 ? "" : " all")
    }' <<'EOF'
path                                            sanitizers  io-hosts  proof  map-sanitizers
#
# The compiler package, which every job of the sanitizers and the I/O hosts
# builds with its corpus test, and what the package reads outside itself as it builds and as
# that test runs. The test-change-scope.sh check finds these reads in the
# package's sources; it cannot tell which of the corpus test's tests a job
# runs, so both read all of them. The map's sanitizers compile only the map,
# its test and the headers named here.
compiler                                        read        read      -      -
compiler/Makefile                               read        read      read   read
compiler/src/backend/completion/bridge.h        read        read      read   read
compiler/src/backend/concurrent_map.c           read        read      read   read
compiler/src/backend/concurrent_map.h           read        read      read   read
compiler/src/backend/concurrent_map_layout.h    read        read      read   read
compiler/src/backend/concurrent_map_test.c      read        read      -      read
compiler/src/backend/keyed_table.c              read        read      read   read
# POSIX runtime read by the Lean host fixtures.
compiler/runtime-units.mk                       read        read      read   -
compiler/src/backend/completion/bridge.c        read        read      read   -
compiler/src/backend/completion/contract.h      read        read      read   -
compiler/src/backend/completion/file_adapter.c  read        read      read   -
compiler/src/backend/completion/file_adapter.h  read        read      read   -
compiler/src/backend/completion/file_posix.c    read        read      read   -
compiler/src/backend/completion/file_posix.h    read        read      read   -
compiler/src/backend/completion/linux_io_uring.c read        read      read   -
compiler/src/backend/completion/linux_io_uring.h read        read      read   -
compiler/src/backend/completion/runtime.c       read        read      read   -
compiler/src/backend/completion/socket_address.h read        read      read   -
compiler/src/backend/completion/stop_signals.c  read        read      read   -
compiler/src/backend/completion/wait_host.c     read        read      read   -
compiler/src/backend/heap.c                     read        read      read   -
compiler/src/backend/ordinary_values.c          read        read      read   -
compiler/src/backend/ordinary_values.h          read        read      read   -
compiler/src/backend/sched/core.c               read        read      read   -
compiler/src/backend/sched/core.h               read        read      read   -
compiler/src/backend/sched/entry.c              read        read      read   -
compiler/src/backend/sched/entry.h              read        read      read   -
compiler/src/backend/sched/prim.h               read        read      read   -
compiler/src/backend/sched/prim_host.c          read        read      read   -
compiler/src/backend/wf_floor.c                 read        read      read   -
rust-toolchain.toml                             read        read      -      -
.cargo/config.toml                              read        read      -      -
lib                                             read        read      -      -
lib/std/fs/module.wfm                           read        read      read   -
lib/std/io/module.wfm                           read        read      read   -
lib/std/modules.wfg                             read        read      read   -
lib/std/net/module.wfm                          read        read      read   -
lib/std/process/module.wfm                      read        read      read   -
lib/std/text/module.wfm                         read        read      read   -
lib/std/time/module.wfm                         read        read      read   -
spec/kernel-spec.md                             read        read      read   -
spec/kernel-appendix.md                         read        read      read   -
tests/conformance                               read        read      read   -
tests/programs                                  read        read      -      -
tests/programs/bound_context_block_end.wf       read        read      read   -
tests/programs/heap_run.wf                      read        read      read   -
tests/package-fixtures                          read        read      -      -
docs/guide                                      read        read      -      -               corpus
docs/manual                                     read        read      -      -               corpus
README.md                                       read        read      -      -               corpus
README.zh-CN.md                                 read        read      -      -               corpus
# A checkout writes each .wf, .wfm and .wfg file byte for byte by this file.
.gitattributes                                  read        read      -      -
#
# Each workflow's own file, the scripts its steps run and the data they read.
.github/workflows/sanitizers.yml                read        -         -      -
.github/workflows/io-hosts.yml                  -           read      -      -
.github/workflows/io-hosts-windows.yml          -           read      -      -
.github/workflows/map-sanitizers.yml            -           -         -      read
.github/workflows/map-sanitizers-macos.yml      -           -         -      read
.github/workflows/proof.yml                     -           -         read   -
.github/gate-scope.sh                           read        read      -      -
.github/gate-matrix.sh                          read        read      -      -
.github/change-scope.sh                         read        read      -      -
.github/lot-check.py                            read        read      -      -
.github/lot_manifest.py                         read        read      -      -
.github/llvm-major                              read        read      -      -
.github/host-toolchain.sh                       read        read      -      -
.github/run-check.pl                            read        read      -      -
.github/junit.py                                read        read      -      -
.github/time-budgets.txt                        read        read      -      -
.github/toolchain/fetch-llvm-mingw.sh           -           read      -      -
.github/toolchain/llvm-assets.json              -           read      -      -
.github/proof-cache-modules.lean                -           -         read   -
.github/proof-cache.pl                          -           -         read   -
.github/proof-check.sh                          -           -         read   -
.github/proof-join.sh                           -           -         read   -
.github/proof-share.pl                          -           -         read   -
.github/proof-sources.pl                        -           -         read   -
.github/actions/proof-share                     -           -         read   -
.github/actions/proof-restore                   -           -         read   -
.github/test-proof-cache.sh                     -           -         read   -
#
# What no job of the sanitizers or the I/O hosts reads.
.github                                         -           -         -      -
.gitignore                                      -           -         -      -
.gitmodules                                     -           -         -      -
AGENTS.md                                       -           -         -      -
LICENSE                                         -           -         -      -
Makefile                                        -           -         -      -
archive                                         -           -         -      -
ci                                              -           -         -      -
design                                          -           -         -      -
docs                                            -           -         -      -
governance                                      -           -         -      -
measure                                         -           -         -      -
proof                                           -           -         read   -               static
research                                        -           -         -      -               static
rustfmt.toml                                    -           -         -      -               static
spec                                            -           -         -      -
tests                                           -           -         -      -
wf-agents.toml                                  read        read      -      -
EOF
}

fail() {
    printf 'change-scope: %s\n' "$*" >&2
    exit 1
}

# decide COLUMN BASE: the decision for the changed paths on standard input.
# The gate column marks the inputs proved confined to static or corpus.
# Everything else is read by every group, including the gate's own files.
decide() {
    TABLE=$(rows) awk -v workflow="$1" -v base="$2" '
        function short(commit) { return substr(commit, 1, 12) }
        BEGIN {
            lines = split(ENVIRON["TABLE"], line, "\n")
            for (i = 1; i <= lines; i++) {
                fields = split(line[i], field)
                if (i == 1) {
                    for (c = 2; c <= fields; c++)
                        if (field[c] == workflow)
                            column = c
                    if (!column) {
                        printf "change-scope: the table has no column for the workflow \"%s\"\n", workflow > "/dev/stderr"
                        broken = 1
                        exit
                    }
                    width = fields
                    continue
                }
                valid = workflow == "gate" ? field[column] ~ /^(static|corpus|all)$/ : field[column] ~ /^(read|-)$/
                if (fields != width || !valid) {
                    printf "change-scope: bad scope row \"%s\" for %s\n", line[i], workflow > "/dev/stderr"
                    broken = 1
                    exit
                }
                count++
                entry[count] = field[1]
                mark[count] = field[column]
            }
        }
        $0 != "" {
            changed++
            best = 0
            for (r = 1; r <= count; r++) {
                e = entry[r]
                if ($0 == e || substr($0, 1, length(e) + 1) == e "/")
                    if (!best || length(e) > length(entry[best]))
                        best = r
            }
            if (workflow == "gate") {
                group = best ? mark[best] : "all"
                printf "  %s: gate %s\n", $0, group > "/dev/stderr"
                if (group == "all") all = 1
                if (group == "corpus") corpus = 1
            } else if (!best) {
                printf "  %s: no row\n", $0 > "/dev/stderr"
                if (!unnamed) unnamed = $0
                reads++
                if (!first) first = $0
            } else {
                printf "  %s: row %s, %s\n", $0, entry[best], mark[best] > "/dev/stderr"
                if (mark[best] == "read") {
                    reads++
                    if (!first) first = $0
                }
            }
        }
        END {
            if (broken)
                exit 2
            if (workflow == "gate") {
                print all ? "all" : corpus ? "static corpus" : "static"
                exit
            }
            name = workflow
            if (unnamed)
                printf "needed=true\nwhy=%s checks the change from %s: it touches %s, which no row of .github/change-scope.sh names\n", name, short(base), unnamed
            else if (reads == 1)
                printf "needed=true\nwhy=%s checks the change from %s: it touches %s, which its jobs read\n", name, short(base), first
            else if (reads)
                printf "needed=true\nwhy=%s checks the change from %s: it touches %s and %d more paths its jobs read\n", name, short(base), first, reads - 1
            else
                printf "needed=false\nwhy=%s checks nothing: the change from %s touches none of the paths its jobs read\n", name, short(base)
        }'
}

case "${1:-}" in
    --gate-groups)
        [ "$#" = 1 ] || fail 'usage: change-scope.sh --gate-groups'
        decide gate ''
        ;;
    --rows)
        [ "$#" = 1 ] || fail 'usage: change-scope.sh --rows'
        rows
        ;;
    --decide)
        [ "$#" = 3 ] || fail 'usage: change-scope.sh --decide WORKFLOW BASE'
        decide "$2" "$3"
        ;;
    -* | '')
        fail 'usage: change-scope.sh WORKFLOW | --decide WORKFLOW BASE | --rows'
        ;;
    *)
        [ "$#" = 1 ] || fail 'usage: change-scope.sh WORKFLOW'
        workflow=$1
        head=$(git rev-parse --verify --quiet 'HEAD^{commit}') ||
            fail 'HEAD is not a commit'
        if [ -n "${WHITEFOOT_LOT_MANIFEST:-}" ]; then
            here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
            base=$(python3 -B "$here/lot_manifest.py" base)
        else
            main=$(git rev-parse --verify --quiet 'refs/remotes/origin/main^{commit}') ||
                fail 'refs/remotes/origin/main does not exist; check out with fetch-depth 0'
            if git merge-base --is-ancestor "$head" "$main"; then
                # The table is read here too, so a broken table fails every run.
                decide "$workflow" "$head" < /dev/null > /dev/null
                printf 'needed=true\nwhy=%s checks %s whole, a revision on main\n' \
                    "$workflow" "$(printf '%.12s' "$head")"
                exit 0
            fi
            base=$(git merge-base "$main" "$head") ||
                fail "origin/main $(printf '%.12s' "$main") and HEAD $(printf '%.12s' "$head") have no merge base"
        fi
        changes=$(git -c core.quotePath=false diff --name-only --no-renames "$base" "$head") ||
            fail "cannot list the change from $(printf '%.12s' "$base")"
        printf 'change-scope: the change from %s to %s, for %s.yml:\n' \
            "$(printf '%.12s' "$base")" "$(printf '%.12s' "$head")" "$workflow" >&2
        printf '%s\n' "$changes" | decide "$workflow" "$base"
        ;;
esac
