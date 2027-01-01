#!/bin/sh
# Test .github/change-scope.sh: the decision it makes for changed paths and for
# commits, and its table against what the jobs of sanitizers.yml, io-hosts.yml
# and io-hosts-windows.yml read, so that a path the jobs read cannot be left
# out of the table unseen. The columns proof and map-sanitizers are held to the
# paths that start their workflows for a pull request.
#
# What the jobs read is found in the files themselves:
# - every tracked file has a row of the table, and every row names a tracked
#   file or a directory that holds one;
# - a workflow's own file, every repository path it names outside its
#   comments, and every file of their directories that a file so named names
#   outside its comments, is read by that workflow;
# - every repository path outside compiler/ that the compiler package names,
#   which every job of the three builds with its corpus test, is read by
#   both columns: a string of a Rust or C source that leaves the package with `../`,
#   and a chain of `.join("...")` of a source that names a path of the
#   repository;
# - a `../` path of compiler/Makefile is read by a workflow whose make targets
#   reach it: through the prerequisites and `$(MAKE)` targets of the targets
#   its `make -C compiler` commands name, the variables their rules use, and
#   the rules of files whose names are made from variables.
# Every failure is reported before the test ends.
set -eu
LC_ALL=C
export LC_ALL
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)
script=$here/change-scope.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-change-scope.XXXXXX")
trap 'rm -rf "$work"' EXIT
failures=0
workflows='sanitizers io-hosts'
base=0123456789abcdef0123456789abcdef01234567

fail() {
    printf 'change-scope: %s\n' "$1" >&2
    if [ -s "$work/out" ]; then
        echo '--- decision:' >&2
        cat "$work/out" >&2
    fi
    failures=$((failures + 1))
}

# decide WORKFLOW PATH...: the decision for these changed paths.
decide() {
    workflow=$1
    shift
    printf '%s\n' "$@" | sh "$script" --decide "$workflow" "$base" > "$work/out" 2> "$work/err"
}

# expect NAME NEEDED WHY-FRAGMENT: after a decision that succeeded.
expect() {
    if ! grep -qx "needed=$2" "$work/out"; then
        fail "$1: expected needed=$2"
    elif [ "$(grep -c '' "$work/out")" != 2 ] || ! grep -q '^why=' "$work/out"; then
        fail "$1: expected only a needed= and a why= line"
    elif ! grep -qF -- "$3" "$work/out"; then
        fail "$1: expected a reason saying '$3'"
    fi
}

# --- The decision for changed paths.

for workflow in $workflows; do
    decide "$workflow" docs/ideas.md governance/README.md design/decisions/compiler.md AGENTS.md
    expect "$workflow, prose only" false "$workflow checks nothing: the change from 0123456789ab touches none of the paths its jobs read"
    decide "$workflow"
    expect "$workflow, no change" false 'touches none of the paths its jobs read'
    decide "$workflow" compiler/src/backend/heap.c
    expect "$workflow, a runtime unit" true "$workflow checks the change from 0123456789ab: it touches compiler/src/backend/heap.c, which its jobs read"
    decide "$workflow" docs/ideas.md compiler/src/backend/heap.c tests/programs/a.wf lib/std/x.wf
    expect "$workflow, several reads" true 'it touches compiler/src/backend/heap.c and 2 more paths its jobs read'
    # The longest entry decides, and an entry names a whole path: a file, or
    # a directory and what is under it.
    decide "$workflow" spec/kernel-spec.md
    expect "$workflow, the specification" true 'touches spec/kernel-spec.md'
    decide "$workflow" spec/kernel-appendix.md
    expect "$workflow, the specification's appendix" true 'touches spec/kernel-appendix.md'
    decide "$workflow" spec/log.md spec/kernel-spec-v0.1.md docs/articles/a.md .github/test-run-check.sh
    expect "$workflow, beside what is read" false 'touches none'
    decide "$workflow" docs/guide/a.md
    expect "$workflow, the guide" true 'touches docs/guide/a.md'
    decide "$workflow" docs/manual/a.md
    expect "$workflow, the manual" true 'touches docs/manual/a.md'
    # A path no row names counts as read, and the reason names it.
    for path in elsewhere/a.md compilers/a.rs README docsguide/a.md; do
        decide "$workflow" docs/ideas.md "$path"
        expect "$workflow, unnamed $path" true "it touches $path, which no row of .github/change-scope.sh names"
    done
done
# The helper for the parts of a gate group runs in no job of either workflow.
for workflow in $workflows; do
    decide "$workflow" .github/shard-tests.pl
    expect "$workflow, a script of the gate's targets alone" false 'checks nothing'
done
decide sanitizers .github/workflows/io-hosts.yml .github/toolchain/llvm-assets.json
expect 'sanitizers, the files of the I/O hosts' false 'checks nothing'
decide io-hosts .github/workflows/io-hosts.yml
expect 'io-hosts, its own file' true 'touches .github/workflows/io-hosts.yml'
decide io-hosts .github/workflows/sanitizers.yml
expect 'io-hosts, the file of the sanitizers' false 'checks nothing'
decide io-hosts .github/workflows/io-hosts-windows.yml
expect 'io-hosts, the file of the Windows job' true 'touches .github/workflows/io-hosts-windows.yml'
decide sanitizers .github/workflows/sanitizers.yml
expect 'sanitizers, its own file' true 'touches .github/workflows/sanitizers.yml'

# The table names a path and the two workflows, and each row decides for its
# own path and a path under it as its mark says.
: > "$work/out"
sh "$script" --rows > "$work/rows" || fail 'the table could not be printed'
header=$(sed -n 1p "$work/rows" | awk '{ $1 = $1; print }')
[ "$header" = 'path sanitizers io-hosts proof map-sanitizers gate' ] || fail "unexpected scope columns: $header"
for workflow in $workflows; do
    # The loop runs in a subshell, so its failures reach the count by a file.
    sed 1d "$work/rows" | while read -r entry sanitizers io_hosts rest; do
        case "$workflow" in
            sanitizers) mark=$sanitizers ;;
            io-hosts) mark=$io_hosts ;;
        esac
        for path in "$entry" "$entry/a-file"; do
            decide "$workflow" "$path"
            case "$mark" in
                read) expect "$workflow, the row $entry, $path" true "$path" ;;
                *) expect "$workflow, the row $entry, $path" false 'checks nothing' ;;
            esac
        done
    done 2> "$work/row-failures"
    if [ -s "$work/row-failures" ]; then
        cat "$work/row-failures" >&2
        failures=$((failures + 1))
    fi
done

: > "$work/out"
if printf 'a\n' | sh "$script" --decide windows "$base" > "$work/out" 2> "$work/err"; then
    fail 'an unknown workflow was decided'
elif ! grep -q 'no column for the workflow "windows"' "$work/err"; then
    fail 'an unknown workflow: wrong refusal'
fi

# --- The decision for commits, in a repository of its own.

repo=$work/repo
git -c init.defaultBranch=main init -q "$repo"
git_in() {
    git -C "$repo" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"
}
commit() { # commit MESSAGE: commits everything
    git_in add -A
    git_in commit -q -m "$1"
}
scope() { # scope WORKFLOW [MANIFEST]: the decision for the fixture's HEAD
    (cd "$repo" && WHITEFOOT_LOT_MANIFEST=${2:-} sh "$script" "$1") > "$work/out" 2> "$work/err"
}
mkdir -p "$repo/compiler/src" "$repo/docs"
echo a > "$repo/compiler/src/a.c"
echo a > "$repo/docs/a.md"
commit 'main'
fork=$(git_in rev-parse HEAD)
: > "$work/out"
if scope sanitizers; then
    fail 'no origin/main: the decision did not fail'
elif ! grep -q 'refs/remotes/origin/main does not exist' "$work/err"; then
    fail 'no origin/main: wrong refusal'
fi
git_in update-ref refs/remotes/origin/main "$fork"
scope sanitizers || fail 'main itself: the decision failed'
expect 'main itself' true "sanitizers checks $(printf '%.12s' "$fork") whole, a revision on main"
git_in checkout -q -b topic
echo b > "$repo/docs/a.md"
commit 'docs'
scope sanitizers || fail 'a change of prose: the decision failed'
expect 'a change of prose' false "the change from $(printf '%.12s' "$fork") touches none"
# Main moves on with a change the jobs read; the branch is charged only with
# its own change, before it merges main and after.
git_in checkout -q --detach "$fork"
echo b > "$repo/compiler/src/b.c"
commit 'main moves on'
moved=$(git_in rev-parse HEAD)
git_in update-ref refs/remotes/origin/main "$moved"
git_in checkout -q topic
scope io-hosts || fail 'behind main: the decision failed'
expect 'behind main' false "the change from $(printf '%.12s' "$fork") touches none"
git_in merge -q --no-edit "$moved"
scope io-hosts || fail 'main merged: the decision failed'
expect 'main merged' false "the change from $(printf '%.12s' "$moved") touches none"
# A file moved out of what the jobs read counts at its old name.
mkdir -p "$repo/docs/old"
git_in mv compiler/src/a.c docs/old/a.c
commit 'move'
scope sanitizers || fail 'a move out of the compiler: the decision failed'
expect 'a move out of the compiler' true 'it touches compiler/src/a.c, which its jobs read'
grep -q '^  docs/old/a.c: row docs, -$' "$work/err" ||
    fail 'a move out of the compiler: its new name was not listed'

# A checked batch uses its own base even when its tail is already on main.
head=$(git_in rev-parse HEAD^)
tail=$(git_in commit-tree "$head^{tree}" -p "$moved" -p "$head" -m 'land the docs change')
git_in checkout -q --detach "$tail"
git_in update-ref refs/remotes/origin/main "$tail"
manifest=$(jq -cn --arg base "$moved" --arg head "$head" --arg tail "$tail" \
    '{version:1, base:$base, works:[{work:1, item:1, head:$head, commit:$tail}], tail:$tail}')
digest=$(printf '%s' "$manifest" | shasum -a 256)
batch=$(printf '{"manifest":%s,"sha256":"%s"}' "$manifest" "${digest%% *}")
for workflow in $workflows; do
    scope "$workflow" "$batch" || fail "$workflow, batch on main: the decision failed"
    expect "$workflow, batch on main" false "the change from $(printf '%.12s' "$moved") touches none"
done

# --- The table against the repository.

cd "$root"
git ls-files > "$work/tracked"
top=$(git ls-tree --name-only HEAD | tr '\n' ' ')

# Every row names something tracked.
sed 1d "$work/rows" | while read -r entry rest; do
    grep -qxF -- "$entry" "$work/tracked" ||
        awk -v entry="$entry/" 'index($0, entry) == 1 { found = 1; exit } END { exit !found }' "$work/tracked" ||
        echo "the row $entry names no tracked file and no directory that holds one"
done > "$work/stale"
if [ -s "$work/stale" ]; then
    sed 's/^/change-scope: /' "$work/stale" >&2
    failures=$((failures + 1))
fi

# Every tracked file has a row.
: > "$work/out"
sh "$script" --decide sanitizers "$base" < "$work/tracked" > /dev/null 2> "$work/err" ||
    fail 'the tracked files could not be decided'
if grep -q ': no row$' "$work/err"; then
    grep ': no row$' "$work/err" |
        sed 's/^ */change-scope: a tracked file has no row of the table: /; s/: no row$//' >&2
    failures=$((failures + 1))
fi

# reads WORKFLOW FROM < PATHS: each path is read by the workflow by a row that
# names it or a directory above it; FROM says where the paths were found.
reads() {
    : > "$work/out"
    sed 's#/$##' | sort -u > "$work/found"
    [ -s "$work/found" ] || return 0
    if ! sh "$script" --decide "$1" "$base" < "$work/found" > /dev/null 2> "$work/err"; then
        fail "$2: the paths could not be decided"
        return 0
    fi
    grep '^  ' "$work/err" | grep -v ', read$' | sed 's/^  //; s/: [^:]*$//' > "$work/unread" || true
    while read -r path; do
        fail "$2 names $path, which no row says $1.yml reads"
    done < "$work/unread"
}

# The repository paths in a file's lines that are not comments: what stands
# before `.github/` and the leading `../` left out.
named_in() { # named_in FILE
    grep -v -E '^[[:space:]]*#' "$1" |
        grep -oE '[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)+' |
        sed -E 's#^(\.\./)+##; s#^.*/(\.github/)#\1#' |
        while read -r path; do
            case " $top " in
                *" ${path%%/*} "*) printf '%s\n' "$path" ;;
            esac
        done
}

for name in $workflows io-hosts-windows; do
    # The Windows job goes by the column of the Linux one.
    workflow=${name%-windows}
    file=.github/workflows/$name.yml
    { printf '%s\n' "$file"; named_in "$file"; } | sort -u > "$work/named"
    reads "$workflow" "$file" < "$work/named"
    # The files beside each tracked file so named that it names. The table's own
    # script names the paths of every column.
    while read -r named; do
        [ "$named" != .github/change-scope.sh ] || continue
        grep -qxF -- "$named" "$work/tracked" || continue
        grep -v -E '^[[:space:]]*#' "$named" > "$work/text" || true
        awk -v directory="${named%/*}/" 'index($0, directory) == 1 && index(substr($0, length(directory) + 1), "/") == 0' "$work/tracked" |
            while read -r sibling; do
                if grep -qF -- "${sibling##*/}" "$work/text"; then
                    printf '%s\n' "$sibling"
                fi
            done
    done < "$work/named" > "$work/siblings"
    reads "$workflow" "a file $file runs or reads" < "$work/siblings"
    grep -qE "change-scope\\.sh $workflow([^a-z-]|\$)" "$file" ||
        fail "$file does not decide by its own column of the table, change-scope.sh $workflow"
done

# The `../` paths in the lines on standard input, without the `../`.
parent_paths() {
    grep -v -E '^[[:space:]]*#' |
        grep -oE "(^|[[:space:](=\"'])\\.\\./[A-Za-z0-9_./-]+" |
        sed -E "s#^[[:space:](=\"']?##; s#^(\\.\\./)+##"
}

# make_reads MAKEFILE TARGET...: the lines of MAKEFILE that making the targets
# reads: the rules of each target and of its prerequisites and `$(MAKE)`
# targets, the rules of files whose names are made from variables, and the
# definition of every variable those lines use. A TARGET that holds a `*`
# stands for every target that begins with what is before it.
make_reads() {
    makefile=$1
    shift
    awk -v wanted="$*" '
        function want(name,   prefix, other) {
            if (index(name, "*")) {
                prefix = substr(name, 1, index(name, "*") - 1)
                for (other in rule)
                    if (index(other, prefix) == 1) want(other)
                return
            }
            if (name in rule && !(name in reached)) {
                reached[name] = 1
                queue[++tail] = name
            }
        }
        # Prints a text and, once each, the definitions of its variables.
        function show(text,   name) {
            print text
            while (match(text, /\$[({](call )?[A-Za-z0-9_]+/)) {
                name = substr(text, RSTART, RLENGTH)
                text = substr(text, RSTART + RLENGTH)
                sub(/^..(call )?/, "", name)
                if (name in value && !(name in shown)) {
                    shown[name] = 1
                    show(value[name])
                }
            }
        }
        /^[[:space:]]*#/ { next }
        defining != "" {
            if ($0 == "endef") defining = ""
            else value[defining] = value[defining] $0 "\n"
            next
        }
        continued != "" {
            value[continued] = value[continued] $0 "\n"
            if ($0 !~ /\\$/) continued = ""
            next
        }
        /^define / { defining = $2; next }
        /^(ifeq|ifneq|ifdef|ifndef|else|endif)/ { next }
        /^\t/ {
            for (i = 1; i <= current; i++) rule[target[i]] = rule[target[i]] $0 "\n"
            next
        }
        prerequisites == "" && /^[A-Za-z0-9_]+[ \t]*[:?+]?=/ {
            name = $0
            sub(/[ \t:?+=].*/, "", name)
            value[name] = value[name] $0 "\n"
            if ($0 ~ /\\$/) continued = name
            current = 0
            next
        }
        # A rule: its targets, then its prerequisites after the colon.
        prerequisites != "" || /^[^ \t=][^=]*:([^=]|$)/ {
            if (prerequisites == "") {
                current = split(substr($0, 1, index($0, ":") - 1), target)
                prerequisites = "prerequisites " substr($0, index($0, ":") + 1)
            } else
                prerequisites = prerequisites " " $0
            if (sub(/\\$/, "", prerequisites)) next
            for (i = 1; i <= current; i++)
                rule[target[i]] = rule[target[i]] prerequisites "\n"
            prerequisites = ""
            next
        }
        { current = 0 }
        END {
            count = split(wanted, first, " ")
            for (i = 1; i <= count; i++) want(first[i])
            for (name in rule)
                if (index(name, "$")) want(name)
            while (head < tail) {
                name = queue[++head]
                lines = split(rule[name], line, "\n")
                for (l = 1; l <= lines; l++) {
                    if (line[l] !~ /^prerequisites |\$\(MAKE\)/) continue
                    words = split(line[l], word)
                    for (w = 1; w <= words; w++) want(word[w])
                }
                show(name)
                show(rule[name])
            }
        }
    ' "$makefile"
}

# make_targets WORKFLOW-FILE: the targets its `make -C compiler` commands
# name, with `*` for an expression of the workflow.
make_targets() {
    sed -e :more -e '/\\$/{N; s/\\\n/ /; b more' -e '}' "$1" |
        grep -v -E '^[[:space:]]*#' |
        grep -oE 'make -C compiler .*' |
        sed -E 's/\$\{\{[^}]*\}\}/*/g; s/^make -C compiler //' |
        tr ' ' '\n' |
        grep -E '^[a-z][a-z0-9*-]*$' | sort -u
}

# What the make targets of each workflow name outside the package.
for name in $workflows io-hosts-windows; do
    workflow=${name%-windows}
    set -f
    targets=$(make_targets ".github/workflows/$name.yml" | tr '\n' ' ')
    [ -n "$targets" ] || fail "no make target of $name.yml was found"
    # shellcheck disable=SC2086
    make_reads compiler/Makefile $targets | parent_paths > "$work/make-$name" || true
    set +f
    reads "$workflow" "a make target of $name.yml" < "$work/make-$name"
done

# Host fixtures build the POSIX runtime and read the standard interfaces.
awk '$1 ~ /^(compiler|lib)\// { print $1 }' proof/fixture-inputs > "$work/host-inputs"
reads proof 'the Lean fixture inputs' < "$work/host-inputs"

# The columns of the workflows that a pull request starts by its paths name
# those paths.
for name in proof map-sanitizers map-sanitizers-macos; do
    column=${name%-macos}
    sed -n '/^  pull_request:/,/^  [a-z_]*:$/s/^      - //p' ".github/workflows/$name.yml" | sed 's#/\*\*$##' | sort > "$work/filter"
    awk -v column="$column" 'NR == 1 { for (i = 1; i <= NF; i++) if ($i == column) at = i; next }
        $at == "read" { print $1 }' "$work/rows" | grep -v '^\.github/workflows/' > "$work/column" || true
    printf '%s\n' ".github/workflows/$name.yml" | sort - "$work/column" > "$work/expected-filter"
    : > "$work/out"
    [ -s "$work/filter" ] && cmp -s "$work/filter" "$work/expected-filter" ||
        fail "the paths that start $name.yml for a pull request differ from the column $column"
done
# The corpus targets of the sanitizers run their stages through a script that a
# variable names, so the derivation reaches it.
grep -qxF .github/run-check.pl "$work/make-sanitizers" ||
    fail 'the targets of sanitizers.yml do not reach the script that runs their stages'

# The derivation follows a prerequisite, a recipe's own `$(MAKE)` and the
# variables, and leaves out a rule that nothing wanted reaches.
printf '%s\n' 'RUN := perl $(abspath ../.github/run-check.pl)' \
    'PARTS := perl $(abspath ../.github/shard-tests.pl)' \
    'define report' '\t$(RUN) $(1)' 'endef' \
    'wanted: first' '\t$(MAKE) second' 'first:' '\t$(call report,first)' \
    'second:' '\tcat ../docs/ideas.md' 'other:' '\t$(PARTS) other' |
    awk '{ sub(/^\\t/, "\t"); print }' > "$work/makefile"
printf '%s\n' .github/run-check.pl docs/ideas.md > "$work/expected"
make_reads "$work/makefile" wanted | parent_paths | sort -u > "$work/derived"
cmp -s "$work/derived" "$work/expected" ||
    fail "the derivation from make targets read: $(tr '\n' ' ' < "$work/derived")"

# What the compiler package names outside itself.
parent_paths < compiler/Makefile > "$work/makefile-paths" || true
: > "$work/package"
grep -E '^compiler/.*\.(rs|c|h)$' "$work/tracked" > "$work/sources"
grep -E '^compiler/tests/' "$work/sources" > "$work/test-sources" || true
grep -v -E '^compiler/tests/' "$work/sources" > "$work/other-sources" || true
# Each source is read line by line: a chain of `.join` may go on over the
# next lines, each beginning with `.join`.
# The repository paths the given sources name outside the package.
package_reads() { # package_reads SOURCE...
awk -v tracked="$work/tracked" -v top="$top" '
    # The path a relative path names from a directory, or "" above the root.
    function resolve(directory, relative,   parts, n, i, out, m, path) {
        m = split(directory, out, "/")
        n = split(relative, parts, "/")
        for (i = 1; i <= n; i++) {
            if (parts[i] == "" || parts[i] == ".") continue
            if (parts[i] == "..") { if (m == 0) return ""; m--; continue }
            out[++m] = parts[i]
        }
        path = ""
        for (i = 1; i <= m; i++) path = path (i > 1 ? "/" : "") out[i]
        return path
    }
    function exists(path) { return path != "" && (path in file || path in dir) }
    # Says a path of the repository outside the package.
    function outside(path,   first) {
        if (path == "" || path ~ /^compiler(\/|$)/) return
        first = path
        sub(/\/.*/, "", first)
        if (first in toplevel) print path
    }
    # A chain names the repository path where the repository has it and the
    # package has no path of that name, or has one but the chain names more
    # than one level; a single name the package has too is the package own.
    function chain(path) {
        if (!exists(path)) return
        if (exists("compiler/" path) && path !~ /\//) return
        outside(path)
    }
    function components(text) {
        gsub(/\.join\("/, "", text)
        gsub(/"\)[ \t]*/, "/", text)
        sub(/\/$/, "", text)
        return text
    }
    BEGIN {
        while ((getline line < tracked) > 0) {
            file[line] = 1
            while (sub(/\/[^\/]*$/, "", line)) dir[line] = 1
        }
        n = split(top, names, " ")
        for (i = 1; i <= n; i++) toplevel[names[i]] = 1
        JOINS = "\\.join\\(\"[^\"]*\"\\)([ \t]*\\.join\\(\"[^\"]*\"\\))*"
    }
    FNR == 1 {
        if (pending != "") chain(pending)
        pending = ""
        here = FILENAME
        sub(/\/[^\/]*$/, "", here)
    }
    /^[ \t]*\/\// { next }
    {
        rest = $0
        while (match(rest, /"\/?(\.\.\/)+[^"]*"/)) {
            string = substr(rest, RSTART + 1, RLENGTH - 2)
            rest = substr(rest, RSTART + RLENGTH)
            if (string ~ /^\//) {
                outside(resolve("compiler", string))
                continue
            }
            near = resolve(here, string)
            if (exists(near)) outside(near)
            else outside(resolve("compiler", string))
        }
        if (FILENAME !~ /\.rs$/) next
        rest = $0
        sub(/^[ \t]*/, "", rest)
        if (pending != "") {
            if (match(rest, "^" JOINS)) {
                pending = pending "/" components(substr(rest, 1, RLENGTH))
                rest = substr(rest, RLENGTH + 1)
                if (rest ~ /^[ \t]*$/) next
            }
            chain(pending)
            pending = ""
        }
        while (match(rest, JOINS)) {
            found = components(substr(rest, RSTART, RLENGTH))
            rest = substr(rest, RSTART + RLENGTH)
            if (rest ~ /^[ \t]*$/) pending = found
            else chain(found)
        }
    }
    END { if (pending != "") chain(pending) }
' "$@"
}
# shellcheck disable=SC2046
package_reads $(cat "$work/sources") >> "$work/package"
for workflow in $workflows; do
    reads "$workflow" 'the compiler package' < "$work/package"
done

# The gate table lets a change to a path skip the groups that never read it:
# a path marked static is read by no group's tests, and a path marked corpus
# only by the corpus group, which runs the integration tests and the binaries
# (`cargo test --bins --test '*'`). The library tests (unit), the build script
# and the compiler Makefile's recipes (runtime) belong to groups that a change
# to such a path would skip, so none of them may name one.
# audit_gate WHERE ALLOWED: paths on standard input; ALLOWED is corpus where
# the corpus group runs the reader and none where another group does.
audit_gate() {
    sh "$script" --gate-groups > /dev/null 2> "$work/audit-err" || return 2
    marks=static
    [ "$2" = corpus ] || marks='static|corpus'
    sed -n -E "s/^  (.*): gate ($marks)\$/\\1/p" "$work/audit-err" > "$work/audit-bad"
    [ ! -s "$work/audit-bad" ] && return 0
    while read -r path; do
        echo "change-scope: $1 names $path, which the gate table marks for fewer groups than read it" >&2
    done < "$work/audit-bad"
    return 1
}
# shellcheck disable=SC2046
package_reads $(cat "$work/test-sources") | audit_gate 'the integration tests' corpus ||
    fail 'the integration tests name a path the gate table marks static'
# shellcheck disable=SC2046
package_reads $(cat "$work/other-sources") | audit_gate 'the library or the build script' none ||
    fail 'the library or the build script names a path the gate table marks static or corpus'
audit_gate 'compiler/Makefile' none < "$work/makefile-paths" ||
    fail 'compiler/Makefile names a path the gate table marks static or corpus'

# The audit must fail on a reader the table does not cover. Each source below
# reads a tracked path as a compiler source would, and the verdicts are the
# ones the table gives its group.
mkdir "$work/synthetic"
printf '%s\n' 'const GUIDE: &str = include_str!("../docs/guide/README.md");' > "$work/synthetic/guide.rs"
printf '%s\n' 'const PROOF: &str = include_str!("../proof/Whitefoot.lean");' > "$work/synthetic/proof.rs"
printf '%s\n' 'const CASES: &str = include_str!("../tests/conformance/manifest.jsonl");' > "$work/synthetic/cases.rs"
package_reads "$work/synthetic/guide.rs" | grep -qxF docs/guide/README.md || fail 'the audit fixture does not name the guide'
if package_reads "$work/synthetic/guide.rs" | audit_gate 'a library test' none 2> /dev/null; then
    fail 'the audit accepted a library test that reads the guide'
fi
package_reads "$work/synthetic/guide.rs" | audit_gate 'an integration test' corpus ||
    fail 'the audit refused an integration test that reads the guide'
if package_reads "$work/synthetic/proof.rs" | audit_gate 'an integration test' corpus 2> /dev/null; then
    fail 'the audit accepted an integration test that reads the proof directory'
fi
package_reads "$work/synthetic/cases.rs" | audit_gate 'a library test' none ||
    fail 'the audit refused a library test that reads the conformance cases'
# The same read in the other shapes a source gives a path: a chain of joins on
# one line, a chain over several lines, and a bare file name joined to the
# repository root. A library test that reads any of them must be refused, since
# a change to the guide, the manual or a README skips the unit group.
printf '%s\n' 'let guide = repository.join("docs").join("guide").join("README.md");' > "$work/synthetic/chain.rs"
printf '%s\n' 'let manual = repository' '    .join("docs")' '    .join("manual");' > "$work/synthetic/lines.rs"
printf '%s\n' 'let readme = repository.join("README.md");' > "$work/synthetic/readme.rs"
printf '%s\n' 'let research = repository.join("research").join("experiments");' > "$work/synthetic/research.rs"
for shape in chain lines readme research; do
    package_reads "$work/synthetic/$shape.rs" > "$work/synthetic/$shape.paths"
    [ -s "$work/synthetic/$shape.paths" ] || fail "the audit does not see the read in the $shape shape"
    if audit_gate "a library test ($shape)" none < "$work/synthetic/$shape.paths" 2> /dev/null; then
        fail "the audit accepted a library test that reads a corpus-only or static-only path in the $shape shape"
    fi
done

if [ "$failures" -gt 0 ]; then
    echo "change-scope: $failures failures" >&2
    exit 1
fi
echo 'change-scope: every decision as expected, and the table holds every path the jobs read'
