#!/bin/sh
# The specification's title, its change log and its released archives.
#
# The working tree is compared with its merge base on BASE-REF, which is what
# a merge would change in main: an archive or log entry main added after this
# branch's fork is not a deletion here. The Makefile passes the commit
# .github/merge-base.sh chose, the merge base of origin/main and HEAD, so the
# merge base taken here is that commit itself; a ref that is not an ancestor of
# HEAD is reduced to the one that is. An engine batch is checked at each
# landing against the previous landing, starting at the manifest's base. A
# merge of a main that moved must only join the two logs. A work merged by hand
# because it conflicts is merged into the batch, so the union driver puts its
# entry below the batch's, and only a repair may change that. Such a merge may
# hold its one new entry below older ones when a repair of the same batch, made
# before main is merged in, puts it on top; the batch's last log is in order.
# The specification carries no version,
# so two branches that amend it write no line in common to claim one; the
# version of an entry is derived from spec/log.md (spec-version.sh). The
# active specification is spec/kernel-spec.md followed by
# spec/kernel-appendix.md, and its bytes are their concatenation: that is what
# "changed", "unchanged" and "a copy" below compare, so an appendix that is
# added empty changes nothing. Rules:
#   - spec/kernel-spec.md starts with the line `# Kernel Specification` and
#     names no version;
#   - spec/kernel-appendix.md exists, and is empty or starts with the line
#     `# Kernel Specification Appendices`;
#   - no released spec/kernel-spec-v*.md is modified, renamed or removed;
#   - a changed active specification adds no archive and exactly one
#     spec/log.md entry; an unchanged one adds no entry;
#   - the log keeps every entry of the base byte for byte, below the new one;
#     blank lines around entries are not significant, so the entries a union
#     merge of two branches keeps need no repair;
#   - a new entry names a version only to start the next major version;
#   - an archive is a milestone: it is added with the specification unchanged,
#     named for the version of the newest entry, and is a copy of the active
#     specification's bytes.
# A green run says only that; it does not judge the amendment's content.
#
# `--require-approval BASE` is the readiness check: an active specification
# changed since BASE needs a newest spec/log.md entry that is new since BASE
# and carries nonempty Rules: and Summary: fields. A field's value is what
# follows its name, surrounding spaces removed. The check cannot tell whether
# Rules: names every changed rule.
#
# `--self-test` builds throwaway repositories and requires each rule to
# accept its valid case and reject its invalid ones for the intended reason.
set -eu
LC_ALL=C
export LC_ALL

TITLE='# Kernel Specification'
APPENDIX_TITLE='# Kernel Specification Appendices'
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

usage() {
    echo 'usage: check-spec-archives.sh BASE-REF | --require-approval BASE | --self-test' >&2
    exit 2
}

fail() {
    printf 'spec archives: %s\n' "$*" >&2
    exit 1
}

# awk reads the major part as decimal, so a zero-padded one stays decimal.
major_successor_of() {
    printf '%s\n' "${1#v}" | awk -F . '{ printf "v%d.0\n", $1 + 1 }'
}

spec_file() { # spec_file PATH [COMMIT]
    if test -n "${2:-}"; then
        git show "$2:$1"
    else
        cat "$1"
    fi
}

spec_exists() { # spec_exists PATH [COMMIT]
    if test -n "${2:-}"; then
        test "$(git cat-file -t "$2:$1" 2>/dev/null)" = blob
    else
        test -f "$1"
    fi
}

# The active specification is the core followed by the appendix. An absent
# appendix reads as empty when comparing with an older commit.
active_text() { # active_text [COMMIT]
    spec_file spec/kernel-spec.md "${1:-}" || return
    if spec_exists spec/kernel-appendix.md "${1:-}"; then
        spec_file spec/kernel-appendix.md "${1:-}"
    fi
}

# Whether the active specification differs from its bytes at COMMIT.
active_changed_since() { # active_changed_since COMMIT SCRATCH-DIRECTORY [HEAD]
    active_text "$1" > "$2/base-spec" || fail "cannot read the specification at $1"
    active_text "${3:-}" > "$2/head-spec" || fail 'cannot read the specification being checked'
    ! cmp -s "$2/base-spec" "$2/head-spec"
}

archives() { # archives [COMMIT]
    if test -n "${1:-}"; then
        git ls-tree --name-only "$1" -- spec/ | grep '^spec/kernel-spec-v.*\.md$' || :
    else
        for file in spec/kernel-spec-v*.md; do
            test ! -e "$file" || printf '%s\n' "$file"
        done
    fi
}

# The entries of a log on standard input, each without its trailing blank
# lines and followed by a marker line; whatever precedes the first entry is
# dropped. Two logs have the same entries exactly when their output is equal.
canonical_entries() {
    awk '
        function flush(   i) {
            if (!started) return
            while (count > 0 && lines[count] ~ /^[ \t]*$/) count--
            for (i = 1; i <= count; i++) print lines[i]
            print "@@end-of-entry@@"
            count = 0
        }
        /^## / { flush(); started = 1 }
        started { lines[++count] = $0 }
        END { flush() }'
}

# Divides the entries of canonical log HEAD into those also in BASE and the
# others, each in HEAD's order.
divide_entries() { # divide_entries BASE HEAD KNOWN FRESH
    : > "$3"
    : > "$4"
    awk -v known="$3" -v fresh="$4" '
        { entry = entry $0 "\n" }
        $0 == "@@end-of-entry@@" {
            if (FILENAME == ARGV[1]) held[entry] = 1
            else if (entry in held) printf "%s", entry > known
            else printf "%s", entry > fresh
            entry = ""
        }' "$1" "$2"
}

# Whether COMMIT, if one is named, is a merge.
is_merge() {
    test -n "${1:-}" && git rev-parse --verify --quiet "$1^2" > /dev/null
}

# Each boundary of a batch is given ORDER, a file that exists while a merged
# entry waits for its repair and then holds the log in its right order.
check() { # check BASE-REF [COMMIT [ORDER]]
    base_ref=$1
    tip=${2:-}
    git rev-parse --verify --quiet "$base_ref^{commit}" >/dev/null ||
        fail "$base_ref must name a commit (.github/merge-base.sh prints the one to use)"
    base=$(git merge-base "$base_ref" "${tip:-HEAD}") || fail "no merge base with $base_ref"
    short=$(git rev-parse --short "$base")

    test "$(spec_file spec/kernel-spec.md "$tip" | head -n 1)" = "$TITLE" ||
        fail "spec/kernel-spec.md must start with the line '$TITLE' and name no version; its version is derived from spec/log.md by .github/spec-version.sh (a branch written under the earlier procedure drops the version from the title, from its log entry heading and its kernel-spec-vN.md archive)"
    spec_exists spec/kernel-appendix.md "$tip" ||
        fail "spec/kernel-appendix.md is missing; the active specification is spec/kernel-spec.md followed by it, and it is empty until the appendices are written"
    changed=$(git diff --name-status --diff-filter=MDRCT "$base" ${tip:+"$tip"} -- 'spec/kernel-spec-v*.md')
    test -z "$changed" ||
        fail "released specifications changed since $short:
$changed"

    tmp=$(mktemp -d "${TMPDIR:-/tmp}/spec-archives.XXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    spec_file spec/kernel-appendix.md "$tip" > "$tmp/appendix"
    test ! -s "$tmp/appendix" || test "$(head -n 1 "$tmp/appendix")" = "$APPENDIX_TITLE" ||
        fail "spec/kernel-appendix.md must be empty or start with the line '$APPENDIX_TITLE'"
    archives "$base" | sort > "$tmp/base"
    archives "$tip" | sort | comm -13 "$tmp/base" - > "$tmp/added"
    added=$(cat "$tmp/added")

    spec_exists spec/log.md "$tip" || fail "spec/log.md is missing"
    git show "$base:spec/log.md" 2>/dev/null | canonical_entries > "$tmp/base-log" || :
    spec_file spec/log.md "$tip" > "$tmp/log.md"
    canonical_entries < "$tmp/log.md" > "$tmp/head-log"
    base_count=$(grep -c '^## ' "$tmp/base-log" || :)
    head_count=$(grep -c '^## ' "$tmp/head-log" || :)
    new=$((head_count - base_count))
    test "$new" -ge 0 ||
        fail "spec/log.md has fewer entries than at $short"
    order=${3:-}
    right=$tmp/base-log
    test -z "$order" || test ! -e "$order" || right=$order
    right_lines=$(wc -l < "$right" | tr -d ' ')
    newest=$tmp/head-log
    if tail -n "$right_lines" "$tmp/head-log" | cmp -s - "$right"; then
        test -z "$order" || rm -f "$order"
    else
        divide_entries "$tmp/base-log" "$tmp/head-log" "$tmp/known" "$tmp/fresh"
        # The old entries stand as they did, and a new one came with a merge.
        test -n "$order" && cmp -s "$tmp/known" "$tmp/base-log" &&
            { test ! -s "$tmp/fresh" || is_merge "$tip"; } ||
            fail "spec/log.md changes or reorders an entry that exists at $short; an entry stays as written and a new one goes first"
        test ! -s "$tmp/fresh" || newest=$tmp/fresh
        cat "$tmp/fresh" "$right" > "$tmp/order"
        cp "$tmp/order" "$order"
    fi

    if ! active_changed_since "$base" "$tmp" "$tip"; then
        test "$new" -eq 0 ||
            fail "the active specification is unchanged since $short, but spec/log.md gained $new entries"
        if test -z "$added"; then
            echo "spec archives: no released archive changed; the active specification is unchanged since $short"
            return
        fi
        version=$(sh "$HERE/spec-version.sh" "$tmp/log.md") || exit 1
        archive="spec/kernel-spec-$version.md"
        test "$added" = "$archive" ||
            fail "an archive of a milestone adds exactly $archive, named for the version of the newest log entry; added archives are:
$added"
        spec_file "$archive" "$tip" | cmp -s - "$tmp/head-spec" ||
            fail "$archive differs from the active specification"
        echo "spec archives: $version archived byte for byte; the active specification is unchanged since $short"
        return
    fi

    test -z "$added" ||
        fail "the active specification changed since $short, and an amendment adds no archive; added archives are:
$added"
    test "$new" -eq 1 ||
        fail "the active specification changed since $short, so spec/log.md must gain exactly one entry; it gained $new"
    heading=$(grep -m 1 '^## ' "$newest")
    printf '%s\n' "$heading" | grep -q '^## [0-9]\{4\}-[0-9]\{2\}-[0-9]\{2\} [^ ]' ||
        fail "the new spec/log.md heading must be '## YYYY-MM-DD <title>'"
    named=$(printf '%s\n' "$heading" | awk '$3 ~ /^v[0-9]+\.[0-9]+:?$/ { sub(/:$/, "", $3); print $3 }')
    if test -n "$named"; then
        git show "$base:spec/log.md" > "$tmp/base-log.md"
        previous=$(sh "$HERE/spec-version.sh" "$tmp/base-log.md") || exit 1
        allowed=$(major_successor_of "$previous")
        test "$named" = "$allowed" ||
            fail "the new spec/log.md entry names $named; an entry names a version only to start the next major version ($allowed after $previous), and every other version is derived from the log"
    fi
    echo "spec archives: the active specification changed since $short with no version in its title, no archive and one new log entry; no released archive changed"
}

# A merge of a main that moved adds nothing of its own to the log: main's
# entries, checked when they landed there, come below those the batch added.
joined() { # joined BEFORE LANDING MAIN ORDER
    base=$(git merge-base "$1" "$3") || fail "no merge base of $1 and $3"
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/spec-joined.XXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    for commit in "$base" "$1" "$2" "$3"; do
        spec_file spec/log.md "$commit" | canonical_entries > "$tmp/$commit"
    done
    if test -e "$4"; then
        # An unchanged log on both sides carries the outstanding order
        # through the merge. The batch must still repair it before landing.
        cmp -s "$tmp/$base" "$tmp/$3" && cmp -s "$tmp/$1" "$tmp/$2" ||
            fail "a repair before the merge of main at $3 must put the new spec/log.md entries first"
    else
        own=$(($(wc -l < "$tmp/$1") - $(wc -l < "$tmp/$base")))
        { head -n "$own" "$tmp/$1"; cat "$tmp/$3"; } | cmp -s - "$tmp/$2" ||
            fail "the merge of main at $3 must keep the batch's new spec/log.md entries first and then main's log"
    fi
    changed=$(git diff --name-only "$3" "$2" -- 'spec/kernel-spec-v*.md' | while read -r file; do
        ! git cat-file -e "$3:$file" 2>/dev/null || printf '%s\n' "$file"
    done)
    test -z "$changed" || fail "the merge of main at $3 changes released specifications:
$changed"
    echo "spec archives: the merge of main keeps every log entry and released specification"
}

readiness() {
    base=$1
    tip=${2:-}
    git rev-parse --verify --quiet "$base^{commit}" >/dev/null ||
        fail "$base must name a commit"
    short=$(git rev-parse --short "$base")
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/spec-readiness.XXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    if ! active_changed_since "$base" "$tmp" "$tip"; then
        echo "spec readiness: the active specification is unchanged since $short"
        return
    fi
    spec_exists spec/log.md "$tip" ||
        fail "the active specification changed since $short, but spec/log.md is missing"
    spec_file spec/log.md "$tip" > "$tmp/log.md"
    # Where the entry of a merged work stands is what `check` judges.
    if is_merge "$tip"; then
        git show "$base:spec/log.md" 2>/dev/null | canonical_entries > "$tmp/base-log" || :
        canonical_entries < "$tmp/log.md" > "$tmp/head-log"
        divide_entries "$tmp/base-log" "$tmp/head-log" "$tmp/known" "$tmp/fresh"
        test ! -s "$tmp/fresh" || grep -vxF '@@end-of-entry@@' "$tmp/fresh" > "$tmp/log.md"
    fi
    heading=$(grep -m 1 '^## ' "$tmp/log.md") ||
        fail "the active specification changed since $short, but spec/log.md has no entry"
    printf '%s\n' "$heading" | grep -q '^## [0-9]\{4\}-[0-9]\{2\}-[0-9]\{2\} [^ ]' ||
        fail "the newest spec/log.md heading must be '## YYYY-MM-DD <title>'"
    if git show "$base:spec/log.md" 2>/dev/null | grep -qxF -- "$heading"; then
        fail "the active specification changed since $short, but the newest spec/log.md entry is not new"
    fi
    entry=$(awk 'found && /^## / { exit } /^## / { found = 1 } found' "$tmp/log.md")
    for field in Rules: Summary:; do
        printf '%s\n' "$entry" | grep -q "^$field[[:space:]]*[^[:space:]]" ||
            fail "the newest spec/log.md entry lacks a nonempty $field field"
    done
    echo "spec readiness: the active specification changed since $short and the newest spec/log.md entry is new and complete"
}

self_test() {
    unset WHITEFOOT_LOT_MANIFEST
    work=$(mktemp -d "${TMPDIR:-/tmp}/spec-archives-test.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    script=$HERE/$(basename -- "$0")
    git init -q -b main "$work/repo"
    cd "$work/repo"
    git config user.email test@example.invalid
    git config user.name test
    mkdir spec
    printf 'spec/log.md merge=union\n' > .gitattributes
    printf '%s\nrules 1\nrules 2\nrules 3\nrules 4\nrules 5\nrules 6\n' "$TITLE" > spec/kernel-spec.md
    : > spec/kernel-appendix.md
    printf '%s v0.0\nrules zero\n' "$TITLE" > spec/kernel-spec-v0.0.md
    printf '# Specification change log\n\nPreface.\n\n## 2026-01-01 v0.1: Base\n\nRules: X-1\n\nSummary: Base.\n' > spec/log.md
    git add -A && git commit -qm base

    passed=0
    test "$(major_successor_of v0.69)" = 'v1.0' &&
        test "$(major_successor_of v1.08)" = 'v2.0' || {
        echo 'spec archives self-test: major_successor_of reads versions as decimal' >&2
        exit 1
    }
    expect() { # expect pass|reject PATTERN DESCRIPTION [OPTION [BASE]]
        outcome=pass
        sh "$script" ${4:-} "${5:-main}" > "$work/out" 2>&1 || outcome=reject
        if test "$outcome" != "$1" || ! grep -q -- "$2" "$work/out"; then
            echo "spec archives self-test: $3: expected $1 matching '$2', got $outcome:" >&2
            cat "$work/out" >&2
            exit 1
        fi
        passed=$((passed + 1))
    }
    branch() {
        git reset -q --hard
        git clean -q -f -d
        git checkout -q -B "$1" main
    }
    amend() { # amend LINE: change one line of the rules, keeping the title
        awk -v n="$1" 'NR == n { print "amended " n; next } { print }' spec/kernel-spec.md > spec/kernel-spec.md.new
        mv spec/kernel-spec.md.new spec/kernel-spec.md
    }
    entry() { # entry HEADING RULES-LINE SUMMARY-LINE [GLUE]: a new top entry
        awk '/^## / { exit } { print }' spec/log.md > "$work/preface"
        awk 'found || /^## / { found = 1; print }' spec/log.md > "$work/entries"
        { cat "$work/preface"
          printf '## %s\n\n%s\n\n%s\n' "$1" "$2" "$3"
          test "${4:-}" = glue || printf '\n'
          cat "$work/entries"; } > spec/log.md.new
        mv spec/log.md.new spec/log.md
    }
    amend_logged() { # amend_logged LINE [HEADING [RULES-LINE [SUMMARY-LINE]]]
        amend "$1"
        entry "${2:-2026-01-02 Second}" "${3:-Rules: X-2}" "${4:-Summary: Amend.}"
    }
    batch_input() {
        start=$1 end=$2
        shift 2
        manifest=$(jq -cn --arg base "$base" --arg first "$start" --arg tail "$end" \
            --arg first_head "$(git rev-parse main)" --arg second_head "$(git rev-parse second^1)" \
            '{version:1, base:$base, works:[{work:1, item:11, head:$first_head, commit:$first},
                                          {work:2, item:12, head:$second_head, commit:$tail}], tail:$tail}
             | reduce $ARGS.positional[] as $mend (.;
                 .works += [{work:3, item:13, head:.tail, commit:$mend}] | .tail = $mend)' --args "$@")
        envelope "$manifest"
    }
    envelope() {
        digest=$(printf '%s' "$1" | shasum -a 256)
        printf '{"manifest":%s,"sha256":"%s"}' "$1" "${digest%% *}"
    }

    branch unchanged
    expect pass 'is unchanged' 'an unchanged branch'
    branch amended
    amend_logged 2
    expect pass 'one new log entry' 'an uncommitted amendment'
    git add -A && git commit -qm amend
    expect pass 'one new log entry' 'a committed amendment'

    branch major
    amend_logged 2 '2026-01-02 v1.0: Major'
    expect pass 'one new log entry' 'an entry that starts the next major version'
    branch minor
    amend_logged 2 '2026-01-02 v0.9: Minor'
    expect reject 'names v0.9; an entry names a version only to start the next major version (v1.0 after v0.1)' 'an entry that names a minor version'
    branch skipped-major
    amend_logged 2 '2026-01-02 v2.0: Skipped'
    expect reject 'names v2.0' 'an entry that skips a major version'
    branch undated
    amend_logged 2 'Second'
    expect reject "must be '## YYYY-MM-DD <title>'" 'an entry heading without a date'

    amend_appendix() { printf '%s\n\nappendix rules\n' "$APPENDIX_TITLE" > spec/kernel-appendix.md; }
    branch appendix-amended
    amend_appendix
    entry '2026-01-02 Second' 'Rules: X-2' 'Summary: Amend.'
    expect pass 'one new log entry' 'an amendment of the appendix alone, logged'
    branch appendix-unlogged
    amend_appendix
    expect reject 'gained 0' 'an amendment of the appendix alone with no new entry'
    branch appendix-missing
    rm spec/kernel-appendix.md
    expect reject 'spec/kernel-appendix.md is missing' 'a missing appendix'
    branch appendix-untitled
    printf 'appendix rules\n' > spec/kernel-appendix.md
    entry '2026-01-02 Second' 'Rules: X-2' 'Summary: Amend.'
    expect reject "must be empty or start with the line '# Kernel Specification Appendices'" 'an appendix without its title'

    # A main from before the appendix: adding it empty changes no byte of the
    # specification, so it needs no entry and is ready as it is.
    git reset -q --hard
    git clean -q -f -d
    git checkout -q main
    git rm -q spec/kernel-appendix.md
    git commit -qm 'main before the appendix'
    branch appendix-arrives
    : > spec/kernel-appendix.md
    expect pass 'is unchanged' 'an empty appendix added to a main that had none'
    expect pass 'is unchanged' 'readiness of an empty appendix added to a main that had none' --require-approval
    git checkout -q main
    git reset -q --hard HEAD~1

    branch versioned-title
    amend_logged 2
    awk 'NR == 1 { print "# Kernel Specification v0.2"; next } { print }' spec/kernel-spec.md > spec/kernel-spec.md.new
    mv spec/kernel-spec.md.new spec/kernel-spec.md
    expect reject "must start with the line '# Kernel Specification'" 'a title that names a version'
    branch untitled
    amend_logged 2
    awk 'NR == 1 { print "# Specification"; next } { print }' spec/kernel-spec.md > spec/kernel-spec.md.new
    mv spec/kernel-spec.md.new spec/kernel-spec.md
    expect reject "must start with the line" 'a different title'

    branch archived-amendment
    amend_logged 2
    git show main:spec/kernel-spec.md > spec/kernel-spec-v0.1.md
    expect reject 'an amendment adds no archive' 'an archive added with an amendment'
    branch unlogged
    amend 2
    expect reject 'gained 0' 'an amendment with no new entry'
    branch two-entries
    amend_logged 2
    entry '2026-01-03 Third' 'Rules: X-3' 'Summary: Again.'
    expect reject 'gained 2' 'an amendment with two new entries'
    branch entry-only
    entry '2026-01-02 Second' 'Rules: X-2' 'Summary: Amend.'
    expect reject 'unchanged since .*gained 1 entries' 'an entry with no amendment'

    branch edited-entry
    amend_logged 2
    awk '{ if ($0 == "Summary: Base.") print "Summary: Edited."; else print }' spec/log.md > spec/log.md.new
    mv spec/log.md.new spec/log.md
    expect reject 'changes or reorders an entry' 'an edited old entry'
    branch removed-entry
    amend_logged 2
    entry '2026-01-03 Third' 'Rules: X-3' 'Summary: Again.'
    awk 'BEGIN { skip = 0 } /^## 2026-01-01/ { skip = 1 } !skip { print }' spec/log.md > spec/log.md.new
    mv spec/log.md.new spec/log.md
    expect reject 'changes or reorders an entry' 'a removed old entry'
    branch entry-below
    amend 2
    { cat spec/log.md; printf '\n## 2026-01-02 Second\n\nRules: X-2\n\nSummary: Amend.\n'; } > spec/log.md.new
    mv spec/log.md.new spec/log.md
    expect reject 'changes or reorders an entry' 'a new entry below an old one'
    branch preface-edit
    awk '{ if ($0 == "Preface.") print "Preface, reworded."; else print }' spec/log.md > spec/log.md.new
    mv spec/log.md.new spec/log.md
    expect pass 'is unchanged' 'a reworded preface'
    branch glued
    amend 2
    entry '2026-01-02 Second' 'Rules: X-2' 'Summary: Amend.' glue
    expect pass 'one new log entry' 'a new entry with no blank line before the old heading'

    branch milestone
    git show main:spec/kernel-spec.md > spec/kernel-spec-v0.1.md
    expect pass 'v0.1 archived byte for byte' 'a milestone archive'
    branch misnamed-milestone
    git show main:spec/kernel-spec.md > spec/kernel-spec-v1.md
    expect reject 'adds exactly spec/kernel-spec-v0.1.md' 'a milestone archive under the wrong name'
    branch edited-milestone
    { git show main:spec/kernel-spec.md; printf 'edited\n'; } > spec/kernel-spec-v0.1.md
    expect reject 'differs from the active specification' 'an edited milestone archive'

    branch modified
    printf 'edited\n' >> spec/kernel-spec-v0.0.md
    expect reject 'released specifications changed' 'a modified released archive'
    branch removed
    git rm -q spec/kernel-spec-v0.0.md
    expect reject 'released specifications changed' 'a removed released archive'

    # A branch behind a main that amended is not charged with main's entry.
    branch behind
    git checkout -q main
    amend_logged 2
    git add -A && git commit -qm 'main amends after the fork'
    git checkout -q behind
    expect pass 'is unchanged' 'a branch behind a main that amended'
    git checkout -q main
    git reset -q --hard HEAD~1

    # Two branches amend different lines and add an entry each, with different
    # texts. The second to merge takes main's entry and keeps its own on top,
    # with no conflict and no entry losing a line to the other. Union may drop
    # the blank line between entries, so the merged log is compared without
    # blank lines against the preface, both new entries and the old entries.
    git show main:spec/log.md | grep -v '^$' > "$work/base-log"
    branch first
    amend_logged 2 '2026-01-02 First' 'Rules: X-2' 'Summary: Amended by the first.'
    git add -A && git commit -qm first
    branch second
    amend_logged 6 '2026-01-03 Second' 'Rules: X-6' 'Summary: Amended by the second.'
    git add -A && git commit -qm second
    git checkout -q main && git merge -q --ff-only first
    git checkout -q second
    git merge -q main -m 'merge main' > "$work/merge" 2>&1 || {
        echo 'spec archives self-test: merging main into the second branch conflicted:' >&2
        cat "$work/merge" >&2
        exit 1
    }
    expect pass 'one new log entry' 'a merge of two branches that each added an entry'
    awk '/^## / && !done { print "## 2026-01-03 Second\nRules: X-6\nSummary: Amended by the second.\n## 2026-01-02 First\nRules: X-2\nSummary: Amended by the first."; done = 1 } { print }' "$work/base-log" > "$work/expected-log"
    grep -v '^$' spec/log.md > "$work/merged-log"
    cmp -s "$work/merged-log" "$work/expected-log" || {
        echo 'spec archives self-test: the union merge did not keep both entries whole, the branch first:' >&2
        diff "$work/expected-log" "$work/merged-log" >&2 || true
        exit 1
    }
    expect pass 'is new and complete' 'readiness of the merged branch, its entry whole' --require-approval

    # Give the same trees the parent order of consecutive engine landings.
    base=$(git rev-parse main^)
    first=$(git commit-tree 'main^{tree}' -p "$base" -p main -m 'land first')
    tail=$(git commit-tree 'HEAD^{tree}' -p "$first" -p HEAD^1 -m 'land second')
    git checkout -q --detach "$first"
    expect pass 'one new log entry' 'the first landing against the original main' '' "$base"
    git checkout -q --detach "$tail"
    expect pass 'one new log entry' 'the second landing against the first' '' "$first"
    expect reject 'must gain exactly one entry; it gained 2' 'two landings without a batch manifest' '' "$base"
    batch=$(batch_input "$first" "$tail")
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect pass 'one new log entry' 'two landings with a batch manifest' '' "$base"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect pass 'is new and complete' 'readiness of both landings with a batch manifest' --require-approval "$base"
    batch_receipt() {
        jq -cn --arg commit "$1" --arg call "$2" '{inputs:{commit:$commit,call:$call}}' > "$work/dispatch"
        WHITEFOOT_LOT_MANIFEST=$batch GITHUB_RUN_ID=42 GITHUB_EVENT_PATH=$work/dispatch \
            python3 -B "$HERE/lot_manifest.py" receipt gate.yml
    }
    receipt=$(batch_receipt "$tail" check-42)
    digest=$(printf '%s\n' "$batch" | jq -r .sha256)
    printf '%s\n' "$receipt" | jq -e --arg commit "$tail" --arg digest "$digest" \
        '. == {commit:$commit, sha256:$digest, workflow:"gate.yml", run:42}' > /dev/null ||
        fail 'batch receipt does not identify the checked landing and workflow run'
    for ref in '' second "$first"; do
        if batch_receipt "$ref" check-42 > "$work/out" 2>&1 ||
            ! grep -q 'dispatch commit must be the full batch tail SHA' "$work/out"; then
            fail "batch receipt accepted dispatch commit '$ref' or rejected it for the wrong reason"
        fi
    done
    if batch_receipt "$tail" '' > "$work/out" 2>&1 ||
        ! grep -q 'batch dispatch requires a call' "$work/out"; then
        fail 'batch receipt accepted a dispatch without a call or rejected it for the wrong reason'
    fi
    WHITEFOOT_LOT_MANIFEST=$(printf '%s' "$batch" | jq -c '.sha256 = "wrong"') \
        expect reject 'SHA-256 does not match' 'a batch with an incorrect digest' '' "$base"
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$(git rev-parse main)" "$tail") \
        expect reject 'incorrect landing parents' 'a batch with an incorrect boundary' '' "$base"
    wrong_parent() {
        landing=$(git commit-tree "$first^{tree}" -p "$2" -p "$3" -m "change the $1 parent")
        later=$(git commit-tree "$tail^{tree}" -p "$landing" -p second^1 -m 'land second')
        git checkout -q --detach "$later"
        WHITEFOOT_LOT_MANIFEST=$(batch_input "$landing" "$later") \
            expect reject 'work 1 has incorrect landing parents' "a batch with the wrong $1 parent" '' "$base"
    }
    second_head=$(git rev-parse second^1)
    wrong_parent first "$second_head" main
    wrong_parent second "$base" "$second_head"
    git checkout -q --detach "$first"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect reject 'tail differs from the checkout' 'the full batch supplied for a prefix checkout' '' "$base"

    # The repairs follow the merges of the works.
    mend=$(git commit-tree "$tail^{tree}" -p "$tail" -m mend)
    git checkout -q --detach "$mend"
    batch=$(batch_input "$first" "$tail" "$mend")
    WHITEFOOT_LOT_MANIFEST=$batch expect pass 'is unchanged' 'a mended batch' --require-approval "$base"
    batch_receipt "$mend" check-42 | jq -e --arg tip "$mend" '.commit == $tip' >/dev/null ||
        fail 'mended batch receipt lacks the exact tip'
    wrong_head=$(printf '%s' "$batch" | jq -c '.manifest | .works[-1].head = .base')
    WHITEFOOT_LOT_MANIFEST=$(envelope "$wrong_head") \
        expect reject 'incorrect landing parents' 'a single-parent landing with another head' '' "$base"
    alone=$(printf '%s' "$batch" | jq -c '.manifest | .base = .works[-1].head | .works = [.works[-1]]')
    WHITEFOOT_LOT_MANIFEST=$(envelope "$alone") \
        expect reject 'incorrect landing parents' 'a mend without any work' '' "$tail"
    tip=$(git commit-tree "$tail^{tree}" -p "$mend" -m 'mend again')
    git checkout -q --detach "$tip"
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$first" "$tail" "$mend" "$tip") \
        expect pass 'is unchanged' 'a batch with two mends' --require-approval "$base"
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$first" "$tail" "$tip") \
        expect reject 'incorrect landing parents' 'a mend off the last landing' '' "$base"
    git checkout -q --detach "$tail"
    amend 3
    git add -A && git commit -qm 'mend without a log entry'
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$first" "$tail" "$(git rev-parse HEAD)") \
        expect reject 'must gain exactly one entry; it gained 0' 'an unlogged mend' '' "$base"

    # A work merged into the batch by hand has its entry below the batch's.
    low=$(git commit-tree "$(
        git checkout -q --detach "$tail"
        awk '/^## / { n++ } { part[n] = part[n] $0 "\n" }
             END { printf "%s%s%s", part[0], part[2], part[1]; for (i = 3; i <= n; i++) printf "%s", part[i] }' \
            spec/log.md > "$work/low-log"
        cp "$work/low-log" spec/log.md
        git add spec/log.md
        git write-tree
        git reset -q --hard)" -p "$first" -p second^1 -m 'land second by hand')
    raise() { # raise TREE: a repair after that merge
        raised=$(git commit-tree "$1" -p "$low" -m 'put the entry first')
        git checkout -q --detach "$raised"
        batch=$(batch_input "$first" "$low" "$raised")
    }
    git checkout -q --detach "$low"
    expect reject 'changes or reorders an entry' 'an entry below an old one outside a batch' '' "$first"
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$first" "$low") \
        expect reject 'must put the new spec/log.md entries first' 'a low entry that no repair raises' '' "$base"
    raise "$low^{tree}"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect reject 'must put the new spec/log.md entries first' 'a repair that leaves the entry low' '' "$base"
    raise "$tail^{tree}"
    WHITEFOOT_LOT_MANIFEST=$batch expect pass 'one new log entry' 'a low entry that a repair raises' '' "$base"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect pass 'is new and complete' 'readiness of a low entry that a repair raises' --require-approval "$base"
    sed 's/^Rules: X-2$/Rules: X-8/' spec/log.md > "$work/rewritten"
    cp "$work/rewritten" spec/log.md
    git add spec/log.md
    raise "$(git write-tree)"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect reject 'changes or reorders an entry' 'a repair that raises one entry and rewrites another' '' "$base"

    # Main moves before the repair without touching the log.
    quiet=$(git commit-tree 'main^{tree}' -p main -m 'main moves')
    quiet_join=$(git commit-tree "$low^{tree}" -p "$low" -p "$quiet" -m "Merge main at $quiet")
    quiet_batch() {
        input=$(batch_input "$first" "$low" "$quiet_join" "$@")
        envelope "$(printf '%s' "$input" | jq -c --arg head "$quiet" '.manifest | .works[2].head = $head')"
    }
    git checkout -q --detach "$quiet_join"
    WHITEFOOT_LOT_MANIFEST=$(quiet_batch) \
        expect reject 'must put the new spec/log.md entries first' 'main cannot clear a pending repair' '' "$base"
    fixed=$(git commit-tree "$tail^{tree}" -p "$quiet_join" -m 'raise after main')
    git checkout -q --detach "$fixed"
    WHITEFOOT_LOT_MANIFEST=$(quiet_batch "$fixed") \
        expect pass 'keeps every log entry' 'raise after an unchanged main log' '' "$base"
    WHITEFOOT_LOT_MANIFEST=$(quiet_batch "$fixed") \
        expect pass 'keeps every log entry' 'readiness after raising across main' --require-approval "$base"

    # Main moves on by an amendment of its own, and the batch takes it in.
    git checkout -q --detach main
    amend 4
    entry '2026-01-04 Third' 'Rules: X-4' 'Summary: Amended by main.'
    git add -A && git commit -qm third
    moved=$(git rev-parse HEAD)
    join() { # join TREE [SUBJECT]: the batch, a mend and the merge of main
        joining=$(git commit-tree "$1" -p "$mend" -p "$moved" -m "${2:-Merge main at $moved}")
        git checkout -q --detach "$joining"
        batch=$(batch_input "$first" "$tail" "$mend" "$joining")
        batch=$(envelope "$(printf '%s' "$batch" | jq -c --arg head "$moved" '.manifest | .works[-1].head = $head')")
    }
    git checkout -q --detach "$mend"
    git merge -q --no-commit "$moved" > "$work/merge" 2>&1 || fail "the merge of main conflicted: $(cat "$work/merge")"
    whole=$(git write-tree)
    git reset -q --hard
    join "$whole"
    WHITEFOOT_LOT_MANIFEST=$batch expect pass 'keeps every log entry' 'a merge of main that moved' '' "$base"
    WHITEFOOT_LOT_MANIFEST=$batch expect pass 'keeps every log entry' 'readiness of a merge of main' --require-approval "$base"
    join "$whole" 'Merge W3 (Item: 13): Another'
    WHITEFOOT_LOT_MANIFEST=$batch expect reject 'is merged after a repair' 'a work after a repair' '' "$base"
    join "$mend^{tree}"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect reject 'entries first and then main' "a merge of main that drops main's entry" '' "$base"
    join "$moved^{tree}"
    WHITEFOOT_LOT_MANIFEST=$batch \
        expect reject 'entries first and then main' "a merge of main that drops the batch's entries" '' "$base"

    for field in Rules Summary; do
        git checkout -q --detach "$first"
        sed "/^$field: .*first\.$/d; /^$field: X-2$/d" spec/log.md > "$work/missing-field"
        mv "$work/missing-field" spec/log.md
        git add spec/log.md && git commit -q --amend -m "first landing without $field"
        incomplete=$(git rev-parse HEAD)
        later=$(git commit-tree "$tail^{tree}" -p "$incomplete" -p second^1 -m 'land second')
        git checkout -q --detach "$later"
        WHITEFOOT_LOT_MANIFEST=$(batch_input "$incomplete" "$later") \
            expect reject "lacks a nonempty $field:" "readiness of a batch missing the first $field" --require-approval "$base"
    done

    git checkout -q --detach "$first"
    git show "$base:spec/log.md" > spec/log.md
    git add spec/log.md && git commit -q --amend -m 'first landing without an entry'
    unlogged=$(git rev-parse HEAD)
    later=$(git commit-tree "$tail^{tree}" -p "$unlogged" -p second^1 -m 'land second')
    git checkout -q --detach "$later"
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$unlogged" "$later") \
        expect reject 'must gain exactly one entry; it gained 0' 'an early landing with no entry' '' "$base"

    git checkout -q --detach "$tail"
    sed 's/^Rules: X-2$/Rules: X-8/' spec/log.md > "$work/rewritten"
    mv "$work/rewritten" spec/log.md
    git add spec/log.md && git commit -q --amend -m 'second landing rewrites the first entry'
    WHITEFOOT_LOT_MANIFEST=$(batch_input "$first" "$(git rev-parse HEAD)") \
        expect reject 'changes or reorders an entry' 'a later landing rewrites the first entry' '' "$base"

    git checkout -q main
    git reset -q --hard HEAD~1

    log_entry() { # log_entry RULES-LINE SUMMARY-LINE
        entry '2026-01-02 Amend' "$1" "$2"
    }

    branch readiness-unchanged
    expect pass 'is unchanged' 'readiness with an unchanged specification' --require-approval
    branch readiness-unlogged
    amend 2
    expect reject 'is not new' 'readiness with an amendment and no new entry' --require-approval
    branch readiness-logged
    amend 2
    log_entry 'Rules: X-1' 'Summary: Amend.'
    expect pass 'is new and complete' 'readiness with an entry that has no approval line' --require-approval
    branch readiness-empty-rules
    amend 2
    log_entry 'Rules:' 'Summary: Amend.'
    expect reject 'nonempty Rules:' 'readiness with an empty Rules: field' --require-approval
    branch readiness-no-summary
    amend 2
    log_entry 'Rules: X-1' 'Notes: none'
    expect reject 'nonempty Summary:' 'readiness with no Summary: field' --require-approval
    branch readiness-spaced
    amend 2
    log_entry 'Rules:   X-1' 'Summary:   Amend.'
    expect pass 'is new and complete' 'readiness with spaces after the field names' --require-approval
    branch readiness-appendix-unlogged
    amend_appendix
    expect reject 'is not new' 'readiness with an amendment of the appendix alone and no new entry' --require-approval
    branch readiness-blank
    amend 2
    log_entry 'Rules:   ' 'Summary: Amend.'
    expect reject 'nonempty Rules:' 'readiness with a blank Rules: field' --require-approval

    echo "spec archives self-test: $passed cases pass"
}

check_change() { # check_change MODE BASE
    if test -z "${WHITEFOOT_LOT_MANIFEST:-}"; then
        "$1" "$2"
        return
    fi
    boundaries=$(python3 -B "$HERE/lot_manifest.py" boundaries)
    track_order=false
    if test "$1" = readiness && printf '%s\n' "$boundaries" | grep -q ' [^ ]* [^ ]'; then
        track_order=true
    fi
    orders=$(mktemp -d "${TMPDIR:-/tmp}/spec-order.XXXXXX")
    trap 'rm -rf "$orders"' EXIT
    while read -r before landing main; do
        # Each check owns and removes a scratch directory.
        if test -n "$main"; then
            (joined "$before" "$landing" "$main" "$orders/log")
        else
            ("$1" "$before" "$landing" "$orders/log")
            # Readiness also needs the expected order across merges of main.
            if "$track_order"; then
                (check "$before" "$landing" "$orders/log")
            fi
        fi
    done <<EOF
$boundaries
EOF
    test ! -e "$orders/log" ||
        fail 'a repair of the batch must put the new spec/log.md entries first, the last merged on top'
}

case "${1:-}" in
    --self-test) test "$#" -eq 1 || usage; self_test ;;
    --require-approval) test "$#" -eq 2 || usage; check_change readiness "$2" ;;
    ''|-*) usage ;;
    *) test "$#" -eq 1 || usage; check_change check "$1" ;;
esac
