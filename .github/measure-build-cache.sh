# Build cache of the measurement scripts (`measure/<name>`), sourced by them.
#
# Whom it serves: the measurements that time what a compiler built from some
# commit produces. The measure workflow runs a slice in three fresh checkouts and
# keeps nothing from one slice to the next, and a cold build of the compiler is
# the largest cost of a slice, so a script builds a compiler through
# `measure_tree`, which keeps each build under the machine's own cache directory
# and builds a commit once. Callers that use the shared cache hold the host
# reservation for the phase, before reading or writing entries. The workflow
# acquires it outside this helper, also for measurements on older revisions.
#
#   . .github/measure-build-cache.sh
#   tree=$(measure_tree COMMIT [OVERLAY_COMMIT OVERLAY_PATH])
#
# `measure_tree` prints the root of a source tree of COMMIT, built in place (its
# compiler is `$tree/compiler/target/gate/whitefootc`), and builds it first when
# the cache has none. With an overlay, the tree's OVERLAY_PATH is the one of
# OVERLAY_COMMIT, so that a commit's compiler is built over another commit's
# library. The tree is built where it stays: the compiler holds the path of the
# library it was built beside (`CARGO_MANIFEST_DIR` in `compiler/src/library.rs`),
# so a tree moved after its build would read another library. An entry is
# usable only once its `done` file exists, which is written after the build ends:
# a build that was stopped leaves an entry without it, which the next call takes
# away and builds again. Each call that finds an entry writes its `done` file
# again, so that the entries kept are the ones used last and the trees a slice
# used in its prepare phases are still there when it times.
#
# The key of an entry holds everything its build reads that is not in the tree:
# the commit, the overlay's tree id, the pinned LLVM major, the Rust toolchain,
# the host's clang and the machine's architecture. Two calls with the same key
# get the same tree; one input more or less is another entry.
#
# Inputs, all optional:
#   MEASURE_REPO          the git repository the commits are in (default: the
#                         current directory's)
#   MEASURE_CACHE_ROOT    where the entries are kept (default
#                         $HOME/.cache/whitefoot-measure)
#   MEASURE_CACHE_KEEP    how many entries stay after a build (default 6, the
#                         newest by the time they were built)
#   MEASURE_CLANG        the clang whose version is in the key (default
#                         /usr/bin/clang)
#   MEASURE_BUILD_COMMAND the command that builds the tree, run in its root
#                         (default: fetch the locked crates, then `make -C
#                         compiler build`); the tests of this file name another
#
# Every message goes to standard error; standard output holds only what a
# function returns.

measure_cache_root() {
    printf '%s\n' "${MEASURE_CACHE_ROOT:-$HOME/.cache/whitefoot-measure}"
}

# Resolve Rust as the exported compiler tree will, without exporting the
# entire source tree on a cache hit.
measure_rust_version() (
    local repo=$1 commit=$2 overlay_commit=$3 overlay_path=$4
    local root probe path revision
    root=$(measure_cache_root)
    mkdir -p "$root" || exit 1
    probe=$(mktemp -d "$root/.rust-toolchain.XXXXXX") || exit 1
    trap 'rm -rf "$probe"' EXIT
    mkdir "$probe/compiler" || exit 1
    for path in rust-toolchain rust-toolchain.toml compiler/rust-toolchain compiler/rust-toolchain.toml; do
        revision=$commit
        if [ -n "$overlay_commit" ]; then
            case "$path" in "$overlay_path"|"$overlay_path"/*) revision=$overlay_commit ;; esac
        fi
        if git -C "$repo" cat-file -e "$revision:$path" 2>/dev/null; then
            git -C "$repo" show "$revision:$path" > "$probe/$path" || exit 1
        fi
    done
    cd "$probe/compiler" || exit 1
    rustc -vV
)

# measure_tree_key COMMIT [OVERLAY_COMMIT OVERLAY_PATH]: the key of the entry.
measure_tree_key() {
    local commit=$1 overlay_commit=${2:-} overlay_path=${3:-}
    local repo=${MEASURE_REPO:-.} full overlay='' llvm toolchain clang
    full=$(git -C "$repo" rev-parse --verify --quiet "$commit^{commit}") || {
        echo "measure-build-cache: $commit is no commit of $repo" >&2
        return 1
    }
    if [ -n "$overlay_commit" ]; then
        overlay=$(git -C "$repo" rev-parse --verify --quiet "$overlay_commit:$overlay_path") || {
            echo "measure-build-cache: $overlay_commit has no $overlay_path" >&2
            return 1
        }
    fi
    llvm=$(git -C "$repo" show "$full:.github/llvm-major" 2>/dev/null || echo none)
    toolchain=$(measure_rust_version "$repo" "$full" "$overlay_commit" "$overlay_path") || return 1
    clang=$("${MEASURE_CLANG:-/usr/bin/clang}" --version 2>/dev/null | head -n 1 || echo none)
    printf 'commit=%s\noverlay=%s:%s\nllvm=%s\ntoolchain=%s\nclang=%s\narch=%s\n' \
        "$full" "$overlay_path" "$overlay" "$llvm" "$toolchain" "$clang" "$(uname -m)" |
        measure_hash | awk -v commit="$full" '{print substr(commit, 1, 12) "-" substr($1, 1, 16)}'
}

# measure_tree COMMIT [OVERLAY_COMMIT OVERLAY_PATH]: the built tree's root.
measure_tree() {
    local commit=$1 overlay_commit=${2:-} overlay_path=${3:-}
    local repo=${MEASURE_REPO:-.} root key entry tree start
    root=$(measure_cache_root)
    key=$(measure_tree_key "$@") || return 1
    entry=$root/$key
    tree=$entry/tree
    if [ -f "$entry/done" ]; then
        echo "measure-build-cache: $key is built already" >&2
        # The newest by use, so that the trees one slice uses outlast a later
        # build's trim.
        touch "$entry/done"
        printf '%s\n' "$tree"
        return 0
    fi
    # An entry without `done` is a build that did not end.
    rm -rf "$entry"
    mkdir -p "$tree"
    # Each step is checked by hand: a caller may run this where `set -e` is off.
    (git -C "$repo" archive "$commit" | tar -x -C "$tree") || {
        echo "measure-build-cache: could not export $commit" >&2
        return 1
    }
    if [ -n "$overlay_commit" ]; then
        rm -rf "${tree:?}/$overlay_path"
        (git -C "$repo" archive "$overlay_commit" "$overlay_path" | tar -x -C "$tree") || {
            echo "measure-build-cache: could not export $overlay_path of $overlay_commit" >&2
            return 1
        }
    fi
    echo "measure-build-cache: building $key (commit $commit${overlay_commit:+, $overlay_path of $overlay_commit})" >&2
    start=$(date +%s)
    if [ -n "${MEASURE_BUILD_COMMAND:-}" ]; then
        (cd "$tree" && bash -c "$MEASURE_BUILD_COMMAND") >&2 || {
            echo "measure-build-cache: the build of $key failed" >&2
            return 1
        }
    else
        (cd "$tree/compiler" && cargo fetch --locked && make build) >&2 || {
            echo "measure-build-cache: the build of $key failed" >&2
            return 1
        }
    fi
    echo "measure-build-cache: built $key in $(($(date +%s) - start)) s" >&2
    : > "$entry/done"
    measure_cache_trim "$root" "${MEASURE_CACHE_KEEP:-6}"
    printf '%s\n' "$tree"
}

# measure_cache_trim ROOT KEEP: removes the entries beyond the KEEP newest.
measure_cache_trim() {
    local root=$1 keep=$2 entry count=0
    # Newest first by the time `done` was written; an entry without it is gone.
    for entry in $(ls -1t "$root"/*/done 2> /dev/null); do
        count=$((count + 1))
        if [ "$count" -gt "$keep" ]; then
            rm -rf "$(dirname "$entry")"
        fi
    done
}

# measure_hash: the sha256 of standard input.
measure_hash() {
    if command -v sha256sum > /dev/null; then
        sha256sum | awk '{print $1}'
    else
        shasum -a 256 | awk '{print $1}'
    fi
}

# measure_image_digest FILE: the sha256 of a built image, which the script logs
# beside the commit it was built from, so a run shows which compiler each side
# used.
measure_image_digest() {
    measure_hash < "$1"
}

# measure_log_compiler SIDE TREE: one line a run's log shows, from which a
# reader checks that the sides built the compilers they should have.
measure_log_compiler() {
    local side=$1 tree=$2 compiler
    compiler=$tree/compiler/target/gate/whitefootc
    if [ -x "$compiler" ]; then
        echo "measure-compiler side=$side tree=$tree image=$(measure_image_digest "$compiler")"
    else
        echo "measure-compiler side=$side tree=$tree image=none"
    fi
}
