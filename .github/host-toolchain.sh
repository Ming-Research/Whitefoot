#!/bin/sh
# The LLVM toolchain a job's tests run with, installed while the job compiles,
# or before the job runs its tests.
#
#   sh .github/host-toolchain.sh start [MODE]            begin the install and return
#   sh .github/host-toolchain.sh wait [MODE]             wait for it, then check the toolchain
#   sh .github/host-toolchain.sh install-command [MODE]  print the install command
#   sh .github/host-toolchain.sh --self-test
#
# MODE is empty for the gate and the other jobs that compile and run programs,
# `clang` for a job that needs only the clang of the pinned major, or
# `sanitizers` for the sanitizer job.
#
# The Linux host takes the LLVM major .github/llvm-major pins from apt.llvm.org
# rather than Ubuntu's older clang, and makes it the /usr/bin/clang and ld.lld
# the compiler runs, so the gate builds with the toolchain releases are built
# with, including the dispatch parts' preserve_none convention, which LLVM 19
# added (compiler/verification). A cached build links its ThinLTO fragments
# with LLD on Linux; the macOS toolchain's own linker does ThinLTO itself, so
# `start` installs nothing there and `wait` only checks what the image holds.
#
# The `sanitizers` mode installs clang, lld, the sanitizer runtimes, and llvm,
# which provides llvm-symbolizer. No mode adds recommended packages, so lldb,
# clangd and their dependency libipt2 are not installed.
#
# The default mode installs clang and lld, and the clang mode clang alone: the
# compute bench links its programs with the default linker, so it needs no lld.
# Every mode installs its packages without recommended packages, so the
# installer's fixed list, with lldb and clangd, is never used. The packages and
# links of each mode are the one table in install_command.
#
# Compiling the compiler needs neither clang nor lld, only running its programs
# does, so the job starts the install, compiles, and the stage waits for the
# install where the tests begin (the Makefile's TOOLCHAIN_READY). The install's
# output is kept in a file and shown when `wait` returns, whatever the result.
# On Linux a `wait` with no `start` fails: the clang the image holds is not the
# one .github/llvm-major pins.
#
# Environment: HOST_TOOLCHAIN_DIR (the log and install records; default
# under RUNNER_TEMP), HOST_TOOLCHAIN_LIMIT (seconds from install start in
# sanitizers mode, or from the start of the wait in other modes; default
# 600), HOST_TOOLCHAIN_LLVM (the numeric LLVM major read when the install
# command is printed; defaults to the pin beside this script, and
# compiler-release supplies the pin from its source commit),
# and, for the self-test only, HOST_TOOLCHAIN_INSTALL and
# HOST_TOOLCHAIN_CHECK (the commands that stand in for the install and the
# check).
set -u

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
dir=${HOST_TOOLCHAIN_DIR:-${RUNNER_TEMP:-${TMPDIR:-/tmp}}/host-toolchain}
limit=${HOST_TOOLCHAIN_LIMIT:-600}
clock_program='print int(clock_gettime(CLOCK_MONOTONIC) * 1000), "\n"'

clock_millis() {
    if [ "$1" = sanitizers ]; then
        perl -MTime::HiRes=clock_gettime,CLOCK_MONOTONIC -e "$clock_program"
    else
        seconds=$(date +%s) || return 1
        printf '%s\n' "$((seconds * 1000))"
    fi
}

# The hosted Ubuntu image's sources supply dependencies. Only those sources
# and the signed apt.llvm.org entry for the pinned major are needed. APT
# refreshes and installs from that pair, keeping the runner's other indexes
# in place. Each installed tool is linked to its versioned binary.
install_chain() {
    ubuntu_sources=/etc/apt/sources.list.d/ubuntu.sources
    apt_sources=$dir/apt-sources
    apt_options="-o Dir::Etc::sourcelist=$ubuntu_sources -o 'Dir::Etc::sourceparts=$apt_sources'"
    printf '%s' "echo 'host toolchain: configuring the LLVM $1 package source' \
&& (test -s '$ubuntu_sources' || { echo 'host toolchain: missing or empty Ubuntu source list: $ubuntu_sources' >&2; exit 1; }) \
&& mkdir -p '$apt_sources' \
&& curl -fsSL -o '$dir/llvm-snapshot.gpg.key' https://apt.llvm.org/llvm-snapshot.gpg.key \
&& sudo install -m 0644 '$dir/llvm-snapshot.gpg.key' /etc/apt/trusted.gpg.d/apt.llvm.org.asc \
&& . /etc/os-release \
&& echo \"deb [signed-by=/etc/apt/trusted.gpg.d/apt.llvm.org.asc] https://apt.llvm.org/\$VERSION_CODENAME/ llvm-toolchain-\$VERSION_CODENAME-$1 main\" > '$apt_sources/apt.llvm.org.list' \
&& echo 'host toolchain: updating Ubuntu and LLVM package indexes' \
&& sudo apt-get $apt_options -o APT::Update::Error-Mode=any --no-list-cleanup update \
&& echo 'host toolchain: installing $2' \
&& sudo apt-get $apt_options install -y --no-install-recommends $2"
    for name in $3; do
        printf ' && sudo ln -sf %s /usr/bin/%s' "'/usr/bin/$name-$1'" "$name"
    done
}

# The commands that install a mode's packages and link its binaries as the
# /usr/bin ones the compiler runs. The major is read once, here.
install_command() {
    if [ -n "${HOST_TOOLCHAIN_LLVM:-}" ]; then
        version=$HOST_TOOLCHAIN_LLVM
    else
        version=$(tr -d '[:space:]' < "$here/llvm-major")
    fi
    # The major is written into the apt suite, the package names and the links,
    # so a value that is not a number is refused before any command is printed.
    case "$version" in
    ''|*[!0-9]*)
        echo "host toolchain: the LLVM major '$version' is not a number" >&2
        return 1
        ;;
    esac
    case "$1" in
    '') install_chain "$version" "clang-$version lld-$version" 'clang ld.lld' ;;
    clang) install_chain "$version" "clang-$version" clang ;;
    sanitizers)
        # The sanitizer mode also installs llvm, which provides llvm-symbolizer,
        # and the runtimes of the three sanitizers the job runs.
        install_chain "$version" "clang-$version lld-$version llvm-$version libclang-rt-$version-dev" 'clang ld.lld llvm-symbolizer'
        ;;
    esac
}

# What a job needs of the host: clang, and LLD on Linux for the default mode;
# clang alone for the clang mode. The sanitizer check also tests the
# llvm-symbolizer link this mode makes and the runtimes of the three sanitizers
# it runs; it does not assert that the job needs the symbolizer.
check_command() {
    case "$1" in
    '')
        if [ "${RUNNER_OS:-}" = Linux ]; then
            printf '%s' 'ld.lld --version && test -x /usr/bin/clang && /usr/bin/clang --version'
        else
            printf '%s' 'test -x /usr/bin/clang && /usr/bin/clang --version'
        fi
        ;;
    clang)
        printf '%s' 'test -x /usr/bin/clang && /usr/bin/clang --version'
        ;;
    sanitizers)
        printf '%s' 'ld.lld --version && test -x /usr/bin/clang && /usr/bin/clang --version && command -v llvm-symbolizer > /dev/null && runtimes=$(/usr/bin/clang -print-resource-dir)/lib/linux && test -f "$runtimes/libclang_rt.asan-x86_64.a" && test -f "$runtimes/libclang_rt.ubsan_standalone-x86_64.a" && test -f "$runtimes/libclang_rt.tsan-x86_64.a"'
        ;;
    esac
}

start() {
    [ "${RUNNER_OS:-}" = Linux ] || return 0
    install=${HOST_TOOLCHAIN_INSTALL:-$(install_command "$1")} || return 1
    mkdir -p "$dir" || return 1
    rm -f "$dir/status" "$dir/status.tmp" "$dir/started" || return 1
    : > "$dir/log" || return 1
    install_clock=
    if [ "$1" = sanitizers ]; then
        started=$(clock_millis "$1") || return 1
        printf '%s\n' "$started" > "$dir/started" || return 1
        install_clock=$clock_program
    fi
    # Publish the exit code with the completion time when the mode needs it.
    nohup sh -c '
        sh -c "$1"
        code=$?
        finished=
        if [ -n "$3" ]; then
            finished=$(perl -MTime::HiRes=clock_gettime,CLOCK_MONOTONIC -e "$3") || exit 1
        fi
        printf "%s%s\n" "$code" "${finished:+ $finished}" > "$2.tmp" && mv "$2.tmp" "$2"
    ' sh "$install" "$dir/status" "$install_clock" > "$dir/log" 2>&1 < /dev/null &
    echo "host toolchain: install started in the background"
}

wait_for_install() {
    # On Linux the log identifies a started install. On other hosts the
    # toolchain check below uses the tools already on the machine.
    if [ ! -f "$dir/log" ]; then
        if [ "${RUNNER_OS:-}" = Linux ]; then
            echo "host toolchain: the install was not started (run \`start\` first)" >&2
            return 1
        fi
        return 0
    fi
    began=$(clock_millis "$1") || return 1
    deadline_base=$began
    if [ "$1" = sanitizers ]; then
        read -r deadline_base < "$dir/started" || return 1
    fi
    deadline=$((deadline_base + limit * 1000))
    while [ ! -f "$dir/status" ]; do
        now=$(clock_millis "$1") || return 1
        if [ "$now" -ge "$deadline" ]; then
            # A sanitizer status written since the last poll carries the
            # install's completion time for the deadline check below.
            if [ "$1" = sanitizers ] && [ -f "$dir/status" ]; then
                break
            fi
            install_timed_out
            return 1
        fi
        sleep 0.2
    done
    read -r status finished < "$dir/status" || return 1
    # The sanitizer wait may begin after compilation and installation ended.
    if [ "$1" = sanitizers ] && [ "$finished" -gt "$deadline" ]; then
        install_timed_out
        return 1
    fi
    # For people reading the log; nothing parses this line.
    now=$(clock_millis "$1") || return 1
    echo "host toolchain: waited $(((now - began) / 1000)) s for the install"
    show_log
    if [ "$status" != 0 ]; then
        echo "host toolchain: the install ended with status $status" >&2
        return 1
    fi
}

install_timed_out() {
    echo "host toolchain: the install did not end in $limit s" >&2
    show_log
}

show_log() {
    echo "::group::host toolchain install log"
    cat "$dir/log"
    echo "::endgroup::"
}

wait_and_check() {
    wait_for_install "$1" || return 1
    sh -c "${HOST_TOOLCHAIN_CHECK:-$(check_command "$1")}" || {
        echo "host toolchain: the check failed" >&2
        return 1
    }
}

self_test() {
    work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-host-toolchain.XXXXXX") || return 1
    trap 'rm -rf "$work"' EXIT
    me=$here/host-toolchain.sh
    n=0
    bad=0
    # The clock and poll stand-ins only run in these timing cases. The
    # installer and waiter still coordinate through the real status file.
    mkdir -p "$work/timing" || return 1
    cat > "$work/timing/await-file" <<'EOF' || return 1
#!/bin/sh
# The bound (about 60 s of polls) ends a wait whose release or publication never
# comes, so a start that never returns cannot hang a case.
attempts=0
while [ ! -f "$1" ]; do
    attempts=$((attempts + 1))
    if [ "$attempts" -ge 6000 ] || [ ! -d "${1%/*}" ]; then
        echo "self-test: $1 was not published" >&2
        exit 1
    fi
    "$TOOLCHAIN_TEST_NATIVE_SLEEP" 0.01 || exit 1
done
EOF
    cat > "$work/timing/date" <<'EOF' || return 1
#!/bin/sh
[ "$#" = 1 ] && [ "$1" = +%s ] || exit 2
exec cat "$TOOLCHAIN_TEST_CLOCK"
EOF
    cat > "$work/timing/perl" <<'EOF' || return 1
#!/bin/sh
[ "$#" = 3 ] && [ "$1" = -MTime::HiRes=clock_gettime,CLOCK_MONOTONIC ] && [ "$2" = -e ] || exit 2
exec cat "$TOOLCHAIN_TEST_CLOCK"
EOF
    cat > "$work/timing/sleep" <<'EOF' || return 1
#!/bin/sh
case $(cat "$TOOLCHAIN_TEST_CLOCK") in
120)
    # Return with the installer pending so the waiter must poll again.
    printf '%s\n' 122 > "$TOOLCHAIN_TEST_CLOCK"
    ;;
122)
    printf '%s\n' 125 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
    : > "$HOST_TOOLCHAIN_DIR/release" || exit 1
    await-file "$HOST_TOOLCHAIN_DIR/status"
    ;;
125)
    # A missing publication ends the wait at its simulated deadline.
    printf '%s\n' 132 > "$TOOLCHAIN_TEST_CLOCK"
    ;;
*)
    # A sanitizer wait past its deadline must not poll. Let the installer
    # finish so even a waiter that ignores the deadline can return.
    : > "$HOST_TOOLCHAIN_DIR/unexpected-poll" || exit 1
    : > "$HOST_TOOLCHAIN_DIR/release" || exit 1
    await-file "$HOST_TOOLCHAIN_DIR/status"
    ;;
esac
EOF
    chmod +x "$work/timing/await-file" "$work/timing/date" "$work/timing/perl" "$work/timing/sleep" || return 1
    (
        TOOLCHAIN_TEST_NATIVE_SLEEP=$(command -v sleep) || exit 1
        TOOLCHAIN_TEST_CLOCK=$work/clock
        HOST_TOOLCHAIN_INSTALL='await-file "$HOST_TOOLCHAIN_DIR/release"'
        HOST_TOOLCHAIN_CHECK=true
        RUNNER_OS=Linux
        PATH=$work/timing:$PATH
        export TOOLCHAIN_TEST_NATIVE_SLEEP TOOLCHAIN_TEST_CLOCK HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL
        export HOST_TOOLCHAIN_CHECK HOST_TOOLCHAIN_LIMIT RUNNER_OS PATH

        # Start returns while the installer is held. The next wait begins
        # after a budget from install start would already have expired.
        HOST_TOOLCHAIN_DIR=$work/default
        HOST_TOOLCHAIN_LIMIT=12
        printf '%s\n' 100 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" start > "$work/out" 2>&1 || { cat "$work/out" >&2; exit 1; }
        [ ! -f "$HOST_TOOLCHAIN_DIR/status" ] || { echo 'self-test: start waited for the install' >&2; exit 1; }
        printf '%s\n' 120 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" wait > "$work/out" 2>&1 || {
            echo 'self-test: the background wait failed' >&2
            cat "$work/out" >&2
            exit 1
        }
        [ -f "$HOST_TOOLCHAIN_DIR/status" ] || { echo 'self-test: wait returned before the install ended' >&2; exit 1; }
        grep -qx 'host toolchain: waited 5 s for the install' "$work/out" || {
            echo 'self-test: the wait did not report five clock seconds' >&2
            cat "$work/out" >&2
            exit 1
        }
        printf '%s\n' 140 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" wait > "$work/out" 2>&1 || {
            echo 'self-test: a delayed default wait rejected a successful install' >&2
            cat "$work/out" >&2
            exit 1
        }

        # The sanitizer deadline is measured from install start. Check a
        # pending install and then its completed status past that deadline.
        HOST_TOOLCHAIN_DIR=$work/late-sanitizer
        HOST_TOOLCHAIN_LIMIT=1
        printf '%s\n' 1000 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" start sanitizers > "$work/out" 2>&1 || { cat "$work/out" >&2; exit 1; }
        printf '%s\n' 2001 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        expect_sanitizer_timeout() {
            wait_code=0
            sh "$me" wait sanitizers > "$work/out" 2>&1 || wait_code=$?
            if [ -f "$HOST_TOOLCHAIN_DIR/unexpected-poll" ]; then
                echo "self-test: the $1 sanitizer wait polled past its deadline" >&2
                cat "$work/out" >&2
                return 1
            fi
            if [ "$wait_code" -eq 0 ] || ! grep -qx 'host toolchain: the install did not end in 1 s' "$work/out"; then
                echo "self-test: the $1 sanitizer install did not time out" >&2
                cat "$work/out" >&2
                return 1
            fi
        }
        expect_sanitizer_timeout pending || exit 1
        if [ -f "$HOST_TOOLCHAIN_DIR/status" ]; then
            echo 'self-test: the sanitizer installer finished before release' >&2
            cat "$HOST_TOOLCHAIN_DIR/status" "$HOST_TOOLCHAIN_DIR/log" >&2
            exit 1
        fi
        : > "$HOST_TOOLCHAIN_DIR/release" || exit 1
        await-file "$HOST_TOOLCHAIN_DIR/status" || exit 1
        if ! grep -qx '0 2001' "$HOST_TOOLCHAIN_DIR/status"; then
            echo 'self-test: the released sanitizer installer failed to publish a successful late completion' >&2
            cat "$HOST_TOOLCHAIN_DIR/status" "$HOST_TOOLCHAIN_DIR/log" >&2
            exit 1
        fi
        expect_sanitizer_timeout late || exit 1

        # Completion at the deadline is timely even when the caller is late.
        HOST_TOOLCHAIN_DIR=$work/timely-sanitizer
        printf '%s\n' 1000 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" start sanitizers > "$work/out" 2>&1 || { cat "$work/out" >&2; exit 1; }
        printf '%s\n' 2000 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        : > "$HOST_TOOLCHAIN_DIR/release" || exit 1
        await-file "$HOST_TOOLCHAIN_DIR/status" || exit 1
        printf '%s\n' 5000 > "$TOOLCHAIN_TEST_CLOCK" || exit 1
        sh "$me" wait sanitizers > "$work/out" 2>&1 || {
            echo 'self-test: a delayed sanitizer wait rejected an on-time install' >&2
            cat "$work/out" >&2
            exit 1
        }

        # A release that appears only after 600 polls is late, not broken,
        # so the wait for it must still succeed.
        mkdir -p "$work/late" || exit 1
        late_polls=0
        late_sleep() {
            late_polls=$((late_polls + 1))
            [ "$late_polls" -lt 600 ] || : > "$work/late/release"
        }
        late_code=0
        (
            set -- "$work/late/release"
            TOOLCHAIN_TEST_NATIVE_SLEEP=late_sleep
            export TOOLCHAIN_TEST_NATIVE_SLEEP
            . "$work/timing/await-file"
        ) || late_code=$?
        [ "$late_code" -eq 0 ] || {
            echo 'self-test: a release published after 600 polls was not waited for' >&2
            exit 1
        }

        # A release that never comes ends the wait at the bound, after 5999
        # polls, with the 'not published' message. The stand-in stops a wait
        # that polls past the bound with another status, so a missing bound
        # fails this case instead of hanging it. The poll count is written
        # once, when the subshell exits, not on each poll.
        mkdir -p "$work/never" || exit 1
        never_code=0
        (
            never_polls=0
            trap 'printf "%s\n" "$never_polls" > "$work/never.polls"' EXIT
            never_sleep() {
                never_polls=$((never_polls + 1))
                if [ "$never_polls" -gt 6000 ]; then
                    echo 'self-test: the wait polled past its bound' >&2
                    exit 3
                fi
            }
            set -- "$work/never/release"
            TOOLCHAIN_TEST_NATIVE_SLEEP=never_sleep
            export TOOLCHAIN_TEST_NATIVE_SLEEP
            . "$work/timing/await-file"
        ) 2> "$work/never.err" || never_code=$?
        [ "$never_code" -eq 1 ] || {
            echo "self-test: a release that never came ended with status $never_code, not 1" >&2
            cat "$work/never.err" >&2
            exit 1
        }
        grep -qF "$work/never/release was not published" "$work/never.err" || {
            echo 'self-test: a release that never came did not say it was not published' >&2
            cat "$work/never.err" >&2
            exit 1
        }
        [ "$(cat "$work/never.polls")" = 5999 ] || {
            echo "self-test: a release that never came was polled $(cat "$work/never.polls") times, not 5999" >&2
            exit 1
        }
    ) || return 1
    # run_case NAME EXPECT RUNNER_OS INSTALL CHECK LIMIT [MODE] starts then waits.
    # EXPECT is ok or fail, and the output is in $work/out.
    run_case() {
        n=$((n + 1))
        rm -rf "$work/d$n"
        HOST_TOOLCHAIN_DIR=$work/d$n
        HOST_TOOLCHAIN_INSTALL=$4
        HOST_TOOLCHAIN_CHECK=$5
        HOST_TOOLCHAIN_LIMIT=$6
        RUNNER_OS=$3
        export HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL HOST_TOOLCHAIN_CHECK HOST_TOOLCHAIN_LIMIT RUNNER_OS
        sh "$me" start "${7:-}" > "$work/out" 2>&1 || { echo "self-test: $1: start failed" >&2; return 1; }
        sh "$me" wait "${7:-}" >> "$work/out" 2>&1
        code=$?
        if { [ "$2" = ok ] && [ "$code" != 0 ]; } || { [ "$2" = fail ] && [ "$code" = 0 ]; }; then
            echo "self-test: $1: wanted $2, wait returned $code" >&2
            cat "$work/out" >&2
            return 1
        fi
    }
    # The install is waited for and its output is shown.
    run_case 'a finished install passes' ok Linux 'echo installed-marker' true 60 sanitizers || return 1
    grep -q installed-marker "$work/out" || { echo 'self-test: the install output is not shown' >&2; return 1; }
    # The wait says how long it waited.
    grep -q 'host toolchain: waited [0-9][0-9]* s' "$work/out" || { echo 'self-test: the wait does not say how long it waited' >&2; return 1; }
    # An install that fails fails the wait, whatever the check says.
    run_case 'a failed install fails' fail Linux 'echo broken; exit 3' true 60 || return 1
    grep -q 'status 3' "$work/out" || { echo 'self-test: the failed install is not named' >&2; return 1; }
    grep -qx broken "$work/out" || { echo 'self-test: the failed install output is not shown' >&2; bad=1; }
    # A finished install with a toolchain that fails the check fails.
    run_case 'a failed check fails' fail Linux 'true' false 60 || return 1
    grep -qx 'host toolchain: the check failed' "$work/out" || { echo 'self-test: the failed check is not named' >&2; return 1; }
    # Where nothing is installed the check alone decides.
    run_case 'macOS installs nothing and checks' ok macOS 'exit 9' true 5 || return 1
    [ ! -e "$work/d$n/log" ] || { echo 'self-test: macOS started an install' >&2; return 1; }
    run_case 'macOS checks too' fail macOS 'exit 9' false 5 || return 1
    # `wait` without a `start`: on Linux it fails whatever the image holds, on
    # macOS, where nothing is installed, the check alone decides.
    HOST_TOOLCHAIN_DIR=$work/never-started
    HOST_TOOLCHAIN_INSTALL='exit 9'
    HOST_TOOLCHAIN_CHECK=true
    HOST_TOOLCHAIN_LIMIT=5
    RUNNER_OS=Linux
    export HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL HOST_TOOLCHAIN_CHECK HOST_TOOLCHAIN_LIMIT RUNNER_OS
    if sh "$me" wait > "$work/out" 2>&1; then
        echo 'self-test: a Linux wait without a start passed' >&2
        return 1
    fi
    grep -q 'not started' "$work/out" || { echo 'self-test: the missing start is not named' >&2; return 1; }
    RUNNER_OS=macOS
    export RUNNER_OS
    sh "$me" wait > "$work/out" 2>&1 || { echo 'self-test: a macOS wait without a start failed' >&2; cat "$work/out" >&2; return 1; }
    # The sanitizer mode's install is a valid command that names the packages
    # its job runs, and none of lldb, clangd or the libipt2 chain they bring.
    # The assertions below name every failing part, so one run shows each part
    # that is broken; a command that is not printed at all stops the self-test.
    # Each mode's install command names exactly the packages and the links its
    # mode needs, with no recommended packages, and none of lldb, clangd,
    # libipt2 or the full installer, which installs them from a fixed list. The
    # major is given by the environment, so the names are fixed here.
    expect_install() {
        # The gate's mode is the empty string; name it in the messages.
        mode_name=${1:-default}
        apt_sources=$work/install/apt-sources
        cmd=$(HOST_TOOLCHAIN_DIR=$work/install HOST_TOOLCHAIN_LLVM=22 sh "$me" install-command "$1") || { echo "self-test: the $mode_name install command is not printed" >&2; bad=1; return 0; }
        sh -n -c "$cmd" || { echo "self-test: the $mode_name install command is not valid shell" >&2; bad=1; }
        for word in lldb clangd liblldb libipt2 llvm.sh; do
            case "$cmd" in
            *"$word"*) echo "self-test: the $mode_name install command names $word" >&2; bad=1 ;;
            esac
        done
        flat=$(printf '%s\n' "$cmd" | tr -d '\\' | tr '\n' ' ')
        apt_commands=$(printf '%s\n' "$flat" | grep -o 'sudo apt-get [^&]*')
        for action in update install; do
            apt_command=$(printf '%s\n' "$apt_commands" | grep -E "[[:space:]]$action([[:space:]]|$)")
            case "$apt_command" in
            *'Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources'*"Dir::Etc::sourceparts=$apt_sources"*) ;;
            *) echo "self-test: the $mode_name apt $action does not select just Ubuntu and the toolchain source directory" >&2; bad=1 ;;
            esac
            if [ "$action" = update ]; then
                case "$apt_command" in
                *'APT::Update::Error-Mode=any'*) ;;
                *) echo "self-test: the $mode_name apt update can pass when a selected source fails" >&2; bad=1 ;;
                esac
            fi
        done
        source_write=$(printf '%s\n' "$flat" | tr '&' '\n' | grep -F " > '$apt_sources/apt.llvm.org.list'")
        if [ -z "$source_write" ]; then
            echo "self-test: the $mode_name install does not write the LLVM source to the selected directory" >&2
            bad=1
        else
            case "$source_write" in
            *'echo "deb [signed-by=/etc/apt/trusted.gpg.d/apt.llvm.org.asc] '*) ;;
            *) echo "self-test: the $mode_name LLVM source does not bind the pinned signing key" >&2; bad=1 ;;
            esac
            case "$source_write" in
            *'https://apt.llvm.org/$VERSION_CODENAME/ llvm-toolchain-$VERSION_CODENAME-22 main"'*) ;;
            *) echo "self-test: the $mode_name LLVM source does not name the pinned apt.llvm.org suite" >&2; bad=1 ;;
            esac
        fi
        packages=$(printf '%s\n' "$flat" | sed -n 's/.*--no-install-recommends \([^&]*\)&&.*/\1/p' | sed 's/ *$//')
        links=$(printf '%s\n' "$flat" | grep -o "ln -sf '/usr/bin/[^']*' /usr/bin/[^ ]*" | sed 's#.* /usr/bin/##' | tr '\n' ' ' | sed 's/ *$//')
        [ "$packages" = "$2" ] || { echo "self-test: the $mode_name install names packages '$packages', not '$2'" >&2; bad=1; }
        [ "$links" = "$3" ] || { echo "self-test: the $mode_name install links '$links', not '$3'" >&2; bad=1; }
    }
    expect_install '' 'clang-22 lld-22' 'clang ld.lld'
    expect_install clang 'clang-22' 'clang'
    expect_install sanitizers 'clang-22 lld-22 llvm-22 libclang-rt-22-dev' 'clang ld.lld llvm-symbolizer'
    # The major comes from the environment when it is set.
    override=$(HOST_TOOLCHAIN_LLVM=23 sh "$me" install-command) || { echo 'self-test: the install command with an override is not printed' >&2; bad=1; }
    case "$override" in
    *clang-23*) ;;
    *) echo 'self-test: HOST_TOOLCHAIN_LLVM does not set the major of the install' >&2; bad=1 ;;
    esac
    # A major that is not a number fails the install command and prints none.
    bad_major=$(HOST_TOOLCHAIN_LLVM=22x sh "$me" install-command 2>/dev/null) && { echo 'self-test: a non-numeric LLVM major printed an install command' >&2; bad=1; }
    [ -z "$bad_major" ] || { echo 'self-test: a non-numeric LLVM major printed output' >&2; bad=1; }
    # The sanitizer check passes with its parts present and fails when one is
    # missing. The check text names the host's clang, so these cases run it with
    # /usr/bin/clang replaced by a stand-in in a directory of their own, with PATH
    # holding only that directory. Each failing case removes one part.
    stand=$work/stand
    mkdir -p "$stand/bin" "$stand/res/lib/linux" || return 1
    printf '#!/bin/sh\ncase "$1" in -print-resource-dir) echo %s ;; *) echo clang stand-in ;; esac\n' "$stand/res" > "$stand/bin/clang"
    printf '#!/bin/sh\necho ld.lld stand-in\n' > "$stand/bin/ld.lld"
    printf '#!/bin/sh\necho llvm-symbolizer stand-in\n' > "$stand/bin/llvm-symbolizer"
    chmod +x "$stand/bin/clang" "$stand/bin/ld.lld" "$stand/bin/llvm-symbolizer" || return 1
    for lib in asan ubsan_standalone tsan; do : > "$stand/res/lib/linux/libclang_rt.$lib-x86_64.a"; done
    sanitizer_check=$(check_command sanitizers | sed "s#/usr/bin/clang#$stand/bin/clang#g")
    check_stand() { PATH=$stand/bin /bin/sh -c "$sanitizer_check" > "$work/check-out" 2>&1; }
    check_stand || { echo 'self-test: the sanitizer check fails with every part present' >&2; cat "$work/check-out" >&2; bad=1; }
    mv "$stand/bin/llvm-symbolizer" "$work/held" || return 1
    check_stand && { echo 'self-test: the sanitizer check passes without llvm-symbolizer' >&2; bad=1; }
    mv "$work/held" "$stand/bin/llvm-symbolizer" || return 1
    for lib in asan ubsan_standalone tsan; do
        mv "$stand/res/lib/linux/libclang_rt.$lib-x86_64.a" "$work/held" || return 1
        check_stand && { echo "self-test: the sanitizer check passes without the $lib runtime" >&2; bad=1; }
        mv "$work/held" "$stand/res/lib/linux/libclang_rt.$lib-x86_64.a" || return 1
    done
    [ "$bad" = 0 ] || return 1
    echo "host-toolchain self-test: ok"
}

mode=${2:-}
case "$mode" in
'' | clang | sanitizers) ;;
*) echo "host toolchain: no mode \`$mode\` (the modes are none, clang and sanitizers)" >&2; exit 2 ;;
esac
case "${1:-}" in
start) start "$mode" ;;
wait) wait_and_check "$mode" ;;
install-command) install_command "$mode" ;;
--self-test) self_test ;;
*) echo "usage: host-toolchain.sh start [MODE] | wait [MODE] | install-command [MODE] | --self-test" >&2; exit 2 ;;
esac
