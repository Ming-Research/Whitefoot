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
    # The bound stops a broken installer from hanging the self-test.
    await_status() {
        attempts=0
        while [ ! -f "$1/status" ]; do
            attempts=$((attempts + 1))
            if [ "$attempts" -ge 500 ]; then
                echo "self-test: the install did not publish its status in $1" >&2
                cat "$1/log" >&2
                return 1
            fi
            sleep 0.01
        done
    }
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
    run_case 'a finished install passes' ok Linux 'echo installed-marker' true 2 sanitizers || return 1
    early_install=$HOST_TOOLCHAIN_DIR
    grep -q installed-marker "$work/out" || { echo 'self-test: the install output is not shown' >&2; return 1; }
    # The wait says how long it waited.
    grep -q 'host toolchain: waited [0-9][0-9]* s' "$work/out" || { echo 'self-test: the wait does not say how long it waited' >&2; return 1; }
    # An install that fails fails the wait, whatever the check says.
    run_case 'a failed install fails' fail Linux 'echo broken; exit 3' true 5 || return 1
    grep -q 'status 3' "$work/out" || { echo 'self-test: the failed install is not named' >&2; return 1; }
    grep -qx broken "$work/out" || { echo 'self-test: the failed install output is not shown' >&2; bad=1; }
    # An install that outlasts the limit fails the wait.
    run_case 'a slow install fails' fail Linux 'sleep 3' true 1 sanitizers || return 1
    late_install=$HOST_TOOLCHAIN_DIR
    grep -q 'did not end' "$work/out" || { echo 'self-test: the timeout is not named' >&2; return 1; }
    # A finished install with a toolchain that fails the check fails.
    run_case 'a failed check fails' fail Linux 'true' false 5 || return 1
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
    # `start` returns while the install still runs, and the wait then outlasts it.
    HOST_TOOLCHAIN_DIR=$work/background
    HOST_TOOLCHAIN_INSTALL='sleep 1'
    HOST_TOOLCHAIN_CHECK=true
    HOST_TOOLCHAIN_LIMIT=5
    RUNNER_OS=Linux
    export HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL HOST_TOOLCHAIN_CHECK HOST_TOOLCHAIN_LIMIT RUNNER_OS
    sh "$me" start > /dev/null 2>&1 || { echo 'self-test: the background start failed' >&2; return 1; }
    [ ! -f "$work/background/status" ] || { echo 'self-test: start waited for the install' >&2; return 1; }
    sh "$me" wait > /dev/null 2>&1 || { echo 'self-test: the background wait failed' >&2; return 1; }
    [ -f "$work/background/status" ] || { echo 'self-test: wait returned before the install ended' >&2; return 1; }
    # The printed wait is read from the clock: it agrees with an outside clock
    # read around the same wait. Each reading is whole seconds, so each of the
    # two differences can be a second off: the bound is two seconds. The polls
    # of this wait run through a sleep that costs 0.3 s more than it is asked
    # for, as the shell's own work does on a busy machine, so a count of polls
    # falls far short of the clock and this case fails it on any host.
    real_sleep=$(command -v sleep) || return 1
    mkdir -p "$work/slow-poll" || return 1
    printf '#!/bin/sh\n%s "$1"\n%s 0.3\n' "$real_sleep" "$real_sleep" > "$work/slow-poll/sleep" || return 1
    chmod +x "$work/slow-poll/sleep" || return 1
    HOST_TOOLCHAIN_DIR=$work/clock
    HOST_TOOLCHAIN_INSTALL='sleep 4'
    HOST_TOOLCHAIN_CHECK=true
    HOST_TOOLCHAIN_LIMIT=12
    RUNNER_OS=Linux
    export HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL HOST_TOOLCHAIN_CHECK HOST_TOOLCHAIN_LIMIT RUNNER_OS
    sh "$me" start > /dev/null 2>&1 || { echo 'self-test: the clock case failed to start' >&2; return 1; }
    t0=$(date +%s)
    PATH=$work/slow-poll:$PATH sh "$me" wait > "$work/clock-out" 2>&1 || { echo 'self-test: the clock case wait failed' >&2; cat "$work/clock-out" >&2; return 1; }
    t1=$(date +%s)
    printed=$(sed -n 's/^host toolchain: waited \([0-9][0-9]*\) s for the install$/\1/p' "$work/clock-out")
    [ -n "$printed" ] || { echo 'self-test: the wait prints no waited time' >&2; return 1; }
    outside=$((t1 - t0))
    if [ "$printed" -gt $((outside + 2)) ] || [ "$printed" -lt $((outside - 2)) ]; then
        echo "self-test: the wait says $printed s, an outside clock says $outside s" >&2
        return 1
    fi
    # A delayed sanitizer wait distinguishes timely and late completions.
    HOST_TOOLCHAIN_DIR=$early_install HOST_TOOLCHAIN_LIMIT=2 sh "$me" wait sanitizers > "$work/out" 2>&1 || {
        echo 'self-test: a delayed wait rejected an on-time install' >&2
        cat "$work/out" >&2
        return 1
    }
    [ -f "$late_install/status" ] || { echo 'self-test: the late install has not finished' >&2; return 1; }
    if HOST_TOOLCHAIN_DIR=$late_install HOST_TOOLCHAIN_LIMIT=1 sh "$me" wait sanitizers > "$work/out" 2>&1 ||
        ! grep -q 'the install did not end in 1 s' "$work/out"; then
        echo 'self-test: a delayed wait did not reject a completed late install as a timeout' >&2
        cat "$work/out" >&2
        return 1
    fi
    # Gate and fast give the waiter its own timeout, even after a long build.
    mkdir -p "$work/default-clock" || return 1
    cat > "$work/default-clock/date" <<'EOF' || return 1
#!/bin/sh
[ "$1" = +%s ] || exit 2
exec cat "$TOOLCHAIN_TEST_SECONDS"
EOF
    chmod +x "$work/default-clock/date" || return 1
    (
        HOST_TOOLCHAIN_DIR=$work/late-default
        HOST_TOOLCHAIN_INSTALL=true
        HOST_TOOLCHAIN_LIMIT=1
        TOOLCHAIN_TEST_SECONDS=$work/default-seconds
        PATH=$work/default-clock:$PATH
        export HOST_TOOLCHAIN_DIR HOST_TOOLCHAIN_INSTALL HOST_TOOLCHAIN_LIMIT TOOLCHAIN_TEST_SECONDS PATH
        printf '%s\n' 100 > "$TOOLCHAIN_TEST_SECONDS" || exit 1
        sh "$me" start || exit 1
        await_status "$HOST_TOOLCHAIN_DIR" || exit 1
        printf '%s\n' 103 > "$TOOLCHAIN_TEST_SECONDS" || exit 1
        sh "$me" wait
    ) > "$work/out" 2>&1 || {
        echo 'self-test: a delayed default wait rejected a successful install' >&2
        cat "$work/out" >&2
        return 1
    }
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
