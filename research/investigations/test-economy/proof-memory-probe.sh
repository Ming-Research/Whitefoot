#!/usr/bin/env bash
# The instrument of research/investigations/test-economy/proof-memory.md.
#
# A commit of the measurement puts this file in place of
# .github/proof-check.sh and writes its mode to .github/proof-memory-mode; the
# fast workflow's check `proof` then runs it from the root of the checkout as
# `proof-check.sh LOGDIR` on a hosted runner:
#
#   normal       delete the restored Lake directory, then run the six stages of
#                the proof check, each in a cgroup of its own
#   probe        `lake build` in a cgroup, then `lake build
#                Fixtures.ArrivalOrderProbe` again with RLIMIT_DATA 4 GiB
#   lean-memory  `lake build` in a cgroup (the commit's lakefile gives Lean its
#                own memory limit)
#   hog MIB RESERVE SWAP
#                one process that reads MIB MiB from /dev/urandom at 512 MiB/s
#                and keeps it for 30 s; RESERVE `none` runs it in no cgroup,
#                otherwise in one with memory.max MemTotal - RESERVE MiB and
#                memory.swap.max SWAP (`0` or `max`)
#
# Every cgroup of the other modes is a child of the cgroup root with
# memory.max MemTotal - 2 GiB and memory.swap.max 0. A sampler reads every process's peak RSS (VmHWM)
# each 0.1 s, keyed by the .lean file a `lean` process compiles or else by
# the process name. The script writes its report as check annotations
# (notices titled pm-1, pm-2, ...), which the job's public check-run page
# lists, prints it last and exits 1, so that the engine shows its end.
set -u
logs=${1:?usage: proof-memory-probe.sh LOGDIR}
mkdir -p "$logs"
mode=$(cat .github/proof-memory-mode)
read -r mode_name hog_mib hog_reserve hog_swap <<< "$mode"
report=$logs/report
: > "$report"
say() { printf '%s\n' "$*" | tee -a "$report"; }
mib() { awk -v b="$1" 'BEGIN { printf "%d", b / 1048576 }'; }
now_ms() { date +%s%3N; }

total_kb=$(awk '/^MemTotal:/ { print $2 }' /proc/meminfo)
limit=$(( total_kb * 1024 - 2 * 1024 * 1024 * 1024 ))
swap_max=0
use_cgroup=yes
if [ "$mode_name" = hog ]; then
    swap_max=$hog_swap
    if [ "$hog_reserve" = none ]; then
        use_cgroup=no
    else
        limit=$(( total_kb * 1024 - hog_reserve * 1024 * 1024 ))
    fi
fi
say "mode $mode; $(grep -m 1 'model name' /proc/cpuinfo | sed 's/.*: //'); nproc $(nproc); kernel $(uname -r)"
say "meminfo: $(awk '/^(MemTotal|MemAvailable|SwapTotal|SwapFree):/ { printf "%s %d MiB; ", $1, $2 / 1024 }' /proc/meminfo)"
say "swaps: $(tail -n +2 /proc/swaps | awk '{ printf "%s %s KiB; ", $1, $3 }')"
if [ "$mode_name" != hog ]; then
say "cgroup fs $(stat -fc %T /sys/fs/cgroup); own $(cat /proc/self/cgroup); root subtree: $(cat /sys/fs/cgroup/cgroup.subtree_control 2>&1)"
say "sudo: $(sudo -n true 2>&1 && echo yes); ulimit -d $(ulimit -d), -v $(ulimit -v); $(lake --version 2>&1 | head -n 1)"
say "systemd-oomd: $(systemctl is-active systemd-oomd 2>&1); root slice: $(systemctl show -p ManagedOOMSwap -p ManagedOOMMemoryPressure -- -.slice 2>&1 | tr '\n' ' ')"
fi
[ "$mode_name" = hog ] || for unit in $(systemctl list-units --type=service --no-legend 2>/dev/null | awk '{ print $1 }' | grep -i -E 'runner|actions|hosted|provision|oom|walinux'); do
    say "unit $unit: $(systemctl show -p ControlGroup -p MemoryMax -p ManagedOOMSwap -p ManagedOOMMemoryPressure -p OOMScoreAdjust -- "$unit" 2>&1 | tr '\n' ' ')"
done
if [ "$use_cgroup" = yes ]; then
    say "limit of each phase: $(mib "$limit") MiB, memory.swap.max $swap_max"
else
    say "no cgroup: the phase runs with no limit"
fi

cat > "$logs/sampler.pl" <<'PERL'
use strict;
use warnings;
use Time::HiRes qw(time sleep);
my ($out) = @ARGV;
my $t0 = time;
my $stop = 0;
$SIG{TERM} = sub { $stop = 1 };
my (%peak, %first, %last, @lines, $min_avail);
my $most_swap = 0;
my ($next, $most_lean) = (0, 0);
sub slurp { open my $f, '<', $_[0] or return ''; local $/; my $s = <$f>; return $s // '' }
while (!$stop) {
    my $t = time - $t0;
    my $mi = slurp('/proc/meminfo');
    my ($avail) = $mi =~ /^MemAvailable:\s+(\d+)/m;
    my ($swap_total) = $mi =~ /^SwapTotal:\s+(\d+)/m;
    my ($swap_free) = $mi =~ /^SwapFree:\s+(\d+)/m;
    $min_avail = $avail if !defined $min_avail || $avail < $min_avail;
    $most_swap = $swap_total - $swap_free if $swap_total - $swap_free > $most_swap;
    opendir my $dir, '/proc' or die "read /proc: $!\n";
    my ($top, $top_key, $lean, $lean_rss) = (0, '-', 0, 0);
    for my $pid (grep { /^\d+$/ } readdir $dir) {
        my $status = slurp("/proc/$pid/status");
        my ($rss) = $status =~ /^VmRSS:\s+(\d+)/m;
        my ($hwm) = $status =~ /^VmHWM:\s+(\d+)/m;
        next unless defined $rss && defined $hwm && $hwm >= 65536;
        my ($name) = $status =~ /^Name:\s+(\S+)/m;
        my $key = $name // '?';
        if ($key eq 'lean') {
            my ($file) = grep { /\.lean$/ } split /\0/, slurp("/proc/$pid/cmdline");
            ($key = $file) =~ s{.*/proof/}{} if defined $file;
            $lean++;
            $lean_rss += $rss;
        }
        $peak{$key} = $hwm if !defined $peak{$key} || $hwm > $peak{$key};
        $first{$key} //= $t;
        $last{$key} = $t;
        ($top, $top_key) = ($rss, $key) if $rss > $top;
    }
    closedir $dir;
    $most_lean = $lean if $lean > $most_lean;
    if ($t >= $next) {
        push @lines, sprintf "%6.1f avail %6d swap-used %5d lean %d rss %6d top %6d %s", $t, $avail / 1024,
            ($swap_total - $swap_free) / 1024, $lean, $lean_rss / 1024, $top / 1024, $top_key;
        $next = $t + 1;
    }
    sleep 0.1;
}
open my $o, '>', $out or die "write $out: $!\n";
printf {$o} "least MemAvailable %d MiB; most swap used %d MiB; most lean processes at once %d\n", $min_avail / 1024,
    $most_swap / 1024, $most_lean;
printf {$o} "peak %6d MiB, seen %6.1f-%6.1f s: %s\n", $peak{$_} / 1024, $first{$_}, $last{$_}, $_
    for sort { $peak{$b} <=> $peak{$a} } keys %peak;
print {$o} "timeline\n", map { "$_\n" } @lines;
PERL
perl "$logs/sampler.pl" "$logs/samples" &
sampler=$!
started=$(now_ms)

# phase NAME COMMAND...: run COMMAND in proof/ in a cgroup of its own.
phase() {
    local name=$1 cg=/sys/fs/cgroup/whitefoot-pm-$1 begin end status
    shift
    if [ "$use_cgroup" = no ]; then
        begin=$(now_ms)
        (cd proof && timeout 840 "$@") > "$logs/$name.log" 2>&1
        status=$?
        end=$(now_ms)
        say "phase $name: exit $status, $(( (begin - started) / 1000 ))-$(( (end - started) / 1000 )) s of the sampler; no cgroup"
        head -n 12 "$logs/$name.log" | cut -c 1-300 | sed "s/^/  $name| /" | tee -a "$report"
        return
    fi
    if ! { sudo mkdir "$cg" && echo "$limit" | sudo tee "$cg/memory.max" > /dev/null \
            && { [ ! -e "$cg/memory.swap.max" ] || echo "$swap_max" | sudo tee "$cg/memory.swap.max" > /dev/null; }; }; then
        say "phase $name: no cgroup; not run"
        return
    fi
    begin=$(now_ms)
    (cd proof && bash -c 'echo $$ | sudo tee "$0/cgroup.procs" > /dev/null && exec "$@"' "$cg" timeout 840 "$@") \
        > "$logs/$name.log" 2>&1
    status=$?
    end=$(now_ms)
    say "phase $name: exit $status, $(( (begin - started) / 1000 ))-$(( (end - started) / 1000 )) s of the sampler;" \
        "peak $(mib "$(cat "$cg/memory.peak" 2>/dev/null || echo 0)") MiB;" \
        "swap peak $(mib "$(cat "$cg/memory.swap.peak" 2>/dev/null || echo 0)") MiB; events $(tr '\n' ' ' < "$cg/memory.events")"
    grep -a -E 'ArrivalOrderProbe|exited with code|memory|PANIC|stderr|Killed|signal|error:' "$logs/$name.log" \
        | head -n 12 | cut -c 1-300 | sed "s/^/  $name| /" | tee -a "$report"
}

grep -qw memory /sys/fs/cgroup/cgroup.subtree_control \
    || echo +memory | sudo tee /sys/fs/cgroup/cgroup.subtree_control > /dev/null \
    || say "could not enable the memory controller for the root's children"

case $mode_name in
normal)
    rm -rf proof/.lake
    phase coverage lake exe coverage
    phase build lake build
    for stage in theorems conformance runs syntax; do
        phase "$stage" lake exe "$stage"
    done
    ;;
probe)
    phase build lake build
    phase rlimit bash -c 'ulimit -d 4194304 && exec lake build Fixtures.ArrivalOrderProbe'
    ;;
lean-memory)
    phase build lake build
    ;;
hog)
    cat > "$logs/hog.pl" <<'HOG'
use strict;
use warnings;
use Time::HiRes qw(time sleep);
my ($mib, $rate, $hold) = @ARGV;
open my $random, '<:raw', '/dev/urandom' or die "open /dev/urandom: $!\n";
my (@kept, $have);
$have = 0;
my $t0 = time;
while ($have < $mib) {
    my $n = $mib - $have < 16 ? $mib - $have : 16;
    push @kept, '';
    while (length $kept[-1] < $n << 20) {
        my $got = sysread $random, $kept[-1], ($n << 20) - length $kept[-1], length $kept[-1];
        die "read /dev/urandom: $!\n" unless $got;
    }
    $have += $n;
    my $due = $t0 + $have / $rate;
    my $now = time;
    sleep $due - $now if $due > $now;
}
printf "hog: holds %d MiB after %.1f s\n", $have, time - $t0;
sleep $hold;
printf "hog: done after %.1f s\n", time - $t0;
HOG
    phase hog perl "$logs/hog.pl" "$hog_mib" 512 30
    ;;
*)
    say "unknown mode $mode"
    ;;
esac

kill -TERM "$sampler"
wait "$sampler"
say "kernel log: $(sudo dmesg 2>/dev/null | grep -i -E 'oom|killed process|out of memory' | tail -n 6 | cut -c 1-220 | tr '\n' '|')"
say "oomd log: $(sudo journalctl -u systemd-oomd --no-pager -n 4 2>/dev/null | cut -c 1-200 | tr '\n' '|')"
if [ "$mode_name" = hog ]; then
    head -n 3 "$logs/samples" >> "$report"
    awk '/^timeline$/ { on = 1; next } on' "$logs/samples" | tail -n 40 >> "$report"
else
    head -n 26 "$logs/samples" >> "$report"
    grep -a -E 'ArrivalOrderProbe' "$logs/samples" | grep -a '^ ' | head -n 40 >> "$report"
    awk '/^timeline$/ { on = 1; next } on && NR % 5 == 0' "$logs/samples" | tail -n 60 >> "$report"
fi
# GitHub read a `::` inside the first notice as the end of its title.
sed -i 's/::/: :/g' "$report"
# Annotations of at most 3000 bytes each.
perl -e '
    local $/; my $text = <STDIN>; my ($chunk, $n) = ("", 0);
    my $emit = sub { return if $chunk eq ""; $n++; (my $m = $chunk) =~ s/%/%25/g; $m =~ s/\r/%0D/g; $m =~ s/\n/%0A/g;
        print "::notice title=pm-$n::$m\n"; $chunk = "" };
    for my $line (split /\n/, $text) { $emit->() if length($chunk) + length($line) + 1 > 3000; $chunk .= "$line\n" }
    $emit->();' < "$report"
cat "$report"
exit 1
