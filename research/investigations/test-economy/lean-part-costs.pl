#!/usr/bin/env perl
# Sums what the machines of divided Lean builds did, from the logs of their runs:
#
#   lean-part-costs.pl DIR...     DIR holds one run's log archive, unpacked, with a
#                                 file `N_Lean part (M).txt` for each machine
#
# A line `Built X (time)` is Lean compiling a module, or taking it from another
# machine; `X:c.o` and `X:dynlib` are its C code compiled and linked. It prints
# for each run: machines, modules made and taken, how many machines compiled the C
# code of a module on the average, the summed seconds of c.o and dynlib, the part
# of them spent on a module some other machine also did, and the four processors'
# seconds from the first to the last of these lines. Lake's times are elapsed
# times of steps that share four processors, so their sum is an upper bound of
# processor time.
use strict;
use warnings;
use List::Util qw(sum0 max min);
use Time::Local qw(timegm);
sub seconds { my ($n, $u) = @_; return $u eq 'ms' ? $n / 1000 : $u eq 'm' ? 60 * $n : $n }
print join("\t", qw(run machines modules c_steps copies native_s repeated_s capacity_s cpu)), "\n";
for my $dir (@ARGV) {
    my (%native, %count, $capacity, @cpu, %lean, $steps);
    my @files = glob(quotemeta($dir) . '/*Lean\ part*.txt') or next;
    for my $file (@files) {
        open my $in, '<', $file or die "read $file: $!\n";
        my ($first, $last);
        while (<$in>) {
            push @cpu, $1 =~ s/ \d+-Core.*| Processor.*//r if /model name\s*:\s*(.+?)\s*$/;
            next unless /^\S*?(\d{4})-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)\S*\s.*\bBuilt (\S+?)(:\S+)?(?: \([^()]*\))*? \(([0-9.]+)(ms|s|m)\)/;
            my $at = timegm($6, $5, $4, $3, $2 - 1, $1);
            my ($module, $facet, $time) = ($7, $8 // '', seconds($9, $10));
            $first //= $at;
            $last = $at;
            if ($facet eq '') { $lean{$module} = 1; next }
            next unless $facet =~ /\A:(?:c\.o|dynlib)/;
            push @{ $native{"$module$facet"} }, $time;
            ++$steps;
        }
        $capacity += 4 * ($last - $first) if defined $first;
    }
    my $all = sum0(map { sum0(@$_) } values %native);
    # One machine has to do it, taken as the mean of those that did.
    my $once = sum0(map { sum0(@$_) / @$_ } values %native);
    printf "%s\t%d\t%d\t%d\t%.2f\t%.0f\t%.0f\t%d\t%s\n", $dir =~ s{.*/}{}r, scalar @files, scalar keys %lean, $steps // 0,
        %native ? $steps / keys %native : 0, $all, $all - $once, $capacity // 0, join(',', map { s/.*(EPYC \S+|Xeon.*?(?:\d\S+)).*/$1/r } @cpu);
}
