#!/usr/bin/env perl
# What a divided Lean build was estimated to need and what Lake then compiled,
# from the logs of its run:
#
#   lean-part-work.pl DIR...     DIR holds one run's log archive, unpacked
#
# For each run: the modules planned and the estimate for one machine's share on
# equal machines (the job proof-start or scope says both), the modules that Lake
# built and those that failed, and the seconds of Lean. A module is printed by
# each machine that made or took it. Its shortest time counts, which still holds
# a wait for a place, so the seconds are an upper bound.
use strict;
use warnings;
use List::Util qw(sum0 max);
sub seconds { my ($n, $u) = @_; return $u eq 'ms' ? $n / 1000 : $u eq 'm' ? 60 * $n : $n }
print join("\t", qw(run machines planned estimate built failed lean_s)), "\n";
for my $dir (@ARGV) {
    my @parts = glob(quotemeta($dir) . '/*Lean\ part*.txt') or next;
    my ($planned, $estimate, %time, %failed) = (0, 0);
    for my $file (glob(quotemeta($dir) . '/*.txt')) {
        open my $in, '<', $file or die "read $file: $!\n";
        while (<$in>) {
            ($planned, $estimate) = ($1, max($estimate, $2)) if /Machine \d+ would make \d+ of (\d+) modules, the last after an estimated (\d+) s/;
            $failed{$1} = 1 if /\x{2716} \[\d+\/\d+\] Building (\S+)/ || /\xE2\x9C\x96 \[\d+\/\d+\] Building (\S+)/;
            next unless $file =~ /Lean part/ && /\bBuilt ([^\s:]+) \(([0-9.]+)(ms|s|m)\)/;
            my $seconds = seconds($2, $3);
            $time{$1} = $seconds if !defined $time{$1} || $seconds < $time{$1};
        }
    }
    printf "%s\t%d\t%d\t%d\t%d\t%d\t%.0f\n", $dir =~ s{.*/}{}r, scalar @parts, $planned, $estimate, scalar keys %time, scalar keys %failed, sum0(values %time);
}
