#!/usr/bin/env perl
# Replays the division of a divided Lean build over other numbers of machines:
#
#   lean-replay.pl SOURCES TIMES OWN [N...]   run from a checkout of the commit
#
# SOURCES is .github/proof-sources.pl, whose own `division` and `place` are used.
# TIMES is a kept record of module times (proof/whitefoot-times), by which the
# workflow divides. OWN has a line `MILLISECONDS PATH` for each module the run
# made, already divided by the speed of the machine that made it. For each N it
# prints when the last module ends, by the times of OWN, of the division made by
# TIMES and of the one made by OWN itself, which no record can better by much.
use strict;
use warnings;
use List::Util qw(max sum0);
my ($sources, $times, $own, @sizes) = @ARGV;
@sizes = (3, 4, 6, 8, 12) unless @sizes;
open my $in, '<', $sources or die "read $sources: $!\n";
my $text = do { local $/; <$in> };
$text =~ s/^if \(\$mode eq 'record'\) \{.*\z//ms or die "$sources has no list of modes\n";
$text .= <<'P';
sub {
    my ($times, $own, @sizes) = @_;
    my $load = sub { my %t; open my $f, '<', $_[0] or die "read $_[0]: $!\n"; while (<$f>) { $t{$2} = $1 || 1 if /\A([0-9]+) (.+)\n/ } return %t };
    read_sources(); read_imports();
    my %true = $load->($own);
    delete @true{ grep { !exists $sha{$_} } keys %true };
    my %kept = $load->($times);
    my @known = sort { $a <=> $b } values %kept;
    my %guess = map { $_ => $kept{$_} // $known[@known / 2] } keys %true;
    my %needs = map { my $n = $_; $n => [grep { exists $true{$_} } sort keys %{ $imports{$n} // {} }] } keys %true;
    my @out = (scalar keys %true, sprintf '%.0f', sum0(values %true) / 1000);
    my %chain; my $chain; $chain = sub { no warnings 'recursion'; my $n = shift; $chain{$n} //= $true{$n} + max(0, map { $chain->($_) } @{ $needs{$n} }) };
    push @out, sprintf '%.0f', max(map { $chain->($_) } keys %true) / 1000;
    for my $size (@sizes) {
        for my $by (\%guess, \%true) {
            my ($plan) = division($by, [(1) x $size]);
            my (@order, %machine);
            for (@$plan) { my ($m, $n) = /\A\d+ (\d+) \S+ (.+)\n/; push @order, $n; $machine{$n} = $m }
            my (undef, $end) = place([(1) x $size], \%true, \@order, \%needs, \%machine);
            push @out, sprintf '%.0f', max(values %$end) / 1000;
        }
    }
    print join("\t", @out), "\n";
}
P
@ARGV = ('record');
my $run = eval $text;
die $@ unless ref $run;
$run->($times, $own, @sizes);
