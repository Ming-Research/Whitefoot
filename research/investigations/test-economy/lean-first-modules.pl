#!/usr/bin/env perl
# What is left of a rebuild once the edited modules are compiled:
#
#   lean-first-modules.pl SOURCES TIMES CHANGED FAILED   run from a checkout of the commit
#
# SOURCES is .github/proof-sources.pl and TIMES a record of module times. CHANGED
# has the paths under proof/ that differ from the kept build, FAILED the modules
# (A.B) that Lean rejected in the run. Prints the edited modules, their seconds on
# four processors, the modules rejected and those of them that were edited, and
# the estimate of the rebuild before and after leaving out all that imports a
# rejected edited module.
use strict;
use warnings;
use List::Util qw(max sum0);
my @given = @ARGV;
open my $in, '<', $given[0] or die "read $given[0]: $!\n";
my $text = do { local $/; <$in> };
$text =~ s/^if \(\$mode eq 'record'\) \{.*\z//ms or die "$given[0] has no list of modes\n";
$text .= <<'P';
sub {
    my (undef, $file, $changed, $failed) = @_;
    my $lines = sub { open my $f, '<', $_[0] or die "read $_[0]: $!\n"; map { s/\n//r } <$f> };
    read_sources(); read_imports();
    my %time = map { /\A([0-9]+) (.+)/ ? ($2 => $1 || 1) : () } $lines->($file);
    my @changed = grep { exists $sha{$_} } $lines->($changed);
    my %changed = map { $_ => 1 } @changed;
    my @failed = grep { exists $sha{$_} } map { tr{.}{/}r . '.lean' } $lines->($failed);
    my @first = grep { $changed{$_} } @failed;
    my %rebuilt = with_importers(@changed);
    my $score = sub { my (undef, $s) = estimate($_[0], 4, %time); return ($s // 0) / 4000 };
    my $before = $score->(\%rebuilt);
    my %cut = with_importers(@first);
    my %left = map { $_ => 1 } grep { !$cut{$_} } keys %rebuilt;
    my %only = %changed;
    printf "%d\t%.0f\t%d\t%d\t%d\t%.0f\t%.0f\n", scalar @changed, $score->(\%only), scalar @failed, scalar @first,
        scalar keys %rebuilt, $before, %left ? $score->(\%left) : 0;
}
P
@ARGV = ('record');
my $run = eval $text;
die $@ unless ref $run;
$run->(@given);
