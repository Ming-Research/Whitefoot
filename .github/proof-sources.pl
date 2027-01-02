#!/usr/bin/env perl
# What the Lean check knows of the sources a kept build was made from: the
# record of them, the modules a build has to make again, which kept build is
# the closest start, and how a large build is divided over several machines.
# .github/proof-check.sh, proof.yml and fast.yml run it from the root of the
# checkout they check, over that checkout's `proof/`.
#
#   anchor COMMIT CONFIG
#                       On the build machine, read main's cache keys from
#                       stdin and name the current anchor's index artifact.
#   record              After a build that passed, writes the source hashes to
#                       proof/.lake/whitefoot-sources (`SHA1 PATH`) and the time
#                       of each module to proof/whitefoot-times
#                       (`MILLISECONDS PATH`).
#   classify PLAN [FILE...]
#                       For a restored directory, prints `K C N CLASS ESTIMATE`:
#                       K of N modules to build, C of them changed, the class
#                       and the estimated seconds (`-` where there is none),
#                       then the diagnostic; or `unknown` where the directory has
#                       no valid record. Writes the modules the build may have to
#                       make to PLAN, as `MILLISECONDS PATH` of their last times.
#   cold PLAN [FILE...] The same for a build from nothing, or `unknown` where
#                       no module timings are kept. With files both commands
#                       still write the full plan for the partial record but
#                       print only the named estimate, the count of modules
#                       to make that have no last time, and Lake targets.
#   partial CHECK BUILD PLAN LOG
#                       After a build that failed or was stopped, of a check that
#                       began at CHECK and a build stage that began at BUILD
#                       (seconds since 1970), writes the record with only the
#                       modules the check finished or did not have to make. A
#                       module left out counts as changed when the directory is
#                       restored. Prints `U S F R`: U modules left out, the S
#                       seconds they last took, F modules of PLAN finished and
#                       their roots R: of the modules left out that import none
#                       left out, a hash of each path, joined by dots, or `-`;
#                       then `PATH SECONDS` for each module the build was
#                       elaborating, one Lake began and neither finished nor
#                       reported failed in LOG, with the seconds since it began.
#                       Lake writes a module's setup file when it begins it and
#                       its trace once the module has passed, so the files' times
#                       decide. Over a directory into which the products of
#                       several machines were unpacked, CHECK is when the first
#                       of them began, and LOG may be empty.
#   joined PLAN         The same after every machine of a divided build passed
#                       from the start the division was made for, over the
#                       directory with all their products: leaves out only what
#                       is left to the last machine. A module of PLAN that Lake
#                       found up to date has no new trace, and is not left out.
#                       Prints `U S F` alone, F with those counted.
#   failed BEGAN PLAN LAKE PARTS
#                       The same where a part of a divided build failed and
#                       nothing more is built, over the directory with all their
#                       products. LAKE is what `lake --no-build build` printed
#                       there, and decides: a module it names is out of date, and
#                       so is what imports one, directly or not. A module's object
#                       or shared file that it names holds back what imports the
#                       module, not the module. Lake builds the whole of the
#                       precompiled library before a module outside it that
#                       imports from it, and says nothing of one it did not get
#                       to, so where anything of the library is named, those are
#                       out of date too. Where Lake gave no answer LAKE is `-` and
#                       the files' times decide, as after `partial`, with BEGAN for
#                       CHECK. PARTS holds the parts' products, `N/logs/` with their
#                       logs. Prints `U S F R`, then for each module left out
#                       `failed PATH` where a part's log reports it failed,
#                       `blocked PATH BY` where it imports the failed module BY,
#                       `library PATH BY` where it waits for the library, which BY
#                       kept from being built, or `unreached PATH`.
#   select CONFIG USE   Chooses the entries of the repository's cache to start
#                       from and writes `key`, `anchor`, `kept` and `cost`
#                       to $GITHUB_OUTPUT. `kept` says whether the cache holds a
#                       build of these sources: full, partial-S (failed ones
#                       only, of which the most complete left S seconds
#                       unfinished) or none. `cost` is the seconds of work left
#                       after the first entry, empty where that is not known.
#   files               Read fast test names from TESTS. Write the requested
#                       Lake sources relative to proof/ to the output files.
#   report FILE...      Give junit.py each file's imports and recorded progress.
#   share KEY MACHINES SECONDS BASE [FILE...]
#                       With files, divide only what they need, including roots
#                       since no other machine will finish the build.
#                       Decides whether several machines build, as `split` does,
#                       where each module is given to one machine, which takes what
#                       it imports from the others while they build
#                       (.github/proof-share.pl). Writes `parts`, the machines'
#                       numbers from 0, to $GITHUB_OUTPUT, and to BASE what they
#                       divide by: `machines N`, `sample PATH` for each small module
#                       that every machine compiles to tell its speed, and
#                       `MILLISECONDS PATH` for each module to make. BASE and `parts`
#                       are empty where one machine builds all.
#   assign BASE SPEEDS OUT
#                       The division itself. One machine makes it for all
#                       (.github/actions/proof-share). SPEEDS has a line `MACHINE
#                       SECONDS` for each machine that timed the sample. A machine
#                       with none is taken to be as slow as the slowest that has
#                       one, and with none at all the machines are equal. Writes to
#                       OUT, as JSON, `speeds`, `targets` and `estimates` by
#                       machine, an estimate being when its last module ends, and
#                       `plan`: a line `ID MACHINE KIND PATH` for each module, the
#                       most urgent first; KIND is `shared` where another machine
#                       needs it, or `own`. The imports are the checkout's and the
#                       times are BASE's: a restored directory may differ between
#                       machines.
#   split KEY MACHINES SECONDS
#                       Divides the build that starts from the entry KEY, or from
#                       nothing where KEY is empty, over at most MACHINES machines
#                       of four processors. Writes to $GITHUB_OUTPUT the JSON lists
#                       `parts`, the machines' numbers from 0, `targets`, the
#                       modules each is to build in Lake's form, and `estimates`,
#                       the seconds each is estimated to take. The lists are empty
#                       where the whole build is estimated to take less than
#                       SECONDS or has no estimate: one machine then builds it.
#                       The key of a failed build names at most the roots of
#                       what it did not finish, and a long list not at all: where
#                       that build is restored, its record of the sources gives
#                       the modules to make.
#   keep LOGS CONFIG USE KEPT MATCHED
#                       After the check, writes `passed` and the `key` to save
#                       the directory under, which is empty where it is not to be
#                       kept. LOGS is the check's log directory and MATCHED the
#                       restored entry's key. Of the fast check it keeps a passed
#                       build that is not small or started from a failed one, and
#                       a failed build that was stopped or is not small, where
#                       it finished a module it had to make and no kept build of
#                       these sources finished as much. A directory to be kept
#                       loses `build/bin`: Lake links the executables again in
#                       seconds, and they were a sixth of an entry.
#   sweep [KEY COMMIT]
#                       Deletes the fast entries of this ref that another one
#                       supersedes: those of sources that only commits of its
#                       commit's work have, among that commit's history off main.
#                       The work is the commit's `Work:` trailer, and a commit
#                       without one supersedes nothing. Of an entry's own sources,
#                       a passed build stays, and so does a failed one that
#                       finished more. KEY is the build fast.yml just saved from
#                       a check of COMMIT. The commit of any other entry is the
#                       newest of a work off main on a remote branch that has its
#                       sources; without one it supersedes nothing yet, since the branch
#                       of a request is deleted once its run is read and the
#                       work's next request brings the commit back. A failure to
#                       read or delete is said and is no failure of the check.
#   estimate REQUEST    Before a check is sent, says from which kept build it would
#                       start and how much it would build again. See "The
#                       estimate before a check" below.
#
# CONFIG is the runner's system and the hash of the toolchain and the lakefile.
# USE is `formal` or `fast`. An entry is named by the Git tree of `proof/`:
#
#   proof-lake-v2-CONFIG-TREE             old whole formal build
#   proof-lake-v2-CONFIG-aRUN.TRY-TREE    formal anchor
#   proof-lake-v2-CONFIG-on-ANCHOR-TREE   passed formal build
#   fast-proof-v3-CONFIG-on-ANCHOR-TREE   passed fast build
#   fast-proof-v3-CONFIG-TREE             whole fast build
#
# Only a fast key can end in -partial-SECONDS[-ROOTS]. Omit roots when
# they would take the key over 512 characters. ANCHOR names the exact whole
# build. New anchors include a run and attempt before the tree so a
# rebuild after eviction cannot revive differences from a lost directory.
#
# A start is an entry whose sources are those of the checked commit or of a
# commit in its history. Where there is none, it is a proof.yml entry of a
# commit in main's history. So a check never starts from another work's
# unmerged sources. Of these, the one with the least work left comes first: the
# times of the modules that changed since or that a failed build did not finish,
# and of all that import them, each counted once. For a key without roots it is
# the larger of the changed modules' times and the unfinished seconds.
# Prefer a difference or an anchor on equal cost. If listing fails, try the exact
# old formal key. The decision is
# lean-builds-start-from-the-closest-history in
# design/decisions/development/verification.md.
#
# The estimate before a check
#
# `estimate REQUEST` reads the JSON file REQUEST and prints a JSON object. It
# makes the choice with the code that `select` and `share` run. It reads the
# commit through Git's objects alone: it runs and writes no file of the commit,
# fetches nothing and asks GitHub nothing. Take this script and change-scope.sh,
# which has to lie beside it, from the commit of main whose workflow will run,
# never from the commit to check:
#
#   git show MAIN:.github/proof-sources.pl > DIR/proof-sources.pl
#   git show MAIN:.github/change-scope.sh > DIR/change-scope.sh
#   perl DIR/proof-sources.pl estimate REQUEST
#
# The same command over a saved request gives the same answer again. The exit
# status is 0 for every answer, `unknown` included, and 2 for a request that is
# not of this form. REQUEST holds:
#
#   version     1
#   repository  the path of a repository with the full history of both commits
#   commit      the commit to check, by its full id
#   main        main's newest commit, by its full id
#   check       `fast` or `formal`
#   requested   for `fast`, whether `proof` is among the checks named; true if absent
#   base        for `formal`, the commit CI will compare with: the manifest's base
#               of a batch, otherwise the merge base with main
#   ref         the ref the run will have, `refs/heads/main` if absent
#   system      the runner's system, `Linux` if absent
#   caches      `read_at`, when the lists were read, and `pages`: for each of the
#               prefixes `proof-lake-v2-SYSTEM-`, `fast-proof-v3-SYSTEM-` (a fast
#               check only) and `proof-times-SYSTEM-` the array of the bodies, as
#               they came, of all pages of
#               GET /repos/OWNER/REPO/actions/caches?per_page=100&key=PREFIX
#               Where a list could not be read, `error` says why instead.
#   timings     optional: `path`, a file with the module timings, and `key`, the
#               key of the cache entry they are of. Outside a run they come from
#               the artifact of that name which proof.yml leaves.
#
# The answer holds, with null for what is not known, never 0:
#
#   state       `not_needed`  the check does not build the Lean model
#               `complete`    a passed build of the same sources is kept
#               `partial`     it starts from what a failed build finished
#               `rebuild`     it starts from a passed build of other sources
#               `cold`        the lists are complete and hold no start
#               `unknown`     the lists or the history do not tell; `reason` says why
#   start       the first choice: `key`, `tree`, `build` (`passed` or `failed`) and
#               `commit`, the newest commit of the searched history that has the
#               tree. A key names no commit: the build may be of another with the
#               same tree.
#   candidates  at most ten in CI's order, the start first, each with `modules` and
#               `work_seconds`. On a miss CI lists and chooses again.
#   modules     `rebuild`, the modules to make by CI's choice, of `total`. It counts
#               all that import a changed or unfinished module. Lake makes fewer
#               where a module it makes again comes out as it was or does not
#               compile, so the real build may be far smaller. Read `rebuild`
#               with `uncounted` as the most there is to make. The seconds are
#               those of `rebuild` alone.
#   uncounted   how many more may be made at most, which CI's choice does not
#               know, for two reasons. The files that proof/fixture-inputs lists
#               for a module, or their contents, differ from those of a commit in
#               the searched history with the start's tree, so the module and what
#               imports it are made; a build of the same tree from a commit
#               outside that history cannot be excluded. And where a module of the
#               shared library is made, so is every module outside it that imports
#               any of the library, as it loads the library's compiled code.
#   work_seconds         the last times of the modules to make, added up. This is
#                        work of a processor and not how long the check takes.
#   chain_seconds        the longest chain of imports among them
#   one_machine_seconds  the compiling on one machine of four processors
#   division    `one_machine`, why one machine builds all, or `by_machines`: for
#               each number of machines CI may take, how many get a module (`used`)
#               and when the last one ends (`seconds`), if all are as fast
#   timings     `key` as given, `ci_key`, the entry CI would restore, and how many
#               (`known`) of the modules to make have a time
#   missing     `cache_list`, `history`, `base` or `timings`
#   uncertain   `importers_may_stay`   `rebuild` is not 0 and is an upper bound, as
#                                      said at `modules`
#               `failed_build_without_roots`  the key does not name what the build
#                                      left, so more may be made than `rebuild`
#               `fixture_inputs`       `uncounted` holds readers whose listed files
#                                      or their contents changed
#               `shared_library`       `uncounted` holds modules that load the library
#               `order_by_module_count`  no times, so the candidates' order may
#                                      differ from CI's
#               `median_times`         a module has no time and takes the median
#               `timings_differ`       the times given are not of `ci_key`
#               `import_cycle`         the imports have a cycle, so no seconds
#               `caches_may_change`    entries come and go until the run reads them
#               `machine_speed`        the times are of other machines and loads
#               `excluded_time`        the queue, the set-up, the restore, the C
#                                      objects, linking, joining and the later stages
#   commit, proof_tree, config, check, main, read_at, and `rules`, the Git blob id
#   of the script that answered
use strict;
use warnings;
use Digest::SHA;
use Encode qw(decode_utf8 encode_utf8);
use File::Basename qw(dirname);
use File::Find;
use File::Path qw(remove_tree);
use List::Util qw(max min sum0);
use Time::HiRes ();

my $record = 'proof/.lake/whitefoot-sources';
my $times = 'proof/whitefoot-times';
my %arguments = (record => 0, partial => 4, joined => 1, failed => 4, select => 2, split => 3,
    anchor => 2, keep => 5, files => 0, assign => 3, estimate => 1);
my $mode = shift @ARGV // '';
$mode eq 'share' && @ARGV >= 4 || $mode =~ /\A(?:classify|cold|report)\z/ && @ARGV >= 1 ||
    defined $arguments{$mode} && @ARGV == $arguments{$mode} || $mode eq 'sweep' && (@ARGV == 0 || @ARGV == 2)
    or die "usage: proof-sources.pl record | classify PLAN [FILE...] | cold PLAN [FILE...] | partial CHECK BUILD PLAN LOG | joined PLAN"
        . " | failed BEGAN PLAN LAKE PARTS"
        . " | anchor COMMIT CONFIG | select CONFIG USE | split KEY MACHINES SECONDS | files | report FILE... | share KEY MACHINES SECONDS BASE [FILE...] | assign BASE SPEEDS OUT | keep LOGS CONFIG USE KEPT MATCHED | sweep [KEY COMMIT] | estimate REQUEST\n";

# When a check's build is divided, by its use: at least so many estimated seconds,
# over at most so many machines. The workflows
# name the same numbers (.github/test-proof-check.sh compares them).
my %limits = (
    fast => { seconds => 600, machines => [16, 8, 3] },
    formal => { seconds => 300, machines => [8] },
);

my %sha;

# The modules that a name in proof/fixture-inputs means, by the lakefile's rule:
# with a slash it is a path under proof/, and without one it is the last part of
# the name of a module under Fixtures.
sub named_readers {
    my ($name) = @_;
    return grep { exists $sha{$_} } "$name.lean" if $name =~ m{/};
    return grep { m{\AFixtures/(?:.*/)?\Q$name\E\.lean\z} } keys %sha;
}

sub read_sources {
    find({
        wanted => sub {
            return if !-f $_ || !/\.lean$/;
            my $path = substr($File::Find::name, length('proof/'));
            return if $path eq 'lakefile.lean';
            open my $file, '<:raw', $_ or die "read $File::Find::name: $!\n";
            $sha{$path} = Digest::SHA->new(1)->addfile($file)->hexdigest;
        },
        preprocess => sub { grep { $_ ne '.lake' && $_ ne '.' && $_ ne '..' } @_ },
        no_chdir => 0,
    }, 'proof');
    # Count the same input changes that the lakefile traces. Lake still
    # decides what to rebuild. This record determines the time estimate.
    return unless -f 'proof/fixture-inputs';
    open my $inputs, '<', 'proof/fixture-inputs' or die "read fixture-inputs: $!\n";
    while (<$inputs>) {
        my ($path, @readers) = split;
        $path =~ s/^\?//;
        next unless -f $path;
        open my $file, '<:raw', $path or die "read $path: $!\n";
        my $digest = Digest::SHA->new(1)->addfile($file)->hexdigest;
        for my $reader (@readers) {
            $sha{$_} = Digest::SHA::sha1_hex("$sha{$_}\0$path\0$digest") for named_readers($reader);
        }
    }
}

# When Lake last began a module (its setup file) and finished it (its trace).
sub product_paths {
    my ($name) = @_;
    (my $stem = $name) =~ s/\.lean$//;
    return (".lake/build/ir/$stem.setup.json", ".lake/build/lib/lean/$stem.trace");
}

sub stamps {
    return map { (Time::HiRes::stat("proof/$_"))[9] } product_paths(@_);
}

# The milliseconds each module took in the build that made the directory.
sub stamp_intervals {
    my %interval;
    for my $name (keys %sha) {
        my ($setup, $trace) = stamps($name);
        next unless defined $setup && defined $trace && $trace > $setup;
        $interval{$name} = int(($trace - $setup) * 1000 + 0.5);
    }
    return %interval;
}

# The intervals a passing build wrote to `proof/whitefoot-times`, for the
# modules the tree has.
sub kept_intervals {
    my %interval;
    open my $in, '<', $times or return %interval;
    while (my $line = <$in>) {
        $interval{$2} = $1 if $line =~ /^([1-9][0-9]*) (.+)$/ && exists $sha{$2};
    }
    return %interval;
}

sub median {
    my @known = sort { $a <=> $b } @_;
    my $middle = int(@known / 2);
    return int(($known[$middle] + $known[int($#known / 2)]) / 2);
}

# A module's weight in milliseconds: its last time, or the median of the known
# ones, and at least a second.
sub weights {
    my %interval = @_;
    my $unknown = %interval ? median(values %interval) : 0;
    return map { $_ => max(1000, $interval{$_} // $unknown) } keys %sha;
}

sub write_record {
    my @names = @_;
    -d 'proof/.lake' or mkdir 'proof/.lake' or die "make proof/.lake: $!\n";
    open my $out, '>', $record or die "write $record: $!\n";
    print {$out} "$sha{$_} $_\n" for sort @names;
    close $out or die "write $record: $!\n";
}

sub write_times {
    my ($path, %interval) = @_;
    open my $out, '>', $path or die "write $path: $!\n";
    print {$out} "$interval{$_} $_\n" for sort keys %interval;
    close $out or die "write $path: $!\n";
}

# Identifier ranges from Lean 4.35.0's Init/Meta/Defs.lean.
# Copyright (c) 2019 Microsoft Corporation. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Meta/Defs.lean#L89-L130
my $letter_like = join '', qw(
    \x{c0}-\x{d6}\x{d8}-\x{f6}\x{f8}-\x{17f}
    \x{391}-\x{39f}\x{3a1}-\x{3a2}\x{3a4}-\x{3a9}
    \x{3b1}-\x{3ba}\x{3bc}-\x{3fb}\x{1f00}-\x{1ffe}
    \x{2100}-\x{214f}\x{1d49c}-\x{1d59f}
);
my $subscript = '\x{2080}-\x{2089}\x{2090}-\x{209c}\x{1d62}-\x{1d6a}\x{2c7c}';
my $id_first = qr/[A-Za-z_$letter_like]/;
my $id_rest = qr/[A-Za-z_0-9'!?$letter_like$subscript]/;
my $name_dot = qr/\.(?=$id_first|\x{ab})/;

sub skip_header_space {
    my ($source) = @_;
    while (1) {
        next if $$source =~ /\G(?:\s+|--[^\n]*)/gc;
        # Lean treats documentation openers as tokens. Ordinary comments
        # can nest, including ones between the tokens of an import.
        last unless $$source =~ m{\G/-(?![-!])}gc;
        my $depth = 1;
        while ($depth && $$source =~ m{/-|-/}gc) {
            $depth += $& eq '/-' ? 1 : -1;
        }
        pos($$source) = length($$source) if $depth;
    }
}

sub header_keyword {
    my ($source, $keyword) = @_;
    # Lake's Lean.parseImports' matches keyword prefixes before reading the
    # module name, so `import all℘` puts an edge to ℘ in Lake's build graph.
    return 0 unless $$source =~ /\G\Q$keyword\E/gc;
    skip_header_space($source);
    return 1;
}

# The imports of the modules of a commit that is not checked out (`estimate`).
my %commit_imports;

sub header_imports {
    my ($path) = @_;
    return @{ $commit_imports{$path} } if exists $commit_imports{$path};
    open my $file, '<:raw', $path or die "read $path: $!\n";
    local $/;
    return imports_of(<$file> // '');
}

sub imports_of {
    my $source = decode_utf8($_[0]);
    my @paths;
    skip_header_space(\$source);
    header_keyword(\$source, 'module');
    header_keyword(\$source, 'prelude');
    while (1) {
        header_keyword(\$source, 'public');
        header_keyword(\$source, 'meta');
        last unless header_keyword(\$source, 'import');
        header_keyword(\$source, 'all');
        my @parts;
        while ($source =~ /\G(?:\x{ab}([^\x{bb}]*)\x{bb}|($id_first$id_rest*))/gc) {
            push @parts, $1 // $2;
            last unless $source =~ /\G$name_dot/gc;
        }
        last unless @parts;
        push @paths, encode_utf8(join('/', @parts) . '.lean');
        skip_header_space(\$source);
    }
    return @paths;
}

my (%imports, %importers);
sub read_imports {
    for my $path (keys %sha) {
        for my $imported (header_imports("proof/$path")) {
            next unless exists $sha{$imported};
            $imports{$path}{$imported} = 1;
            $importers{$imported}{$path} = 1;
        }
    }
}

sub read_model {
    return if %sha;
    read_sources();
    read_imports();
}

# The changed modules and every module that imports one, directly or not.
sub with_importers {
    my %rebuilt = map { $_ => 1 } @_;
    my @queue = keys %rebuilt;
    while (defined(my $name = shift @queue)) {
        for my $importer (keys %{ $importers{$name} // {} }) {
            next if $rebuilt{$importer};
            $rebuilt{$importer} = 1;
            push @queue, $importer;
        }
    }
    return %rebuilt;
}

# This machine's processors, or undef.
sub available_processors {
    my $processors = qx(nproc 2>/dev/null);
    chomp $processors;
    return $? == 0 && $processors =~ /\A[1-9][0-9]*\z/ ? $processors : undef;
}

sub estimate {
    my ($rebuilt, $processors, %interval) = @_;
    return 'no positive previous module timings' unless %interval;
    return 'could not determine the available processor count' unless defined $processors;
    my %weight = weights(%interval);

    my %pending = map { $_ => scalar keys %{ $imports{$_} // {} } } keys %sha;
    my @ready = grep { !$pending{$_} } keys %sha;
    my (%chain, %rebuild_chain);
    my ($work, $rebuild_work, $longest, $rebuild_longest, $visited) = (0, 0, 0, 0, 0);
    while (defined(my $name = shift @ready)) {
        my $weight = $weight{$name};
        my $rebuild_weight = $rebuilt->{$name} ? $weight : 0;
        my @parents = keys %{ $imports{$name} // {} };
        $work += $weight;
        $rebuild_work += $rebuild_weight;
        $chain{$name} = $weight + max(0, @chain{@parents});
        $rebuild_chain{$name} = $rebuild_weight + max(0, @rebuild_chain{@parents});
        $longest = max($longest, $chain{$name});
        $rebuild_longest = max($rebuild_longest, $rebuild_chain{$name});
        ++$visited;
        for my $importer (keys %{ $importers{$name} // {} }) {
            push @ready, $importer if --$pending{$importer} == 0;
        }
    }
    return 'the import graph has a cycle' if $visited != keys %sha;

    # Compare the estimates scaled by the processor count to keep the exact
    # one-third boundary in integer arithmetic.
    my $full_score = max($work, $processors * $longest);
    my $rebuild_score = max($rebuild_work, $processors * $rebuild_longest);
    return (undef, $rebuild_score, $full_score, $processors, scalar(keys %interval), $rebuild_longest);
}

# The sources the directory's build was made from, by path, or undef where it
# has no valid record.
sub read_record {
    my %kept;
    open my $in, '<', $record or return undef;
    while (my $line = <$in>) {
        $line =~ /^([0-9a-f]{40}) (.+)$/ or return undef;
        $kept{$2} = $1;
    }
    return \%kept;
}

sub changed_since {
    my ($kept) = @_;
    return grep { !defined $kept->{$_} || $kept->{$_} ne $sha{$_} } keys %sha;
}

sub classify {
    my ($plan, @files) = @_;
    read_sources();
    # A build from nothing builds every module, so nothing is kept. A restored
    # directory lacks the time of a module its build did not finish.
    my $kept = {};
    my %interval = kept_intervals();
    %interval = (%interval, stamp_intervals()) if $mode eq 'classify';
    $kept = read_record() if $mode eq 'classify';
    my %weight = weights(%interval);
    unless (@files || ($mode eq 'cold' ? %interval : defined $kept)) {
        write_times($plan, %weight);
        print "unknown\n";
        return;
    }
    read_imports();
    my @changed = changed_since($kept // {});
    my %rebuilt = with_importers(@changed);
    write_times($plan, map { $_ => $weight{$_} } keys %rebuilt);
    if (@files) {
        restrict_build(\%rebuilt, @files);
        my ($why, $score) = estimate(\%rebuilt, 4, %interval);
        # The median says little of a module that no build has timed: it may run
        # hundreds of programs.
        my $untimed = grep { !$interval{$_} } keys %rebuilt;
        print defined $why ? '-' : sprintf('%.3f', $score / 4000);
        print " $untimed ", join(' ', map { lake_target($_) } @files), "\n";
        return;
    }

    my $module_count = keys %sha;
    my $rebuild_count = keys %rebuilt;
    my $wide_by_count = 3 * $rebuild_count > $module_count;
    my ($unavailable, $rebuild_score, $full_score, $processors, $known_count) = estimate(\%rebuilt, scalar(available_processors()), %interval);
    my $wide_by_time = !defined $unavailable && 3 * $rebuild_score > $full_score;
    my $wide_by_limit = !defined $unavailable && $rebuild_score > 125_000 * $processors;
    printf "%d %d %d %s %s\n", $rebuild_count, scalar(@changed), $module_count,
        $wide_by_count || $wide_by_time || $wide_by_limit ? 'wide' : 'narrow',
        defined $unavailable ? '-' : sprintf('%.3f', $rebuild_score / ($processors * 1000));
    if (defined $unavailable) {
        print "using module count only; $unavailable\n";
        return;
    }
    my $reason = $mode eq 'cold' ? 'every module to build'
        : $wide_by_count ? 'wide by module count'
        : $wide_by_time ? 'wide by estimated time'
        : $wide_by_limit ? 'wide by estimated time over 125 s' : 'narrow by count and estimated time';
    printf "estimated rebuild %.3f s of %.3f s (%d processors, %d of %d previous module timings); %s\n",
        $rebuild_score / ($processors * 1000), $full_score / ($processors * 1000),
        $processors, $known_count, $module_count, $reason;
}

# The modules the build log reports failed, as their files.
sub failed_modules {
    my ($log) = @_;
    my %failed;
    open my $in, '<:raw', $log or die "read $log: $!\n";
    while (my $line = <$in>) {
        next unless $line =~ /^\xe2\x9c\x96 \[[0-9]+\/[0-9]+\] Building (\S+)/;
        (my $path = $1) =~ s/\xc2[\xab\xbb]//g;
        $path =~ s{\.}{/}g;
        $failed{"$path.lean"} = 1;
    }
    return %failed;
}

# The modules a build may have to make, with the milliseconds they last took.
sub read_plan {
    my ($plan) = @_;
    my %planned;
    open my $in, '<', $plan or die "read $plan: $!\n";
    while (my $line = <$in>) {
        $line =~ /^([0-9]+) (.+)$/ or die "$plan has the line $line";
        $planned{$2} = $1;
    }
    return %planned;
}

# A main build restored after a miss may be newer than the parts. Read
# GNU tar's C-locale escaped paths in extraction order, retaining the last
# writer of each file. Zero denotes the restored base.
my %writer;
sub read_overlay {
    return unless defined $ENV{WHITEFOOT_JOIN_LISTS};
    my $count = $ENV{WHITEFOOT_JOIN_LISTS};
    $count =~ /^\d+$/ or die "invalid extraction count\n";
    my %escape = (a => "\a", b => "\b", f => "\f", n => "\n", r => "\r", t => "\t", v => "\013", "\\" => "\\");
    for my $index (1 .. $count) {
        my $list = "$ENV{RUNNER_TEMP}/extracted-$index";
        open my $in, '<:raw', $list or die "read $list: $!\n";
        while (my $path = <$in>) {
            chomp $path;
            $path =~ s/\\([0-7]{3}|.)/exists $escape{$1} ? $escape{$1} : chr(oct($1))/ge;
            $writer{$path} = $index if $path =~ /\.(?:setup\.json|trace)\z/;
        }
        close $in or die "close $list: $!\n";
    }
    # Readers prefer the on-disk interval to prior timings. Remove positive
    # intervals spanning builds before the directory can be saved.
    for my $name (keys %sha) {
        my ($setup, $trace) = product_paths($name);
        next if ($writer{$setup} // 0) == ($writer{$trace} // 0);
        my ($a, $b) = stamps($name);
        next unless defined $a && defined $b && $b > $a;
        system('touch', '-m', '-r', "proof/$trace", "proof/$setup") == 0
            or die "cannot discard mixed timing for $name\n";
        ($a, $b) = stamps($name);
        defined $a && defined $b && $a == $b or die "mixed timing remains for $name\n";
    }
}

# Whether the files of a module say that it was made since the check began, or
# that the check neither had to make it nor began to.
sub finished_since {
    my ($name, $check, $planned) = @_;
    my ($setup, $trace) = stamps($name);
    if (defined $ENV{WHITEFOOT_JOIN_LISTS}) {
        my ($start, $end) = product_paths($name);
        return defined $trace && ($writer{$end} || !exists $planned->{$name} && !$writer{$start});
    }
    return defined $trace && ($trace >= $check || !exists $planned->{$name} && !(defined $setup && $setup >= $check));
}

sub partial {
    my ($check, $build, $plan, $log) = @_;
    read_sources();
    read_overlay();
    my %planned = read_plan($plan);
    my %failed = failed_modules($log);
    my (@unfinished, @compiling);
    my $now = Time::HiRes::time();
    for my $name (sort keys %sha) {
        my ($setup, $trace) = stamps($name);
        # A stage before the build may have built modules, so the check's
        # start decides what is finished.
        push @unfinished, $name unless finished_since($name, $check, \%planned);
        push @compiling, sprintf("%s %.0f", $name, $now - $setup)
            if defined $setup && $setup >= $build && !(defined $trace && $trace >= $build) && !$failed{$name};
    }
    read_imports();
    leave_out(\%planned, @unfinished);
    print "$_\n" for @compiling;
}

# Records every module but the unfinished ones, and prints `U S F R`.
sub leave_out {
    my ($planned, @unfinished) = @_;
    my %left = map { $_ => 1 } @unfinished;
    my @done = grep { !$left{$_} } keys %sha;
    write_record(@done);
    # A module that imports an unfinished one is unfinished too, so the roots
    # give the whole set back.
    my @roots = grep { !grep { $left{$_} } keys %{ $imports{$_} // {} } } @unfinished;
    printf "%d %.0f %d %s\n", scalar @unfinished, sum0(map { $planned->{$_} // 1000 } @unfinished) / 1000,
        scalar(grep { exists $planned->{$_} } @done),
        @roots ? join('.', sort map { module_hash($_) } @roots) : '-';
}

# What `lake --no-build build` says is out of date though all it needs is
# current: modules, objects and shared files, by Lake's names.
sub out_of_date {
    my ($log) = @_;
    my @named;
    open my $in, '<:raw', $log or die "read $log: $!\n";
    while (my $line = <$in>) {
        next unless $line =~ /^\xe2\x9c\x96 \[[0-9]+\/[0-9]+\] \S+ (\S+)/;
        push @named, $1 =~ s/\xc2[\xab\xbb]//gr;
    }
    return sort @named;
}

sub failed {
    my ($began, $plan, $lake, $parts) = @_;
    read_sources();
    read_overlay();
    read_imports();
    my %planned = read_plan($plan);
    my %failed = map { failed_modules($_) } glob("\Q$parts\E/*/logs/proof-build*.log");
    my %library = library();
    # No module of the library imports one outside it.
    my %waits = with_importers(keys %library);
    delete @waits{keys %library};
    # `held` is the first thing of the library that is out of date.
    my (%left, $held);
    if ($lake eq '-') {
        %left = map { $_ => 1 } grep { !finished_since($_, $began, \%planned) } keys %sha;
    } else {
        for my $named (out_of_date($lake)) {
            my ($module, $facet) = split /:/, $named, 2;
            my $path = $module =~ tr{.}{/}r . '.lean';
            # The library's own files are named after it, as its root is.
            $held //= $named if $library{$path};
            next if !exists $sha{$path};
            my %rebuilt = with_importers($path);
            delete $rebuilt{$path} if defined $facet;
            @left{keys %rebuilt} = values %rebuilt;
        }
        @left{keys %waits} = values %waits if defined $held;
    }
    my @unfinished = sort keys %left;
    leave_out(\%planned, @unfinished);
    my @broken = grep { $failed{$_} } @unfinished;
    my ($by) = grep { $library{$_} } @broken;
    $by //= $held;
    my %blocked;
    for my $module (@broken) {
        my %users = with_importers($module);
        $blocked{$_} //= $module for keys %users;
    }
    for my $name (@unfinished) {
        print $failed{$name} ? "failed $name\n"
            : defined $blocked{$name} ? "blocked $name $blocked{$name}\n"
            : $waits{$name} && defined $by ? "library $name $by\n"
            : "unreached $name\n";
    }
}

sub module_hash {
    my ($name) = @_;
    return substr(Digest::SHA::sha1_hex($name), 0, 8);
}

# The entries a check of this use may read, each with its key's parts.
sub parse_key {
    my ($key, $config, $use) = @_;
    my $tree = qr/[0-9a-f]{40,64}/;
    my $run = qr/a[0-9]+\.[0-9]+-/;
    $key =~ /\A(proof-lake-v2|fast-proof-v3)-\Q$config\E-(?:on-($run$tree)-|($run))?($tree)(?:-partial-([0-9]+)(?:-([0-9a-f]{8}(?:\.[0-9a-f]{8})*))?)?\z/ or return;
    my %entry = (key => $key, space => $1, base => $2, tree => $4, unfinished => $5, roots => $6);
    my $formal = $entry{space} eq 'proof-lake-v2';
    return if $formal ? defined $entry{unfinished} : $use ne 'fast' || defined $3;
    # Only a formal anchor can have differences on it.
    $entry{anchor} = $3 . $entry{tree} if defined $3;
    return \%entry;
}

# The cache's entries whose key begins with the prefix, as GitHub lists them.
sub list_caches {
    my ($prefix, $strict) = @_;
    require JSON::PP;
    my @listed;
    open my $list, '-|', 'gh', 'api', '--paginate', '--slurp',
        "repos/$ENV{GITHUB_REPOSITORY}/actions/caches?per_page=100&key=$prefix"
        or return (undef, "gh did not start: $!");
    my $text = do { local $/; <$list> };
    close $list or return (undef, 'gh ended with status ' . ($? >> 8));
    my $pages = eval { JSON::PP::decode_json($text // '') };
    return (undef, 'the list is not JSON') unless ref $pages eq 'ARRAY';
    return (undef, 'incomplete cache list') if $strict && !whole_list($pages);
    for my $page (@$pages) {
        return (undef, 'the list has no actions_caches') unless ref $page eq 'HASH' && ref $page->{actions_caches} eq 'ARRAY';
        push @listed, @{ $page->{actions_caches} };
    }
    return (\@listed, undef);
}

# Adds the entries of a list's pages that a run of $ref may read. Returns why the
# pages are not such a list, or undef.
sub read_pages {
    my ($pages, $config, $use, $ref, $entries) = @_;
    for my $page (@$pages) {
        return 'the list has no actions_caches' unless ref $page eq 'HASH' && ref $page->{actions_caches} eq 'ARRAY';
        for my $listed (@{ $page->{actions_caches} }) {
            # A run can restore only its own ref's entries and main's.
            next unless $listed->{ref} eq 'refs/heads/main' || $listed->{ref} eq $ref;
            my $entry = parse_key($listed->{key}, $config, $use) or next;
            @$entry{qw(id ref created_at)} = @$listed{qw(id ref created_at)};
            $entries->{ $entry->{key} } = $entry;
        }
    }
    return undef;
}

# A work may finish on the previous anchor. New starts from formal
# builds move to the current one. Leave older anchors to age out so a
# running join can still restore its exact key.
sub live_entries {
    my ($entries, $commit, $in_main) = @_;
    my @recent = sort {
        ($b->{created_at} // '') cmp ($a->{created_at} // '') || $b->{id} <=> $a->{id}
    } grep { $commit->{ $_->{tree} } || ($_->{space} eq 'proof-lake-v2' && $in_main->{ $_->{tree} }) } @$entries;
    my ($current, $previous) = grep { defined } map { $_->{anchor} } @recent;
    my $formal = 0;
    return [grep {
        if (!$_->{base}) {
            !$_->{anchor} || $_->{anchor} eq $current
        } elsif ($_->{space} eq 'fast-proof-v3') {
            $_->{base} eq ($current // '') || $_->{base} eq ($previous // '')
        } else {
            $_->{base} eq ($current // '') && ++$formal <= 10
        }
    } @recent];
}

sub list_entries {
    my ($config, $use) = @_;
    my %entries;
    for my $space ('proof-lake-v2', $use eq 'fast' ? 'fast-proof-v3' : ()) {
        my ($caches, $failure) = list_caches("$space-$config-");
        $failure //= read_pages([{ actions_caches => $caches }], $config, $use, $ENV{GITHUB_REF}, \%entries);
        return (undef, $failure) if defined $failure;
    }
    delete $entries{$ENV{MISSING}} if defined $ENV{MISSING};
    return ([values %entries], undef);
}

sub git_lines {
    my @command = @_;
    open my $out, '-|', 'git', @command or die "start git: $!\n";
    chomp(my @lines = <$out>);
    close $out or die "git @command failed\n";
    return @lines;
}

# The files under `proof/` that differ between two of its trees.
sub changed_files {
    local $/ = "\0";
    return git_lines('diff-tree', '-r', '-z', '--no-renames', '--name-only', @_);
}

# The distinct `proof/` trees of a commit and its history, or of what the
# arguments of `git rev-list` name, newest first, each
# with the newest commit that has it and its place in that order.
sub history {
    my (@revisions) = @_;
    my (@trees, %commit, %place);
    open my $out, '-|', 'bash', '-o', 'pipefail', '-c',
        'git rev-list "$@" -- | sed "s/.*/&:proof &/" | git cat-file --batch-check="%(objectname) %(rest)"', 'sh', @revisions
        or die "start git: $!\n";
    while (my $line = <$out>) {
        $line =~ /\A([0-9a-f]{40,64}) ([0-9a-f]{40,64})\n\z/ or next;
        next if $commit{$1};
        push @trees, $1;
        ($commit{$1}, $place{$1}) = ($2, scalar @trees);
    }
    close $out or die "the history of @revisions could not be read\n";
    return (\@trees, \%commit, \%place);
}

# The workflows check out one commit. The choice needs the commits before it
# and main's, and their trees, but no file of theirs.
sub fetch_history {
    my ($shallow) = git_lines('rev-parse', '--is-shallow-repository');
    my $have_main = system('git rev-parse --verify --quiet refs/remotes/origin/main > /dev/null') == 0;
    return if $shallow eq 'false' && $have_main;
    my ($head) = git_lines('rev-parse', 'HEAD');
    my $began = Time::HiRes::time();
    my $status = system('git', 'fetch', '--quiet', '--no-tags', '--filter=blob:none',
        ($shallow eq 'true' ? '--unshallow' : ()), 'origin', $head, '+refs/heads/main:refs/remotes/origin/main');
    printf "The history %s in %.1f s.\n", $status == 0 ? 'was fetched' : 'could not be fetched', Time::HiRes::time() - $began;
}

sub write_outputs {
    my @pairs = @_;
    open my $out, '>>', $ENV{GITHUB_OUTPUT} or die "write $ENV{GITHUB_OUTPUT}: $!\n";
    while (my ($name, $value) = splice @pairs, 0, 2) {
        print {$out} "$name<<END_OF_KEYS\n$value\nEND_OF_KEYS\n";
    }
    close $out or die "write $ENV{GITHUB_OUTPUT}: $!\n";
}

sub check_use {
    my ($use) = @_;
    $use eq 'formal' || $use eq 'fast' or die "a check is formal or fast, not '$use'\n";
}

# The entries that a check of $revision, whose sources are $tree, may start from,
# the one with the least work first, and the revision whose history has them. Each
# gets its `commit`, the modules to make (`rebuilt`), their number and the `cost`
# in milliseconds.
sub ranked_starts {
    my ($entries, $tree, $revision, $main) = @_;
    my $searched = $revision;
    my (undef, $commit, $place) = history($revision);
    my (undef, $in_main, $order) = defined $main ? history($main) : (undef, {}, {});
    $entries = live_entries($entries, $commit, $in_main);
    my @starts = grep { $commit->{ $_->{tree} } } @$entries;
    if (!@starts && defined $main) {
        $searched = $main;
        ($commit, $place) = ($in_main, $order);
        @starts = @$entries;
    }
    return ([], $searched) unless @starts;
    read_model();
    my %weight = weights(kept_intervals());
    my %changed;
    my %named = map { module_hash($_) => $_ } keys %sha;
    for my $start (@starts) {
        my $rebuilt = $changed{ $start->{tree} } //= do {
            my %set = with_importers(grep { exists $sha{$_} }
                $start->{tree} eq $tree ? () : changed_files($start->{tree}, $tree));
            \%set;
        };
        if (defined $start->{roots}) {
            my @roots = grep { exists $named{$_} } split /\./, $start->{roots};
            my %both = (%$rebuilt, with_importers(@named{@roots}));
            $rebuilt = \%both;
        }
        $start->{commit} = $commit->{ $start->{tree} };
        $start->{rebuilt} = $rebuilt;
        $start->{modules} = keys %$rebuilt;
        $start->{cost} = sum0(@weight{ keys %$rebuilt });
        $start->{cost} = max($start->{cost}, 1000 * $start->{unfinished})
            if defined $start->{unfinished} && !defined $start->{roots};
    }
    @starts = sort { $a->{cost} <=> $b->{cost} || defined($b->{base} // $b->{anchor}) <=> defined($a->{base} // $a->{anchor})
        || defined $a->{unfinished} <=> defined $b->{unfinished}
        || $place->{ $a->{tree} } <=> $place->{ $b->{tree} } || $b->{key} cmp $a->{key} } @starts;
    return (\@starts, $searched);
}

sub choose {
    my ($config, $use) = @_;
    check_use($use);
    my $began = Time::HiRes::time();
    fetch_history();
    my ($tree) = git_lines('rev-parse', 'HEAD:proof');
    my $main = 'refs/remotes/origin/main';
    my $have_main = system("git rev-parse --verify --quiet $main > /dev/null") == 0;
    my ($entries, $failure) = list_entries($config, $use);
    my ($key, $anchor, $kept) = ('', '', 'none');
    my $cost = '';
    if (defined $failure) {
        print "The kept builds could not be listed: $failure.\n";
        my $exact = "proof-lake-v2-$config-$tree";
        if (($ENV{MISSING} // '') ne $exact) {
            $key = $anchor = $exact;
            print "Asking for $key\n";
        }
    } else {
        my ($starts, $searched) = ranked_starts($entries, $tree, 'HEAD', $have_main ? $main : undef);
        my @same = grep { $_->{tree} eq $tree } @$starts;
        $kept = (grep { !defined $_->{unfinished} } @same) ? 'full'
            : @same ? 'partial-' . min(map { $_->{unfinished} } @same) : 'none';
        my @starts = @$starts;
        print "No kept build is of these sources' history; reading main's.\n" if $searched ne 'HEAD';
        splice @starts, 10 if @starts > 10;
        if (@starts) {
            $key = $starts[0]{key};
            $anchor = $starts[0]{base} ? "proof-lake-v2-$config-$starts[0]{base}" : $key;
            $cost = sprintf '%.0f', $starts[0]{cost} / 1000;
            printf "%s of %.12s: %d modules changed or import a change, %.0f s of work\n",
                $_->{key}, $_->{commit}, $_->{modules}, $_->{cost} / 1000 for @starts;
        } else {
            print "No kept build is of these sources' history or main's; the build starts from nothing.\n";
        }
    }
    printf "The start was chosen in %.1f s.\n", Time::HiRes::time() - $began;
    write_outputs(key => $key, anchor => $anchor, kept => $kept, cost => $cost);
}

# The modules that only the last machine builds, whatever a part builds: all but
# those that the roots of the shared library import, directly or not. To build a
# module of another library or a program, Lake first builds the whole of that
# precompiled library, so a machine given one would build every module. The
# roots only import others.
sub left_to_last {
    my %shared = library();
    delete @shared{library_roots()};
    return map { $_ => 1 } grep { !$shared{$_} } keys %sha;
}

sub library_roots { return grep { exists $sha{$_} } qw(Whitefoot.lean Fixtures.lean) }

# The modules of the shared library: its roots and what they import, directly or
# not.
sub library {
    return dependencies(library_roots());
}

sub dependencies {
    my @queue = @_;
    my %library = map { $_ => 1 } @queue;
    while (defined(my $name = shift @queue)) {
        push @queue, grep { !$library{$_}++ } keys %{ $imports{$name} // {} };
    }
    return %library;
}

# The default roots and the Fixtures glob in proof/lakefile.lean. A source
# under Whitefoot/ can exist without any target importing it.
sub files {
    read_model();
    my %built = dependencies(grep { exists $sha{$_} }
        qw(Whitefoot.lean StandardAxioms.lean Coverage.lean Theorems.lean Runs.lean Syntax.lean),
        grep { m{\AFixtures(?:/|\.lean\z)} } keys %sha);
    my $tests = $ENV{TESTS} // '';
    my %seen;
    my @files;
    my $only = 'true';
    for my $name ($tests =~ /\n/ ? split(/\n/, $tests) : split(/\s+/, $tests)) {
        $name =~ s/^\s+|\s+$//g;
        next unless length $name;
        unless ($name =~ m{\Aproof/}) {
            $only = 'false';
            next;
        }
        if ($name =~ m{\Aproof/([\w'!?-]+(?:/[\w'!?-]+)*\.lean)\z} && $built{$1} && !-l $name) {
            push @files, $1 unless $seen{$1}++;
        } else {
            print "No test is named $name\n";
        }
    }
    write_outputs(files => join(' ', @files), only_files => $only);
}

sub lake_target {
    my ($path) = @_;
    return '+' . ($path =~ s/\.lean\z//r =~ tr{/}{.}r);
}

sub restrict_build {
    my ($rebuilt, @files) = @_;
    my %needed = dependencies(@files);
    delete $rebuilt->{$_} for grep { !$needed{$_} } keys %$rebuilt;
}

sub report {
    require JSON::PP;
    read_model();
    my $done = read_record() // {};
    my %files;
    for my $path (@_) {
        my %needed = dependencies($path);
        $files{$path} = { needs => [sort keys %needed], built => ($done->{$path} // '') eq $sha{$path} ? 1 : 0 };
    }
    print JSON::PP->new->encode(\%files);
}

# A machine builds the modules assigned to it and every module to rebuild that
# they import, so one may be built on several machines. Of the modules not left
# to the last machine, only those that no other such module imports are assigned,
# the heaviest first, each to the machine that then has the least to build. Moves
# away from the fullest machine follow while they help. Ties go by name and
# number, so that the same model always gives the same division.
sub divide {
    my ($rebuilt, $machines, $weight) = @_;
    my %last = left_to_last();
    my %closure;
    my $close;
    $close = sub {
        no warnings 'recursion';
        my ($name) = @_;
        return $closure{$name} //= do {
            my %set = $rebuilt->{$name} ? ($name => 1) : ();
            for my $imported (keys %{ $imports{$name} // {} }) {
                $set{$_} = 1 for keys %{ $close->($imported) };
            }
            \%set;
        };
    };
    my @leaves = grep {
        !$last{$_} && !grep { !$last{$_} } keys %{ $importers{$_} // {} }
    } sort keys %$rebuilt;
    my %whole = map { $_ => sum0(@$weight{ keys %{ $close->($_) } }) } @leaves;
    @leaves = sort { $whole{$b} <=> $whole{$a} || $a cmp $b } @leaves;

    # For each machine its leaves, how many of them need each module, and the
    # milliseconds of the modules it builds.
    my @machine = map { +{ leaves => {}, needs => {}, load => 0 } } 1 .. $machines;
    my $added = sub {
        my ($to, $leaf) = @_;
        return $to->{load} + sum0(map { $to->{needs}{$_} ? 0 : $weight->{$_} } keys %{ $closure{$leaf} });
    };
    my $put = sub {
        my ($to, $leaf) = @_;
        $to->{load} = $added->($to, $leaf);
        $to->{leaves}{$leaf} = 1;
        ++$to->{needs}{$_} for keys %{ $closure{$leaf} };
    };
    for my $leaf (@leaves) {
        my @loads = map { $added->($_, $leaf) } @machine;
        my $least = min(@loads);
        my ($to) = grep { $loads[$_] == $least } 0 .. $#machine;
        $put->($machine[$to], $leaf);
    }
    for (1 .. 300) {
        my ($full) = sort { $machine[$b]{load} <=> $machine[$a]{load} || $a <=> $b } 0 .. $#machine;
        my $from = $machine[$full];
        my @best;
        for my $leaf (sort keys %{ $from->{leaves} }) {
            my $freed = sum0(map { $from->{needs}{$_} == 1 ? $weight->{$_} : 0 } keys %{ $closure{$leaf} });
            next unless $freed;
            for my $other (grep { $_ != $full } 0 .. $#machine) {
                my $fullest = max($from->{load} - $freed, $added->($machine[$other], $leaf));
                @best = ($fullest, $leaf, $other, $freed) if $fullest < ($best[0] // $from->{load});
            }
        }
        last unless @best;
        my (undef, $leaf, $other, $freed) = @best;
        delete $from->{leaves}{$leaf};
        --$from->{needs}{$_} for keys %{ $closure{$leaf} };
        $from->{load} -= $freed;
        $put->($machine[$other], $leaf);
    }

    my %left = map { $_ => 1 } grep { !$last{$_} } keys %$rebuilt;
    # A machine with no module is left out: a build that names no target
    # builds everything.
    @machine = grep { %{ $_->{leaves} } } @machine;
    for my $one (@machine) {
        $one->{modules} = { map { $_ => 1 } grep { $one->{needs}{$_} } keys %{ $one->{needs} } };
        delete @left{ keys %{ $one->{modules} } };
    }
    die 'no machine builds ' . join(' ', sort keys %left) . "\n" if %left;
    return @machine;
}

sub joined {
    my ($plan) = @_;
    read_sources();
    read_imports();
    my %last = left_to_last();
    my %planned = read_plan($plan);
    my @left = grep { $last{$_} } keys %planned;
    write_record(grep { !($last{$_} && exists $planned{$_}) } keys %sha);
    printf "%d %.0f %d\n", scalar @left, sum0(@planned{@left}) / 1000, keys(%planned) - @left;
}

# The modules to rebuild from the entry KEY, the known times, and why one machine
# builds them all, where one does.
sub to_divide {
    my ($key, $machines, $seconds, @files) = @_;
    $machines =~ /\A[1-9][0-9]*\z/ && $seconds =~ /\A[0-9]+\z/
        or die "split takes whole numbers, not '$machines' and '$seconds'\n";
    my $processors = 4;
    read_sources();
    read_imports();
    my @changed = keys %sha;
    if ($key ne '') {
        my ($tree, $unfinished) = $key =~ /-([0-9a-f]{40,64})(-partial-[0-9]+(?:-[0-9a-f.]+)?)?\z/ or die "the key $key names no tree\n";
        my $kept = defined $unfinished ? read_record() : undef;
        if (defined $kept) {
            @changed = changed_since($kept);
        } else {
            my ($checked) = git_lines('rev-parse', 'HEAD:proof');
            @changed = grep { exists $sha{$_} } $tree eq $checked ? () : changed_files($tree, $checked);
        }
    }
    my %rebuilt = with_importers(@changed);
    restrict_build(\%rebuilt, @files) if @files;
    my %interval = kept_intervals();
    my ($why, $score) = estimate(\%rebuilt, $processors, %interval);
    $why //= under_limit($score, $processors, $seconds);
    return (\%rebuilt, \%interval, $why);
}

sub under_limit {
    my ($score, $processors, $seconds) = @_;
    return undef if $score >= 1000 * $processors * $seconds;
    return sprintf 'the build is estimated at %.0f s, under %d s', $score / (1000 * $processors), $seconds;
}

sub split_build {
    my ($key, $machines, $seconds) = @_;
    my $processors = 4;
    my ($rebuilt, $interval, $why) = to_divide($key, $machines, $seconds);
    my %rebuilt = %$rebuilt;
    my %interval = %$interval;
    my @machines;
    if (!defined $why) {
        my %weight = weights(%interval);
        @machines = divide(\%rebuilt, $machines, \%weight);
        $why = 'only files that the last machine builds changed';
    }
    print "One machine builds it all: $why.\n" unless @machines;
    my (@targets, @estimates);
    for my $number (0 .. $#machines) {
        my $one = $machines[$number];
        my (undef, $own) = estimate($one->{modules}, $processors, %interval);
        push @estimates, sprintf '%.3f', $own / (1000 * $processors);
        push @targets, join ' ', map { s/\.lean\z//r =~ tr{/}{.}r =~ s/\A/+/r } sort keys %{ $one->{leaves} };
        printf "Machine %d builds %d of %d modules in an estimated %.0f s.\n",
            $number, scalar keys %{ $one->{modules} }, scalar keys %rebuilt, $estimates[-1];
    }
    require JSON::PP;
    my $json = JSON::PP->new;
    write_outputs(
        parts => $json->encode([0 .. $#machines]),
        targets => $json->encode(\@targets),
        estimates => $json->encode(\@estimates),
    );
}

# The seconds from the end of a module on one machine to its use on another
# (proof-share.pl and the action proof-share).
use constant EXCHANGE => 15;

# Gives each module of $needs, which maps it to the modules to rebuild that it
# imports, to the machine where it ends first when what another machine makes
# comes EXCHANGE seconds later. A module takes its weight times the number of
# its machine in $speeds. The longest remaining chain goes first, so what a
# module imports is placed before it. Where $fixed names the machine of each
# module, only the ends are worked out. Returns the machine and the end of each.
sub place {
    my ($speeds, $weight, $order, $needs, $fixed) = @_;
    my @processors = map { [(0) x 4] } @$speeds;
    my (%machine, %end);
    for my $name (@$order) {
        my @best;
        for my $number ($fixed ? $fixed->{$name} : 0 .. $#$speeds) {
            my $ready = max(0, map { $end{$_} + ($machine{$_} == $number ? 0 : 1000 * EXCHANGE) } @{ $needs->{$name} });
            # The processor that is free last by then, or else first.
            my $free = $processors[$number];
            my @idle = grep { $free->[$_] <= $ready } 0 .. $#$free;
            my ($one) = @idle ? sort { $free->[$b] <=> $free->[$a] || $a <=> $b } @idle
                : sort { $free->[$a] <=> $free->[$b] || $a <=> $b } 0 .. $#$free;
            my $end = max($ready, $free->[$one]) + $weight->{$name} * $speeds->[$number];
            @best = ($end, $number, $one) if !@best || $end < $best[0];
        }
        ($end{$name}, $machine{$name}, my $one) = @best;
        $processors[ $machine{$name} ][$one] = $end{$name};
    }
    return (\%machine, \%end);
}

# The division of the modules of $weight over one machine for each number of
# $speeds, so that each module is made once: the lines of the plan, and the
# targets and the estimate of each machine. With $leave, a machine that gets no
# module is left out.
sub division {
    my ($weight, $speeds, $leave) = @_;
    my (%needed, %tail);
    my %needs = map { my $name = $_; $name => [grep { exists $weight->{$_} } sort keys %{ $imports{$name} // {} }] } keys %$weight;
    for my $name (sort keys %needs) { push @{ $needed{$_} }, $name for @{ $needs{$name} } }
    my $tail;
    $tail = sub {
        no warnings 'recursion';
        my ($name) = @_;
        return $tail{$name} //= $weight->{$name} + max(0, map { $tail->($_) } @{ $needed{$name} // [] });
    };
    my @order = sort { $tail->($b) <=> $tail->($a) || $a cmp $b } sort keys %needs;
    my ($machine, $end) = place($speeds, $weight, \@order, \%needs);
    # A build that names no target builds everything, so a machine with no module
    # takes the least urgent one of the machine that has the most.
    my $moved;
    for my $number ($leave ? () : 0 .. $#$speeds) {
        my %count;
        ++$count{$_} for values %$machine;
        next if $count{$number};
        my ($full) = sort { $count{$b} <=> $count{$a} || $a <=> $b } keys %count;
        last if !defined $full || $count{$full} < 2;
        my ($least) = grep { $machine->{$_} == $full } reverse @order;
        $machine->{$least} = $number;
        $moved = 1;
    }
    ($machine, $end) = place($speeds, $weight, \@order, \%needs, $machine) if $moved;
    # Lean reads what a module imports through others too, so a machine takes
    # every module that its own import, directly or not.
    my %taken;
    for my $number (0 .. $#$speeds) {
        my @queue = grep { $machine->{$_} == $number } @order;
        my %seen = map { $_ => 1 } @queue;
        while (defined(my $name = shift @queue)) {
            push @queue, grep { !$seen{$_}++ } @{ $needs{$name} };
        }
        $taken{$_} = 1 for grep { $machine->{$_} != $number } keys %seen;
    }
    my @plan = map { sprintf "%05d %d %s %s\n", $_, $machine->{ $order[$_] }, $taken{ $order[$_] } ? 'shared' : 'own', $order[$_] } 0 .. $#order;
    my @machines;
    for my $number (0 .. $#$speeds) {
        my @own = grep { $machine->{$_} == $number } @order or next;
        push @machines, {
            number => $number,
            modules => scalar @own,
            estimate => sprintf('%.3f', max(@$end{@own}) / 1000),
            targets => join(' ', map { lake_target($_) }
                sort grep { !grep { $machine->{$_} == $number } @{ $needed{$_} // [] } } @own),
        };
    }
    return (\@plan, \@machines);
}

# Small modules that every machine compiles before the division to tell its
# speed. They import only Lean's library, so they need nothing built. The bounds
# are those of the sample that was measured
# (research/investigations/test-economy/lean-machine-speeds.md).
sub sample {
    my ($interval) = @_;
    my %library = library();
    my ($total, @sample) = (0);
    for my $name (sort { $interval->{$b} <=> $interval->{$a} || $a cmp $b }
        grep { $library{$_} && !%{ $imports{$_} // {} } && $interval->{$_} <= 1500 } keys %$interval) {
        next if $total + $interval->{$name} > 4500;
        $total += $interval->{$name};
        push @sample, $name;
        last if @sample == 4;
    }
    return @sample;
}

# The division over at most $machines machines, all as fast: the milliseconds of the
# modules they make and what each gets, or else why one machine builds them all.
sub equal_division {
    my ($rebuilt, $interval, $machines, $named) = @_;
    my %last = $named ? () : left_to_last();
    my %all = weights(%$interval);
    my %weight = map { $_ => $all{$_} } grep { !$last{$_} } keys %$rebuilt;
    return ({}, [], 'only files that the last machine builds changed') unless %weight;
    # A machine that would end nothing sooner is left out.
    my $used = @{ (division(\%weight, [(1) x $machines], 1))[1] };
    # One machine would only be a stop before the last one, which builds all.
    return ({}, [], 'a second machine would not end it sooner') if $used < 2;
    return (\%weight, (division(\%weight, [(1) x $used]))[1]);
}

# Decides whether several machines build, and gives them what they divide by.
sub share {
    my ($key, $machines, $seconds, $base, @files) = @_;
    my ($rebuilt, $interval, $why) = to_divide($key, $machines, $seconds, @files);
    my ($weight, $equal) = ({}, []);
    ($weight, $equal, $why) = equal_division($rebuilt, $interval, $machines, scalar @files) if !defined $why;
    my %weight = %$weight;
    my @equal = @$equal;
    my %sample_times = @files ? (map { $_ => $interval->{$_} } grep { exists $weight{$_} } keys %$interval) : %$interval;
    my @sample = @equal ? sample(\%sample_times) : ();
    open my $out, '>', $base or die "write $base: $!\n";
    if (@equal) {
        printf {$out} "machines %d\n", scalar @equal;
        print {$out} "sample $_\n" for @sample;
        # Ask Lake to verify even a named target estimated to be current.
        print {$out} "check $_\n" for grep { !exists $weight{$_} } @files;
        print {$out} "$weight{$_} $_\n" for sort keys %weight;
    }
    close $out or die "write $base: $!\n";
    if (@equal) {
        printf "Machine %d would make %d of %d modules, the last after an estimated %.0f s, if all were as fast.\n",
            $_->{number}, $_->{modules}, scalar keys %$rebuilt, $_->{estimate} for @equal;
        print @sample ? "Each machine tells its speed by @sample.\n"
            : "::warning::No small module of the model imports only Lean's library, so the machines are taken as equally fast.\n";
    } else {
        print "One machine builds it all: $why.\n";
    }
    require JSON::PP;
    write_outputs(parts => JSON::PP->new->encode([map { $_->{number} } @equal]));
}

# The division by the speeds that the machines measured.
sub assign {
    my ($base, $speeds, $file) = @_;
    my ($machines, %weight, %seconds, @check);
    open my $in, '<', $base or die "read $base: $!\n";
    while (my $line = <$in>) {
        if ($line =~ /\Amachines ([1-9][0-9]*)\n\z/) { $machines = $1 }
        elsif ($line =~ /\A([1-9][0-9]*) (.+)\n\z/) { $weight{$2} = $1 }
        elsif ($line =~ /\Acheck (.+)\n\z/) { push @check, lake_target($1) }
        elsif ($line !~ /\Asample .+\n\z/) { die "$base has the line $line" }
    }
    defined $machines && %weight or die "$base divides nothing\n";
    open $in, '<', $speeds or die "read $speeds: $!\n";
    while (my $line = <$in>) {
        $line =~ /\A([0-9]+) ([0-9]+(?:\.[0-9]+)?)\n\z/ && $1 < $machines && $2 > 0 or die "$speeds has the line $line";
        $seconds{$1} = $2;
    }
    # A machine's speed is its seconds over the geometric mean of those known.
    # One that said nothing is taken to be as slow as the slowest that did.
    my $mean = %seconds ? exp(sum0(map { log $seconds{$_} } sort { $a <=> $b } keys %seconds) / keys %seconds) : 1;
    my $slowest = %seconds ? max(values %seconds) : 1;
    my @speeds = map { ($seconds{$_} // $slowest) / $mean } 0 .. $machines - 1;
    @speeds = (1) x $machines if !grep { $_ != $speeds[0] } @speeds;
    read_sources();
    read_imports();
    my ($plan, $division) = division(\%weight, \@speeds);
    $division->[0]{targets} .= " $_" for @check;
    @$division == $machines or die "the plan has no module for a machine\n";
    require JSON::PP;
    open my $out, '>', $file or die "write $file: $!\n";
    print {$out} JSON::PP->new->canonical->encode({
        speeds => [map { sprintf '%.3f', $_ } @speeds],
        plan => join('', @$plan),
        targets => [map { $_->{targets} } @$division],
        estimates => [map { $_->{estimate} } @$division],
    });
    close $out or die "write $file: $!\n";
    printf "Machine %d takes %.2f times the mean and makes %d of %d modules, the last after an estimated %.0f s%s.\n",
        $_->{number}, $speeds[ $_->{number} ], $_->{modules}, scalar keys %weight, $_->{estimate},
        exists $seconds{ $_->{number} } ? '' : '; it told no speed' for @$division;
}

sub keep {
    my ($logs, $config, $use, $kept, $matched) = @_;
    check_use($use);
    my ($tree) = git_lines('rev-parse', 'HEAD:proof');
    my $read = sub {
        open my $in, '<', "$logs/$_[0]" or return undef;
        local $/;
        return <$in> // '';
    };
    my ($label, $status) = ($read->('stages') // '') =~ /^(proof-build\S*) ([0-9]+)$/m;
    my $passed = defined $status && $status == 0;
    # A driver older than build-class says a small rebuild by its label.
    my $class = $read->('build-class') // (($label // '') eq 'proof-build-cached' ? 'narrow' : 'wide');
    chomp $class;
    # Even if every requested target passed, only a whole build can pass.
    $passed = 0 if $class eq 'files' || $class eq 'files-narrow';
    $class = 'narrow' if $class eq 'files-narrow';
    # A driver older than the partial record leaves no such file.
    my $unfinished = $read->('unfinished') // '';
    chomp $unfinished;
    # How many modules it had to make the build finished; a driver older than
    # the count leaves no such file.
    my $finished = $read->('finished') // '';
    chomp $finished;
    my $restored = parse_key($matched, $config, $use);
    if ($restored && $restored->{tree} eq $tree) {
        my $left = $restored->{unfinished};
        if (!defined $left) {
            $kept = 'full';
        } elsif ($kept ne 'full') {
            $kept = 'partial-' . min($left, $kept =~ /\Apartial-([0-9]+)\z/ ? $1 : ());
        }
    }
    # The unfinished seconds of the most complete failed build of these sources.
    my ($held) = $kept =~ /\Apartial-([0-9]+)\z/;
    my $from_failed = $restored && defined $restored->{unfinished};
    my $stopped = defined $status && $status == 124;
    my $base = $restored && ($restored->{base} // $restored->{anchor});
    my $suffix = $base ? "on-$base-$tree"
        : $use eq 'formal' && $passed ? "a$ENV{GITHUB_RUN_ID}.$ENV{GITHUB_RUN_ATTEMPT}-$tree" : $tree;
    my ($key, $why) = ('');
    if (!defined $status) {
        $why = 'the build did not run';
    } elsif ($kept eq 'full') {
        $why = 'the cache holds a passed build of these sources';
    } elsif ($use eq 'formal') {
        $passed ? ($key = "proof-lake-v2-$config-$suffix") : ($why = 'the build failed');
    } elsif ($passed) {
        # What a failed build left to do is kept when done, however small, or
        # every later check that starts from the failed one would do it again.
        $class ne 'narrow' || $from_failed ? ($key = "fast-proof-v3-$config-$suffix") : ($why = 'the rebuild was small');
    } elsif ($class eq 'narrow' && !$stopped) {
        $why = 'the rebuild was small';
    } elsif ($unfinished !~ /\A[0-9]+\z/) {
        $why = 'the build failed and left no record of what it finished';
    } elsif ($finished eq '0') {
        $why = 'the build finished no module it had to make';
    } elsif (defined $held && $unfinished >= $held) {
        $why = 'the cache holds a failed build of these sources that finished as much or more';
    } else {
        $key = "fast-proof-v3-$config-$suffix-partial-$unfinished";
        # A driver older than the roots leaves no such file.
        my $roots = $read->('unfinished-roots') // '';
        chomp $roots;
        $key .= "-$roots"
            if $roots =~ /\A[0-9a-f]{8}(?:\.[0-9a-f]{8})*\z/ && length("$key-$roots") <= 512;
    }
    remove_tree('proof/.lake/build/bin') if $key ne '';
    print $key eq '' ? "The build directory is not kept: $why.\n" : "The build directory is kept as $key.\n";
    write_outputs(key => $key, passed => $passed ? 'true' : 'false');
}

# The `proof/` trees that only commits of the work of a commit have, among its
# commits off main, and that no commit of main has.
sub superseded_trees {
    my ($revision, $in_main) = @_;
    my $main = 'refs/remotes/origin/main';
    my ($work) = git_lines('log', '-1', '--format=%(trailers:key=Work,valueonly,separator=%x2C)', $revision, '--');
    return {} if !$work;
    # The work of each commit off main, empty where its message names none.
    my %work = map { (split /\t/, $_, 2) }
        git_lines('log', '--format=%H%x09%(trailers:key=Work,valueonly,separator=%x2C)', "$main..$revision", '--');
    my @commits = keys %work;
    my %owners;
    if (@commits) {
        open my $out, '-|', 'sh', '-c',
            'printf "%s:proof %s\\n" "$@" | git cat-file --batch-check="%(objectname) %(rest)"', 'sh',
            map { ($_, $_) } @commits or die "start git: $!\n";
        while (my $line = <$out>) {
            $line =~ /\A([0-9a-f]{40,64}) ([0-9a-f]{40,64})\n\z/ or next;
            $owners{$1}{ $work{$2} } = 1;
        }
        close $out or die "the history of $revision could not be read\n";
    }
    return { map { $_ => 1 } grep { !$in_main->{$_} && join("\n", keys %{ $owners{$_} }) eq $work } keys %owners };
}

sub sweep {
    my ($saved, $revision) = @_;
    my ($shallow) = git_lines('rev-parse', '--is-shallow-repository');
    die "the history is shallow\n" if $shallow ne 'false';
    my (@entries, %formal);
    # Look for the anchors after listing the differences that need them.
    for my $space ('fast-proof-v3', 'proof-lake-v2') {
        my ($listed, $failure) = list_caches("$space-", 1);
        if (defined $failure) {
            print "No kept build is deleted: they could not be listed: $failure.\n";
            return;
        }
        for my $cache (@$listed) {
            next unless $cache->{ref} eq $ENV{GITHUB_REF} || $cache->{ref} eq 'refs/heads/main';
            my ($config) = $cache->{key} =~ /\A$space-([^-]+-[^-]+)-/ or next;
            my $entry = parse_key($cache->{key}, $config, 'fast') or next;
            @$entry{qw(config id created_at)} = ($config, @$cache{qw(id created_at)});
            if ($space eq 'proof-lake-v2') {
                next unless $entry->{anchor};
                return unless defined $entry->{created_at};
                push @{ $formal{$config} }, $entry;
            } elsif ($cache->{ref} eq $ENV{GITHUB_REF}) {
                push @entries, $entry;
            }
        }
    }
    my (undef, $in_main) = history('refs/remotes/origin/main');
    # The works' commits off main that remote branches hold, by their sources. A
    # trial merge names no work, and may have the sources of a work's own commit.
    my (undef, $commit, $place) = history('--date-order', '--grep=^Work: ', '--remotes', '--not', 'refs/remotes/origin/main');
    my @kept = map { { %$_, commit => $commit->{ $_->{tree} } } }
        sort { $place->{ $a->{tree} } <=> $place->{ $b->{tree} } || $a->{key} cmp $b->{key} }
        grep { !$in_main->{ $_->{tree} } && $commit->{ $_->{tree} } && $_->{key} ne ($saved // '') } @entries;
    if (defined $saved) {
        my ($entry) = grep { $_->{key} eq $saved } @entries;
        return unless $entry;
        unshift @kept, { %$entry, commit => $revision };
    }
    printf "%d kept builds, %d of sources main has, %d of no work's commit on a branch now.\n", scalar @entries,
        scalar(grep { $in_main->{ $_->{tree} } } @entries),
        scalar(grep { !$in_main->{ $_->{tree} } && !$commit->{ $_->{tree} } && $_->{key} ne ($saved // '') } @entries);
    # Check every successor before deleting anything. A late save may
    # already have lost its anchor by the time this job lists the cache.
    @kept = grep {
        my $entry = $_;
        my (undef, $own) = history($entry->{commit}, '--not', 'refs/remotes/origin/main');
        my $anchors = $formal{$entry->{config}} // [];
        grep { $_ == $entry } @{ live_entries([$entry, @$anchors], $own, $in_main) }
    } @kept;
    # Newest first, and an entry that is deleted supersedes nothing after that,
    # so that two entries never delete each other.
    my %gone;
    for my $kept (@kept) {
        next if $gone{ $kept->{key} };
        my $trees = superseded_trees($kept->{commit}, $in_main);
        for my $entry (@entries) {
            next if $gone{ $entry->{key} };
            next if $entry->{key} eq $kept->{key} || !$trees->{ $entry->{tree} };
            # A work that has come to main's configuration (CONFIG) does not go back to an
            # earlier one. One that tries a configuration of its own may.
            next if $entry->{config} ne $kept->{config}
                && ($entry->{tree} eq $kept->{tree} || $kept->{config} ne ($ENV{CONFIG} // ''));
            # Two checks of the same sources may finish in either order: of them,
            # a build supersedes only one that finished no more than it did, and a
            # whole one no difference: the conversion deletes the whole one.
            next if $entry->{tree} eq $kept->{tree} && (!defined $entry->{unfinished} || $entry->{base} && !$kept->{base}
                || defined $kept->{unfinished} && $entry->{unfinished} < $kept->{unfinished});
            $gone{ $entry->{key} } = 1;
            my $status = system('gh', 'api', '--method', 'DELETE',
                "repos/$ENV{GITHUB_REPOSITORY}/actions/caches/$entry->{id}");
            print $status == 0 ? "Deleted $entry->{key}.\n" : "$entry->{key} could not be deleted.\n";
        }
    }
}

# The output of `git cat-file` with @options, asked for each of $names.
sub git_objects {
    my ($names, @options) = @_;
    return git_given($names, 'cat-file', @options);
}

# The output of the Git command given $lines. They go through a file, as a pipe to
# and from one program can block.
sub git_given {
    my ($lines, @command) = @_;
    open my $in, '+>', undef or die "make a temporary file: $!\n";
    print {$in} "$_\n" for @$lines;
    seek $in, 0, 0 or die "rewind a temporary file: $!\n";
    my $pid = open(my $out, '-|') // die "start git: $!\n";
    if (!$pid) {
        open STDIN, '<&', $in or die "read a temporary file: $!\n";
        exec 'git', @command or die "start git: $!\n";
    }
    binmode $out;
    return $out;
}

# Reads the model from the objects of $commit, regular files alone: the modules
# with their imports, and the text of the other files named, by path.
sub read_commit {
    my ($commit, @others) = @_;
    my %wanted = map { $_ => 1 } @others;
    my @files;
    {
        local $/ = "\0";
        for my $line (git_lines('ls-tree', '-r', '-z', '--full-tree', $commit, '--', 'proof', @others)) {
            my ($type, $object, $path) = $line =~ /\A100[0-7]{3} (blob) ([0-9a-f]+)\t(.+)\z/s or next;
            my $module = $path =~ m{\Aproof/.+\.lean\z}s && $path ne 'proof/lakefile.lean' && $path !~ m{/\.lake/};
            push @files, [$path, $object, $module] if $module || $wanted{$path};
        }
    }
    my %text;
    my $objects = git_objects([map { $_->[1] } @files], '--batch');
    for my $file (@files) {
        my ($path, $object, $module) = @$file;
        my $head = <$objects> // '';
        my ($size) = $head =~ /\A\Q$object\E blob ([0-9]+)\n\z/ or die "the object of $path is missing\n";
        my $text = '';
        (read($objects, $text, $size + 1) // -1) == $size + 1 or die "the object of $path could not be read\n";
        chop $text;
        $text{$path} = $text if $wanted{$path};
        next unless $module;
        $sha{ substr $path, length 'proof/' } = $object;
        $commit_imports{$path} = [imports_of($text)];
    }
    close $objects or die "git cat-file failed\n";
    read_imports();
    return \%text;
}

# The files that each module named in the text of a proof/fixture-inputs reads.
sub inputs_of {
    my ($text) = @_;
    my %inputs;
    for my $line (split /\n/, $text) {
        my ($path, @names) = split ' ', $line;
        push @{ $inputs{$_} }, $path =~ s/^\?//r for @names;
    }
    return \%inputs;
}

# The object of each of @paths that is a file in $tree. It asks for no file's
# contents, which a repository may lack.
sub objects_in {
    my ($tree, @paths) = @_;
    local $/ = "\0";
    return map { /\A1[0-7]+ blob ([0-9a-f]+)\t(.+)\z/s ? ($2 => $1) : () }
        git_lines('ls-tree', '-z', '--full-tree', $tree, '--', @paths);
}

# The modules whose listed inputs differ, as paths or in contents, between $commit
# and some commit of the history of $searched whose `proof/` is $tree, and all
# that import one. $text is the list of $commit.
sub input_readers {
    my ($text, $commit, $searched, $tree) = @_;
    my $inputs = inputs_of($text);
    my $listed = 'fixture-inputs';
    my %list = objects_in($tree, $listed);
    my $kept = '';
    if (defined $list{$listed}) {
        my $object = git_objects([$list{$listed}], '--batch');
        my $head = <$object> // '';
        $head =~ / blob [0-9]+\n\z/ or die "the repository lacks proof/fixture-inputs of the kept build\n";
        $kept = do { local $/; <$object> } // '';
        close $object or die "git cat-file failed\n";
    }
    $kept = inputs_of($kept);
    my %paths = map { $_ => 1 } map { @$_ } values %$inputs, values %$kept;
    my @paths = sort keys %paths or return;

    my @commits = git_lines('rev-list', $searched, '--');
    my $trees = git_objects(["$commit^{tree}", map { ("$_:proof", "$_^{tree}") } @commits], '--batch-check=%(objectname)');
    chomp(my ($own, @trees) = <$trees>);
    close $trees or die "git cat-file failed\n";
    my %whole = map { $trees[2 * $_] eq $tree ? ($trees[2 * $_ + 1] => 1) : () } 0 .. $#commits;

    # Each such commit's files are those of $commit but for what differs.
    my %now = objects_in($commit, @paths);
    my @then;
    my $changes = git_given([map { "$_ $own" } sort keys %whole],
        qw(--literal-pathspecs -c core.quotePath=false diff-tree --stdin -r --raw --no-abbrev --no-renames --), @paths);
    while (my $line = <$changes>) {
        if ($line =~ /\A[0-9a-f]+ [0-9a-f]+\n\z/) {
            push @then, {%now};
        } elsif (@then && $line =~ /\A:([0-7]+) [0-7]+ ([0-9a-f]+) [0-9a-f]+ [A-Z]\t(.+)\n\z/) {
            my ($mode, $object, $path) = ($1, $2, $3);
            if ($mode =~ /\A1[02]/) { $then[-1]{$path} = $object } else { delete $then[-1]{$path} }
        } else {
            die "git diff-tree said: $line";
        }
    }
    close $changes && @then == keys %whole or die "git diff-tree failed\n";

    my $read = sub {
        my ($paths, $objects) = @_;
        return join "\n", map { exists $objects->{$_} ? "$_ $objects->{$_}" : () } @{ $paths // [] };
    };
    my %differs;
    for my $name (keys %{ { %$inputs, %$kept } }) {
        my $is = $read->($inputs->{$name}, \%now);
        $differs{$name} = 1 if grep { $read->($kept->{$name}, $_) ne $is } @then;
    }
    return with_importers(map { named_readers($_) } keys %differs);
}

# Whether change-scope.sh, as the job `scope` of proof.yml asks it, has the change
# from $base to $commit checked.
sub in_scope {
    my ($base, $commit) = @_;
    open my $in, '+>', undef or die "make a temporary file: $!\n";
    print {$in} "$_\n" for git_lines('-c', 'core.quotePath=false', 'diff-tree', '-r', '--name-only', '--no-renames', $base, $commit);
    seek $in, 0, 0 or die "rewind a temporary file: $!\n";
    my $pid = open(my $out, '-|') // die "start sh: $!\n";
    if (!$pid) {
        open STDIN, '<&', $in or die "read a temporary file: $!\n";
        open STDERR, '>', '/dev/null' or die "open /dev/null: $!\n";
        exec 'sh', dirname(__FILE__) . '/change-scope.sh', '--decide', 'proof', $base or die "start sh: $!\n";
    }
    my $said = do { local $/; <$out> } // '';
    close $out or die "change-scope.sh beside this script failed\n";
    my ($needed) = $said =~ /^needed=(true|false)$/m or die "change-scope.sh said nothing of the change\n";
    my ($why) = $said =~ /^why=(.*)$/m;
    return ($needed eq 'true', $why);
}

# Whether the pages are the whole list: every entry they count, each once.
sub whole_list {
    my ($pages) = @_;
    return 0 unless ref $pages eq 'ARRAY' && @$pages;
    my %seen;
    for my $page (@$pages) {
        return 0 unless ref $page eq 'HASH' && ref $page->{actions_caches} eq 'ARRAY' && defined $page->{total_count};
        for my $listed (@{ $page->{actions_caches} }) {
            return 0 unless ref $listed eq 'HASH' && !grep { !defined $listed->{$_} || ref $listed->{$_} } qw(id key ref);
            return 0 if $seen{ $listed->{id} }++;
        }
    }
    return !grep { $_->{total_count} ne keys %seen } @$pages;
}

# The key of the module timings a run of $ref restores: those of $tree, else the
# newest, of its own ref before main's.
sub timings_key {
    my ($pages, $prefix, $ref, $tree) = @_;
    my @listed = sort { ($b->{created_at} // '') cmp ($a->{created_at} // '') }
        grep { index($_->{key}, $prefix) == 0 } map { @{ $_->{actions_caches} } } @$pages;
    for my $of ($ref, 'refs/heads/main') {
        my @own = grep { $_->{ref} eq $of } @listed or next;
        my ($same) = grep { $_->{key} eq "$prefix$tree" } @own;
        return ($same // $own[0])->{key};
    }
    return undef;
}

# The request, or undef and what is wrong with it.
sub read_request {
    my ($path) = @_;
    require JSON::PP;
    open my $in, '<:raw', $path or return (undef, "read $path: $!");
    my $request = eval { JSON::PP::decode_json(do { local $/; <$in> } // '') };
    return (undef, 'it is not a JSON object') unless ref $request eq 'HASH';
    my $text = sub { defined $_[0] && !ref $_[0] && $_[0] =~ $_[1] };
    my $id = qr/\A[0-9a-f]{40,64}\z/;
    $request->{ref} //= 'refs/heads/main';
    $request->{system} //= 'Linux';
    return (undef, 'version is not 1') unless $text->($request->{version}, qr/\A1\z/);
    return (undef, 'repository is no path') unless $text->($request->{repository}, qr/./);
    for my $name (qw(commit main)) {
        return (undef, "$name is no full commit id") unless $text->($request->{$name}, $id);
    }
    return (undef, 'base is no full commit id') if defined $request->{base} && !$text->($request->{base}, $id);
    return (undef, 'check is neither fast nor formal') unless $text->($request->{check}, qr/\A(?:fast|formal)\z/);
    return (undef, 'ref is no full ref') unless $text->($request->{ref}, qr{\Arefs/.});
    return (undef, 'system is no name') unless $text->($request->{system}, qr/\A[A-Za-z]+\z/);
    my $caches = $request->{caches};
    return (undef, 'caches has neither pages nor error')
        unless ref $caches eq 'HASH' && (ref $caches->{pages} eq 'HASH' || $text->($caches->{error}, qr/./));
    my $timings = $request->{timings};
    return (undef, 'timings needs a path and a key') if defined $timings
        && !(ref $timings eq 'HASH' && $text->($timings->{path}, qr/./) && $text->($timings->{key}, qr/./));
    return $request;
}

# Fills the answer in. Sets `missing` before it dies where something is not there.
sub answer {
    my ($request, $answer) = @_;
    my ($commit, $main, $use, $ref) = @$request{qw(commit main check ref)};
    my $lacks = sub { push @{ $answer->{missing} }, $_[0]; die "$_[1]\n" };
    my $finish = sub { @$answer{qw(state reason)} = @_ };
    return $finish->('not_needed', 'proof is not among the checks named')
        if $use eq 'fast' && exists $request->{requested} && !$request->{requested};

    # Git may neither fetch what is missing nor read another repository.
    delete @ENV{qw(GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NAMESPACE GIT_PREFIX)};
    @ENV{qw(GIT_NO_LAZY_FETCH GIT_OPTIONAL_LOCKS GIT_NO_REPLACE_OBJECTS)} = (1, 0, 1);
    delete $ENV{GIT_DIR};
    my ($directory, $shallow) = eval { git_lines('-C', $request->{repository}, 'rev-parse', '--absolute-git-dir', '--is-shallow-repository') };
    $lacks->('history', 'the repository could not be read') unless defined $directory;
    $ENV{GIT_DIR} = $directory;
    eval {
        die "the history is shallow\n" if $shallow ne 'false';
        # Such a clone lacks directories, and a commit without proof/ looks the same.
        my @filters = split /\n/, qx(git config --get-regexp '^remote\\..*\\.partialclonefilter\$');
        die "the repository lacks directories\n" if grep { / (?:tree|sparse|combine):/ } @filters;
        git_lines('rev-list', '--count', $commit, $main, '--');
        1;
    } or $lacks->('history', "the history of the commits could not be read: $@" =~ s/\n\z//r);
    my ($tree) = eval { git_lines('rev-parse', '--verify', '--quiet', "$commit:proof") };
    $lacks->('history', 'the commit has no proof directory') unless defined $tree;
    $answer->{proof_tree} = $tree;
    if ($use eq 'formal') {
        $lacks->('base', 'the request names no base') unless defined $request->{base};
        eval { git_lines('cat-file', '-e', "$request->{base}^{commit}"); 1 } or $lacks->('base', 'the base is not in the repository');
        my ($needed, $why) = in_scope($request->{base}, $commit);
        return $finish->('not_needed', $why) unless $needed;
    }

    my @configured = qw(proof/lean-toolchain proof/lakefile.lean);
    my $text = read_commit($commit, @configured, qw(proof/fixture-inputs .github/proof-check.sh));
    # As the function hashFiles of the workflows' expressions.
    my @digests = map { Digest::SHA::sha256($text->{$_}) } grep { exists $text->{$_} } @configured;
    my $config = $answer->{config} = "$request->{system}-" . (@digests ? Digest::SHA::sha256_hex(@digests) : '');

    my $caches = $request->{caches};
    $lacks->('cache_list', "the kept builds could not be listed: $caches->{error}") if defined $caches->{error};
    my %entries;
    for my $space ('proof-lake-v2', $use eq 'fast' ? 'fast-proof-v3' : ()) {
        my $pages = $caches->{pages}{"$space-$request->{system}-"};
        $lacks->('cache_list', "the list of $space-$request->{system}- is not whole") unless whole_list($pages);
        my $failure = read_pages($pages, $config, $use, $ref, \%entries);
        $lacks->('cache_list', $failure) if defined $failure;
    }

    my $uncertain = $answer->{uncertain};
    my $prefix = "proof-times-$request->{system}-";
    my $timings = $request->{timings};
    my $listed = $caches->{pages}{$prefix};
    my $ci_key = whole_list($listed) ? timings_key($listed, $prefix, $ref, $tree) : undef;
    # No file of the commit or the working directory is read for the times.
    $times = defined $timings ? $timings->{path} : '/dev/null';
    my %interval = kept_intervals();
    if (%interval) {
        push @$uncertain, 'timings_differ' if !defined $ci_key || $ci_key ne $timings->{key};
    } else {
        push @{ $answer->{missing} }, 'timings';
        push @$uncertain, 'order_by_module_count';
    }

    my ($starts, $searched) = ranked_starts([values %entries], $tree, $commit, $main);
    my $start = $starts->[0];
    my $rebuilt = $start ? $start->{rebuilt} : { map { $_ => 1 } keys %sha };
    my $limit = $limits{$use};
    my ($unavailable, $score, undef, $processors, undef, $chain) = estimate($rebuilt, 4, %interval);
    push @$uncertain, 'import_cycle' if %interval && defined $unavailable;
    my $seconds = sub { defined $unavailable ? undef : 0 + sprintf '%.3f', $_[0] / 1000 };

    my @first = @$starts > 10 ? @$starts[0 .. 9] : @$starts;
    $answer->{candidates} = [map { +{
        key => $_->{key}, tree => $_->{tree}, commit => $_->{commit},
        build => defined $_->{unfinished} ? 'failed' : 'passed',
        modules => 0 + $_->{modules}, work_seconds => $seconds->($_->{cost}),
    } } @first];
    $answer->{start} = { map { $_ => $answer->{candidates}[0]{$_} } qw(key tree commit build) } if $start;
    $answer->{modules} = { rebuild => scalar(keys %$rebuilt), total => scalar(keys %sha) };
    my %readers = $start ? input_readers($text->{'proof/fixture-inputs'} // '', $commit, $searched, $start->{tree}) : ();
    delete @readers{ keys %$rebuilt };
    # A module outside the precompiled library that imports some of it loads the
    # whole library, and Lake makes it again with any change of the library.
    my %library = library();
    my %loading;
    if (grep { $library{$_} } keys %$rebuilt, keys %readers) {
        %loading = with_importers(keys %library);
        delete @loading{ keys %library, keys %$rebuilt, keys %readers };
    }
    $answer->{uncounted} = keys(%readers) + keys %loading;
    push @$uncertain, 'importers_may_stay' if %$rebuilt;
    push @$uncertain, 'fixture_inputs' if %readers;
    push @$uncertain, 'shared_library' if %loading;
    my $known = grep { exists $interval{$_} } keys %$rebuilt;
    push @$uncertain, 'median_times' if %interval && $known < keys %$rebuilt;
    $answer->{timings} = { key => %interval ? $timings->{key} : undef, ci_key => $ci_key, known => $known };

    my $cost;
    if (!defined $unavailable) {
        my %weight = weights(%interval);
        $cost = $start ? $start->{cost} : sum0(@weight{ keys %$rebuilt });
        # What a failed build left is at least this much, though its key names none.
        $score = max($score, 1000 * $start->{unfinished}) if $start && defined $start->{unfinished} && !defined $start->{roots};
        $answer->{work_seconds} = $seconds->($cost);
        $answer->{chain_seconds} = $seconds->($chain);
        $answer->{one_machine_seconds} = $seconds->($score / $processors);
    }
    push @$uncertain, 'failed_build_without_roots' if $start && defined $start->{unfinished} && !defined $start->{roots};

    # The workflows' conditions, in their order.
    my ($why, @divided);
    if (($text->{'.github/proof-check.sh'} // '') !~ /WHITEFOOT_PROOF_TARGETS/) {
        $why = "the commit's check cannot build a part";
    } elsif (defined $unavailable) {
        # Without an estimate no build is divided.
        $why = $unavailable;
    } elsif ($use eq 'fast' && $start && sprintf('%.0f', $cost / 1000) < $limit->{seconds}) {
        $why = sprintf '%.0f s of work are left, under %d s', $cost / 1000, $limit->{seconds};
    } else {
        $why = under_limit($score, $processors, $limit->{seconds});
        for my $machines (defined $why ? () : @{ $limit->{machines} }) {
            my (undef, $equal, $one) = equal_division($rebuilt, \%interval, $machines);
            if (!@$equal) {
                $why = $one;
                @divided = ();
                last;
            }
            push @divided, { machines => $machines, used => scalar(@$equal), seconds => 0 + max(map { $_->{estimate} } @$equal) };
        }
    }
    # Of times that the request lacks, CI may have some and divide.
    $answer->{division} = @divided ? { by_machines => \@divided } : { one_machine => $why }
        if %interval || $why ne ($unavailable // '');
    push @$uncertain, qw(caches_may_change machine_speed excluded_time);
    return $finish->('cold', 'no kept build is of the history of the commit or of main') unless $start;
    return $finish->('partial', 'a failed build is the closest') if defined $start->{unfinished};
    return $finish->('complete', 'a passed build of the same sources is kept') if $start->{tree} eq $tree;
    return $finish->('rebuild', 'a passed build of other sources is the closest');
}

sub estimate_check {
    my ($request, $wrong) = read_request(@_);
    if (!$request) {
        print STDERR "proof-sources.pl: not a request: $wrong\n";
        exit 2;
    }
    open my $own, '<:raw', __FILE__ or die "read this script: $!\n";
    my $script = do { local $/; <$own> };
    my %answer = (
        (map { $_ => undef } qw(state reason start proof_tree config modules uncounted work_seconds chain_seconds
            one_machine_seconds division timings)),
        candidates => [], missing => [], uncertain => [], version => 1,
        (map { $_ => $request->{$_} } qw(commit main check)), read_at => $request->{caches}{read_at},
        rules => Digest::SHA::sha1_hex('blob ' . length($script) . "\0$script"),
    );
    if (!eval { answer($request, \%answer); 1 }) {
        chomp(my $why = $@);
        # What was worked out before the fault is no estimate. A fault that names
        # nothing else is of reading the repository.
        push @{ $answer{missing} }, 'history' if !grep { $_ ne 'timings' } @{ $answer{missing} };
        @answer{qw(state reason)} = ('unknown', $why);
        @answer{qw(start modules uncounted work_seconds chain_seconds one_machine_seconds division timings)} = ();
        @answer{qw(candidates uncertain)} = ([], []);
    }
    print JSON::PP->new->canonical->pretty->encode(\%answer);
}

if ($mode eq 'record') {
    read_sources();
    write_record(keys %sha);
    my %interval = stamp_intervals();
    %interval ? write_times($times, %interval) : unlink $times;
} elsif ($mode eq 'classify' || $mode eq 'cold') {
    classify(@ARGV);
} elsif ($mode eq 'partial') {
    partial(@ARGV);
} elsif ($mode eq 'joined') {
    joined(@ARGV);
} elsif ($mode eq 'failed') {
    failed(@ARGV);
} elsif ($mode eq 'estimate') {
    estimate_check(@ARGV);
} elsif ($mode eq 'anchor') {
    # The engine gives main's cache keys newest first. As in live_entries,
    # ignore anchors of checks whose trees never reached main.
    require JSON::PP;
    my ($revision, $config) = @ARGV;
    my ($trees, $commit) = history($revision);
    my @keys = @{ JSON::PP::decode_json(do { local $/; <STDIN> }) };
    # The engine has sorted by creation time and ID. Preserve that order
    # when applying the reader's limits on anchors and differences.
    my $rank = scalar @keys;
    my @entries = map { $_->{id} = $rank--; $_ } map { parse_key($_, $config, 'formal') } @keys;
    my $live = live_entries(\@entries, $commit, {});
    my ($anchor) = grep { $_->{anchor} } @$live;
    my %answer;
    if ($anchor) {
        my ($run) = $anchor->{anchor} =~ /^a([0-9]+)/;
        %answer = (run => 0 + $run, artifact => $anchor->{key});
        # GitHub cannot refresh an immutable key that fell outside the
        # live differences. Only a new anchor can keep that tree again.
        if (grep { $_->{tree} eq $trees->[0] && ($_->{base} // '') eq $anchor->{anchor} } @entries) {
            %answer = ();
        }
    }
    %answer = (skip => JSON::PP::true()) if grep { $_->{tree} eq $trees->[0] } @$live;
    print JSON::PP::encode_json(\%answer), "\n";
} elsif ($mode eq 'select') {
    choose(@ARGV);
} elsif ($mode eq 'split') {
    split_build(@ARGV);
} elsif ($mode eq 'files') {
    files();
} elsif ($mode eq 'report') {
    report(@ARGV);
} elsif ($mode eq 'share') {
    share(@ARGV);
} elsif ($mode eq 'assign') {
    assign(@ARGV);
} elsif ($mode eq 'sweep') {
    # Nothing here is a failure of the check whose build was kept.
    eval { sweep(@ARGV); 1 } or print "No more kept builds are deleted: $@";
} else {
    keep(@ARGV);
}
