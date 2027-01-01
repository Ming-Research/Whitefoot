#!/usr/bin/perl
# The language manual under docs/manual/ keeps three size limits, so that it
# stays a book an agent reads whole: a `whitefoot` example holds at most
# 20 lines, a file at most 16 KiB and the whole manual at most 192 KiB. Raising
# a limit is the owner's decision; this file is the one place that states them.
#
# A file is every path `git ls-files docs/manual` lists, of any extension, and
# its size is its bytes. The example limit reads Markdown files: a fence is a
# line of at least three backticks or tildes, indented by at most three spaces,
# up to the line that opens with the same character at least as many times and
# nothing after it; what lies inside a fence is never read as another fence,
# so a longer fence can show a fence. An example is a fence whose info string
# starts with the word `whitefoot`, which includes the `reject` and `run`
# forms; `whitefoot-output` is not one. Its length is the number of lines
# between the two fence lines.
# `--self-test` builds a throwaway repository and requires the check to reject
# a 21-line example, a file one byte over the file limit (a Markdown file and
# a file of another extension) and a manual one byte over the total, and to
# accept examples, files and a total at their limits, long `text` fences and a
# long `whitefoot` fence shown inside a longer fence.
use strict;
use warnings;
use File::Temp qw(tempdir);

my $EXAMPLE_LINES = 20;
my $FILE_BYTES    = 16 * 1024;
my $TOTAL_BYTES   = 192 * 1024;

sub usage {
    print STDERR "usage: check-manual-size.pl [--self-test]\n";
    exit 2;
}

# The paths git tracks under docs/manual, in order.
sub manual_paths {
    open(my $pipe, '-|', 'git', 'ls-files', '-z', '--', 'docs/manual')
        or die "check-manual-size: git: $!\n";
    my @paths = do { local $/ = "\0"; my @lines = <$pipe>; chomp(@lines); @lines };
    close($pipe) or die "check-manual-size: git ls-files failed\n";
    return sort @paths;
}

# The `whitefoot` examples of a Markdown text longer than the limit, each as
# [line of its opening fence, number of lines it holds].
sub long_examples {
    my ($text) = @_;
    my @found;
    my @lines = split /\n/, $text, -1;
    my ($char, $length, $example, $opening, $count);
    for my $number (1 .. @lines) {
        my $line = $lines[$number - 1];
        $line =~ s/\r\z//;
        if (defined $char) {
            if ($line =~ /\A {0,3}(\Q$char\E{3,})[ \t]*\z/ and length($1) >= $length) {
                push @found, [$opening, $count] if $example and $count > $EXAMPLE_LINES;
                undef $char;
            } else {
                $count++;
            }
        } elsif ($line =~ /\A {0,3}(`{3,}|~{3,})[ \t]*(.*?)[ \t]*\z/) {
            ($char, $length) = (substr($1, 0, 1), length($1));
            $example = $2 =~ /\Awhitefoot(?:[ \t]|\z)/ ? 1 : 0;
            ($opening, $count) = ($number, 0);
        }
    }
    return @found;
}

sub scan {
    my @findings;
    my $total = 0;
    for my $path (manual_paths()) {
        open(my $file, '<:raw', $path) or die "check-manual-size: $path: $!\n";
        my $bytes = do { local $/; <$file> };
        close($file);
        $bytes = '' unless defined $bytes;
        my $size = length($bytes);
        $total += $size;
        push @findings, "$path: $size bytes, over the file limit of $FILE_BYTES"
            if $size > $FILE_BYTES;
        next unless $path =~ /\.md\z/;
        for my $example (long_examples($bytes)) {
            push @findings, "$path:$example->[0]: example of $example->[1] lines, "
                . "over the limit of $EXAMPLE_LINES";
        }
    }
    push @findings, "docs/manual: $total bytes in all, over the limit of $TOTAL_BYTES"
        if $total > $TOTAL_BYTES;
    return @findings;
}

# A text of exactly SIZE bytes made of the given lines and padding comments.
sub padded {
    my ($size, $body) = @_;
    my $text = $body;
    my $missing = $size - length($text);
    die "check-manual-size: self-test body is longer than $size\n" if $missing < 0;
    $text .= 'x' x $missing;
    return $text;
}

sub self_test {
    my $work = tempdir('whitefoot-manual-size-test.XXXXXX', TMPDIR => 1, CLEANUP => 1);
    my $example = sub { my ($n, $info) = @_; return "```$info\n" . ("line\n" x $n) . "```\n" };
    my $first = $example->($EXAMPLE_LINES, 'whitefoot');
    my @cases = (
        # [name, files as [path, bytes], expected finding prefixes]
        ['a 20-line example, a long text fence and a nested example pass',
         { 'docs/manual/a.md' => $first . $example->(40, 'text') . "````markdown\n"
               . $example->(30, 'whitefoot') . "````\n" . $example->(30, 'whitefoot-output') },
         []],
        ['a 20-line file of a multi-file example passes and a 21-line one fails',
         { 'docs/manual/a.md' => $example->($EXAMPLE_LINES, 'whitefoot part=app/modules.wfg root=app')
               . $example->($EXAMPLE_LINES + 1, 'whitefoot part=app/x.wf over=previous reject MOD-5') },
         ['docs/manual/a.md:23: example of 21 lines']],
        ['a 21-line example fails',
         { 'docs/manual/a.md' => "intro\n" . $example->($EXAMPLE_LINES + 1, 'whitefoot reject OWN-1') },
         ['docs/manual/a.md:2: example of 21 lines']],
        ['a 21-line example in a tilde fence fails',
         { 'docs/manual/a.md' => "~~~whitefoot run exit=0\n" . ("line\n" x 21) . "~~~\n" },
         ['docs/manual/a.md:1: example of 21 lines']],
        ['a file of the limit passes and one byte more fails',
         { 'docs/manual/a.md' => padded($FILE_BYTES, ''), 'docs/manual/b.md' => padded($FILE_BYTES + 1, '') },
         ['docs/manual/b.md: 16385 bytes']],
        ['a file of another extension counts',
         { 'docs/manual/a.txt' => padded($FILE_BYTES + 1, '') },
         ['docs/manual/a.txt: 16385 bytes']],
        ['a manual of the total limit passes',
         { map { ("docs/manual/f$_.md" => padded($FILE_BYTES, '')) } 1 .. 12 },
         []],
        ['a manual one byte over the total fails',
         { (map { ("docs/manual/f$_.md" => padded($FILE_BYTES, '')) } 1 .. 11),
           'docs/manual/g.md' => padded($FILE_BYTES - 1, ''), 'docs/manual/h.md' => padded(2, '') },
         ['docs/manual: 196609 bytes in all']],
    );
    delete @ENV{qw(GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE)};
    my $failed = 0;
    for my $case (@cases) {
        my ($name, $files, $expected) = @$case;
        my $dir = "$work/" . ($name =~ s/\W+/-/gr);
        mkdir($dir) or die "check-manual-size: $dir: $!\n";
        chdir($dir) or die "check-manual-size: $dir: $!\n";
        system('git', 'init', '-q', '-b', 'main') == 0 or die "check-manual-size: git init failed\n";
        mkdir('docs') or die "check-manual-size: docs: $!\n";
        mkdir('docs/manual') or die "check-manual-size: docs/manual: $!\n";
        for my $path (sort keys %$files) {
            open(my $file, '>:raw', $path) or die "check-manual-size: $path: $!\n";
            print $file $files->{$path};
            close($file) or die "check-manual-size: $path: $!\n";
        }
        system('git', 'add', '--', sort keys %$files) == 0 or die "check-manual-size: git add failed\n";
        my @found = scan();
        my @missing = grep { my $want = $_; !grep { index($_, $want) == 0 } @found } @$expected;
        my $unexpected = @found - @$expected;
        if (@missing or $unexpected) {
            print STDERR "check-manual-size: self-test '$name' found\n  "
                . join("\n  ", @found) . "\nexpected\n  " . join("\n  ", @$expected) . "\n";
            $failed = 1;
        }
    }
    chdir('/') or die "check-manual-size: /: $!\n";
    exit 1 if $failed;
}

usage() if @ARGV > 1 or (@ARGV == 1 and $ARGV[0] ne '--self-test');
if (@ARGV) {
    self_test();
    exit 0;
}
my @tracked = manual_paths();
die "check-manual-size: git lists no file under docs/manual\n" unless @tracked;
my @findings = scan();
if (@findings) {
    print STDERR "manual size: the manual is over a limit; raising a limit is the owner's decision:\n";
    print STDERR "$_\n" for @findings;
    exit 1;
}
print "manual size: every example, file and the whole manual are within their limits\n";
