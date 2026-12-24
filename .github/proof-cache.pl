#!/usr/bin/env perl
# Prune a restored Lake build from the proof package directory.
use strict;
use warnings;
use Encode qw(encode_utf8);
use Errno qw(ENOENT ENOTDIR);
use Fcntl qw(S_ISDIR S_ISREG);
use FindBin qw($Bin);
use IPC::Open2 qw(open2);
use JSON::PP qw(decode_json);

my $lib = '.lake/build/lib/lean';
my $ir = '.lake/build/ir';
# Lake.Config.Module in the pinned toolchain defines these artifact suffixes.
# A module has one Lean trace, while compiled objects and plugins have a trace
# alongside the file they record.
my $lib_suffix = qr/\.(?:(?:olean(?:\.(?:server|private))?|ilean|ir(?:\.sig)?)(?:\.hash)?|trace(?:\.nobuild)?)\z/;
my $ir_suffix = qr/\.(?:setup\.json|ltar|c(?:\.o\.(?:export|noexport))?|bc(?:\.o)?)(?:\.hash|\.trace(?:\.nobuild)?)?\z/;
my $native_suffix = qr/\.(?:so|dylib|dll)(?:\.hash|\.trace(?:\.nobuild)?)?\z/;

sub path_mode {
    my ($path) = @_;
    my @info = stat $path;
    return $info[2] if @info;
    return undef if $! == ENOENT || $! == ENOTDIR;
    die "stat $path: $!\n";
}

sub regular_file {
    my ($path) = @_;
    my $mode = path_mode($path);
    return defined $mode && S_ISREG($mode);
}

sub path_source {
    my ($relative, $suffix) = @_;
    return "$1.lean" if $relative =~ /\A(.*[^\/])$suffix/s;
    return undef;
}

sub native_sources {
    my (@names) = @_;
    my %sources;
    return %sources unless @names;

    # The Lean executable does not link Lake's configuration loader. Load the
    # shared library from the same toolchain before elaborating the helper.
    open my $print_libdir, '-|', 'lean', '--print-libdir' or die "start lean --print-libdir: $!\n";
    my $libdir = <$print_libdir>;
    close $print_libdir or die "lean --print-libdir failed\n";
    defined $libdir or die "Lean did not report its library directory\n";
    chomp $libdir;
    my $lake_lib = "$libdir/libLake_shared.so";
    $lake_lib = "$libdir/libLake_shared.dylib" if $^O eq 'darwin';
    $lake_lib = "$libdir/../../bin/libLake_shared.dll" if $^O eq 'MSWin32';

    # The helper reads all stems before returning the tagged JSON result.
    my $pid = open2(my $out, my $in, 'lean', "--load-dynlib=$lake_lib",
        '--run', "$Bin/proof-cache-modules.lean");
    print {$in} "$_\n" for @names;
    close $in or die "send module stems to Lean: $!\n";
    my $modules;
    while (my $line = <$out>) {
        if ($line =~ s/\Amodules //) {
            $modules = $line;
        } else {
            print STDERR $line;
        }
    }
    close $out or die "read module paths from Lean: $!\n";
    waitpid($pid, 0) == $pid && $? == 0 or die "Lean could not decode the native module names\n";
    defined $modules or die "Lean did not return the native module paths\n";
    for my $entry (@{decode_json($modules)}) {
        my ($stem, $source) = @$entry;
        $sources{$stem} = encode_utf8($source);
    }
    return %sources;
}

my (%artifacts, %native);
for my $root ($lib, $ir) {
    my $mode = path_mode($root);
    next unless defined $mode && S_ISDIR($mode);
    open my $files, '-|', 'find', $root, '-type', 'f', '-print0' or die "list $root: $!\n";
    {
        local $/ = "\0";
        while (my $file = <$files>) {
            chomp $file;
            my $relative = substr($file, length($root) + 1);
            if ($root eq $lib && $relative =~ /\A([a-zA-Z0-9_]+)$native_suffix/) {
                push @{$native{$1}}, $relative;
            } else {
                my $source = path_source($relative, $root eq $lib ? $lib_suffix : $ir_suffix);
                push @{$artifacts{$source}}, $file if defined $source;
            }
        }
    }
    close $files or die "find failed for $root\n";
}

my %native_sources = native_sources(sort keys %native);
for my $stem (keys %native) {
    for my $relative (@{$native{$stem}}) {
        my $source = $native_sources{$stem};
        my $ordinary = path_source($relative, $lib_suffix);
        if (defined $ordinary) {
            # A flat native trace shares its path with the trace of a module
            # named with the library extension. Keep it for a live module.
            next if regular_file($ordinary);
            if (!defined $source) {
                # A matching .olean identifies a deleted ordinary module.
                # A trace alone does not establish that ownership.
                my $olean = $ordinary =~ s/\.lean\z/.olean/r;
                next unless regular_file("$lib/$olean");
                $source = $ordinary;
            }
        }
        push @{$artifacts{$source}}, "$lib/$relative" if defined $source;
    }
}

my $removed = 0;
for my $source (keys %artifacts) {
    next if regular_file($source);
    for my $file (@{$artifacts{$source}}) {
        unlink $file or die "remove $file: $!\n";
        ++$removed;
    }
}
print "$removed\n";
