# Run with awk -f tests/proof/check-build-warnings.awk on a proof job log.
# A successful Lake exit alone does not distinguish these warnings from
# other diagnostics. Require the complete build stage before judging them.

/== START proof-build(-cached(-wide)?)? .*: lake build ==/ {
    building = 1
}

building && /warning: .*\.lean:[0-9]+:[0-9]+:/ &&
    /has been deprecated|is deprecated|Variable name .* is not explicitly referenced|automatically included section variable/ {
    print
    warned = 1
}

building && /== END proof-build(-cached(-wide)?)?:/ {
    completed = ($0 ~ /, exit 0 ==/)
    building = 0
}

END {
    if (!completed || building) {
        print "Expected the log of a complete, successful proof build." > "/dev/stderr"
        exit 2
    }
    exit warned
}
