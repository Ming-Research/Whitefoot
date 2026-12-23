#!/usr/bin/env bash
# Temporary (#1820): each fault of .github/proof-sources.pl must turn
# .github/test-proof-check.sh red.
set -u
root=$PWD; work=$(mktemp -d); export root work
cat > "$work/list" <<'F'
none	s/^#!/#!/
cost-ignored	s/\$a->\{cost\} <=> \$b->\{cost\} \|\| //
history-ignored	s/my \@starts = grep \{ \$commit->\{ \$_->\{tree\} \} \} \@\$entries/my \@starts = \@\$entries/
main-fallback-reads-fast	s/\$_->\{space\} eq 'proof-lake-v2' && \$commit/\$commit/
main-fallback-gone	s/if \(!\@starts && \$have_main\)/if (0)/
other-ref-read	s/next unless \$listed->\{ref\} eq .*;/;/
unfinished-ignored	s/ \+ 1000 \* \(\$start->\{unfinished\} \/\/ 0\)//
formal-reads-fast	s/ : \$use ne 'fast';/ : 0;/; s/\$use eq 'fast' \? 'fast-proof-v3' : \(\)\) \{/'fast-proof-v3') {/
list-failure-asks-by-prefix	s/^(\s*)splice \@keys, 10 if \@keys > 10;/$1unshift \@keys, "proof-lake-v2-\$config-"; splice \@keys, 10 if \@keys > 10;/
no-restore-keys	s/restore_keys => join\("\\n", \@keys\[1 \.\. \$#keys\]\)/restore_keys => ''/
exact-not-seen	s/\$kept = \(grep \{ !defined \$_->\{unfinished\} \} \@same\) \? 'full' : \@same \? 'partial' : 'none';/\$kept = 'none';/
record-names-unfinished	s/push \@unfinished, \$name;/push \@unfinished, \$name; push \@done, \$name;/
failed-formal-kept	s/\$passed \? \(\$key = "proof-lake/1 ? (\$key = "proof-lake/
F
one() {
  name=${1%%$'\t'*} edit=${1#*$'\t'} d=$work/$name
  mkdir "$d"; cp -R "$root/.github" "$root/proof" "$d/"
  perl -pi -e "$edit" "$d/.github/proof-sources.pl"
  same=changed; cmp -s "$root/.github/proof-sources.pl" "$d/.github/proof-sources.pl" && same=UNCHANGED
  perl -c "$d/.github/proof-sources.pl" 2>/dev/null || same="$same BROKEN"
  s=$SECONDS
  (cd "$d" && TMPDIR=$d bash .github/test-proof-check.sh) > "$d.log" 2>&1; rc=$?
  { echo "FAULT $name exit $rc $same $((SECONDS - s)) s"; [ $rc = 0 ] || grep -v '^==' "$d.log" | tail -8 | cut -c1-300; } > "$d.out"
  cat "$d.out"
}
export -f one
tr '\n' '\0' < "$work/list" | xargs -0 -P 4 -I{} bash -c 'one "$1"' _ {}
