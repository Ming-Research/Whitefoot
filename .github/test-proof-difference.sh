#!/usr/bin/env bash
# A join can lose the cache entry after the parts start. Give it only
# the original anchor and the copy carried by part zero.
set -euo pipefail
lake=$(cd "$(dirname "$0")" && pwd)/actions/proof-restore/lake.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-difference.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export RUNNER_TEMP=$PWD GITHUB_OUTPUT=$PWD/out GITHUB_ENV=$PWD/env
export ANCHOR=proof-lake-v2-config-tree ANCHOR_HIT=true DIFFERENCE_HIT=true
export KEY=$ANCHOR
restore() {
    : > out
    : > env
    cp -Rp whole proof/.lake
    bash "$lake" restore
}
matched() {
    grep -Fxq "matched=$KEY" out
    grep -Fxq WHITEFOOT_PROOF_CACHE=restored env
}
clean() {
    [ ! -e proof/.lake ] && [ ! -e proof-difference ] && [ ! -s env ] && ! grep -q '^matched=' out
}

mkdir proof whole part
echo same > whole/unchanged
echo old > whole/replaced
echo old > whole/written
echo gone > whole/'deleted file'
ln -s unchanged whole/link
echo joined > part/product
touch -t 200002020000 part/product
tar -cf part.tar -C part product
restore
matched
KEY=fast-proof-v3-config-on-tree-work
rm proof/.lake/'deleted file' proof/.lake/link
ln -s missing proof/.lake/link
echo new > proof/.lake/written
echo new > replacement
touch -t 200001010000 replacement
mv replacement proof/.lake/replaced
bash "$lake" pack
zstd -dcq proof-difference/files.tar.zst | tar -tf - > names
! grep -q unchanged names || exit 1
mv proof-difference carried
rm -r proof/.lake

ANCHOR_HIT=false restore
clean
grep -Fxq "missing=$ANCHOR" out
DIFFERENCE_HIT=false restore
clean
grep -Fxq "missing=$KEY" out

cp -R carried proof-difference
restore
matched
tar -xf part.tar -C proof/.lake
KEY=fast-proof-v3-config-on-tree-joined
bash "$lake" pack
rm -r proof/.lake
restore
matched
[ "$(cat proof/.lake/written)" = new ]
[ "$(cat proof/.lake/replaced)" = new ]
[ "$(cat proof/.lake/product)" = joined ]
[ "$(readlink proof/.lake/link)" = missing ]
[ ! -e proof/.lake/'deleted file' ]
[ proof/.lake/unchanged -nt proof/.lake/replaced ]
[ proof/.lake/unchanged -nt proof/.lake/product ]

# Drop only the last byte so tar can have written files when zstd fails.
rm -r proof/.lake
perl -e 'truncate $ARGV[0], (-s $ARGV[0]) - 1 or die $!' proof-difference/files.tar.zst
restore
clean
cp -R carried proof-difference
restore
clean

# Test both sides of the rotation threshold without compressing 600 MB.
KEY=$ANCHOR
restore
matched
KEY=proof-lake-v2-config-on-tree-next
export GITHUB_RUN_ID=7 GITHUB_RUN_ATTEMPT=2
mkdir bin
printf '%s\n' '#!/bin/sh' 'echo "$SIZE"' > bin/wc
chmod +x bin/wc
: > out
PATH=$PWD/bin:$PATH SIZE=600000000 bash "$lake" pack
grep -Fxq "key=$KEY" out
grep -Fxq path=proof-difference out
: > out
PATH=$PWD/bin:$PATH SIZE=600000001 bash "$lake" pack
grep -Fxq key=proof-lake-v2-config-a7.2-next out
grep -Fxq path=proof/.lake out

# A compressor that leaves a partial archive must publish no save key.
printf '%s\n' '#!/bin/sh' 'cat >/dev/null' 'echo cut > "$5"' 'exit 1' > bin/zstd
chmod +x bin/zstd
: > out
if PATH=$PWD/bin:$PATH bash "$lake" pack; then exit 1; fi
[ -s proof-difference/files.tar.zst ]
[ ! -s out ]

rm -r proof/.lake proof-difference
KEY=fast-proof-v3-config-work
ANCHOR=$KEY
restore
matched
KEY=fast-proof-v3-config-next
bash "$lake" pack
grep -Fxq "key=$KEY" out
grep -Fxq path=proof/.lake out
[ ! -e proof-difference ]
echo 'test-proof-difference: ok'
