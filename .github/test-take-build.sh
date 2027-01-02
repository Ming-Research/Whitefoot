#!/usr/bin/env bash
# Two promoted proof trees and an exact restore, with a stand-in for Lake.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lake=$here/actions/proof-restore/lake.sh
temp=$(mktemp -d "${TMPDIR:-/tmp}/take-build.XXXXXX")
trap 'rm -rf "$temp"' EXIT
cd "$temp"
export RUNNER_TEMP=$PWD GITHUB_OUTPUT=$PWD/out GITHUB_RUN_ID=17 GITHUB_RUN_ATTEMPT=2
export WF_DIRECT_ROOT=$PWD/builder
repo=wf-checks/o/r.git
installation=00000000-0000-0000-0000-000000000001
call=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
receipt=builder/works/$installation/1/landed-$call
mkdir -p "$repo/proof" "$(dirname "$receipt")" builder/main/proof/.lake bin
echo version > "$repo/proof/lean-toolchain"
echo library > "$repo/proof/lakefile.lean"
cp "$repo"/proof/* builder/main/proof/
export CONFIG=Linux-$(python3 - "$repo" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
print(sha256(b''.join(sha256((Path(sys.argv[1]) / 'proof' / file).read_bytes()).digest()
                      for file in ('lean-toolchain', 'lakefile.lean'))).hexdigest())
PY
)
git init -q "$repo"
cat > bin/lake <<'SH'
#!/bin/sh
[ "$*" = "--no-build build" ] || exit 2
echo asked >> "$RUNNER_TEMP/log"
exit "${STALE:-0}"
SH
chmod +x bin/lake
export PATH=$PWD/bin:$PATH
promote() {
    echo "$1" > "$repo/proof/Model.lean"
    git -C "$repo" add proof/Model.lean proof/lean-toolchain proof/lakefile.lean
    git -C "$repo" -c commit.gpgsign=false -c user.name=test -c user.email=test@example.org commit -qm "$1"
    head=$(git -C "$repo" rev-parse HEAD)
    printf %s "$head" > builder/main/.wf-revision
    printf '%s\nbuilt' "$head" > "$receipt"
    request="{\"installation\":\"$installation\",\"work\":1,\"repository\":\"$repo\",\"call\":\"$call\",\"commit\":\"$head\""
}
receive() {
    echo "$request,$1}" | "$here/direct-check" pack | zstd -dcq | tar -C "$repo" -xpf -
    : > out
    (cd "$repo" && bash "$lake" receive)
    KEY=$(sed -n 's/^key=//p' out)
    ANCHOR=$(sed -n 's/^anchor=//p' out)
    export KEY ANCHOR
    test -f "$repo/proof/.lake/build/bin/program"
    # Ask the ordinary formal writer for its key on the same tree.
    echo 'proof-build 0' > stages
    GIT_DIR=$PWD/$repo/.git GIT_WORK_TREE=$PWD/$repo GITHUB_OUTPUT=$RUNNER_TEMP/formal \
        perl "$here/proof-sources.pl" keep "$RUNNER_TEMP" "$CONFIG" formal none "$ANCHOR"
    grep -Fxq "$KEY" formal
    : > formal
    : > out
}
check() { (cd "$repo" && bash "$lake" check); }

promote one
# A passing whole check that skipped proof cannot offer an inherited build.
printf %s "$head" > "$receipt"
echo "$request,\"caches\":[]}" | "$here/direct-check" index | jq -e '.skip' >/dev/null
if echo "$request,\"index\":null}" | "$here/direct-check" pack >/dev/null 2>err; then exit 1; fi
grep -q 'did not build' err
printf '%s\nbuilt' "$head" > "$receipt"
mkdir -p builder/main/proof/.lake/build/bin
echo machine > builder/main/proof/.lake/build/bin/program
echo same > builder/main/proof/.lake/unchanged
echo old > builder/main/proof/.lake/change
echo old > builder/main/proof/.lake/gone
echo "$request,\"caches\":[]}" | "$here/direct-check" index | grep -Fxq '{}'
receive '"index":null'
base=proof-lake-v2-$CONFIG-a17.2-$(git -C "$repo" rev-parse HEAD:proof)
[ "$KEY" = "$base" ]
[ -z "$ANCHOR" ]
check
[ ! -e "$repo/proof/.lake/build/bin" ]
grep -Fxq path=proof/.lake out
mv "$repo/proof/.lake" original
echo "$request,\"caches\":[\"$base\"]}" | "$here/direct-check" index | jq -e '.skip' >/dev/null

promote two
echo new > builder/main/proof/.lake/change
touch -t 200001010000 builder/main/proof/.lake/change
rm builder/main/proof/.lake/gone
ln -s change builder/main/proof/.lake/link
echo "$request,\"caches\":[\"$base\"]}" | "$here/direct-check" index |
    jq -e --arg base "$base" '.run == 17 and .artifact == $base' >/dev/null
receive "\"artifact\":\"$base\",\"index\":$(jq -Rs . original/whitefoot-anchor.json)"
[ "$ANCHOR" = "$base" ]
[ "$KEY" = "proof-lake-v2-$CONFIG-on-${base#proof-lake-v2-$CONFIG-}-$(git -C "$repo" rev-parse HEAD:proof)" ]
zstd -dcq "$repo/proof-difference/files.tar.zst" | tar -tf - > names
grep -Fxq ./change names
if grep -q unchanged names; then exit 1; fi
if ANCHOR_HIT=false check; then exit 1; fi
[ ! -s out ]
export ANCHOR_HIT=true
cp -Rp original/. "$repo/proof/.lake/"
STALE=3 check | grep -q 'Saving nothing'
[ "$(cat out)" = refused=true ]
: > out
rm -r "$repo/proof/.lake"
cp -Rp original "$repo/proof/.lake"
if STALE=127 check; then exit 1; fi
[ ! -s out ]
rm -r "$repo/proof/.lake"
cp -Rp original "$repo/proof/.lake"
check
grep -Fxq path=proof-difference out
grep -Fxq "key=$KEY" out
test -f builder/main/proof/.lake/build/bin/program
diff -r -x bin builder/main/proof/.lake "$repo/proof/.lake"
[ "$(wc -l < log)" -eq 4 ]

# Ten newer differences exclude this difference even though its key still exists.
keys=$(for n in {1..10}; do
    promote "older-$n"
    echo "proof-lake-v2-$CONFIG-on-${base#proof-lake-v2-$CONFIG-}-$(git -C "$repo" rev-parse HEAD:proof)"
done)
promote two
listing=$(printf '%s\n%s\n%s\n' "$keys" "$KEY" "$base" | jq -Rsc 'split("\n")[:-1]')
ten=$(jq -c '.[1:]' <<< "$listing")
echo "$request,\"caches\":$ten}" | "$here/direct-check" index | jq -e '.skip' >/dev/null
echo "$request,\"caches\":$listing}" | "$here/direct-check" index | grep -Fxq '{}'
echo newer > builder/main/.wf-revision
if echo "$request,\"index\":null}" | "$here/direct-check" pack > /dev/null 2>err; then exit 1; fi
grep -q "not the promoted build" err

# Exercise the workflow's download and delete with a draft whose assets
# are listed in the opposite order to the pack.
python3 - "$here/workflows/take-build.yml" <<'PY'
from pathlib import Path
import sys, textwrap
text = Path(sys.argv[1]).read_text()
download, upload, cleanup, *_ = text.split('  receive:')[0].split('    steps:')[1].split('\n      - ')[1:]
assert "if: always() && steps.download.outputs.trusted == 'true'" in cleanup and 'retention-days: 1' in upload
assert 'checkout@' not in text.split('  receive:')[0]
assert 'contents: write' not in text.split('  receive:')[1]
assert 'lot-check.py --receive' in text
assert "if: steps.checked.outputs.key != ''" in text.split('uses: ./.github/actions/cache-save')[1].split('with:')[0]
remove = text.split('  cleanup:')[1]
assert 'steps.handoff.outputs.artifact-id' in text and 'id: handoff' in upload
assert "if: always() && needs.download.outputs.pack != ''" in remove
assert 'needs: [download, receive]' in remove and 'checkout@' not in remove
for name, step in [('get', download), ('delete', cleanup), ('remove', remove)]:
    Path(name).write_text(textwrap.dedent(step.split('run: |\n')[1]))
PY
cat > bin/gh <<'SH'
#!/bin/sh
case "$*" in
    *check-runs*) echo '{"check_runs":[{"app":{"id":7,"slug":"test"},"conclusion":"success","name":"wf-agents check"}]}' ;;
    *DELETE*releases/9) touch deleted ;;
    'api --method DELETE repos/o/r/actions/artifacts/42') touch removed ;;
    *releases/9) jq -n '{draft:true,tag_name:("wf-build-" + env.CALL),author:{login:env.GITHUB_ACTOR},
                       assets:[{id:1,name:"part-000001"},{id:2,name:"part-000000"}]}' ;;
    *assets/1) printf c ;;
    *assets/2) printf ab ;;
    *) exit 2 ;;
esac
SH
chmod +x bin/gh
export APP=7 GITHUB_ACTOR='test[bot]' GITHUB_REPOSITORY=o/r CALL=$call RELEASE=9
export GITHUB_SHA=$head COMMIT=$head DIGEST=ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
: > out
if GITHUB_ACTOR=manual bash -eo pipefail get >/dev/null 2>&1; then exit 1; fi
[ ! -s out ]
bash -eo pipefail get
grep -Fxq trusted=true out
[ "$(cat build.zst)" = abc ]
if DIGEST=$call$call bash -eo pipefail get >/dev/null 2>&1; then exit 1; fi
bash -eo pipefail delete
test -f deleted
PACK=42 bash -eo pipefail remove
test -f removed
echo 'test-take-build: ok'
