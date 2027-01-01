#!/usr/bin/env bash
# A join can lose the cache entry after the parts start. Give it only
# the original anchor and the copy carried by part zero.
set -euo pipefail
lake=$(cd "$(dirname "$0")" && pwd)/actions/proof-restore/lake.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-difference.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export RUNNER_TEMP=$PWD GITHUB_OUTPUT=$PWD/out GITHUB_ENV=$PWD/env
export ANCHOR=proof-lake-v2-config-a1.1-tree ANCHOR_HIT=true DIFFERENCE_HIT=true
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
    [ ! -e proof/.lake/whitefoot-anchor.json ]
}
names() {
    zstd -dcq proof-difference/files.tar.zst | tar -tf - > names
}
clean() {
    [ ! -e proof/.lake ] && [ ! -e proof-difference ] && [ ! -s env ] && ! grep -q '^matched=' out
}

mkdir proof whole part
echo same > whole/unchanged
echo old > whole/replaced
echo old > whole/written
echo abc > whole/byte
echo mode > whole/mode
echo file > whole/kind
ir=build/ir/Sub
lib=build/lib/lean/Sub
mkdir -p "whole/$ir" "whole/$lib"
for module in A B C; do
    echo setup > "whole/$ir/$module.setup.json"
    echo trace > "whole/$lib/$module.trace"
done
echo old > whole/M.olean
echo same > whole/M.trace
echo gone > whole/'deleted file'
ln -s unchanged whole/link
echo joined > part/product
touch -t 200002020000 part/product
tar -cf part.tar -C part product
mv whole proof/.lake
bash "$lake" pack
test -s proof/.lake/whitefoot-anchor.json
mv proof/.lake whole
restore
matched
KEY=fast-proof-v3-config-on-a1.1-tree-work
rm proof/.lake/'deleted file' proof/.lake/link
ln -s missing proof/.lake/link
rm proof/.lake/kind
ln -s file proof/.lake/kind
echo same > proof/.lake/unchanged
echo abd > proof/.lake/byte
chmod +x proof/.lake/mode
echo changed > "proof/.lake/$ir/A.setup.json"
echo changed > "proof/.lake/$lib/B.trace"
touch "proof/.lake/$ir/C.setup.json" "proof/.lake/$lib/C.trace"
echo new > proof/.lake/written
echo new > proof/.lake/M.olean
echo new > replacement
touch -t 200001010000 replacement
mv replacement proof/.lake/replaced
bash "$lake" pack
names
if grep -E 'unchanged|whitefoot-anchor|/C\.' names; then exit 1; fi
for file in byte kind mode "$ir/A.setup.json" "$lib/A.trace" "$ir/B.setup.json" "$lib/B.trace"; do
    grep -Fxq "./$file" names
done
mv proof-difference carried
rm -r proof/.lake

# Exercise the action's conditions, paths, shell steps and output expressions.
# Supply the downloads and the selector's answer locally.
python3 - "$lake" <<'PY'
import os, re, shutil, subprocess, sys, textwrap
from pathlib import Path

action = Path(sys.argv[1]).parent
header, *steps = action.joinpath('action.yml').read_text().split('    - id: ')
anchor, key = os.environ['ANCHOR'], os.environ['KEY']
lake = Path('proof/.lake')
def check(copy, next_anchor, next_key, hits, requests, expected):
    values = {'inputs.key':key, 'inputs.anchor':anchor, 'inputs.copy':copy}
    def expand(expr):
        expr = re.sub(r'(?:inputs|steps)\.[\w.-]+', lambda m: repr(values.get(m[0], '')), expr)
        return eval(expr.replace('&&', ' and ').replace('||', ' or '), {'__builtins__':{}})
    def field(name):
        found = re.search(r'^ +'+name+r': (.+)', step, re.M)
        if not found:
            return ''
        value = found[1]
        if value.startswith('${{ '):
            value = expand(value[4:-3])
        return str(value).lower() if isinstance(value, bool) else value.strip("'")
    asked = []
    for step in steps:
        name = step.splitlines()[0]
        prefix = 'steps.'+name+'.'
        if '      if:' in step and field('if') != 'true':
            continue
        outputs = {}
        if field('uses'):
            item = field('key') or field('name')
            asked.append(item)
            if item in hits:
                shutil.copytree(hits[item], field('path'), symlinks=True)
                values[prefix+'outcome'] = 'success'
                outputs['cache-hit'] = 'true'
        elif name == 'again':
            assert field('MISSING') == key
            outputs = {'key': next_key, 'anchor': next_anchor}
        else:
            env = {n:field(n) for n in re.findall(r'^        ([A-Z_]+):', step, re.M)}
            run = field('run')
            if run == '|':
                run = textwrap.dedent(step.split('run: |')[1])
            Path('out').write_text('')
            subprocess.run(['bash','-e','-c',run], check=True,
                           env=dict(os.environ, GITHUB_ACTION_PATH=str(action), **env))
            outputs = dict(line.split('=',1) for line in Path('out').read_text().splitlines())
        values.update({prefix+'outputs.'+n:v for n,v in outputs.items()})
    result = [expand(expr) for expr in re.findall(r'value: \$\{\{ (.*?) }}',header)]
    assert asked == requests and result == expected, (asked,result)
    if expected[0]:
        assert (lake/'written').read_text().strip() == ('new' if expected[0] != expected[1] else 'old')
        shutil.rmtree(lake)
    else:
        assert not lake.exists() and not Path('proof-difference').exists()
    shutil.rmtree('proof-difference', ignore_errors=True)

check('proof-start-1','','',{anchor:'whole','proof-start-1':'carried'},
      [anchor,'proof-start-1'],[key,anchor])
check('',anchor,anchor,{anchor:'whole'},[anchor,key],[anchor,anchor])
shutil.copytree('carried', 'retry')
Path('retry/key').write_text('D2\n')
check('',anchor,'D2',{anchor:'whole','D2':'retry'},[anchor,key,'D2'],['D2',anchor])
check('','B','B',{anchor:'whole','B':'whole'},[anchor,key,'B'],['B','B'])
check('','B','D2',{anchor:'whole','B':'whole'},[anchor,key,'B','D2'],['',''])
check('','','',{anchor:'whole'},[anchor,key],['',''])
PY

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
[ "$(cat proof/.lake/byte)" = abd ]
echo abc > proof/.lake/byte
KEY=fast-proof-v3-config-on-a1.1-tree-joined
bash "$lake" pack
names
if grep -q byte names; then exit 1; fi
rm -r proof/.lake
restore
matched
[ "$(cat proof/.lake/written)" = new ]
[ "$(cat proof/.lake/M.olean)" = new ]
[ "$(cat proof/.lake/M.trace)" = same ]
[ "$(cat proof/.lake/replaced)" = new ]
[ "$(cat proof/.lake/product)" = joined ]
[ "$(readlink proof/.lake/link)" = missing ]
[ "$(readlink proof/.lake/kind)" = file ]
[ -x proof/.lake/mode ]
[ "$(cat proof/.lake/byte)" = abc ]
[ "$(cat "proof/.lake/$lib/B.trace")" = changed ]
[ ! -e proof/.lake/'deleted file' ]
[ proof/.lake/unchanged -nt proof/.lake/replaced ]
[ proof/.lake/unchanged -nt proof/.lake/product ]

# A valid zstd stream can contain a broken tar archive.
rm -r proof/.lake
cp -R proof-difference valid
printf invalid | zstd -q -f -o proof-difference/files.tar.zst
restore
clean
mv valid proof-difference

# Drop only the last byte so tar can have written files when zstd fails.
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
KEY=proof-lake-v2-config-on-a1.1-tree-next
export GITHUB_RUN_ID=7 GITHUB_RUN_ATTEMPT=2
mkdir bin
printf '%s\n' '#!/bin/sh' 'echo "$SIZE"' > bin/wc
chmod +x bin/wc
: > out
PATH=$PWD/bin:$PATH SIZE=600000000 bash "$lake" pack
grep -Fxq "key=$KEY" out
grep -Fxq path=proof-difference out
: > out
echo rotated > proof/.lake/byte
PATH=$PWD/bin:$PATH SIZE=600000001 bash "$lake" pack
grep -Fxq key=proof-lake-v2-config-a7.2-next out
grep -Fxq path=proof/.lake out
python3 - <<'PY'
import hashlib, json
index = json.load(open('proof/.lake/whitefoot-anchor.json'))
assert index['./byte'][1] == hashlib.sha256(b'rotated\n').hexdigest()
assert './whitefoot-anchor.json' not in index
PY
rm proof/.lake/whitefoot-anchor.json

# A failed traversal can still produce a valid empty archive.
printf '%s\n' '#!/bin/sh' 'case "$*" in *-cnewer*) exit 1 ;; esac' 'exec /usr/bin/find "$@"' > bin/find
chmod +x bin/find
: > out
if PATH=$PWD/bin:$PATH bash "$lake" pack; then exit 1; fi
[ ! -s out ]
rm bin/find

# A compressor that leaves a partial archive must publish no save key.
printf '%s\n' '#!/bin/sh' 'cat >/dev/null' 'echo cut > "$5"' 'exit 1' > bin/zstd
chmod +x bin/zstd
: > out
if PATH=$PWD/bin:$PATH bash "$lake" pack; then exit 1; fi
[ -s proof-difference/files.tar.zst ]
[ ! -s out ]
rm bin/zstd

# Conversion compares every file and checks a real unpack before saving.
rm -r proof/.lake proof-difference
cp -Rp whole proof/.lake
bash "$lake" record
KEY=fast-proof-v3-config-on-a1.1-tree-converted
touch -t 200001010000 proof/.lake/unchanged
echo changed > "proof/.lake/$lib/A.trace"
bash "$lake" convert > log
grep -Fq 'Only time differs: files=1, bytes=5' log
names
grep -Fxq "./$ir/A.setup.json" names
if grep -q unchanged names; then exit 1; fi
rm -r proof/.lake
cp -Rp whole proof/.lake
bash "$lake" verify
echo wrong > proof/.lake/unchanged
if bash "$lake" verify; then exit 1; fi

# A check on an older anchor keeps all writes, including identical ones.
rm -r proof/.lake proof-difference whole/whitefoot-anchor.json
KEY=$ANCHOR
restore
matched
echo same > proof/.lake/unchanged
KEY=fast-proof-v3-config-on-a1.1-tree-legacy
bash "$lake" pack
names
grep -Fxq ./unchanged names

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
# A record is named by the number of the build's entry: none where the entry or
# its anchor is gone, where two have the key, or where another check kept it.
mkdir stub
cat > stub/gh <<'END'
#!/usr/bin/env bash
[ ! -e refuse ] || exit 1
jq -r "${!#}" entries
END
chmod +x stub/gh
named() {
    : > out
    PATH=$PWD/stub:$PATH GITHUB_REPOSITORY=o/r GITHUB_REF=refs/heads/try KEY=work ANCHOR=whole bash "$lake" record-name "$@" > /dev/null
    cat out
}
entry() { echo "{\"id\":$1,\"key\":\"$2\",\"created_at\":\"2027-01-01T0$3:00:00.5Z\",\"ref\":\"refs/heads/${4:-main}\"}"; }
list() { printf '%s\n' "$@" | jq -s '{actions_caches: .}' > entries; }
list "$(entry 7 work 2)" "$(entry 8 work-partial 2)" "$(entry 9 whole 1)"
[ "$(named)" = record=lean-record-7 ]
echo 2027-01-01T02:00:00 > packed-at
[ "$(named saved)" = record=lean-record-7 ]
echo 2027-01-01T02:30:00 > packed-at
[ -z "$(named saved)" ]
list "$(entry 7 work 2 try)" "$(entry 9 whole 1)"
[ "$(named)" = record=lean-record-7 ]
list "$(entry 7 work 2)" "$(entry 9 whole 1 other)"
[ -z "$(named)" ]
list "$(entry 7 work 2)"
[ -z "$(named)" ]
list "$(entry 9 whole 1)"
[ -z "$(named)" ]
list "$(entry 7 work 2)" "$(entry 6 work 1)" "$(entry 9 whole 1)"
[ -z "$(named)" ]
: > refuse
[ -z "$(named)" ]
echo 'test-proof-difference: ok'
