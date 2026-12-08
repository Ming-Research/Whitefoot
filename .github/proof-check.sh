#!/usr/bin/env bash
# Temporary probe of item 912, taken back by the next commit: in place of the
# six stages, it replays the pushes to main that changed `proof/` from
# 6cfce147e to e41e8aa0b on one hosted machine. It builds 6cfce147e's `proof/`
# from nothing, then puts each later merge's `proof/` in place in turn and
# times `lake build`, which rebuilds what that merge changed, as the push run of
# that merge did from the directory the push before it kept; it ends with a
# build from nothing of the last. For each step it compares the modules Lake
# built with the ones the import lines predict. It prints its table last and
# exits 1, so that the end of the step's output is the table.
set -u
started=$(date +%s)
logs=${1:-${RUNNER_TEMP:-/tmp}/proof-logs}
probe=$logs/probe
mkdir -p "$probe"
chain="6cfce147e8ee8ea7141c52b1264634f3ca4985e1 9105b25338315a34b709e604ad4f9d3a5afdbcb4 7a3a4aab2fa3b97936190ac011f00325280b36b5 cbfc816279b21dfc6d1805de45ea11dd79826a9e 07a60c36da7fa41344f347ccd33eeef6f5dd28b8 f6e3178586230b67b23b50e2eee43099ff02a544 72b7d64e678dcfc7b0d39b169b62a5ab9b936181 786996692b0ba51726b39e2d575175a155d7e432 7d682ca08db0efd2db3107845009a681c08231cd 7d2b357c226bc83dcb29337f57f12c71a96fe3be e41e8aa0bb9340d69fe11915479696a1aa77081d"
rows=()
git fetch --quiet --no-tags --depth=1 origin $chain > "$probe/fetch.log" 2>&1 || rows+=("fetch failed: $(tail -c 150 "$probe/fetch.log" | tr '\n' ' ')")
cat > "$probe/parse.py" <<'PY'
import collections, hashlib, json, os, re, sys
ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
BUILT = re.compile(r"\[(\d+)/(\d+)\] Built (\S+)(?: \(([^)]*)\))?")
def modules(root="."):
    mods = {}
    for d, _, fs in os.walk(root):
        if ".lake" in d.split(os.sep):
            continue
        for f in fs:
            if f.endswith(".lean") and f != "lakefile.lean":
                p = os.path.join(d, f)
                mods[os.path.relpath(p, root)[:-5].replace(os.sep, ".")] = p
    return mods
def rdeps(mods):
    r = collections.defaultdict(set)
    for m, p in mods.items():
        for l in open(p, encoding="utf-8"):
            s = l.strip()
            if s.startswith("public import "):
                s = s[7:]
            if s.startswith("import "):
                for x in s[7:].split():
                    if x in mods:
                        r[x].add(m)
    return r
def closure(r, seeds):
    seen = set(seeds)
    st = list(seeds)
    while st:
        x = st.pop()
        for y in r[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return seen
def ms(tok):
    m = re.fullmatch(r"([\d.]+)(ms|s|m|min|h)", tok)
    if not m:
        return 0
    return float(m.group(1)) * {"ms": 1, "s": 1000, "m": 60000, "min": 60000, "h": 3600000}[m.group(2)]
def jobs(log):
    out = []
    total = 0
    for line in ANSI.sub("", open(log, encoding="utf-8", errors="replace").read()).splitlines():
        m = BUILT.search(line)
        if m:
            total = max(total, int(m.group(2)))
            out.append((m.group(3), sum(ms(t) for t in (m.group(4) or "").split())))
    return out, total
def hashes():
    return {m: hashlib.sha1(open(p, "rb").read()).hexdigest() for m, p in modules().items()}
mode = sys.argv[1]
if mode == "hashes":
    json.dump(hashes(), open(sys.argv[2], "w"))
elif mode == "row":
    name, log, wall, rc, before = sys.argv[2:7]
    mods = modules()
    r = rdeps(mods)
    js, total = jobs(log)
    old = json.load(open(before)) if before != "-" else {}
    new = hashes()
    changed = {m for m in new if old.get(m) != new[m]} if before != "-" else set(new)
    pred = closure(r, changed)
    built = {j.split(":")[0] for j, _ in js if j.split(":")[0] in mods}
    facets = collections.Counter(j.split(":", 1)[1] if ":" in j else "lean" for j, _ in js)
    f = " ".join(f"{k}{v}" for k, v in sorted(facets.items()))
    s = sum(d for _, d in js) / 1000
    print(f"{name} n={len(mods)} ch={len(changed)} pred={len(pred)} mods={len(built)} miss={len(pred - built)} extra={len(built - pred)} jobs={len(js)}/{total} [{f}] wall={float(wall):.1f} sum={s:.1f} rc={rc}")
PY
py() { python3 -I "$probe/parse.py" "$@"; }
now() { date +%s.%N; }
put() {
    find proof -path proof/.lake -prune -o -type f -name '*.lean' -print0 | xargs -0 rm -f
    git archive "$1" proof | tar -x
}
model=$(grep -m 1 'model name' /proc/cpuinfo | sed 's/^[^:]*: *//')
rows+=("cpu $(nproc) x $model")
rm -rf proof/.lake
first=1
for sha in $chain; do
    if [ $(( $(date +%s) - started )) -gt 900 ]; then
        rows+=("${sha:0:9} skipped: $(( $(date +%s) - started )) s used")
        continue
    fi
    if [ $first -eq 1 ]; then before=-; else (cd proof && py hashes "$probe/before.json"); before=$probe/before.json; fi
    put "$sha"
    t0=$(now); (cd proof && lake build > "$probe/${sha:0:9}.log" 2>&1); rc=$?; t1=$(now)
    rows+=("$(cd proof && py row "${sha:0:9}" "$probe/${sha:0:9}.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" "$before")")
    first=0
done
if [ $(( $(date +%s) - started )) -le 780 ]; then
    rm -rf proof/.lake
    t0=$(now); (cd proof && lake build > "$probe/cold.log" 2>&1); rc=$?; t1=$(now)
    rows+=("$(cd proof && py row cold "$probe/cold.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" -)")
else
    rows+=("cold skipped: $(( $(date +%s) - started )) s used")
fi
echo
echo "== PROBE 912 REPLAY =="
for row in "${rows[@]}"; do
    echo "$row"
done
echo "probe used $(( $(date +%s) - started )) s"
exit 1
