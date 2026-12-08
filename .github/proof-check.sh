#!/usr/bin/env bash
# Temporary probe of item 912, taken back by the next commit: in place of the
# six stages, it times `lake build` from the Lake build directory main kept,
# after one theorem is appended to each of a few modules chosen by how many
# modules import them, and once from nothing, on one hosted machine. For each
# edit it compares the modules Lake built with the ones the import lines
# predict, and runs `lake build --no-build` first. It prints its table last and
# exits 1, so that the end of the step's output, which the engine shows of a
# failed step, is the table.
set -u
started=$(date +%s)
logs=${1:-${RUNNER_TEMP:-/tmp}/proof-logs}
mkdir -p "$logs"
probe=$logs/probe
mkdir -p "$probe"
cd proof || exit 1
cat > "$probe/parse.py" <<'PY'
import collections, json, os, re, sys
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
def closure(r, m):
    seen = {m}
    st = [m]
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
    v = float(m.group(1))
    return v * {"ms": 1, "s": 1000, "m": 60000, "min": 60000, "h": 3600000}[m.group(2)]
def jobs(log):
    out = []
    total = 0
    for line in ANSI.sub("", open(log, encoding="utf-8", errors="replace").read()).splitlines():
        m = BUILT.search(line)
        if m:
            total = max(total, int(m.group(2)))
            d = sum(ms(t) for t in (m.group(4) or "").split())
            out.append((m.group(3), d))
    return out, total
mode = sys.argv[1]
if mode == "deps":
    mods = modules()
    r = rdeps(mods)
    print(len(closure(r, sys.argv[2])) - 1)
elif mode == "row":
    name, log, wall, rc, nb_rc, nb_log, edited = sys.argv[2:9]
    mods = modules()
    r = rdeps(mods)
    js, total = jobs(log)
    built = {j.split(":")[0] for j, _ in js if j.split(":")[0] in mods}
    other = [j for j, _ in js if j.split(":")[0] not in mods]
    pred = closure(r, edited) if edited != "-" else set()
    nb = ANSI.sub("", open(nb_log, encoding="utf-8", errors="replace").read()) if nb_log != "-" else ""
    nb_mods = {m for m in mods if re.search(r"(?<![\w.])" + re.escape(m) + r"(?![\w.])", nb)}
    s = sum(d for _, d in js) / 1000
    print(f"{name} pred={len(pred)} built={len(js)}/{total} mods={len(built)} miss={len(pred - built)} extra={len(built - pred)} other={len(other)} wall={float(wall):.1f} sum={s:.1f} rc={rc} nb={nb_rc}/{len(nb.splitlines())}/{len(nb_mods)}")
elif mode == "vector":
    log = sys.argv[2]
    mods = modules()
    js, total = jobs(log)
    per = collections.Counter()
    other = 0
    for j, d in js:
        m = j.split(":")[0]
        if m in mods:
            per[m] += d
        else:
            other += d
    names = sorted(mods)
    vals = [str(round(per[m] / 100)) for m in names]
    print(f"vector {len(names)} modules first={names[0]} last={names[-1]} other={round(other / 100)} (tenths of s, module order of sorted names)")
    line = ""
    for v in vals:
        if len(line) + len(v) + 1 > 180:
            print(line)
            line = ""
        line += ("," if line else "") + v
    print(line)
elif mode == "facets":
    log = sys.argv[2]
    js, _ = jobs(log)
    c = collections.Counter()
    d = collections.Counter()
    for j, t in js:
        f = j.split(":", 1)[1] if ":" in j else "-"
        c[f] += 1
        d[f] += t
    print("facets " + " ".join(f"{k}:{c[k]}/{d[k] / 1000:.0f}s" for k in sorted(c)))
PY
py() { python3 -I "$probe/parse.py" "$@"; }
now() { date +%s.%N; }
model=$(grep -m 1 'model name' /proc/cpuinfo | sed 's/^[^:]*: *//')
rows=()
rows+=("cpu $(nproc) x $model; lake $(lake --version 2>&1 | head -1 | cut -c1-60); restored=${WHITEFOOT_PROOF_CACHE:-none}")
t0=$(now); lake build > "$probe/init.log" 2>&1; rc=$?; t1=$(now)
rows+=("$(py row init "$probe/init.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" - - -)")
snapshot=${RUNNER_TEMP:-/tmp}/lake-snapshot
t0=$(now); rm -rf "$snapshot"; cp -a .lake "$snapshot"; t1=$(now)
rows+=("snapshot $(du -sh .lake | cut -f1) copied in $(awk "BEGIN{printf \"%.1f\", $t1 - $t0}") s; rsync $(command -v rsync >/dev/null && echo yes || echo no)")
trace=$(find .lake/build/lib/lean/Whitefoot -maxdepth 1 -name 'Value.trace' | head -1)
[ -n "$trace" ] && rows+=("trace $(head -c 170 "$trace" | tr '\n' ' ')")
rows+=("files $(ls .lake/build/lib/lean/Whitefoot/ | grep '^Value\.' | tr '\n' ' ' | cut -c1-150)")
restore() {
    if command -v rsync >/dev/null; then
        rsync -a --delete "$snapshot/" .lake/
    else
        rm -rf .lake
        cp -a "$snapshot" .lake
    fi
}
scenario() {
    local name=$1 module=$2
    if [ $(( $(date +%s) - started )) -gt 780 ]; then
        rows+=("$name skipped: $(( $(date +%s) - started )) s used")
        return
    fi
    local file=${module//.//}.lean
    printf '\n/-- probe of item 912 -/\ntheorem zzProbe912 : True := trivial\n' >> "$file"
    lake build --no-build > "$probe/$name.nb.log" 2>&1
    local nb_rc=$?
    local t0 t1 rc
    t0=$(now); lake build > "$probe/$name.log" 2>&1; rc=$?; t1=$(now)
    rows+=("$(py row "$name" "$probe/$name.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" "$nb_rc" "$probe/$name.nb.log" "$module")")
    git checkout -q -- "$file"
    restore
}
t0=$(now); lake build > "$probe/none.log" 2>&1; rc=$?; t1=$(now)
rows+=("$(py row none "$probe/none.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" - - -)")
scenario fixture1 Fixtures.Chapter6Testing
scenario sealing5 WhitefootProof.Sealing
scenario leaf47 Whitefoot.OpProof.Windows
scenario value179 Whitefoot.Value
if [ $(( $(date +%s) - started )) -le 600 ]; then
    rm -rf .lake
    t0=$(now); lake build > "$probe/cold.log" 2>&1; rc=$?; t1=$(now)
    rows+=("$(py row cold "$probe/cold.log" "$(awk "BEGIN{print $t1 - $t0}")" "$rc" - - -)")
    rows+=("$(py facets "$probe/cold.log")")
    restore
else
    rows+=("cold skipped: $(( $(date +%s) - started )) s used")
fi
scenario ops68 Whitefoot.Ops
scenario grammar110 Whitefoot.Grammar
scenario step136 Whitefoot.Step
echo
echo "== PROBE 912 RESULTS =="
for row in "${rows[@]}"; do
    echo "$row"
done
[ -f "$probe/cold.log" ] && py vector "$probe/cold.log"
echo "probe used $(( $(date +%s) - started )) s"
exit 1
