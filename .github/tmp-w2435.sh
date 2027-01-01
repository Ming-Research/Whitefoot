#!/usr/bin/env bash
# Temporary (work W2435). Never merged. Samples the stacks of one case.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/reader; chmod +x "$bin"
if [ "$1" = spelled ]; then
  one() { ulimit -v 6000000; out=$(timeout 100 "$bin" "$1" 2>&1); s=$?; grep -q '^RESULT' <<<"$out" || out="$out"$'\n'"RESULT"$'\t'"$1"$'\t'"NO RESULT, exit $s"; tail -c 2000 <<<"$out"; }
  export -f one; export bin
  ls ../tests/w2435/spelled/*.wf | xargs -P 3 -I{} bash -c 'one "$@"' _ {}
  exit 0
fi
if [ "$1" = programs ]; then for f in ../tests/w2435/v/*.wf ; do timeout 100 "$bin" "$f" 2>&1 | cut -c1-900; done; for c in eff5-pos-captured-length-outlives-the-replaced-window fn4-neg-bound-actual-signature; do timeout 100 "$bin" $c 2>&1 | cut -c1-900; done; exit 0; fi
sudo apt-get update -qq; sudo apt-get install -y -qq linux-tools-common "linux-tools-$(uname -r)" >/dev/null 2>&1
perf --version
sudo sysctl -w kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0 >/dev/null
d=$RUNNER_TEMP/prof; mkdir -p "$d"
timeout -s INT 240 perf record -e cpu-clock -F 29 --call-graph dwarf,32768 -o "$d/data" "$bin" "$1" 2>&1 | grep -v '^\[' | cut -c1-600 | tail -n 30
timeout 1500 perf script -i "$d/data" -F comm,ip,sym 2>/dev/null > "$d/stacks"
python3 - "$d/stacks" <<'P'
import sys,re,collections
incl=collections.Counter(); own=collections.Counter(); pair=collections.Counter(); n=0; st=[]
def name(l):
    p=l.split(None,1); s=(p[1] if len(p)>1 else "?").strip()
    s=re.sub(r"^(lp_|l_)?whitefoot_x2dproof_","",s); s=re.sub(r"^lp_","",s)
    return re.sub(r"(___redArg|___boxed|_spec__\d+.*|___lam__\d+.*|___lambda__\d+.*|\.\w+\.\d+|\.part\.\d+)+$","",s)[:110]
def flush():
    global n
    if not st: return
    n+=1; f=[name(x) for x in st]; own[f[0]]+=1
    for x in set(f): incl[x]+=1
    k=[x for x in f if "Kernel" in x]; seen=[]
    for x in reversed(k):
        if x not in seen: seen.append(x)
    pair[" > ".join(x.replace("Kernel_","") for x in seen[:14])]+=1
for l in open(sys.argv[1],errors="replace"):
    if not l.strip(): flush(); st=[]
    elif l[0] in " \t": st.append(l)
flush()
print("samples",n)
if n:
    print("INCLUSIVE")
    for k,v in incl.most_common(70): print(f"{100*v/n:5.1f}% {k}")
    print("SELF")
    for k,v in own.most_common(25): print(f"{100*v/n:5.1f}% {k}")
    print("OUTER PATHS")
    for k,v in pair.most_common(12): print(f"{100*v/n:5.1f}% {k}")
P
exit 0
