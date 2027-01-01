#!/usr/bin/env bash
# Temporary (work W2435). Never merged. Samples the stacks of one case.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/reader; chmod +x "$bin"
sudo apt-get update -qq; sudo apt-get install -y -qq elfutils >/dev/null 2>&1
d=$RUNNER_TEMP/prof; mkdir -p "$d"
timeout 240 "$bin" "$1" > "$d/out" 2>&1 &
sleep 3; n=0
while [ $n -lt 130 ]; do
  pid=$(pgrep -x reader | head -n 1); [ -n "$pid" ] || break
  echo "SAMPLE $n" >> "$d/stacks"; sudo timeout 20 eu-stack -n 0 -q -p "$pid" >> "$d/stacks" 2>> "$d/err" || true
  n=$((n+1)); sleep 1
done
wait; cut -c1-500 "$d/out"; sort "$d/err" | uniq -c | sort -rn | head -n 3
python3 - "$d/stacks" <<'P'
import sys,re,collections
S=[]; T=[]; cur=[]
def close():
    if cur: T.append(list(cur)); cur.clear()
for l in open(sys.argv[1],errors="replace"):
    if l.startswith("SAMPLE"): close(); S.append(T); T=[]
    elif l.startswith("TID"): close()
    else:
        m=re.match(r"#\d+\s+0x[0-9a-f]+\s*(.*)",l)
        if m: cur.append(m[1].strip() or "?")
close(); S.append(T)
def name(s):
    s=re.sub(r"^.*?(Kernel_|List_|CaseReader_|Array_)",r"\1",s)
    return re.sub(r"(___redArg|___boxed|___lam__\d+|_spec__\d+|___at__.*)","",s)[:80]
best=[max(t,key=lambda f:sum("Kernel" in x or "CaseReader" in x for x in f)) for t in S if t]
incl=collections.Counter(); chain=collections.Counter(); own=collections.Counter()
for f in best:
    k=[name(x) for x in f if "Kernel" in x]
    for x in set(k): incl[x]+=1
    if k: own[k[0]]+=1
    out=[]
    for x in reversed(k):
        if x not in out: out.append(x)
    chain[" > ".join(x.replace("Kernel_","") for x in out[:22])]+=1
n=len(best); print("samples",n,"frames",[len(f) for f in best[:5]])
for t,c,m in (("INCLUSIVE",incl,60),("INNERMOST",own,15),("CHAINS",chain,8)):
    print(t)
    for k,v in c.most_common(m): print(f"{100*v/max(n,1):5.1f}% {k}")
P
exit 0
