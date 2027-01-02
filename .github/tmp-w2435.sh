#!/usr/bin/env bash
# Temporary (work W2435). Never merged. Times the phases of reading one case.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/reader; chmod +x "$bin"
d=$RUNNER_TEMP/phase; mkdir -p "$d"
cat > "$d/t.py" <<'P'
import sys,time,collections
own=collections.Counter(); inc=collections.Counter(); n=collections.Counter(); top=collections.defaultdict(float)
st=[]; last=None; on=False; rest=0.0
def key(s): return s
for l in sys.stdin:
    t=time.monotonic(); l=l.rstrip("\n")
    if l=="TRACE": on=True; last=t; begun=t; continue
    if l=="END": print("TRACED %.1f s, outside every span %.1f s"%(t-begun,rest)); on=False; continue
    if not on or l[:2] not in ("B ","E "):
        print("ERR",l[:300]); continue
    dt=t-last; last=t
    if st: own[st[-1][0]]+=dt
    else: rest+=dt
    if l[0]=="B": st.append((l[2:],t)); n[l[2:]]+=1
    else:
        k,b=st.pop()
        if k not in [x[0] for x in st]: inc[k]+=t-b
        path=" > ".join(x[0] for x in st if not x[0].startswith("point"))+" > "+k
        if k!="derive" and not k.startswith("point"): top[path]+=t-b
for k,v in inc.most_common(40): print("SPAN %8.2f s with what it holds, %8.2f s own, %7d times  %s"%(v,own[k],n[k],k))
for k,v in sorted(top.items(),key=lambda x:-x[1])[:25]: print("PATH %8.2f %s"%(v,k))
P
PHASES=1 timeout 1500 "$bin" "$1" 2>&1 >"$d/out" | python3 "$d/t.py"
cut -c1-300 "$d/out"
timeout 400 "$bin" "$1" | cut -c1-300
exit 0
