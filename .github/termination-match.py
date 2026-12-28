import collections as c
import json, os, re, runpy, sys
from pathlib import Path
base=Path(__file__).resolve().parent
api=runpy.run_path(str(base/'termination-report.py'))
decide=runpy.run_path(str(base/'termination-decision.py'))['decide']
tmp=Path(os.environ['RUNNER_TEMP'])
mode=sys.argv[1]

def compare(site,a,b):
    if not a or not b: return 'old-only' if a else 'new-only'
    if any(row['gap'] for row in a+b): return 'premise-gap'
    if any(not row['stable'] for row in a+b): return 'unstable-binding'
    def index(rows):
        return {json.dumps(row['identity']):row for row in rows}
    x,y=index(a),index(b)
    if len(x)!=len(a) or len(y)!=len(b): return 'ambiguous'
    if x.keys()!=y.keys(): return 'instance-gap'
    count=0
    proved=0
    for key,row in x.items():
        other=y[key]
        if row['signature']!=other['signature']: return 'signature-gap'
        if row['edges']!=other['edges']: return 'edge-gap'
        left=row['queries']
        right=other['queries']
        if not left or not right: return 'no-query'
        if set(left)!=set(right): return 'coordinate-gap'
        if any(len(left[q])!=1 or len(right[q])!=1 for q in left): return 'ambiguous'
        if any(left[q][0][0]!=right[q][0][0] for q in left): return 'context-gap'
        if any(left[q][0][1]!=right[q][0][1] for q in left): return 'different'
        count+=len(left)
        for q in left:
            verdict=decide(['Proved' if left[q][0][1] in ('+','-') else 'Open'], not row['gap'])
            proved+=verdict=='confirmed'
    print('PAIRED',site,count,proved)
    return 'matched'

if mode=='compare':
    old,new=[json.loads(Path(p).read_text()) for p in sys.argv[2:]]
    counts=c.Counter()
    for k in sorted(old.keys()|new.keys()):
        a,b=old.get(k,[]),new.get(k,[])
        status=compare(k,a,b)
        counts[status]+=1
        print('STRICT',k,status,len(a),len(b),sum(len(r['queries']) for r in a),
              sum(len(r['queries']) for r in b),sep='\t')
    print('CLASSIFIED',counts)
    assert len(old)==718 and len(new)==213 and counts['matched'] and not counts['different']
    # Withhold one prerequisite from a real matched comparison and
    # keep its answers, bindings and context fingerprints untouched.
    key=next(k for k in sorted(new) if compare(k,old.get(k,[]),new[k])=='matched')
    row=old[key][0]
    row['gap']=1
    assert compare(key,old[key],new[key])=='premise-gap'
    row['gap']=0
    row['identity'].append('changed-binding')
    assert compare(key,old[key],new[key])=='instance-gap'
    row['identity'].pop()
    next(iter(row['queries'].values()))[0][0]='other-premises'
    assert compare(key,old[key],new[key])=='context-gap'
    print('MUTATIONS',key,'missing prerequisite, changed binding and changed facts excluded')
    sys.exit()

lines=(tmp/'firn-on').read_text().splitlines()
gaps={}
signatures=c.defaultdict(set)
observations=c.defaultdict(lambda:c.defaultdict(set))
for line in lines:
    if line.startswith('PAIR '):
        _,key,site,expr,edge,digest,answer=line.split()
        observations[key,site][expr+'@'+edge].add((digest,answer))
    if line.startswith('PREMISE '):
        _,key,n=line.split()
        gaps[key]=max(gaps.get(key,0),int(n))
    if line.startswith('BOUND '):
        _,key,signature=line.split(' ',2)
        signatures[key].add(signature)
views=list(api['graphs'](lines))
if mode=='old':
    views=[max(views,key=len)]
    assert len(views[0])==2574
result=c.defaultdict(list)
for g in views:
    graph={i:set(v[4]) & g.keys() for i,v in g.items()}
    cyclic={i:comp for comp in api['components'](graph) for i in comp}
    def symbol(i):
        return g[i][0].split(':',3)[3] if i in g else '?'
    def stable(name):
        return name!='?' and ('$instance$' not in name or len(name.rsplit('$',1)[-1])==16)
    for i,(key,fn,waiting,actuals,calls,trace) in g.items():
        if not trace: continue
        def add(site,edges,callee=None):
            ids=[i]+([] if callee is None else [callee])
            identity=[[symbol(j),[symbol(n) for n in g[j][3]]] for j in ids]
            trusted=all(stable(name) and all(map(stable,bindings)) for name,bindings in identity)
            gap=max(gaps.get(g[j][0],1) for j in ids) if mode=='old' else 0
            sig=[sorted(signatures[g[j][0]]) for j in ids]
            trusted=trusted and all(len(v)==1 and v[0].startswith('false ') for v in sig)
            queries={q:sorted(values) for q,values in observations[key,site].items()}
            result[fn+'/'+site].append(dict(identity=identity,signature=sig,stable=trusted,
                                            edges=edges,gap=gap,queries=queries))
        for part in trace[4]:
            if part.startswith('L'):
                site,h,loc,edges,answer=part.split(':',4)
                if answer!='counted': add(site,[h,loc,edges])
            if part.startswith('B'):
                for ev in part.split('=')[1].split('/')[0].split(','):
                    if not ev or ev in ('a','j'): continue
                    call,loc,formal,wait,site,proof=ev.split(':')
                    j=int(call[1:])
                    if j in cyclic.get(i,()): add('call'+site,[part.split('=')[0],loc,formal,call[0]],j)
print('RECORDS',mode,len(result),sum(map(len,result.values())),len(observations))
(tmp/(mode+'.json')).write_text(json.dumps(result,sort_keys=True))
