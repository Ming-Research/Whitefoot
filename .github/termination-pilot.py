"""Read the graph and trace rows of an isolated invocation."""
import sys, os, collections as c, json, runpy
from pathlib import Path
api=runpy.run_path(str(Path(__file__).with_name('termination-report.py')))
graphs,analyse=api['graphs'],api['analyse']
tmp=Path(os.environ['RUNNER_TEMP'])
mode=sys.argv[1]
if mode=='controls':
    entries={}
    for p in sorted((tmp/'controls').glob('*.out')):
        entries['control/'+p.stem]=[max(graphs(p.read_text().splitlines()),key=len)]
    r=analyse('control',entries)
    marks=r['marked']
    assert {s.rsplit('/',1)[1] for s in marks if s.startswith('control/service/')}=={'pump','main'}
    assert not any(s.startswith('control/finite/') for s in marks)
    assert 'control/unmeasured/accept_callback@0' in marks
    assert 'control/unmeasured/ordinary_return' not in marks
    assert any(d.startswith('control/atomic-loop/') for d,s in r['failures'])
    assert any('control/recursive/visit_client' in comp for comp in r['cycles'])
    assert not any('control/callback/visit_client' in comp for comp in r['cycles'])
    assert any(d=='control/service/pump' and w=={(2,2)} for (d,s),w in r['waits'].items())
    reach=api['closure']
    parent='control/service/main'
    pump='control/service/pump'
    assert pump in r['arcs'][parent]
    assert parent not in reach(r['roots'],dict(r['users'],**{pump:set()}))
    actual='control/unmeasured/accept_callback@0'
    assert r['arcs'][actual] & marks and actual in marks
    assert reach(set(),{'a':{'b'},'b':{'a'}})==set()
    print('controls passed')
    sys.exit()
if mode=='compare':
    a,b=[json.loads(Path(p).read_text()) for p in sys.argv[2:]]
    gaps=a.pop('!gaps')
    for k in sorted(a.keys()|b.keys()):
        result='new-only' if k not in a else 'old-only' if k not in b else 'agree' if a[k]==b[k] else 'differ'
        print('MATCH',k,result,gaps.get(k,'?'),json.dumps(a.get(k),separators=(',',':')),json.dumps(b.get(k),separators=(',',':')),sep='\t')
    common=a.keys() & b.keys()
    different=sorted(k for k in common if a[k]!=b[k])
    print('CROSS',len(a),len(b),len(common),len(different),different[:6])
    for k in different[:5]: print(k,a[k],b[k])
    print('ONLY',sorted(a.keys()-b.keys())[:5],sorted(b.keys()-a.keys())[:5])
    sys.exit()
lines=(tmp/'firn-on').read_text().splitlines()
views=list(graphs(lines))
print('views', sorted(map(len,views),reverse=True)[:30])
largest=max(views,key=len)
if mode=='old':
    assert len(largest)==2574
    analyse('firn',{'firn/test':[largest]})
    views=[largest]
else:
    analyse('partial',{'partial/firn':views})
premises={}
for line in lines:
    if line.startswith('PREMISE '):
        _,key,n=line.split()
        premises[key]=max(premises.get(key,0),int(n))
gaps={}
rows=c.defaultdict(set)
for g in views:
    graph={i:set(v[4]) & g.keys() for i,v in g.items()}
    cyclic={i:comp for comp in api['components'](graph) for i in comp}
    for i,(key,fn,waiting,actuals,calls,tr) in g.items():
        if not tr: continue
        for p in tr[4]:
            if p.startswith('L'):
                site,h,loc,edges,answer=p.split(':',4)
                if answer=='counted': continue
                k=fn+'/'+site
                gaps[k]=max(gaps.get(k,0),premises.get(key,99999))
                rows[k].add((h,edges,answer))
            elif p.startswith('B'):
                for e in p.split('=')[1].split('/')[0].split(','):
                    if e and e[0] in 'rcs' and int(e.split(':')[0][1:]) in cyclic.get(i,()):
                        k=fn+'/call'+e.split(':')[4]
                        gaps[k]=max(gaps.get(k,0),premises.get(key,99999))
                        j=int(e.split(':')[0][1:])
                        rows[k].add((p.split('=')[0],g[j][1],e.split(':')[2],e.split(':')[5]))
print('ROWS',len(rows), 'mixed',sum(len(v)>1 for v in rows.values()))
for k,v in sorted(rows.items()):
    if k.startswith(('scripting.','package.halo.vm.drive')): print('SAMPLE',k,sorted(v))
data={k:sorted(v) for k,v in rows.items()}
if mode=='old': data['!gaps']=gaps
(tmp/(mode+'.json')).write_text(json.dumps(data,sort_keys=True))
