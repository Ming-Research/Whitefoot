"""Join trial records with the independently enumerated source inventory."""
import collections as c
import json, re, sys
from pathlib import Path

def expected():
    cases = {'case/'+json.loads(line)['id'] for line in Path('tests/conformance/manifest.jsonl').read_text().splitlines() if line.startswith('{')}
    root = Path('tests/programs')
    programs = set()
    for p in root.rglob('*.wf'):
        if (p.parent/'modules.wfg').exists():
            programs.add('program/'+p.parent.name)
        elif re.search(r'^fn main\(', p.read_text(), re.M):
            programs.add('program/'+str(p.relative_to(root)))
    return cases | programs

def read(path):
    results, data = {}, {}
    active = None
    for line in open(path):
        if line.startswith('INPUT '):
            assert active is None, active
            active = line.split()[1]
            assert active not in results
            data[active] = []
        elif line.startswith('VERDICT '):
            _, name, verdict = line.strip().split(' ',2)
            assert name == active
            results[name] = verdict
            active = None
        elif active and line.startswith(('TRACE ','BEGIN_GRAPH ','BODY ','END_GRAPH')):
            data[active].append(line.rstrip())
    assert active is None
    return results, data

def verify(names, a, b):
    assert names == a.keys(), sorted(names ^ a.keys())[:10]
    assert a == b, [(n,a.get(n),b.get(n)) for n in names if a.get(n)!=b.get(n)][:8]
    assert all(v.split(':')[0] in ['accept','reject','unsupported'] for v in b.values())

def graphs(lines):
    traces = {}
    for line in lines:
        if line.startswith('TRACE '):
            _,key,module,name,atoms,starts,*parts = line.split()
            traces[key] = (module,name,int(atoms),int(starts),parts)
        elif line.startswith('BEGIN_GRAPH '):
            graph = {}
            size,edges = map(int,line.split()[1:3])
        elif line.startswith('BODY '):
            key,name,waits,actuals,calls = re.fullmatch(r'BODY (\S+) (\S+) (\w+) (\[.*?\]) (\[.*\])',line).groups()
            idx = int(key.split(':')[0])
            graph[idx] = (key,name,waits,json.loads(actuals),json.loads(calls),traces.get(key))
        elif line == 'END_GRAPH':
            assert len(graph)==size and sum(len(g[4]) for g in graph.values())==edges
            yield graph

def report(group, data, results):
    count = c.Counter()
    examples = c.defaultdict(list)
    modules = c.Counter()
    def issue(kind, *args):
        count[kind]+=1
        if len(examples[kind])<4: examples[kind].append(args)
    for name,lines in data.items():
        if not name.startswith(group+'/'): continue
        verdict = results[name].split(':')[0]
        count[verdict]+=1
        if verdict!='accept':
            if group=='program': issue('prior',name,results[name])
            continue
        views = list(graphs(lines))
        if not views: issue('no-view',name); continue
        if len(views)>1: count['multiple']+=1
        g = max(views,key=len)
        for i,(key,fn,waits,actuals,calls,trace) in g.items():
            count['bodies']+=1
            if not trace: issue('no-form',name,key[:100]); continue
            module,observed,atoms,starts,parts = trace
            assert fn==observed
            modules[module]+=1
            count['atoms']+=atoms
            seen,spawned = [],0
            for part in parts:
                if part.startswith('L'):
                    _,header,loc,edges,answer=part.split(':',4)
                    if answer=='counted': count['counted']+=1; continue
                    count['ordinary']+=1
                    if loc.startswith('b'): count['local']+=1
                    if answer=='X': issue('missing',name,fn)
                    if answer=='!': issue('contradictory',name,fn)
                    if answer=='0': count['no-backedge']+=1
                    elif any(len(set(s.split(':')[1]))==1 for s in answer.split(',') if ':' in s):
                        count['strict']+=1
                elif part.startswith('B'):
                    events=part.split('=')[1].split('/')[0]
                    for event in events.split(','):
                        if not event or event in ['a','j']: continue
                        target,loc,formal,wait,site,proof=event.split(':')
                        seen.append(int(target[1:]))
                        spawned+=target[0]=='s'
                        count['formal']+=int(formal)
                        count['tails']+=target[0]=='r'
                        if loc.startswith('g'): count['guard']+=1
                        if int(target[1:])==i:
                            count['self']+=1
                            if proof: count['smaller']+=1
            if sorted(calls)!=sorted(seen): issue('edges',name,fn,len(calls),len(seen))
            if starts!=spawned: issue('starts',name,fn,starts,spawned)
    print(group,dict(count),modules.most_common(12),dict(examples),flush=True)

a,_ = read(sys.argv[1])
b,data = read(sys.argv[2])
names = expected()
for fault in [dict(list(b.items())[1:]),dict(b,extra='accept'),dict(b,**{next(iter(b)):'different'})]:
    try: verify(names,a,fault)
    except AssertionError: pass
    else: raise AssertionError('missed verdict discrepancy')
verify(names,a,b)
for group in ['case','program']: report(group,data,b)
