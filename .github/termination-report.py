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
            assert fn.split(".")[-1]==observed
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

# A transfer graph is per composition. Its signature dependencies, by
# contrast, are shared across specializations and users of a source file.
from graphlib import TopologicalSorter
import itertools

def closure(roots, arcs):
    found = set(roots)
    queue = list(found)
    while queue:
        for j in arcs.get(queue.pop(), ()):
            if j not in found:
                found.add(j)
                queue.append(j)
    return found

def components(arcs):
    reverse = c.defaultdict(set)
    order, seen = [], set()
    for i,js in arcs.items():
        for j in js: reverse[j].add(i)
    for node in arcs:
        stack = [(node,False)]
        while stack:
            i,done = stack.pop()
            if done: order.append(i)
            elif i not in seen:
                seen.add(i)
                stack.append((i,True))
                stack.extend((j,False) for j in arcs[i] if j not in seen)
    seen.clear()
    for node in reversed(order):
        if node in seen: continue
        group = set()
        stack=[node]
        while stack:
            i=stack.pop()
            if i in seen: continue
            seen.add(i)
            group.add(i)
            stack.extend(reverse[i])
        if len(group)>1 or node in arcs[node]: yield group

# Bit 1 denotes no wait, bit 2 at least one. A zero mask denotes no return.
def flow(blocks, start, ends, summaries, modular):
    work=[(start,1)]
    seen=set()
    result=0
    while work:
        block,bit=work.pop()
        if (block,bit) in seen: continue
        seen.add((block,bit))
        events, successors=blocks[block]
        mask=bit
        for event in events:
            if event in ('a','j'): effect=2
            else:
                kind,target,wait=event
                if kind=='s': continue
                if not modular and target in summaries: effect=summaries[target]
                elif wait==2: effect=2
                elif wait==1: effect=3
                else: effect=1
            if not effect:
                mask=0
                break
            mask=(mask & effect & 1) | ((mask | effect) & 2)
        if block in ends:
            result |= mask
            continue
        for dest in successors:
            if dest=='R':
                if not ends: result |= mask
            elif dest!=start or not ends:
                work.extend((dest,b) for b in (1,2) if mask & b)
    return result

def wait_masks(cfg):
    normal={i:0 for i in cfg}
    reverse=c.defaultdict(set)
    for i,blocks in cfg.items():
        for events,_ in blocks.values():
            for e in events:
                if isinstance(e,tuple) and e[0]!='s': reverse[e[1]].add(i)
    queue=set(cfg)
    while queue:
        i=queue.pop()
        new=flow(cfg[i],'0',set(),normal,False)
        if new!=normal[i]:
            assert new | normal[i] == new
            normal[i]=new
            queue.update(reverse[i])
    return normal

def measures(answer):
    if answer=='0': return {'constant'}
    out=set()
    for term in answer.split(','):
        if ':' not in term: continue
        binding,signs=term.split(':')
        if set(signs)=={'-'}: out.add('b'+binding)
        if set(signs)=={'+'}: out.add('-b'+binding)
    return out

def region(loc):
    return loc[0] in 'gb'

def analyse(group, entries):
    loops, rec, waits, local = {}, {}, c.defaultdict(set), {}
    arcs, users, per_input = c.defaultdict(set), c.defaultdict(set), c.defaultdict(set)
    formals, decls, statements, cycles, transfers = set(),set(),set(),set(),set()
    at_calls, callsites, bindings = c.defaultdict(set), c.defaultdict(set), c.defaultdict(set)
    ambiguous, gaps, structural = set(),set(),set()
    live=set()
    direct=set()
    counted=set()
    decoder=set()
    if group=='program':
        for file in ['raw_deflate','raw_deflate_dynamic','raw_deflate_dynamic_decode']:
            decoder.update(re.findall(r'^fn (\w+)',Path('tests/programs/'+file+'.wf').read_text(),re.M))
    for name,views in entries.items():
        def source(fn):
            if fn.startswith('std.'): return 'lib/'+fn
            if name.startswith('program/raw_deflate_') and fn in decoder: return 'decoder/'+fn
            return name+'/'+fn
        # Union source sites across module and entry views. Do not connect
        # numeric IDs from separate views into a recursive component.
        for g in views:
            keys={i:source(v[1]) for i,v in g.items()}
            graph={i:set(v[4]) & g.keys() for i,v in g.items()}
            mains={i for i in keys if g[i][1].split('.')[-1]=='main'}
            if mains:
                direct.add(name)
                live.update(keys[i] for i in closure(mains,graph))
            cyclic={}
            for component in components(graph):
                cycle=tuple(sorted({keys[i] for i in component}))
                cycles.add(cycle)
                for i in component: cyclic[i]=component
            cfg,headers={},[]
            for i,(key,fn,waiting,actuals,calls,trace) in g.items():
                d=keys[i]
                decls.add(d)
                per_input[name].add(d)
                for n,target in enumerate(actuals):
                    formal=d+'@'+str(n)
                    formals.add(formal)
                    if target in keys:
                        arcs[formal].add(keys[target])
                        bindings[keys[target]].add(formal)
                if trace is None:
                    gaps.add(d)
                    arcs[d].update(keys[j] for j in graph[i])
                    continue
                module,observed,atoms,starts,parts=trace
                statements.update((d,str(n)) for n in range(atoms))
                blocks={}
                cfg[i]=blocks
                resolved=[]
                for part in parts:
                    if part[0]=='L':
                        site,h,loc,edges,answer=part.split(':',4)
                        if answer=='counted':
                            counted.add((d,site))
                            continue
                        k=(d,site)
                        candidates=measures(answer)
                        loops.setdefault(k,candidates).intersection_update(candidates)
                        if region(loc): local[k]=(d,loc[1:])
                        headers.append((i,k,h,set(edges.split(',')) if edges else set()))
                        continue
                    b,rest=part[1:].split('=')
                    events,succ=rest.split('/')
                    steps=[]
                    blocks[b]=(steps,succ.split(',') if succ else [])
                    for event in events.split(','):
                        if not event: continue
                        if event in ('a','j'):
                            steps.append(event)
                            continue
                        target,loc,formal,wait,site,proof=event.split(':')
                        j=int(target[1:])
                        resolved.append(j)
                        steps.append((target[0],j,int(wait)))
                        if j not in keys: continue
                        dest=keys[j]
                        callsites[dest].add((d,site))
                        boundaries={dest}
                        if formal=='1':
                            positions=[n for n,a in enumerate(actuals) if a==j]
                            if len(positions)!=1: ambiguous.add((d,site))
                            if positions: boundaries={d+'@'+str(n) for n in positions}
                        arcs[d].update(boundaries)
                        if region(loc): at_calls[(d,loc[1:],loc[0],site)].update(boundaries)
                        if j in cyclic.get(i,()):
                            transfers.add((d,site,dest))
                            offered=set(proof.split('.')) if proof and formal=='0' else set()
                            rec.setdefault(d,offered).intersection_update(offered)

                if sorted(resolved)!=sorted(calls):
                    gaps.add(d)
                    arcs[d].update(keys[j] for j in graph[i])
            normal=wait_masks(cfg)
            for i,k,h,ends in headers:
                if not ends: continue
                waits[k].add(tuple(flow(cfg[i],h,ends,normal,m) for m in (True,False)))
    # Same coordinate in every occurrence of a declaration, including
    # overlapping projections of different concrete components.
    while True:
        changed=False
        for comp in cycles:
            common=set.intersection(*(rec.get(d,set()) for d in comp))
            for d in comp:
                if rec.get(d,set())!=common:
                    rec[d]=common.copy()
                    changed=True
        if not changed: break
    for d,targets in arcs.items():
        for t in targets: users[t].add(d)
    required=closure(set().union(*at_calls.values()),arcs)
    needed={k for k in loops if k in local or k[0] in required}
    needed_rec=set(rec) & required
    def programs(ds):
        return sum(bool(xs & ds) for xs in per_input.values())
    def counts(ds):
        return dict(c.Counter('lib' if d.startswith('lib/') else 'dependency' if '/package.' in d else 'own' for d in ds))
    print('INVENTORY',group,len(entries),counts(decls),len(formals),len(statements),'gaps',len(gaps),sorted(gaps)[:8],
          'ambiguous',len(ambiguous),sorted(ambiguous)[:5])
    print('SITES',group,counts(d for d,s in loops),counts(rec),len(cycles),len(transfers),
          'mandatory',counts(d for d,s in needed),counts(needed_rec),sum(bool(set(c)&required) for c in cycles),
          sum(d in required for d,s,t in transfers),'local',len(local))
    for mode in ('bare','scalar'):
        assigned={k for k,v in loops.items() if mode=='scalar' and v}
        ranked={d for d,v in rec.items() if mode=='scalar' and v}
        remaining=set(loops)-assigned
        roots={d for d,s in remaining}|(set(rec)-ranked)
        marked=closure(roots,users)
        failures={local[k] for k in remaining if k in local}
        bad=c.Counter()
        for (d,s,r,site),targets in at_calls.items():
            if targets & marked:
                failures.add((d,s))
                bad[r]+=1
        changed=(marked & decls)|ranked|{d for d,s in assigned}
        print('POLICY',group,mode,'marks',counts(marked&decls),'formal',len(marked&formals),
              'assigned',counts(d for d,s in assigned),counts(ranked),'mandatory assigned',len(assigned&needed),len(ranked&needed_rec),
              'affected',programs(changed),'atomics',len(failures),dict(bad),programs({d for d,s in failures}),
              'read-free incoming',sum(len(callsites[d]) for d in ranked),sum(len(bindings[d]) for d in ranked))
        print('REACH',group,mode,len(direct),len(live),len(live&marked),sum(d in live for d,s in loops),
              len(live&set(rec)),len(counted),'ranked transfers',sum(d in ranked for d,s,t in transfers),
              'ranked cycles',sum(set(comp)<=ranked for comp in cycles))
        if group in ('firn','case','program','partial'):
            assert not gaps
        if mode=='bare':
            bare=marked
            continue
        for version in (0,1):
            def mask(k):
                bits=0
                for w in waits[k]: bits |= w[version]
                return bits
            extra={k for k in remaining if mask(k)&1 and k not in needed}
            print('WAITS',group,version,dict(c.Counter(mask(k) for k in remaining-needed)),
                  'extra',len(extra),programs({d for d,s in extra}),
                  'new programs',sum(bool(xs&{d for d,s in extra}) and not xs&{d for d,s in failures} for xs in per_input.values()),
                  'examples',[(n,sorted(k for k in remaining-needed if mask(k)==n)[:3]) for n in [0,1,2,3]])
        print('ATOMIC-OPEN',group,sorted(needed-assigned)[:15],sorted(needed_rec-ranked)[:8])
        print('ATOMIC-SITES',group,sorted(failures)[:12])
        print('RECURSIVE',group,sorted(ranked)[:6],sorted(set(rec)-ranked)[:8])
        if group=='control': print('CONTROL',sorted(marked),sorted(assigned),sorted(ranked),sorted(failures),dict(waits))
    if group in ('case','program','firn','partial'):
        def emit(*args):
            print('LEDGER',group,*args,sep='\t')
        for d,site in sorted(loops):
            k=d,site
            bits=[]
            for ix in [0,1]:
                bit=0
                for w in waits[k]: bit |= w[ix]
                bits.append(bit)
            emit(d,site,int(k in needed),min(loops[k],default='-'),*bits,'-','-')
        for d in sorted(rec):
            incoming=','.join(a+'#'+s for a,s in sorted(callsites[d])) or '-'
            emit(d,'R',int(d in needed_rec),'p'+min(rec[d]) if rec[d] else '-', '-', '-',
                 incoming,','.join(sorted(bindings[d])) or '-')
        for d,site,t in sorted(transfers):
            print('TRANSFER',group,d,site,t,sep='\t')
        for d in sorted(bare):
            print('MARK',group,d,int(d in marked),sep='\t')
        for d,s in sorted(failures):
            print('BLOCKED',group,d,s,sep='\t')
    return locals()

def main():
    a,_ = read(sys.argv[1])
    b,data = read(sys.argv[2])
    names = expected()
    for fault in [dict(list(b.items())[1:]),dict(b,extra='accept'),dict(b,**{next(iter(b)):'different'})]:
        try: verify(names,a,fault)
        except AssertionError: pass
        else: raise AssertionError('missed verdict discrepancy')
    verify(names,a,b)
    for group in ['case','program']:
        report(group,data,b)
        analyse(group,{n:list(graphs(data[n])) for n in b if n.startswith(group+'/') and b[n]=='accept'})

if __name__=='__main__': main()
