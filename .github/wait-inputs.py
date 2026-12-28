"""Replay both wait policies on identical trial traces and fixed source annotations."""
import collections
import contextlib
import csv
import io
import os
from pathlib import Path
import runpy
import sys

tmp = Path(os.environ['RUNNER_TEMP'])
api = runpy.run_path(str(Path(sys.argv[1]) / '.github/termination-report.py'))
graphs = api['graphs']
root = Path(__file__).resolve().parents[1] / 'research/investigations/termination'

def table(name, group):
    with (root / (name + '.tsv')).open() as f:
        return [r for r in csv.DictReader(f, delimiter='\t') if r['group'] == group]

def analyse(group, entries):
    with contextlib.redirect_stdout(io.StringIO()):
        return api['analyse'](group, entries)

def masks(result, key):
    bits = [0,0]
    for pair in result['waits'][key]:
        for n in range(2):
            bits[n] |= pair[n]
    return bits

def witness(rows):
    loop = ('lib/std.collections.hash_map.hash_map_rebuild','L1')
    assert loop in rows['program/containers/hash-map-program.wf']
    assert loop not in rows['program/map_hash_map_values.wf']

def compare(group, entries):
    full = analyse(group, entries)
    remaining = full['remaining']
    assert remaining == {(r['declaration'],r['site']) for r in table('sites',group)
                         if r['site']!='R' and r['measure']=='-'}
    marks = {r['signature'] for r in table('marks',group) if r['remains']=='1'}
    assert marks == full['marked']
    baseline = {(r['declaration'],r['atomic']) for r in table('blocks',group)}
    assert baseline == full['failures']
    legacy = {name: {k for k in full['extra'] if k[0] in ds}
              for name,ds in full['per_input'].items()}
    old = set().union(*legacy.values())
    print('BEFORE',group,len(old),sum(map(bool,legacy.values())))
    if group == 'program':
        try:
            witness(legacy)
        except AssertionError:
            print('Original shared-owner regression reproduced')
        else:
            raise AssertionError('expected failing baseline')
    seen = collections.Counter()
    blocked = set()
    failures = set()
    totals = collections.defaultdict(lambda: [0,0])
    hits = [collections.defaultdict(set) for _ in range(2)]
    required = collections.defaultdict(set)
    rows = []
    for name,views in sorted(entries.items()):
        item = analyse(group,{name:views})
        assert item['decls'] == full['per_input'][name]
        seen.update(item['decls'])
        pending = remaining.intersection(item['loops'])
        bad = {item['local'][k] for k in pending if k in item['local']}
        bad.update((d,s) for (d,s,_,_),targets in item['at_calls'].items() if targets & marks)
        if bad:
            blocked.add(name)
            failures.update(bad)
        for k in sorted(pending):
            assert k[0] in marks
            mandatory = k in item['needed']
            required[k].add(mandatory)
            bits = masks(item,k)
            rows.append((name,*k,int(bool(bad)),int(mandatory),*bits))
            if mandatory:
                assert bad
                continue
            for n in range(2):
                totals[k][n] |= bits[n]
                if bits[n] & 1:
                    hits[n][name].add(k)
    assert failures == baseline
    assert set(required)==remaining
    print('SHARING',group,len(entries),sum(n>1 for n in seen.values()),len(blocked),
          'mixed mandatory',sorted(k for k,v in required.items() if len(v)>1))
    for n,users in enumerate(hits):
        if group=='program':
            witness(users)
            assert 'program/containers/hash-map-program.wf' not in blocked
            assert 'program/map_hash_map_values.wf' in blocked
        sites=set().union(*users.values())
        programs={name for name,v in users.items() if v}
        print('AFTER',group,n,dict(collections.Counter(v[n] for v in totals.values())),
              len(sites),len(programs),len(programs-blocked),'new sites',sorted(sites-old),
              'added inputs',sorted(programs-{name for name,v in legacy.items() if v}))
    for row in rows:
        print('WAITROW',group,*row,sep='\t')

if sys.argv[2]=='firn':
    view=max(graphs((tmp/'firn-on').read_text().splitlines()),key=len)
    assert len(view)==2574
    compare('firn',{'firn/test':[view]})
else:
    a,_=api['read'](tmp/'off')
    b,data=api['read'](tmp/'on')
    api['verify'](api['expected'](),a,b)
    for group in ['case','program']:
        compare(group,{n:list(graphs(data[n])) for n in b if n.startswith(group+'/') and b[n]=='accept'})
