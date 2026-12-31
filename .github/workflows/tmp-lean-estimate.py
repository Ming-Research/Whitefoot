import json, os, re, subprocess, sys, datetime, shutil, collections
from concurrent.futures import ThreadPoolExecutor
REPO = os.environ['GITHUB_REPOSITORY']
ROOT = os.getcwd()
TMP = os.environ['RUNNER_TEMP']
def sh(*a, **k): return subprocess.run(a, capture_output=True, text=True, errors='replace', **k)
def api(path): 
    r = sh('gh', 'api', path)
    return r.stdout if r.returncode == 0 else None
MAIN = sh('git', 'rev-parse', 'refs/remotes/origin/main').stdout.strip()
PREFIXES = ('proof-lake-v2-Linux-', 'fast-proof-v3-Linux-', 'proof-times-Linux-')
def have(c):
    if sh('git', 'cat-file', '-e', c + '^{commit}').returncode == 0: return True
    return sh('git', 'fetch', '--quiet', '--no-tags', 'origin', c).returncode == 0
def estimate(commit, check, pages, times, name):
    q = dict(version=1, repository=ROOT, commit=commit, main=MAIN, check=check, caches=dict(read_at='x', pages=pages))
    if check == 'formal': q['base'] = sh('git', 'rev-list', '--max-parents=0', MAIN).stdout.split()[0]
    if times: q['timings'] = times
    p = f'{TMP}/{name}.json'; json.dump(q, open(p, 'w'))
    r = sh('perl', '.github/proof-sources.pl', 'estimate', p)
    return json.loads(r.stdout) if r.returncode == 0 else dict(state='ERROR ' + r.stderr)
def snapshot():
    pages = {}
    for p in PREFIXES:
        pages[p] = json.loads(sh('gh', 'api', '--paginate', '--slurp', f'repos/{REPO}/actions/caches?per_page=100&key={p}').stdout)
        json.dump(pages[p], open(f'{TMP}/{p}.list', 'w'))
        print(p, [x['total_count'] for x in pages[p]])
    os.makedirs(f'{TMP}/bin')
    # main's select reads the saved list, by its prefix with the configuration.
    open(f'{TMP}/bin/gh', 'w').write(f'''#!/usr/bin/env python3
import json, sys
p = sys.argv[-1].split('&key=')[1]
kind = next(k for k in {PREFIXES!r} if p.startswith(k))
out = json.load(open('{TMP}/' + kind + '.list'))
for page in out: page['actions_caches'] = [e for e in page['actions_caches'] if e['key'].startswith(p)]
print(json.dumps(out))
''')
    os.chmod(f'{TMP}/bin/gh', 0o755)
    open(f'{TMP}/main.pl', 'w').write(sh('git', 'show', f'{MAIN}:.github/proof-sources.pl').stdout)
    shutil.copy('proof/whitefoot-times', f'{TMP}/times')
    commits = [MAIN]
    # Commits of kept fast builds are not named by their keys; take known heads.
    commits += 'cb6e9ce90c 6e0a7b85c1 612d555dfc 5b47fef77d 9cd2c01b74 6c0f96d173 9e9f2c93f8 b3fa2ff00f'.split()
    r = json.loads(api(f'repos/{REPO}/actions/workflows/fast.yml/runs?per_page=60') or '{}')
    kinds = collections.Counter()
    for c in commits:
        c = sh('git', 'rev-parse', '--verify', '--quiet', c + '^{commit}').stdout.strip() or c
        if len(c) < 40:
            full = json.loads(api(f'repos/{REPO}/commits/{c}') or '{}').get('sha')
            if not full or not have(full): print('not on GitHub:', c); continue
            c = full
        tree = f'{TMP}/tree'
        sh('git', 'worktree', 'remove', '--force', tree); sh('git', 'worktree', 'add', '--detach', tree, c)
        shutil.copy(f'{TMP}/times', f'{tree}/proof/whitefoot-times')
        for check in ('fast', 'formal'):
            a = estimate(c, check, pages, dict(path=f'{TMP}/times', key='proof-times-Linux-restored'), 's')
            out = f'{TMP}/out'; open(out, 'w').close()
            env = dict(os.environ, PATH=f'{TMP}/bin:' + os.environ['PATH'], GITHUB_OUTPUT=out, GITHUB_REF='refs/heads/main')
            said = sh('perl', f'{TMP}/main.pl', 'select', a['config'], check, cwd=tree, env=env)
            v = dict(re.findall(r'^(\w+)<<END_OF_KEYS\n(.*?)\nEND_OF_KEYS$', open(out).read(), re.M | re.S))
            keys = [k for k in [v['key'], *v['restore_keys'].split('\n')] if k]
            same = keys == [x['key'] for x in a['candidates']]
            cost = not keys or '%.0f' % a['work_seconds'] == v['cost']
            parts = []
            limit = 600 if check == 'fast' else 300
            for by in (a['division'].get('by_machines') or [dict(machines=8, used=0)]):
                open(out, 'w').close()
                sh('perl', f'{TMP}/main.pl', 'share', v['key'], str(by['machines']), str(limit), f'{TMP}/base', cwd=tree, env=env)
                n = len(json.loads(re.search(r'^parts<<END_OF_KEYS\n(.*)$', open(out).read(), re.M)[1]))
                parts.append((by['machines'], by['used'], n))
            kinds[check, a['state']] += 1
            print(f"{c[:10]} {check} {a['state']} modules={a['modules']} uncounted={a['uncounted']} work={a['work_seconds']} chain={a['chain_seconds']} one={a['one_machine_seconds']} keys_same={same} cost_same={cost} division={a['division']} share(machines,estimate,main)={parts} start={(a['start'] or {}).get('key','')[:170]} uncertain={a['uncertain']}")
    print(kinds)
def logs(job):
    return re.sub(r'^\S+Z ', '', api(f'repos/{REPO}/actions/jobs/{job}/logs') or '', flags=re.M)
LINE = re.compile(r'^((?:proof-lake-v2|fast-proof-v3)-\S+) of ([0-9a-f]{12}): (\d+) modules changed or import a change, (\d+) s of work$', re.M)
def one(run_check):
    run, check = run_check
    jobs = json.loads(api(f"repos/{REPO}/actions/runs/{run['id']}/jobs?per_page=100") or '{}').get('jobs', [])
    names = {j['name']: j for j in jobs}
    start = names.get('proof-start') if check == 'fast' else next((j for n, j in names.items() if n in ('scope', 'Choose what to check') or 'scope' in n.lower()), None)
    if not start or start['conclusion'] != 'success': return None
    text = logs(start['id'])
    listed = LINE.findall(text)
    commit = re.search(r'^\s*ref: ([0-9a-f]{40})$', text, re.M)
    if not listed or not commit: return None
    last = names.get('proof') or names.get('Lean model and proofs')
    parts = [j for n, j in names.items() if n.startswith('Lean part') and j['conclusion'] in ('success', 'failure')]
    builder = parts[0] if parts else last
    if not builder or builder['conclusion'] not in ('success', 'failure'): return None
    text = logs(builder['id'])
    count = re.search(r'(\d+) of (\d+) modules to rebuild \((\d+) changed', text)
    restored = re.search(r'^(?:Cache restored from key: |Restored )((?:proof-lake-v2|fast-proof-v3)-\S+)$', text, re.M)
    estimated = re.search(r'estimated rebuild ([0-9.]+) s', text)
    return dict(run=run['id'], at=run['created_at'], check=check, commit=commit[1], listed=listed, divided=len(parts), count=count and count.groups(), restored=restored and restored[1], estimated=estimated and estimated[1])
def finished():
    runs = []
    for wf, check, pages in (('fast.yml', 'fast', 3), ('proof.yml', 'formal', 1)):
        for page in range(1, pages + 1):
            got = json.loads(api(f'repos/{REPO}/actions/workflows/{wf}/runs?per_page=60&status=completed&page={page}') or '{}').get('workflow_runs', [])
            runs += [(r, check) for r in got]
    with ThreadPoolExecutor(6) as pool: found = [x for x in pool.map(one, runs) if x]
    print(len(runs), 'finished runs searched,', len(found), 'with a choice and a build')
    tally = collections.Counter()
    for f in found:
        if not f['count'] or not f['restored']: tally['no count or restored key in the log'] += 1; continue
        if not have(f['commit']): tally['commit gone'] += 1; continue
        keys = [k for k, *_ in f['listed']]
        pages = {p: [dict(total_count=0, actions_caches=[])] for p in PREFIXES[:2]}
        for n, k in enumerate(keys):
            p = next(p for p in PREFIXES if k.startswith(p))
            pages[p][0]['actions_caches'].append(dict(id=n, key=k, ref='refs/heads/main')); pages[p][0]['total_count'] += 1
        a = estimate(f['commit'], f['check'], pages, None, 'f')
        by = {c['key']: c['modules'] for c in a.get('candidates', [])}
        chose = {k: int(n) for k, _, n, _ in f['listed']}
        r = f['restored']; k = int(f['count'][0])
        first = r == keys[0]
        kind = 'failed' if '-partial-' in r else 'passed'
        d = None if r not in by else k - by[r]
        tally[f['check'], kind, 'first' if first else 'NOT FIRST', 'equal' if d == 0 else 'differs' if d is not None else 'not listed'] += 1
        print(f"{f['run']} {f['at']} {f['check']} {f['commit'][:10]} state={a['state']} {kind} {'first' if first else 'NOT-FIRST'} parts={f['divided']} estimate={by.get(r)} select={chose.get(r)} lake={k} of {f['count'][1]} ({f['count'][2]} changed) uncounted={a.get('uncounted')} reason={a.get('reason')} restored={r[:14]}..{re.sub('^.*?-[0-9a-f]{64}-', '', r)[:60]}")
    for k, v in sorted(tally.items(), key=str): print(v, k)
globals()[sys.argv[1]]()
