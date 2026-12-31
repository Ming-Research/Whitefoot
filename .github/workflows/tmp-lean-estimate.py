import collections, io, json, os, re, shutil, subprocess, sys, zipfile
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
    commits = [MAIN, *sh('git', 'rev-parse', 'HEAD^2', 'HEAD^3').stdout.split()]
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
        for check in ('fast',):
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
LINE = re.compile(r'^((?:proof-lake-v2|fast-proof-v3)-\S+) of ([0-9a-f]{12}): (\d+) modules changed or import a change, (\d+) s of work$', re.M)
failures = collections.Counter()
def ask(*path):
    r = subprocess.run(['gh', 'api', *path], capture_output=True)
    if r.returncode: failures[(path[0].split('/')[-1][:30], r.stderr.decode()[:160])] += 1; return None
    return r.stdout
def one(run_check):
    run, check = run_check
    got = ask(f"repos/{REPO}/actions/runs/{run['id']}/jobs?per_page=100")
    if not got: return 'no jobs'
    jobs = {j['name']: j for j in json.loads(got)['jobs']}
    first, last = ('proof-start', 'proof') if check == 'fast' else ('Choose whether to check', 'Lean model and proofs')
    parts = [n for n, j in jobs.items() if n.startswith('Lean part (') and j['conclusion'] in ('success', 'failure', 'cancelled')]
    if jobs.get(first, {}).get('conclusion') != 'success': return 'no choice'
    if not parts and jobs.get(last, {}).get('conclusion') not in ('success', 'failure'): return 'no build'
    z = ask(f"repos/{REPO}/actions/runs/{run['id']}/logs")
    if not z: return 'no log'
    text = {}
    with zipfile.ZipFile(io.BytesIO(z)) as archive:
        for n in archive.namelist():
            m = re.fullmatch(r'-?\d+_(.*)\.txt', n)
            if m: text[m[1]] = re.sub(r'^\S+Z ', '', archive.read(n).decode('utf-8', 'replace').lstrip('\ufeff').replace('\r\n', '\n'), flags=re.M)
    if first not in text: return 'log without the choice'
    listed = LINE.findall(text[first]); commit = re.search(r'^\s*ref: ([0-9a-f]{40})$', text[first], re.M)
    if not listed or not commit: return 'no list in the log'
    builders = [text[n] for n in [*parts, last] if n in text and (n in parts or jobs[last]['conclusion'] in ('success', 'failure'))]
    if not builders: return 'no log of a build'
    built, failed = set(), set()
    for t in builders:
        built |= set(re.findall(r'\bBuilt ([^\s:]+)(?: \([^()]*\))* \([0-9.]+(?:ms|s|m)\)', t))
        failed |= set(re.findall('^\\S*\u2716 .*?\\bBuilding ([^\\s:]+)', t, re.M))
    whole = text.get(last, '')
    count = re.search(r'(\d+) of (\d+) modules to rebuild \((\d+) changed', whole)
    restored = re.search(r'^(?:Cache restored from key: |Restored )((?:proof-lake-v2|fast-proof-v3)-\S+)$', builders[0], re.M)
    ends = sorted({jobs[n]['conclusion'] for n in (parts or [last])})
    joined = re.search(r'^Restored (\S+)$', whole, re.M)
    from datetime import datetime
    at = lambda t: datetime.fromisoformat(t.replace('Z', '+00:00'))
    took = [(at(x['completed_at']) - at(x['started_at'])).seconds for n in parts for x in jobs[n]['steps']
            if x['name'] == "Build this machine's modules" and x['completed_at'] and x['started_at']]
    return dict(run=run['id'], at=run['created_at'], check=check, commit=commit[1], listed=listed, parts=len(parts), ends='+'.join(ends),
                count=count and count.groups(), restored=restored and restored[1], built=built, failed=failed, joined=joined and joined[1], took=max(took, default='-'))
def importers(commit):
    r = sh('git', 'grep', '-E', r'^ *(public +)?(meta +)?import +', commit, '--', 'proof/*.lean')
    of = collections.defaultdict(set)
    for l in r.stdout.splitlines():
        m = re.match(r'[0-9a-f]+:proof/(.*?)\.lean: *(?:public +)?(?:meta +)?import +(?:all +)?(\S+)', l)
        if m: of[m[2]].add(m[1].replace('/', '.'))
    return of
def closure(names, of):
    seen, left = set(names), list(names)
    while left:
        for n in of.get(left.pop(), ()):
            if n not in seen: seen.add(n); left.append(n)
    return seen
def finished(wf, check, page):
    print(json.loads(ask('rate_limit'))['rate'])
    ids = {}
    for r in json.loads(ask(f'repos/{REPO}/actions/workflows/{wf}/runs?per_page=50&status=completed&page={page}') or b'{}').get('workflow_runs', []):
        ids[r['id']] = (r, check)
    for n in NAMED if (check, page) == ('fast', '1') else ():
        r = ask(f'repos/{REPO}/actions/runs/{n}')
        if r: ids[n] = (json.loads(r), 'fast')
    with ThreadPoolExecutor(12) as pool: got = list(pool.map(one, ids.values()))
    found = [x for x in got if isinstance(x, dict)]
    print(len(ids), 'finished runs searched,', len(found), 'with a choice and a build;', collections.Counter(x for x in got if isinstance(x, str)))
    print(failures)
    tally = collections.Counter()
    print('\t'.join('run at check commit state start order parts ends estimate select record lake_built lake_failed stopped_by_failure unchanged_products beyond uncounted build_s join codes'.split()))
    there = {f['commit'] for f in found if have(f['commit'])}
    def judge(f):
        if not f['restored']: tally['no restored key'] += 1; return
        if f['commit'] not in there: tally['commit gone'] += 1; return
        keys = [k for k, *_ in f['listed']]
        pages = {p: [dict(total_count=0, actions_caches=[])] for p in PREFIXES[:2]}
        for n, k in enumerate(keys):
            p = next(p for p in PREFIXES if k.startswith(p))
            pages[p][0]['actions_caches'].append(dict(id=n, key=k, ref='refs/heads/main')); pages[p][0]['total_count'] += 1
        a = estimate(f['commit'], f['check'], pages, None, f"f{f['run']}")
        by = {c['key']: c['modules'] for c in a.get('candidates', [])}
        chose = {k: int(n) for k, _, n, _ in f['listed']}
        r = f['restored']; e = by.get(r)
        order = 'first' if r == keys[0] else 'other' if r in keys else 'unlisted'
        kind = 'failed' if '-partial-' in r else 'passed'
        made = f['built'] | f['failed']
        # What imports a module that failed is not made; the rest that is not made is as it was.
        # A failed module of the library also stops what loads the library.
        of = importers(f['commit'])
        library = lambda n: n.split('.')[0] in ('Whitefoot', 'Fixtures')
        stopped = closure(f['failed'], of)
        if any(map(library, stopped)): stopped |= {n for n in closure({x for x in of if library(x)}, of) if not library(n)}
        stopped -= made
        u = a.get('uncounted')
        left = None if e is None else e + u - len(made | stopped)
        row = [f['run'], f['at'], f['check'], f['commit'][:10], a['state'], kind, order, f['parts'], f['ends'], e, chose.get(r),
               f['count'][0] if f['count'] else '-', len(f['built']), len(f['failed']), len(stopped), max(left, 0) if left is not None else '-',
               max(-left, 0) if left is not None else '-', u, f['took'], 'other-join' if f['joined'] and f['joined'] != r else '-', ' '.join(x for x in a['uncertain'] if x in ('fixture_inputs', 'shared_library', 'failed_build_without_roots'))]
        print('\t'.join(map(str, row)) + '\n', end='', flush=True)
        tally[f['check'], kind, order, 'select equal' if e == chose.get(r) else 'SELECT DIFFERS', 'within' if left is not None and left >= 0 else 'BEYOND'] += 1
    with ThreadPoolExecutor(4) as pool: list(pool.map(judge, found))
    for k, v in sorted(tally.items(), key=str): print(v, k)
NAMED = [53042479669, 53042482730, 53035972170, 53029075708, 53029260272, 53029294507, 53029499592, 53030094603, 53030420575]
globals()[sys.argv[1]](*sys.argv[2:])
