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
    r = sh('perl', NAMING, 'estimate', p)
    return json.loads(r.stdout) if r.returncode == 0 else dict(state='ERROR ' + r.stderr)
NAMING = TMP + '/naming.pl'
text = open('.github/proof-sources.pl').read()
at = "    $answer->{uncounted} = keys(%readers) + keys %loading;\n"
assert text.count(at) == 1
open(NAMING, 'w').write(text.replace(at, at + "    $answer->{names} = [sort keys %$rebuilt]; $answer->{more} = [sort keys %readers, keys %loading];\n"))
shutil.copy('.github/change-scope.sh', TMP)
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
        failed |= set(re.findall('^\\S*[\u26a0\u2716] .*?\\bBuilding ([^\\s:]+)', t, re.M))
    warned = {m for t in builders for m in re.findall('^\\S*\u26a0 .*?\\bBuilt ([^\\s:]+)', t, re.M)}
    stops = sum(len(re.findall('Timeout|timed out|was stopped|out of memory|reached the limit', t)) for t in builders)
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
                count=count and count.groups(), restored=restored and restored[1], built=built, failed=failed, warned=warned, stops=stops, joined=joined and joined[1], took=max(took, default='-'))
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
def finished(shard):
    ids = RUNS[int(shard)::6]
    def begin(x):
        got = ask(f'repos/{REPO}/actions/runs/{x[0]}')
        return one((json.loads(got), x[1])) if got else 'no run'
    with ThreadPoolExecutor(12) as pool: got = list(pool.map(begin, ids))
    found = [x for x in got if isinstance(x, dict)]
    print(len(ids), 'runs,', len(found), 'read;', collections.Counter(x for x in got if isinstance(x, str)), failures)
    print('ROW ' + ' '.join('run check start ends estimate uncounted built failed warned unpredicted stopped left left_changed last_job_only no_stage left_names'.split()))
    there = {f['commit'] for f in found if have(f['commit'])}
    def judge(f):
        if f['commit'] not in there: print('gone', f['run']); return
        keys = [k for k, *_ in f['listed']]
        pages = {p: [dict(total_count=0, actions_caches=[])] for p in PREFIXES[:2]}
        for n, k in enumerate(keys):
            p = next(p for p in PREFIXES if k.startswith(p))
            pages[p][0]['actions_caches'].append(dict(id=n, key=k, ref='refs/heads/main')); pages[p][0]['total_count'] += 1
        a = estimate(f['commit'], f['check'], pages, None, f"f{f['run']}")
        name = lambda p: p[:-5].replace('/', '.')
        own = {name(x) for x in a['names']}; more = {name(x) for x in a['more']}
        of = importers(f['commit'])
        library = lambda n: n.split('.')[0] in ('Whitefoot', 'Fixtures')
        outside = lambda names: {n for n in closure({x for x in of if library(x)}, of) if not library(n)} if any(map(library, names)) else set()
        made = f['built'] | f['failed']
        stopped = closure(f['failed'], of); stopped |= outside(stopped); stopped -= made
        left = (own | more) - made - stopped
        tree = re.sub('^.*?-[0-9a-f]{64}-', '', keys[0])[:40]
        changed = {name(x) for x in sh('git', 'diff-tree', '-r', '--name-only', tree, f['commit'] + ':proof').stdout.split() if x.endswith('.lean')}
        # Without a part's product, the last job builds nothing: neither the roots nor what is outside the library.
        last = {n for n in left if not library(n) or n in ('Whitefoot', 'Fixtures')} if f['parts'] else set()
        names = sorted(left)
        print('ROW ' + ' '.join(map(str, [f['run'], f['check'], 'failed' if '-partial-' in keys[0] else 'passed', f['ends'], len(own), len(more), len(f['built']), len(f['failed']), len(f['warned']),
              len(made - own - more), len(stopped), len(left), len(left & changed), len(last), f['stops'], ','.join(names[:12])])) + ('\nUNPREDICTED ' + ' '.join(sorted(made - own - more)[:10]) if made - own - more else '')
              + ('\nCHANGED ' + ' '.join(sorted(left & changed)[:10]) if left & changed else '') + '\n', end='', flush=True)
    with ThreadPoolExecutor(4) as pool: list(pool.map(judge, found))
RUNS = [[53028374989, "formal"], [53028555319, "formal"], [53029075708, "fast"], [53029260272, "fast"], [53029294507, "fast"], [53029352813, "formal"], [53029499592, "fast"], [53029781661, "formal"], [53030034960, "formal"], [53030094603, "fast"], [53030420575, "fast"], [53030919365, "formal"], [53030932059, "formal"], [53031581993, "formal"], [53032488270, "formal"], [53032669132, "formal"], [53032734185, "formal"], [53032985252, "formal"], [53033443220, "fast"], [53033488171, "fast"], [53033552676, "fast"], [53034041022, "formal"], [53034114633, "fast"], [53034235172, "fast"], [53034281929, "fast"], [53034285513, "fast"], [53034332503, "fast"], [53034349863, "fast"], [53034353554, "formal"], [53034482592, "fast"], [53034506393, "fast"], [53034509221, "fast"], [53034516537, "fast"], [53034525497, "fast"], [53034666655, "fast"], [53034701555, "fast"], [53034704388, "fast"], [53034808835, "fast"], [53034988804, "fast"], [53035115914, "fast"], [53035167952, "fast"], [53035247744, "fast"], [53035420819, "fast"], [53035573218, "fast"], [53035592648, "fast"], [53035731440, "formal"], [53035774428, "fast"], [53035904829, "fast"], [53035945362, "fast"], [53035972170, "fast"], [53035981268, "fast"], [53036026227, "fast"], [53036083296, "fast"], [53036148534, "fast"], [53036334434, "formal"], [53036430850, "fast"], [53036437135, "fast"], [53036493251, "fast"], [53036615347, "fast"], [53036677480, "fast"], [53036691515, "fast"], [53039306460, "fast"], [53039308295, "fast"], [53039318018, "fast"], [53039321176, "fast"], [53039324703, "fast"], [53039327823, "fast"], [53039331738, "fast"], [53039343274, "formal"], [53039371388, "formal"], [53039406814, "fast"], [53039410810, "fast"], [53039475872, "fast"], [53039479488, "fast"], [53039496912, "formal"], [53039576203, "fast"], [53039589934, "formal"], [53039600068, "fast"], [53039608944, "fast"], [53039640978, "fast"], [53039734197, "fast"], [53039896944, "fast"], [53039911992, "fast"], [53039914429, "fast"], [53039917994, "fast"], [53039931682, "fast"], [53039936521, "fast"], [53040053433, "fast"], [53040114906, "fast"], [53040157782, "fast"], [53040161230, "fast"], [53040201273, "fast"], [53040229610, "fast"], [53040325370, "fast"], [53040384322, "fast"], [53040417511, "formal"], [53040518849, "fast"], [53040533894, "fast"], [53040537495, "fast"], [53040576480, "fast"], [53040590956, "fast"], [53040684151, "fast"], [53040722338, "fast"], [53040725668, "fast"], [53040773747, "fast"], [53040777500, "fast"], [53040781723, "fast"], [53040868845, "fast"], [53040914638, "formal"], [53040965645, "fast"], [53040975208, "formal"], [53041040003, "formal"], [53041043330, "fast"], [53041110338, "fast"], [53041165762, "fast"], [53041271391, "fast"], [53041274272, "fast"], [53041332401, "fast"], [53041340472, "fast"], [53041414674, "fast"], [53041419248, "fast"], [53041471721, "fast"], [53041477849, "fast"], [53041614476, "fast"], [53041677419, "fast"], [53041690854, "fast"], [53041694113, "fast"], [53041755854, "formal"], [53041826891, "fast"], [53042078180, "fast"], [53042081330, "fast"], [53042096297, "fast"], [53042115575, "fast"], [53042153875, "formal"], [53042156873, "fast"], [53042347175, "fast"], [53042351554, "fast"], [53042384395, "fast"], [53042417256, "formal"], [53042447103, "fast"], [53042479669, "fast"], [53042482730, "fast"], [53042597695, "fast"], [53042666001, "fast"], [53042684299, "fast"], [53042729264, "fast"], [53042762165, "fast"], [53042899664, "formal"], [53042958633, "fast"], [53042977929, "fast"], [53043035211, "fast"], [53043152585, "fast"], [53043164603, "fast"], [53043419514, "fast"], [53043599999, "fast"], [53043613314, "fast"], [53043668629, "fast"], [53043823550, "fast"], [53043915774, "fast"], [53043929631, "fast"], [53044254681, "formal"], [53044619361, "fast"], [53044811086, "fast"], [53045128199, "fast"], [53045131885, "fast"], [53045177888, "fast"], [53045331259, "fast"], [53045533061, "fast"], [53045536112, "fast"], [53045948393, "fast"]]
globals()[sys.argv[1]](*sys.argv[2:])
