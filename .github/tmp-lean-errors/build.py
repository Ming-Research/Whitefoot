"""Judge every module of the Lean models past errors (temporary, W2257)."""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, time
root = pathlib.Path('proof').resolve()
lib = root / '.lake/build/lib/lean'
state = pathlib.Path(os.environ['STATE']).resolve()
state.mkdir(parents=True, exist_ok=True)
driver = str(pathlib.Path('.github/tmp-lean-errors/Frontend.lean').resolve())
limit = time.time() + 60 * int(os.environ.get('MINUTES', '70'))
src, imports, sha = {}, {}, {}
for d in ('Whitefoot', 'WhitefootProof', 'Fixtures', 'SpecText'):
    for p in list((root / d).rglob('*.lean')) + [root / (d + '.lean')]:
        if p.exists():
            m = '.'.join(p.relative_to(root).with_suffix('').parts)
            t = p.read_text()
            src[m] = p
            sha[m] = hashlib.sha1(p.read_bytes()).hexdigest()
            imports[m] = re.findall(r'^(?:public )?(?:meta )?import (?:all )?([\w.«»]+)', t, re.M)
for m in imports: imports[m] = [i for i in imports[m] if i in src]
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for i in imports[m]: visit(i)
    order.append(m)
sys.setrecursionlimit(10000)
for m in sorted(src): visit(m)
closure = {}
for m in order: closure[m] = set(imports[m]).union(*[closure[i] for i in imports[m]])
# The parts: the modules under OwnProofs with all they import, the ones the
# rest of the model and the fixtures of this work import beside them, and the
# ones above both.
chosen = {'Fixtures.' + n for n in ('GuardReads', 'OwnershipStopsTesting', 'OwnershipCounterexamples', 'StoppedKeyReads', 'ReadBodies', 'ReadBodyUnread')}
wanted = {m for m in order if m.startswith('Whitefoot.') or m.startswith('Fixtures.Key') or m in chosen}
wanted = wanted.union(*[closure[m] for m in wanted])
under = {m for m in order if m.startswith('Whitefoot.OwnProofs')}
low = under.union(*[closure[m] for m in under])
above = {m for m in wanted if m not in low and closure[m] & under}
# The typing walk with its proofs and fixtures, and what they import.
tops = {'Whitefoot.' + n for n in ('CodeProgress', 'KeyTapes', 'DescriptorFormation', 'ReadProgram.RowReading')} | {
    'Fixtures.' + n for n in ('KeySelections', 'KeySelectors', 'Review1926Again', 'MapMeasures', 'DescriptorBorrows',
                              'DescriptorPrograms', 'RowsRealized', 'TypingLimits', 'KeyFirstTesting', 'KeyOriginChecks')}
assert tops <= set(order), tops - set(order)
typing = tops.union(*[closure[m] for m in tops])
home = {'own': low, 'others': wanted - low - above, 'users': above, 'typing': typing}[os.environ['PART']]
need = home.union(*[closure[m] for m in home])
order = [m for m in order if m in need]
kept = {}
rec = root / '.lake/whitefoot-sources'
if rec.exists():
    for l in rec.read_text().splitlines():
        h, p = l.split(' ', 1); kept['.'.join(pathlib.Path(p).with_suffix('').parts)] = h
def olean(m): return lib / (m.replace('.', '/') + '.olean')
base = {m for m in order if kept.get(m) == sha[m] and olean(m).exists()}
base = {m for m in base if closure[m] <= base}
sf = state / 'state.json'
earlier = []
for d in sorted(pathlib.Path(os.environ['EARLIER']).glob('*')):
    if (d / 'state.json').exists(): earlier.append((d, json.loads((d / 'state.json').read_text())))
weight = {}
tf = root / 'whitefoot-times'
if tf.exists():
    for l in tf.read_text().splitlines():
        ms, p = l.split(' ', 1); weight['.'.join(pathlib.Path(p).with_suffix('').parts)] = int(ms) / 1000
rest = {}
users = {m: [] for m in order}
for m in order:
    for i in imports[m]: users[i].append(m)
for m in reversed(order): rest[m] = weight.get(m, 5) + max([rest[u] for u in users[m]], default=0)
print(f'{len(order)} modules, {len(base)} of the kept build, {sum(len(e) for _, e in earlier)} of earlier runs, '
      f'{sum(weight.get(m, 5) for m in order if m not in base):.0f} s of work at most', flush=True)
iface, done, new = {m: 'base' for m in base}, set(base), {}
todo = [m for m in order if m not in base]
running, compiled, reused = {}, 0, 0
env = dict(os.environ, LEAN_NUM_THREADS='1')
env['LEAN_PATH'] = str(lib)
def files(m):
    n = m
    return state / f'{n}.olean', state / f'{n}.hash', state / f'{n}.log'
def place(m):
    o = olean(m); o.parent.mkdir(parents=True, exist_ok=True)
    for old_file in o.parent.glob(o.stem + '.*'):
        if old_file.name[len(o.stem):] in ('.olean', '.ir', '.olean.server', '.olean.private', '.ir.sig'): old_file.unlink()
    for f in state.glob(m + '.*'):
        s = f.name[len(m):]
        if s in ('.olean', '.ir', '.olean.server', '.olean.private', '.ir.sig'): os.link(f, o.parent / (o.stem + s))
def save(): sf.write_text(json.dumps({m: e for m, e in new.items() if m in home}))
def finish(m, code, secs):
    global compiled
    o, h, l = files(m)
    ok = o.exists() and h.exists()
    if ok:
        iface[m] = h.read_text(); place(m)
        new[m] = dict(sha=sha[m], deps={d: iface[d] for d in closure[m]}, hash=iface[m], code=code, secs=secs)
    else: new.pop(m, None)
    return ok
failed = set()
last = time.time()
while todo or running:
    for m in sorted([m for m in todo if all(i in done for i in imports[m])], key=lambda m: -rest[m]):
        if any(i in failed for i in closure[m]): todo.remove(m); failed.add(m); done.add(m); continue
        deps = {d: iface[d] for d in closure[m]}
        hit = next(((d, e[m]) for d, e in earlier if m in e and e[m]['sha'] == sha[m] and e[m]['deps'] == deps
                    and (d / f'{m}.olean').exists()), None)
        if hit:
            for f in hit[0].glob(m + '.*'):
                if f.name[len(m):] in ('.olean', '.ir', '.olean.server', '.olean.private', '.ir.sig', '.hash', '.log'): os.link(f, state / f.name)
            iface[m] = hit[1]['hash']; new[m] = hit[1]; place(m); done.add(m); todo.remove(m); reused += 1; continue
        if len(running) >= os.cpu_count() or time.time() > limit: continue
        todo.remove(m)
        o, h, l = files(m)
        for f in (o, h, l): f.unlink(missing_ok=True)
        p = subprocess.Popen(['timeout', '1200', 'lean', '--run', driver, m, str(src[m].relative_to(root)), str(o), str(h)],
                             cwd=root, env=env, stdout=l.open('w'), stderr=subprocess.STDOUT)
        running[m] = (p, time.time())
    if not running and time.time() > limit: break
    time.sleep(0.05)
    for m, (p, t) in list(running.items()):
        if p.poll() is not None:
            del running[m]; compiled += 1
            if not finish(m, p.returncode, time.time() - t):
                failed.add(m); print(f'NO OLEAN {m} (exit {p.returncode})', flush=True)
            done.add(m)
            if len(failed) and compiled == len([f for f in failed if files(f)[2].exists()]) and compiled >= 3: sys.exit('the driver fails: ' + files(m)[2].read_text()[:3000])
    if time.time() - last > 30:
        last = time.time(); save()
        print(f'{len(done)} done, {len(todo)} left; running ' + ' '.join(running), flush=True)
save()
live = {f'{m}' for m in new}
bad = 0
for m in order:
    l = files(m)[2]
    if m not in home or m in base or not l.exists() or (m not in new and m not in failed): continue
    text = l.read_text()
    text = '\n'.join(x for x in text.split('\n'))
    if not text.strip(): continue
    bad += 1
    print(f'===== {src[m].relative_to(root)}')
    parts = re.split(r'(?m)^(?=\S+\.lean:\d+:\d+: )', text)
    real = [q for q in parts if q.strip() and "declaration uses `sorry`" not in q and "declaration uses 'sorry'" not in q]
    for q in real[:40]: print(q[:4000].rstrip() + (' ...CUT' if len(q) > 4000 else ''))
    if len(real) > 40: print(f'... {len(real) - 40} more messages')
print(f'===== {compiled} modules compiled, {reused} reused, {bad} with messages, {len(todo)} not reached, {len(failed)} without an olean: ' + ' '.join(sorted(todo)[:40]))
for f in state.iterdir():
    if f.name != 'state.json' and not any(f.name.startswith(m + '.') and f.name[len(m) + 1:].split('.')[0] in ('olean', 'ir', 'hash', 'log') for m in new if m in home): f.unlink()
