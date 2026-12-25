# Temporary for #2038: prints a JSON list of the targets of each of K machines.
# tmp-split.py BASE_COMMIT K TIMES
import json, re, subprocess, sys
base, K, times = sys.argv[1], int(sys.argv[2]), sys.argv[3]
sys.setrecursionlimit(20000)
def git(*a): return subprocess.run(['git', *a], capture_output=True, text=True, check=True).stdout
mod = lambda p: p[6:-5].replace('/', '.')
files = [p for p in git('ls-files', 'proof').splitlines() if p.endswith('.lean') and p != 'proof/lakefile.lean']
text = {mod(p): open(p).read() for p in files}
g = {n: {m for m in re.findall(r'^(?:public )?import +(?:all )?(\S+)', t, re.M) if m in text} for n, t in text.items()}
top = {'Conformance', 'Coverage', 'Overlay', 'Runs', 'SpecText', 'StandardAxioms', 'Syntax', 'Theorems'}
heads = top | {'Whitefoot', 'WhitefootProof', 'Fixtures'}
changed = {mod(p) for p in git('diff', '--name-only', '--no-renames', base, 'HEAD', '--', 'proof').splitlines() if p.endswith('.lean')}
memo = {}
def dirty(m):
    if m not in memo: memo[m] = m in changed or any([dirty(i) for i in g[m]])
    return memo[m]
ms = {}
for l in open(times):
    a, b = l.rstrip('\n').split(' ', 1); ms[b[:-5].replace('/', '.')] = int(a)
med = sorted(ms.values())[len(ms) // 2]
w = {m: max(1000, ms.get(m, med)) / 1000 for m in g if dirty(m) and m not in top}
closure = {}
def cl(m):
    if m not in closure:
        s = {m} if m in w else set()
        for i in g[m]: s = s | cl(i)
        closure[m] = s
    return closure[m]
imported = set().union(*(g[m] for m in g if m not in heads))
leaves = sorted((m for m in w if m not in imported and m not in heads), key=lambda m: (-sum(w[x] for x in cl(m)), m))
own = [[] for _ in range(K)]
wt = lambda s: sum(w[x] for x in s)
S = [set() for _ in range(K)]; L = [0.0] * K
for m in leaves:
    n = [(L[k] + wt(cl(m) - S[k]), wt(cl(m) - S[k]), k) for k in range(K)]
    t, _, k = min(n); S[k] |= cl(m); L[k] = t; own[k].append(m)
for _ in range(300):
    k = max(range(K), key=lambda i: L[i]); best = None
    cnt = {}
    for m in own[k]:
        for x in cl(m): cnt[x] = cnt.get(x, 0) + 1
    for m in own[k]:
        u = sum(w[x] for x in cl(m) if cnt[x] == 1)
        if u <= 0: continue
        for j in range(K):
            if j != k:
                n = max(L[j] + wt(cl(m) - S[j]), L[k] - u)
                if n < L[k] - .5 and (best is None or (n, m, j) < best): best = (n, m, j)
    if not best: break
    _, m, j = best
    own[k].remove(m); own[j].append(m); S[j] |= cl(m); L[j] = wt(S[j])
    S[k] = set().union(*(cl(q) for q in own[k])) if own[k] else set(); L[k] = wt(S[k])
print(len(w), 'modules', round(wt(w)), 's; machines', [round(x) for x in L], 'union', len(set().union(*S)), file=sys.stderr)
print(json.dumps([' '.join('+' + m for m in o) for o in own]))
