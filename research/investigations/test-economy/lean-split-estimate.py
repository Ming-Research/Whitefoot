"""Replays the merges of lean-split-estimate.md and prints its data file.

    python3 lean-split-estimate.py USES.gz TIMES.gz > DATA.tsv

Run it in the repository. USES is what lean-declaration-uses.lean printed in
run 51738841495 and TIMES main's kept module timings, as that run printed
them. The totals and the count of changes of each file go to standard error.
"""
import collections
import functools
import gzip
import re
import statistics
import subprocess
import sys

BASE = '700caefa6a5ddea59e46d71c21d5017aa304d7a5'
SIX = ['Whitefoot.OwnProofs.Interface', 'Whitefoot.StateStatements', 'Whitefoot.StateSources',
       'Whitefoot.Concurrency', 'Whitefoot.Realizes', 'Whitefoot.ConcurrencyLemmas']


def git(*args, data=None):
    return subprocess.run(['git', *args], input=data, capture_output=True, check=True).stdout


def note(*words):
    print(*words, file=sys.stderr)


# The sources: for a commit, each module's blob and text.
texts = {}


def tree(commit):
    found = {}
    for line in git('ls-tree', '-r', commit, 'proof').decode().splitlines():
        head, path = line.split('\t')
        if path.endswith('.lean') and path != 'proof/lakefile.lean':
            found[path[6:-5].replace('/', '.')] = head.split()[2]
    return found


def read(blobs):
    missing = [b for b in dict.fromkeys(blobs) if b not in texts]
    if missing:
        out, at = git('cat-file', '--batch', data=('\n'.join(missing) + '\n').encode()), 0
        for blob in missing:
            line = out.index(b'\n', at)
            size = int(out[at:line].split()[2])
            texts[blob] = out[line + 1:line + 1 + size].decode()
            at = line + 2 + size


base = tree(BASE)
read(base.values())
imports = {m: [i for i in re.findall(r'^(?:public )?import (?:all )?(\S+)', texts[b], re.M) if i in base]
           for m, b in base.items()}
source = {m: re.sub(r'/-.*?-/|--[^\n]*', '', texts[b], flags=re.S) for m, b in base.items()}
words = {m: set(re.findall(r"[\w'!?]+", s)) for m, s in source.items()}


@functools.lru_cache(None)
def above(module):
    """Every module this one imports, directly or not."""
    seen, queue = set(), [module]
    while queue:
        for other in imports[queue.pop()]:
            if other not in seen:
                seen.add(other)
                queue.append(other)
    return seen


def reach(changed, graph):
    """The nodes that a change of these rebuilds, themselves included."""
    readers = collections.defaultdict(list)
    for node, used in graph.items():
        for other in used:
            readers[other].append(node)
    seen = {c for c in changed if c in graph}
    queue = list(seen)
    while queue:
        for node in readers[queue.pop()]:
            if node not in seen:
                seen.add(node)
                queue.append(node)
    return seen


HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*'
                  r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[]+)')


def declarations(text):
    """Each declaration's full name and its text without comments and layout."""
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m[0].count('\n'), text, flags=re.S)
    spaces, found, current = [], {}, None
    for line in text.split('\n'):
        scope = re.match(r'^(namespace|section|end)\b\s*(\S*)', line)
        if scope or re.match(r'^(noncomputable section|mutual)', line):
            current = None
            if not scope:
                spaces.append('')
            elif scope[1] != 'end':
                spaces.append(scope[2] if scope[1] == 'namespace' else '')
            elif spaces:
                spaces.pop()
            continue
        head = HEAD.match(line)
        if head:
            current = '.'.join([s for s in spaces if s] + [head[1]]).replace('_root_.', '')
            found[current] = [line]
        elif re.match(r'^(open|variable|set_option|attribute|deriving|import|universe|@\[)', line):
            if line.startswith('deriving') and current:
                found[current].append(line)
            else:
                current = None
        elif current:
            found[current].append(line)
    return {k: re.sub(r'\s+', ' ', re.sub(r'--.*', '', '\n'.join(v))).strip() for k, v in found.items()}


# What the probe printed.
place, inner, outer, modules = {}, {}, {}, {}
with gzip.open(sys.argv[1], 'rt') as lines:
    for line in lines:
        part = line.rstrip('\n').split(' ')
        if part[0] == 'D':
            place[int(part[1])] = (part[2], ' '.join(part[4:]))
        elif part[0] == 'I':
            inner[int(part[1])] = {int(x) for x in part[2:] if x}
        elif part[0] == 'U':
            outer[part[1]] = {int(x) for x in part[2:] if x}
        elif part[0] == 'M':
            modules[part[1]] = {x for x in part[2:] if x}
with gzip.open(sys.argv[2], 'rt') as lines:
    seconds = {p[:-5].replace('/', '.'): max(1.0, int(t) / 1000) for t, p in (x.split() for x in lines)}
SIXTEEN = sorted({m for m, _ in place.values()})
last = {i: name.split('.')[-1] for i, (_, name) in place.items()}
# Auxiliary constants the source does not name, and those a module uses
# without importing their file, are not declarations of the file.
bad = {i for i in place if last[i] not in source[place[i][0]]}
bad |= {i for m, u in outer.items() for i in u if place[i][0] != m and place[i][0] not in above(m)}
place = {i: p for i, p in place.items() if i not in bad}
inner = {i: u - bad - {i} for i, u in inner.items() if i in place}
terms = {m: outer.get(m, set()) - bad for m in base}
names = {m: terms[m] | {i for i in place if place[i][0] in above(m) and len(last[i]) > 6 and last[i] in words[m]}
         for m in base}
numbered = collections.defaultdict(list)
for i, (m, name) in place.items():
    numbered[m, re.sub(r'^_private\..*?\.0\.', '', name)].append(i)

# The graph in which each module imports exactly the modules it uses: those of
# its terms and those that alone define a name its source has.
umbrella = {m for m in base if not re.sub(r'^import .*$', '', source[m], flags=re.M).strip()}
syntax = {m for m in base if re.search(r'^\s*(scoped |local )?(macro|syntax|notation|infix\w?|elab|simproc|macro_rules)\b',
                                       source[m], re.M)}
definers = collections.defaultdict(set)
for m in base:
    for name in declarations(source[m]):
        definers[name.split('.')[-1]].add(m)
exact = {}
for m in base:
    if m in umbrella or m not in modules:
        exact[m] = list(imports[m])
        continue
    used = modules[m] & above(m)
    for word in words[m]:
        if len(word) > 3 and len(definers.get(word, ())) == 1:
            used |= (definers[word] - {m}) & above(m)
    exact[m] = sorted(used | {x for x in imports[m] if x in syntax})


def split(graph, files, uses, keep):
    """Each declaration of `files` in a node of its own. The parts keep their
    file's imports, and with `keep` so do the modules that imported the file."""
    ids = {i for i, (m, _) in place.items() if m in files}
    result = {}
    for m, used in graph.items():
        if m in files:
            continue
        out = []
        for other in used:
            if other not in files:
                out.append(other)
            elif keep:
                out += [x for x in graph[other] if x not in files]
        if m in umbrella:
            out += [i for i in ids if place[i][0] in used]
        result[m] = out + [i for i in uses[m] if i in ids]
    for i in ids:
        result[i] = [x for x in graph[place[i][0]] if x not in files] + [j for j in inner.get(i, ()) if j in ids]
    return result


def merge_parts(graph, files, first):
    """The split with two files for each file: the declarations in `first` and the rest."""
    node = lambda x: (place[x][0], x in first) if isinstance(x, int) else x
    result = collections.defaultdict(set)
    for x, used in graph.items():
        result[node(x)] |= {node(y) for y in used} - {node(x)}
    return result, node


def by_reach(graph, files, cut):
    """The declarations more than `cut` modules reach, and all they use."""
    ids = [i for i, (m, _) in place.items() if m in files]
    first = {i for i in ids if sum(isinstance(x, str) for x in reach([i], graph)) > cut}
    queue = list(first)
    while queue:
        for j in inner.get(queue.pop(), ()):
            if j in ids and j not in first:
                first.add(j)
                queue.append(j)
    return first


def by_change(files, moving):
    """The declarations that use none of `moving`, directly or not."""
    ids = {i for i, (m, _) in place.items() if m in files}
    held = {x for x in reach([i for i in moving if i in ids], {i: inner.get(i, set()) & ids for i in ids})}
    return ids - held


# The merges, oldest first.
merges = []
log = git('log', '--first-parent', '--since=2026-12-22T00:00', '--format=%H %P|%cd', '--date=format:%m-%d', BASE, '--', 'proof')
for line in reversed(log.decode().splitlines()):
    commits, day = line.split('|')
    if day < '12-23':
        continue
    new, old = (tree(c) for c in commits.split()[:2])
    changed = [m for m in new if m in base and new[m] != old.get(m)]
    read([t[m] for m in changed if m in SIXTEEN for t in (new, old) if m in t])
    touched = {}
    for m in changed:
        if m in SIXTEEN:
            a, b = (declarations(texts[t[m]]) if m in t else {} for t in (old, new))
            touched[m] = ({n for n in b if n in a and a[n] != b[n]}, {n for n in b if n not in a})
    merges.append((commits[:12], day, changed, touched))

times = collections.Counter(i for _, _, _, touched in merges for m, (edited, _) in touched.items()
                            for n in edited for i in numbered.get((m, n), ()))
changes = {k: {i for i, n in times.items() if n >= k} for k in (1, 2)}


def seeds(merge, files):
    out = []
    for m in merge[2]:
        if m in files:
            out += [i for kind in merge[3][m] for n in kind for i in numbered.get((m, n), ())]
        else:
            out.append(m)
    return out


def total(nodes):
    return round(sum(seconds.get(x, 1.0) for x in nodes if isinstance(x, str)))


def column(graph, files, node=lambda x: x):
    return [total(reach({node(x) for x in seeds(merge, files)}, graph)) for merge in merges]


table = collections.OrderedDict()
table['seconds'] = column(imports, [])
table['seconds_six_free'] = [total(reach([m for m in x[2] if m not in SIX], imports)) for x in merges]
for label, uses in (('terms', terms), ('names', names)):
    alone = split(imports, SIX, uses, True)
    table[f'seconds_ideal_{label}'] = column(alone, SIX)
    for key, first in (('two', by_reach(alone, SIX, 450)), ('changed_once', by_change(SIX, changes[1])),
                       ('changed_twice', by_change(SIX, changes[2]))):
        graph, node = merge_parts(alone, SIX, first)
        table[f'seconds_{key}_{label}'] = column(graph, SIX, node)
    table[f'seconds_exact_{label}'] = column(split(exact, SIX, uses, False), SIX)
    table[f'seconds_sixteen_{label}'] = column(split(imports, SIXTEEN, uses, True), SIXTEEN)
    table[f'seconds_sixteen_exact_{label}'] = column(split(exact, SIXTEEN, uses, False), SIXTEEN)

print('\t'.join(['commit', 'landed', 'changed', 'six', 'modules', *table]))
for i, (commit, day, changed, _) in enumerate(merges):
    six = ','.join(m.split('.')[-1] for m in changed if m in SIX) or '-'
    print('\t'.join(map(str, [commit, day, len(changed), six, len(reach(changed, imports)), *(c[i] for c in table.values())])))
whole = sum(table['seconds'])
for key, values in table.items():
    note(f'{key:32} {sum(values):8} saved {1 - sum(values) / whole:6.1%} median {statistics.median(values):.0f}')
for m in SIX:
    ids = [i for i in place if place[i][0] == m and '._' not in place[i][1]]
    written = declarations(texts[base[m]])
    kept = {i for i in ids if re.sub(r'^_private\..*?\.0\.', '', place[i][1]) in written}
    top = sorted((i for i in kept if times[i] > 1), key=lambda i: (-times[i], place[i][1]))
    users = lambda i: sum(i in u for n, u in terms.items() if n != m)
    note(m, len(written), 'declarations, changed', len(kept & changes[1]), 'twice or more', len(top), 'most',
         [(place[i][1], times[i], users(i), sum(isinstance(x, str) for x in reach([i], split(imports, SIX, terms, True)))) for i in top[:3]])
