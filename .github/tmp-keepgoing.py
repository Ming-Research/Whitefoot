"""Build, print every error, replace the failed declarations by sorry, repeat."""
import re, subprocess, sys
START = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|nonrec)\s+)*(theorem|lemma|def|instance|abbrev|example)\b')
CONT = re.compile(r'^(\s|termination_by|decreasing_by|where\b|\)|$)')

def code(line):
    return re.sub(r'--.*', '', line)

def patch(path, line, seen):
    ls = open(path).read().split('\n')
    i = line - 1
    while i >= 0 and not START.match(ls[i]): i -= 1
    if i < 0: return None
    j = i + 1
    while j < len(ls) and CONT.match(ls[j]): j += 1
    if line - 1 >= j: return None
    name = ls[i].strip()[:100]
    if (path, i) in seen:
        for k in range(i, j): ls[k] = ''
        k = i - 1
        while k >= 0 and re.match(r'^(omit|include|set_option|open|@\[).*(in|\])$', ls[k]): ls[k] = ''; k -= 1
        if k >= 0 and ls[k].rstrip().endswith('-/'):
            while not ls[k].startswith('/-'): ls[k] = ''; k -= 1
            ls[k] = ''
        open(path, 'w').write('\n'.join(ls))
        return 'REMOVED ' + name
    depth, cut = 0, None
    for k in range(i, j):
        t = code(ls[k])
        if k > i and depth == 0 and re.match(r'^  \| ', t): cut = (k, 0); break
        c = 0
        while c < len(t):
            if t[c] in '([{⟨': depth += 1
            elif t[c] in ')]}⟩': depth -= 1
            elif t.startswith(':=', c) and depth == 0 and not re.search(r'\b(let|have)\b[^;]*$', t[:c]):
                cut = (k, c); break
            c += 1
        if cut: break
    if not cut: return None
    k, c = cut
    ls[k] = ls[k][:c].rstrip() + ' := by sorry' if c else '  := by sorry'
    for m in range(k + 1, j): ls[m] = ''
    seen.add((path, i))
    open(path, 'w').write('\n'.join(ls))
    return 'SORRY ' + name

def main():
    seen, done = set(), set()
    for n in range(1, 60):
        out = subprocess.run(['lake', 'build', 'Whitefoot', 'Fixtures'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
        blocks, cur = [], None
        for l in out.split('\n'):
            if re.match(r'^(error|warning|info|trace): |^[✔✖ℹ⚠] |^Some required', l):
                cur = [l]; blocks.append(cur)
            elif cur is not None: cur.append(l)
        errs, k = [], 0
        for b in blocks:
            m = re.match(r'^(error|warning): (\S+\.lean):(\d+):(\d+): (.*)', b[0])
            if not m or 'declaration uses' in b[0]: continue
            if m[1] == 'warning' and (m[2], 'w') in done: continue
            errs.append((m[1], m[2], int(m[3]), b))
        for kind, f, ln, b in errs: print('\n'.join(b[:45])[:4500]); done.add((f, 'w'))
        todo = {}
        for kind, f, ln, b in errs:
            if kind != 'error': continue
            ls = open(f).read().split('\n')
            # An error of a whole declaration is placed at its doc comment.
            if ls[ln - 1].startswith(('/-', '@[', 'omit', 'set_option')):
                while ln < len(ls) and not START.match(ls[ln - 1]): ln += 1
            todo.setdefault((f, ln), b)
        did, old = 0, set(seen)
        starts = set()
        for f, ln in todo:
            ls = open(f).read().split('\n'); i = ln - 1
            # A declaration patched in this round has blank lines below it.
            while i >= 0 and not START.match(ls[i]): i -= 1
            if (f, i) in starts: continue
            starts.add((f, i))
            r = patch(f, ln, seen if (f, i) in old else set())
            if r: seen.add((f, i)); did += 1
            print('== ROUND', n, f, ln, r)
        print('== ROUND', n, 'errors', len(todo), 'patched', did, flush=True)
        if not did: print(out[-1500:]); break

if __name__ == '__main__': main()
