# Temporary for W762: build the model past each failing proof and print every
# error once. A failing proof is replaced by sorry in the runner's copy only.
import re, subprocess, sys, time
decl = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*(theorem|lemma|def|instance|example|abbrev|structure|inductive)\b')
top = re.compile(r'^(?:@\[|/--|/-!|end\b|namespace\b|section\b|open\b|variable\b|set_option\b|#|private\b|protected\b|noncomputable\b|theorem\b|lemma\b|def\b|instance\b|example\b|abbrev\b|structure\b|inductive\b|mutual\b|@\[)')
err = re.compile(r'^error: ((?:Whitefoot|Fixtures)[^:]*\.lean):(\d+):(\d+): ')
stop = re.compile(r'^(?:error|warning|info|trace): |^[✔✖ℹ⚠]|^Some required|^== ')
given = set()
targets = sys.argv[1:]
began = time.time()
def body(text):
    depth, i = 0, 0
    while i < len(text):
        c = text[i]
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        elif depth == 0 and text.startswith(':=', i):
            if not re.match(r'\s*(let|letI|haveI)\b', text[text.rfind('\n', 0, i) + 1:i]): return i
        elif depth == 0 and text.startswith('\n  | ', i): return i
        i += 1
for turn in range(60):
    out = subprocess.run(['lake', 'build', *targets], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    lines, found, i = out.split('\n'), {}, 0
    while i < len(lines):
        m = err.match(lines[i])
        if m:
            j = i + 1
            while j < len(lines) and not stop.match(lines[j]): j += 1
            found.setdefault(m[1], []).append((int(m[2]), '\n'.join(lines[i:min(j, i + 45)])))
            i = j
        else: i += 1
    print(f'== turn {turn}: {len(found)} files at {time.time() - began:.0f} s', flush=True)
    for f, es in found.items():
        for _, text in es: print(text[:3000])
    sys.stdout.flush()
    if not found:
        print('\n'.join(x for x in lines if x.startswith('error') or x.startswith('- '))[:4000])
        break
    moved = False
    for f, es in found.items():
        src = open(f).read().split('\n')
        starts = {}
        for line, _ in es:
            s = line - 1
            while s >= 0 and not (decl.match(src[s]) or src[s].startswith('#')): s -= 1
            e = s + 1
            while e < len(src) and not top.match(src[e]): e += 1
            if s >= 0: starts[s] = e
        for s in sorted(starts, reverse=True):
            e, name = starts[s], src[s][:120]
            if (f, name) in given: print('STUCK', f, name); continue
            given.add((f, name))
            if src[s].startswith('#'):
                src[s:e] = ['']; moved = True; continue
            text = '\n'.join(src[s:e])
            at = body(text)
            if at is None or not re.search(r'\b(theorem|lemma|example)\b', src[s]): print('STUCK', f, name); continue
            src[s:e] = (text[:at] + ' := sorry\n').split('\n'); moved = True
        open(f, 'w').write('\n'.join(src))
    if not moved or time.time() - began > 8400: break
print('SORRIED', len(given))
