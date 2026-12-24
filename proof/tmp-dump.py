import subprocess, sys
variant = sys.argv[1]
def edit(path, old, new):
    text = open(path).read()
    assert text.count(old) == 1, (path, old, text.count(old))
    open(path, 'w').write(text.replace(old, new))
line = '      carried := carried + w.cover.carried\n'
edit('proof/Runs.lean', line, line + '''\
      IO.println s!"DUMP {id} counts {FactSource.all.map fun k => (w.cover.facts.lookup k).getD 0} {w.cover.carried}"
      for (q, t) in c.targets.toList do
        for f in t.state.facts do
          IO.println s!"DUMP {id} {q.fn} {reprStr q.pos} {q.phase} {q.tag} | {f.source.text} | {f.stated.writtenKey} | conditions {f.cond.length}"
''')
if variant.startswith('old'):
    old = subprocess.run(['git', 'show', '876a69dcb^:proof/Whitefoot/IntervalTheory.lean'], check=True, capture_output=True, text=True).stdout
    open('proof/Whitefoot/IntervalTheory.lean', 'w').write(old)
    src = 'proof/Fixtures/SourceStates.lean'
    edit(src, 'import Whitefoot.ObligationProblem.Derives\n', 'import Whitefoot.ObligationProblem.Derives\nimport Whitefoot.IntervalTheory\n')
    if variant == 'oldtheory':
        edit(src, 'ObligationProblem.contra (fragmentSettingOf d)', 'IntervalTheory.contra (fragmentSettingOf d)')
        edit(src, 'ObligationProblem.sup (fragmentSettingOf d)', 'IntervalTheory.sup (fragmentSettingOf d)')
    else:
        edit(src, '  ObligationProblem.derives\n', '  IntervalTheory.derives (sourceStateSettingOf d)\n')
