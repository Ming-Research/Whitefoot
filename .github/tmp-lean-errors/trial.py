"""Drop one clause of the realization relation (temporary, W1899)."""
import pathlib, sys
p = pathlib.Path('proof/Whitefoot/Realizes.lean')
t = p.read_text()
K = '(c.body.decl? x).any (fun d => (c.tc.object d.1).any (·.1 == k)) && '
CLOSE = 'h == Place.binding act y && d == Place.binding act x && next n'
edits = {
    'kind': (K, ''),
    'walk': (K + 'w v == releaseWalk c.tc t v && ', K),
    'value': ('w v == releaseWalk c.tc t v && fitsTy c.tc t v && ', 'w v == releaseWalk c.tc t v && '),
    'content': ('((tc.object tx).map (·.2) == some t && srcTyped tc b t s)', 'srcTyped tc b t s'),
    'read-only': ('!tc.readOnly th && x != y &&', 'x != y &&'),
    'close-binding': (CLOSE, 'h == Place.binding act y && next n'),
    'close-handle': (CLOSE, 'd == Place.binding act x && next n'),
    'close-result': ('(tc.state th).any fun t => closeResult tc tx t', '(tc.state th).isSome'),
    'begin-state': ('tc.handle th && tc.state th == some tx && g.all', 'tc.handle th && (tc.object th).map (·.2) == some tx && g.all'),
}
old, new = edits[sys.argv[1]]
assert t.count(old) == 1, t.count(old)
p.write_text(t.replace(old, new))
print('dropped', sys.argv[1])
