#!/usr/bin/env python3
"""Stands in for `lean` while a proof is written: a module with errors is
written all the same (tmp-keep.lean), its errors are kept in a directory of
their own, and Lake goes on with the modules after it. `report` prints them."""
import json, os, subprocess, sys

logs = os.environ.get('KEEP_LOGS', '/tmp/keep-logs')


def report():
    names = sorted(os.listdir(logs), key=lambda n: os.path.getmtime(os.path.join(logs, n)))
    print(len(names), 'modules with errors or warnings')
    for name in names:
        rows = []
        for line in open(os.path.join(logs, name)):
            try:
                row = json.loads(line)
            except ValueError:
                rows.append((0, 0, line.strip()))
                continue
            if row.get('severity') in ('error', 'warning'):
                rows.append((row['pos']['line'], row['pos']['column'], row['data']))
        print('#### %s: %d errors' % (name, len(rows)))
        for line, column, text in rows[:40]:
            text = text if len(text) < 2200 else text[:1400] + '\n  [...]\n' + text[-700:]
            print('error: %s:%d:%d: %s\n-----' % (name, line, column, text))


def main():
    args = sys.argv[1:]
    here = os.path.dirname(os.path.realpath(__file__))
    lean = os.path.join(here, 'lean-own')
    if '--setup' not in args or '-o' not in args:
        os.execv(lean, [lean] + args)
    run = subprocess.run([lean] + args, stdout=subprocess.PIPE)
    source = next(a for a in args if a.endswith('.lean'))
    kept = os.path.join(logs, os.path.relpath(source).replace('/', '.'))
    if run.returncode == 0:
        if b'"severity":"warning"' in run.stdout:
            os.makedirs(logs, exist_ok=True)
            with open(kept, 'wb') as out:
                out.write(run.stdout)
        sys.stdout.buffer.write(run.stdout)
        return 0
    os.makedirs(logs, exist_ok=True)
    with open(kept, 'wb') as out:
        out.write(run.stdout)
    env = dict(os.environ)
    again = subprocess.run([lean, '-j1', '--run', os.path.join(here, 'keep.lean')] + args, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, env=env)
    if again.returncode != 0:
        with open(kept, 'ab') as out:
            out.write(b'NOT WRITTEN: ' + again.stdout[-1500:] + b'\n')
        print('not written', kept)
        return 1
    return 0


if sys.argv[1:2] == ['report']:
    report()
else:
    sys.exit(main())
