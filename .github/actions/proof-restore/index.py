"""Compare Lake files with a formal anchor. Read NUL-separated names from find."""
import hashlib
import json
import os
import stat
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

temp = Path(os.environ['RUNNER_TEMP'])
index = temp / 'anchor.json'
expected = temp / 'work.json'
packed = temp / 'proof-difference' if sys.argv[1] == 'send' else Path('../../proof-difference')


def fingerprint(path):
    mode = os.lstat(path).st_mode
    digest = hashlib.sha256()
    if stat.S_ISLNK(mode):
        digest.update(os.fsencode(os.readlink(path)))
    else:
        with open(path, 'rb') as stream:
            while block := stream.read(256 * 1024):
                digest.update(block)
    return [mode, digest.hexdigest()]


def fingerprints(paths):
    # Batch small files so the pool need not schedule each one separately.
    paths = list(paths)

    def batch(start):
        return [(p, fingerprint(p)) for p in paths[start:start + 32]]

    with ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        return dict(pair for group in pool.map(batch, range(0, len(paths), 32)) for pair in group)


def names(data):
    return set(os.fsdecode(data).split('\0')) - {''}


def write_names(file, paths):
    with file.open('wb') as out:
        for path in sorted(paths):
            out.write(os.fsencode(path) + b'\0')


def report(label, paths):
    size = sum(os.lstat(p).st_size for p in paths)
    print(f'{label}: files={len(paths)}, bytes={size}')


def select(here, convert):
    candidates = here if convert or command == 'send' else names((temp / 'candidates').read_bytes())
    if index.exists():
        anchor = json.loads(index.read_text())
        now = fingerprints(candidates)
        changed = {p for p in now if now[p] != anchor.get(p)}
        gone = anchor.keys() - here
        if convert:
            expected.write_text(json.dumps(now))
            times = json.loads((temp / 'anchor-times').read_text())
            content = {p for p in changed if p not in anchor or now[p][1] != anchor[p][1]}
            report('New or different content', content)
            report('Different kind or mode with equal content', changed - content)
            report('Only time differs', {p for p in here - changed if os.lstat(p).st_mtime_ns != times[p]})
        elif command == 'pack' and os.environ['KEY'].startswith('proof-lake-'):
            # A large formal difference becomes an anchor. Reuse untouched hashes.
            anchor.update(now)
            for p in gone:
                del anchor[p]
            (temp / 'next.json').write_text(json.dumps(anchor))
    else:
        gone = names((temp / 'anchor-files').read_bytes()) - here
        changed = candidates

    # stamp_intervals needs both ends of a module's interval from one build.
    for path in changed | gone:
        if path.startswith('./build/ir/') and path.endswith('.setup.json'):
            stem = path.removeprefix('./build/ir/').removesuffix('.setup.json')
            mate = f'./build/lib/lean/{stem}.trace'
        elif path.startswith('./build/lib/lean/') and path.endswith('.trace'):
            stem = path.removeprefix('./build/lib/lean/').removesuffix('.trace')
            mate = f'./build/ir/{stem}.setup.json'
        else:
            continue
        if mate in here:
            changed.add(mate)
    write_names(temp / 'changed', changed)
    write_names(packed / 'gone', gone)


command = sys.argv[1]
files = names(sys.stdin.buffer.read())
if command == 'index':
    index.write_text(json.dumps(fingerprints(files)))
elif command == 'record':
    if not index.exists():
        index.write_text(json.dumps(fingerprints(files)))
    (temp / 'anchor-times').write_text(json.dumps({p: os.lstat(p).st_mtime_ns for p in files}))
elif command == 'verify':
    if fingerprints(files) != json.loads(expected.read_text()):
        sys.exit('Restored files differ. Keeping the original.')
else:
    select(files, command == 'convert')
