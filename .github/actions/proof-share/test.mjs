// Tests exchange.mjs over a stand-in for the artifact service. It needs GNU tar
// and zstd, and .github/test-proof-check.sh runs it with a fresh directory.
import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { spawnSync } from 'child_process';
import { exchange, names, pause } from './exchange.mjs';

const directory = process.argv[2];
const at = (name) => path.join(directory, name);
for (const one of ['in', 'out', 'gone', 'store']) fs.mkdirSync(at(one), { recursive: true });

const plan = '00000 0 shared A.lean\n00001 1 shared B.lean\n00002 1 shared C.lean\n00003 1 shared D.lean\n';
const other = '00000 0 shared A.lean\n00001 1 shared D.lean\n00002 1 shared C.lean\n00003 1 shared B.lean\n';
const stored = [];
function store(name, products) {
  const from = at(`store/${name}`);
  for (const [id, status, text] of products) {
    fs.mkdirSync(path.join(from, id), { recursive: true });
    fs.writeFileSync(path.join(from, id, 'status'), status);
    fs.writeFileSync(path.join(from, id, 'olean'), text);
  }
  const file = `${from}.tar.zst`;
  const packed = spawnSync('tar', ['-C', from, '-I', 'zstd', '-cf', file, ...products.map(([id]) => id)]);
  assert.equal(packed.status, 0, String(packed.stderr));
  stored.push({ name, file, id: stored.length, size: 1 });
}
// In the attempt before, machine 1 made 1 and 2 by this plan, and 1 and 3 by
// another plan, whose lines 1 and 3 name other modules.
store(names(other).write('piece', 1, '1', 1), [['00001', '0', 'wrong'], ['00003', '0', 'wrong']]);
store(names(plan).write('piece', 1, '1', 1), [['00001', '0', 'right'], ['00002', '1', 'failed']]);

let looks = 0;
const tried = [];
const client = {
  listArtifacts: async () => { looks++; return { artifacts: [...stored] }; },
  downloadArtifact: async (id, { path: into }) => { fs.copyFileSync(stored[id].file, path.join(into, 'piece.tar.zst')); return {}; },
  uploadArtifact: async (name, [file]) => {
    // The first five uploads fail, whatever they hold.
    tried.push(name);
    if (tried.length <= 5) throw new Error('no answer');
    const listed = name.includes('-piece-') ? String(spawnSync('tar', ['-I', 'zstd', '-tf', file]).stdout) : '';
    stored.push({ name, file, id: stored.length, size: 1, listed });
    return { size: 1 };
  },
};

fs.writeFileSync(at('plan'), plan);
fs.writeFileSync(at('machine'), '0');
fs.mkdirSync(at('out/00000'));
fs.writeFileSync(at('out/00000/status'), '0');
process.env.GITHUB_RUN_ATTEMPT = '2';
const running = exchange(directory, client, 100);
// The first look counts, the second takes, and the third comes after that.
const late = Date.now() + 30000;
while ((looks < 3 || stored.length < 3) && Date.now() < late) await new Promise((done) => setTimeout(done, 50));
fs.writeFileSync(at('end'), '');
await running;

assert.deepEqual(fs.readdirSync(at('in')), ['00001'], 'a product of another plan, or one that failed before, was taken');
assert.equal(fs.readFileSync(at('in/00001/olean'), 'utf8'), 'right', 'a product of another plan was taken');
assert.equal(new Set(tried).size, tried.length, 'an upload was tried again under the same name');
assert.deepEqual(fs.readdirSync(at('out')), [], 'a product was not given');
const gave = stored.slice(2).map(({ name, listed }) => `${names(plan).read(name)?.kind} ${listed?.split('/')[0] ?? ''}`.trim());
assert.deepEqual(gave, ['piece 00000', 'end'], 'what was given after failed uploads');

// The room of a machine lasts the 95 minutes a part may take, and no pause in
// the first 30 minutes comes near to the 200 s that follow a spent room.
for (const room of [79, 118, 158]) {
  let time = 0;
  let count = 0;
  let longest = 0;
  while (time < 95 * 60000) {
    const wait = pause(time, room - count, 10000);
    if (time < 30 * 60000) longest = Math.max(longest, wait);
    time += wait;
    count++;
  }
  assert.ok(count <= room, `a machine with room for ${room} gave ${count}`);
  assert.ok(longest < 120000, `a machine with room for ${room} paused ${longest} ms`);
}
