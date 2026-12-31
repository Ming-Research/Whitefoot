// Tests exchange.mjs over a stand-in for the artifact service. It needs GNU tar
// and zstd, and .github/test-proof-check.sh runs it with a fresh directory.
import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { spawnSync } from 'child_process';
import { fileURLToPath } from 'url';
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
const running = exchange(directory, client, 95, 100);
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

// The room of a machine lasts the time a part may take, 95 minutes in proof.yml
// and 155 in fast.yml, and no pause in the first 30 minutes comes near to the
// 200 s that follow a spent room.
for (const [minutes, rooms] of [[95, [79, 118, 158]], [155, [3, 6, 8].map((all) => Math.floor(950 / all))]]) {
  for (const room of rooms) {
    let time = 0;
    let count = 0;
    let longest = 0;
    let after = 0;
    while (time < minutes * 60000) {
      const wait = pause(time, room - count, 10000, minutes * 60000);
      if (time < 30 * 60000) longest = Math.max(longest, wait);
      after = Math.max(after, wait);
      time += wait;
      count++;
    }
    assert.ok(count <= room, `a machine with room for ${room} gave ${count} in ${minutes} minutes`);
    assert.ok(longest < 120000, `a machine with room for ${room} paused ${longest} ms`);
    assert.ok(after <= 200000, `a machine with room for ${room} paused ${after} ms late in its build`);
  }
}

// The bundle that the workflows run hands the minutes to the process it leaves
// behind. That process has no service to reach here, and ends with its directory.
const bundle = fileURLToPath(new URL('dist/index.js', import.meta.url));
const left = at('bundle');
for (const one of ['in', 'out', 'gone']) fs.mkdirSync(path.join(left, one), { recursive: true });
fs.writeFileSync(path.join(left, 'plan'), plan);
fs.writeFileSync(path.join(left, 'machine'), '0');
const start = (minutes) => spawnSync(process.execPath, [bundle],
  { env: { PATH: process.env.PATH, GITHUB_RUN_ATTEMPT: '1', INPUT_DIRECTORY: left, ...minutes }, encoding: 'utf8' });
for (const minutes of [{}, ...['', '0', '-5', '1.5', 'long'].map((one) => ({ INPUT_MINUTES: one }))]) {
  const refused = start(minutes);
  assert.notEqual(refused.status, 0, `the bundle took ${JSON.stringify(minutes)}`);
  assert.match(refused.stderr, /not a positive whole number/);
}
assert.ok(!fs.existsSync(path.join(left, 'exchange.log')), 'a refused start left a process');
const begun = start({ INPUT_MINUTES: '155' });
assert.equal(begun.status, 0, begun.stderr);
const log = () => fs.readFileSync(path.join(left, 'exchange.log'), 'utf8');
const until = Date.now() + 30000;
while (!log().includes('room for') && Date.now() < until) await new Promise((done) => setTimeout(done, 50));
const said = log();
// Under its old name the process may still write there while it is emptied.
fs.renameSync(left, `${left}-ended`);
fs.rmSync(`${left}-ended`, { recursive: true });
assert.match(said, /room for 475 over 155 minutes/, `the process of the bundle said: ${said}`);
