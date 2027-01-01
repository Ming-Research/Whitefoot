// Tests exchange.mjs over a stand-in for the artifact service. It needs GNU tar
// and zstd, and .github/test-proof-check.sh runs it with a fresh directory.
import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { spawnSync } from 'child_process';
import { fileURLToPath } from 'url';
import { exchange, names, openings, pause } from './exchange.mjs';

const directory = process.argv[2];
const at = (name) => path.join(directory, name);
fs.mkdirSync(at('store'), { recursive: true });
const sources = fileURLToPath(new URL('../../proof-sources.pl', import.meta.url));

// The division. Sixteen modules of 100 s that import one of 10 s, on three
// machines of one run that share a store of artifacts. A machine that gets a
// division has the bytes that every other one has, whatever fails on the way,
// and no name is uploaded twice.
const tree = at('tree');
const leaves = [...'ABCDEFGHIJKLMNOP'];
fs.mkdirSync(path.join(tree, 'proof'), { recursive: true });
fs.writeFileSync(path.join(tree, 'proof/Base.lean'), 'def x := 1\n');
for (const leaf of leaves) fs.writeFileSync(path.join(tree, `proof/${leaf}.lean`), 'import Base\n');
fs.writeFileSync(path.join(tree, 'proof/Whitefoot.lean'), leaves.map((leaf) => `import ${leaf}\n`).join(''));
const toDivide = ['machines 3', 'sample Base.lean', '10000 Base.lean', ...leaves.map((leaf) => `100000 ${leaf}.lean`), ''].join('\n');
process.env.GITHUB_WORKSPACE = tree;

let runs = 0;
class Run {
  constructor() { this.store = at(`run-${runs++}`); this.artifacts = []; this.tried = []; fs.mkdirSync(this.store); }

  // A machine's client. `upload` says what becomes of an upload: '' is stored,
  // 'answer' is stored with no answer, 'lost' is not stored, and 'stuck' never
  // ends. `download` may fail, or never end, for an artifact by its name, and so
  // may `list`.
  client(upload, download, list) {
    return {
      listArtifacts: async () => { await list(); return { artifacts: [...this.artifacts] }; },
      downloadArtifact: async (id, { path: into }) => { const { name, file, base } = this.artifacts[id]; await download(name); fs.copyFileSync(file, path.join(into, base)); return {}; },
      uploadArtifact: async (name, [file]) => {
        this.tried.push(name);
        const fate = upload(name);
        if (fate === 'stuck') return new Promise(() => {});
        if (fate === 'lost') throw new Error('no answer');
        const kept = path.join(this.store, name);
        fs.copyFileSync(file, kept);
        this.artifacts.push({ name, file: kept, base: path.basename(file), id: this.artifacts.length, size: 1 });
        if (fate === 'answer') throw new Error('no answer');
        return { size: 1 };
      },
    };
  }

  // One attempt on the machines of `speeds`, null for one that did not time the
  // sample. `starts` delays a machine, by milliseconds or until what it gives
  // ends, and `without` is one that never starts.
  // Gives what each machine that ran has to build by, '' for nothing.
  async attempt(number, speeds, { upload = () => '', download = () => {}, list = () => {}, starts = {}, without = -1, decideAfter = 20000, until = Infinity } = {}) {
    process.env.GITHUB_RUN_ATTEMPT = String(number);
    const machines = [0, 1, 2].filter((one) => one !== without);
    const place = (one) => path.join(this.store, `${number}-${one}`);
    const running = machines.map(async (one) => {
      const own = place(one);
      fs.mkdirSync(own);
      fs.writeFileSync(path.join(own, 'base'), toDivide);
      fs.writeFileSync(path.join(own, 'machine'), String(one));
      fs.copyFileSync(sources, path.join(own, 'proof-sources.pl'));
      if (speeds[one] !== null) fs.writeFileSync(path.join(own, 'speed'), `${speeds[one]}\n`);
      await (typeof starts[one] === 'function' ? starts[one]() : new Promise((done) => setTimeout(done, starts[one] ?? 0)));
      await exchange(own, this.client((name) => upload(one, name), download, () => list(one)), 95, { pieceEvery: 100, decideAfter, callLimit: 500, lookEvery: 50 });
    });
    const divided = () => machines.every((one) => fs.existsSync(path.join(place(one), 'plan')));
    const late = Date.now() + Math.min(until, 30000);
    while (!divided() && Date.now() < late) await new Promise((done) => setTimeout(done, 50));
    for (const one of machines) fs.writeFileSync(path.join(place(one), 'end'), '');
    await Promise.all(running);
    assert.equal(new Set(this.tried).size, this.tried.length, 'a name was uploaded twice');
    return machines.map((one) => (fs.existsSync(path.join(place(one), 'plan')) ? fs.readFileSync(path.join(place(one), 'plan'), 'utf8') : ''));
  }
}
const plans = (run) => run.tried.filter((name) => openings(toDivide).isPlan(name)).length;
const modules = (plan) => [0, 1, 2].map((one) => plan.split('\n').filter((line) => line.split(' ')[1] === String(one)).length);
function alike(what, given) {
  assert.ok(given[0], `${what}: no division came`);
  assert.equal(new Set(given).size, 1, `${what}: the machines have different divisions`);
  return modules(given[0]);
}
const isPlan = (name) => name.includes('-plan-');

// The cases run at once, since each mostly waits.
const first = new Run();
let counts;
await Promise.all([
  (async () => {
    counts = alike('every machine told its speed', await first.attempt(1, [2, 2, 4]));
    assert.ok(counts[2] < counts[0] && counts[2] < counts[1], `the slow machine makes as much as a fast one: ${counts}`);
    assert.equal(plans(first), 1);
  })(),
  (async () => {
    const made = alike('a machine could not time the sample', await new Run().attempt(1, [2, 4, null]));
    assert.ok(made[2] < made[0], `a machine of unknown speed makes as much as the fastest: ${made}`);
  })(),
  (async () => {
    const made = alike('a machine cannot tell its speed', await new Run().attempt(1, [2, 4, 2],
      { upload: (one, name) => (one === 2 && name.includes('-speed-') ? 'lost' : ''), decideAfter: 500 }));
    assert.ok(made[2] < made[0], `a machine that told no speed makes as much as the fastest: ${made}`);
  })(),
  // Machine 1's speed is listed before machine 2's and never comes.
  ...Object.entries({
    fails: () => { throw new Error('cannot be fetched'); },
    'never ends': () => new Promise(() => {}),
  }).map(async ([how, download]) => {
    const made = alike(`the download of a speed ${how}`, await new Run().attempt(1, [2, 2, 4],
      { download: (name) => (openings(toDivide).readSpeed(name)?.from === '1' ? download() : undefined), starts: { 2: 200 }, decideAfter: 1500 }));
    assert.equal(made[1], made[2], `a speed that never came does not count as the slowest known: ${made}`);
    assert.ok(made[1] < made[0], `the speed of a machine after the one that never came was not read: ${made}`);
  }),
  (async () => {
    // The third machine starts once the others have divided, however long that took.
    const run = new Run();
    const late = async () => { while (!plans(run)) await new Promise((done) => setTimeout(done, 50)); };
    const made = alike('a machine tells its speed late', await run.attempt(1, [2, 4, 2], { starts: { 2: late }, decideAfter: 500 }));
    assert.ok(made[2] < made[0], `a speed told after the division changed it: ${made}`);
  })(),
  ...['answer', 'lost', 'stuck'].map(async (fate) => {
    let failed = 0;
    alike(`the first upload of the division fails (${fate})`, await new Run().attempt(1, [2, 2, 4],
      { upload: (one, name) => (isPlan(name) && !failed++ ? fate : '') }));
    assert.ok(failed, 'no upload of the division failed');
  }),
  (async () => {
    const asked = new Set();
    const once = (one) => (asked.has(one) ? undefined : (asked.add(one), new Promise(() => {})));
    alike('the first listing of every machine never ends', await new Run().attempt(1, [2, 2, 4], { list: once }));
    assert.equal(asked.size, 3);
  })(),
  (async () => {
    let first = true;
    const once = (name) => (isPlan(name) && first ? ((first = false), new Promise(() => {})) : undefined);
    alike('a download of the division never ends', await new Run().attempt(1, [2, 2, 4], { download: once }));
    assert.ok(!first);
  })(),
  (async () => {
    // Another division than the one that is listed must not come.
    const run = new Run();
    await run.attempt(1, [2, 2, 4]);
    const fails = (name) => { if (isPlan(name)) throw new Error('cannot be fetched'); };
    assert.deepEqual(await run.attempt(2, [4, 2, 2], { download: fails, decideAfter: 200, until: 2000 }), ['', '', '']);
    assert.equal(plans(run), 1, 'a second division was made beside one that cannot be fetched');
  })(),
  (async () => {
    // Only machine 0 divides.
    const run = new Run();
    assert.deepEqual(await run.attempt(1, [2, 2, 4], { without: 0, decideAfter: 200, until: 2000 }), ['', ''], 'a machine divides in place of machine 0');
    assert.equal(plans(run), 0);
  })(),
]);
// The jobs of a run started again measure other speeds, and take the division
// there is.
const earlier = first.artifacts.find((one) => isPlan(one.name));
const again = await first.attempt(2, [4, 2, 2]);
assert.deepEqual(alike('an attempt before left a division', again), counts);
assert.equal(again[0], JSON.parse(fs.readFileSync(earlier.file, 'utf8')).plan);
assert.equal(plans(first), 1, 'a second division was made');

// The products.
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

// The attempt before left the division too, by which this one goes on.
const base = 'machines 2\n1000 A.lean\n1000 B.lean\n1000 C.lean\n1000 D.lean\n';
fs.writeFileSync(at('store/plan.json'), JSON.stringify({ speeds: ['1.000', '1.000'], plan, targets: ['+A', '+B +C +D'], estimates: ['1.000', '1.000'] }));
stored.push({ name: openings(base).plan(1, 1), file: at('store/plan.json'), id: stored.length, size: 1 });

let looks = 0;
const tried = [];
const client = {
  listArtifacts: async () => { looks++; return { artifacts: [...stored] }; },
  downloadArtifact: async (id, { path: into }) => { fs.copyFileSync(stored[id].file, path.join(into, isPlan(stored[id].name) ? 'plan.json' : 'piece.tar.zst')); return {}; },
  uploadArtifact: async (name, [file]) => {
    // The first five uploads fail, whatever they hold.
    tried.push(name);
    if (tried.length <= 5) throw new Error('no answer');
    const listed = name.includes('-piece-') ? String(spawnSync('tar', ['-I', 'zstd', '-tf', file]).stdout) : '';
    stored.push({ name, file, id: stored.length, size: 1, listed });
    return { size: 1 };
  },
};

fs.writeFileSync(at('base'), base);
fs.writeFileSync(at('machine'), '0');
fs.mkdirSync(at('out/00000'), { recursive: true });
fs.writeFileSync(at('out/00000/status'), '0');
process.env.GITHUB_RUN_ATTEMPT = '2';
const running = exchange(directory, client, 95, { pieceEvery: 100 });
// The first look finds the division, the second counts, the third takes, and the
// fourth comes after that.
const late = Date.now() + 30000;
while ((looks < 4 || stored.length < 4) && Date.now() < late) await new Promise((done) => setTimeout(done, 50));
fs.writeFileSync(at('end'), '');
await running;

assert.equal(fs.readFileSync(at('plan'), 'utf8'), plan);
assert.equal(fs.readFileSync(at('targets'), 'utf8'), '+A', "another machine's targets were taken");
assert.deepEqual(fs.readdirSync(at('in')), ['00001'], 'a product of another plan, or one that failed before, was taken');
assert.equal(fs.readFileSync(at('in/00001/olean'), 'utf8'), 'right', 'a product of another plan was taken');
assert.equal(new Set(tried).size, tried.length, 'an upload was tried again under the same name');
assert.deepEqual(fs.readdirSync(at('out')), [], 'a product was not given');
const gave = stored.slice(3).map(({ name, listed }) => `${names(plan).read(name)?.kind} ${listed?.split('/')[0] ?? ''}`.trim());
assert.deepEqual(gave, ['piece 00000', 'end'], 'what was given after failed uploads');

// A machine that makes 470 modules for others at even steps and gives a piece
// when it has one and the pause is over. Its room lasts to the end of a build that
// takes up to three times the estimate, within the time a part may take, 95
// minutes in proof.yml and 155 in fast.yml.
for (const [minutes, rooms] of [[95, [79, 118, 158]], [155, [3, 6, 8].map((all) => Math.floor(950 / all))]]) {
  const lasts = 60 * minutes;
  for (const room of rooms) {
    for (const estimate of [300, 1000, 3000]) {
      for (const slowness of [1, 2, 3]) {
        const build = estimate * slowness;
        let count = 0;
        let last = 0;
        let given = 0;
        let longest = 0;
        for (let time = 0; time <= Math.min(build, lasts); time += 0.5) {
          const made = Math.floor((470 * time) / build);
          const wait = pause({ elapsed: 1000 * time, estimate: 1000 * estimate, done: made / 470, remaining: 470 - made, left: room - count, lasts: 1000 * lasts }, 5000);
          if (made === given || 1000 * (time - last) < wait) continue;
          longest = Math.max(longest, wait);
          given = made;
          last = time;
          count++;
        }
        const what = `a machine with room for ${room} and an estimate of ${estimate} s that takes ${build} s of ${minutes} minutes`;
        assert.ok(count < room, `${what} gave ${count} pieces`);
        // The last pieces are kept for pauses of 200 s until the part's time is over.
        const most = (room - 12) * 60 >= Math.min(build, lasts) ? 60000 : 200000;
        assert.ok(longest <= most, `${what} paused ${longest} ms`);
        if (room === 118 && build === 1000) assert.ok(longest <= 20000, `${what} paused ${longest} ms`);
      }
    }
  }
}

// The bundle that the workflows run hands the minutes to the process it leaves
// behind. That process has no service to reach here, so no division comes to it.
const bundle = fileURLToPath(new URL('dist/index.js', import.meta.url));
const left = at('bundle');
fs.mkdirSync(left);
fs.writeFileSync(path.join(left, 'base'), base);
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
while (!log().includes('minutes') && Date.now() < until) await new Promise((done) => setTimeout(done, 50));
fs.writeFileSync(path.join(left, 'end'), '');
while (!fs.existsSync(path.join(left, 'ended')) && Date.now() < until) await new Promise((done) => setTimeout(done, 50));
assert.match(log(), /: a part may take 155 minutes$/m, `the process of the bundle said: ${log()}`);
assert.ok(fs.existsSync(path.join(left, 'ended')), 'the process of the bundle did not end');
