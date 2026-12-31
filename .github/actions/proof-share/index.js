// Exchanges the products of a divided Lean build between the machines of a run
// (.github/proof-share.pl). A step of a workflow uploads only once it has
// ended, and a machine's build is one step, so this action leaves a process
// behind that uploads and downloads while the build goes on. It ends once
// `end` is in the directory and the last products are uploaded, or with the job.
//
// It uploads, lists and downloads with GitHub's package @actions/artifact.
// `dist/index.js` is this file bundled with it: package.json says how, and
// `dist/licenses.txt` holds the licences. GitHub gives the package's token to an
// action and not to a script, and the process reads it from its input, so that
// the code being checked does not get it in its environment.
//
// In attempt A of the run, machine M's artifacts are, with one count K:
//
//   proof-piece-A-M-K  a compressed tar of the products, a directory `ID/` each
//   proof-sign-A-M-K   says that the machine is there, after 120 s with no piece
//   proof-end-A-M      nothing follows
//
// The package lists at most 1000 artifacts of a run. So a machine leaves 10 s
// between two pieces, and after 90 artifacts 200 s, which makes at most 115 in
// the 95 minutes a part may take, 920 for eight machines.
//
// A machine not heard of for 300 s is given up: `gone/M` holds why, and
// proof-share.pl compiles its modules here. So is one that ended without a
// module that is waited for. A fault of the exchange costs time and no result.
import fs from 'fs';
import path from 'path';
import { spawn, spawnSync } from 'child_process';
import { DefaultArtifactClient } from '@actions/artifact';

const PAUSE = 2000;
const PIECE_EVERY = 10000;
const SIGN_EVERY = 120000;
const MANY = 90;
const EVERY_AFTER_MANY = 200000;
const GIVE_UP = 300000;

if (process.argv[2] !== 'exchange') {
  const directory = process.env.INPUT_DIRECTORY;
  const log = fs.openSync(path.join(directory, 'exchange.log'), 'a');
  const child = spawn(process.execPath, [process.argv[1], 'exchange', directory],
    { detached: true, stdio: ['pipe', log, log], env: { PATH: process.env.PATH } });
  const given = Object.entries(process.env).filter(([name]) => /^(ACTIONS|GITHUB|RUNNER)_/.test(name));
  child.stdin.end(JSON.stringify(Object.fromEntries(given)));
  child.stdin.on('finish', () => { child.unref(); process.exit(0); });
} else {
  Object.assign(process.env, JSON.parse(fs.readFileSync(0, 'utf8')));
  exchange(process.argv[3])
    .catch((error) => { console.log(`The exchange ended: ${error.stack}`); process.exit(1); });
}

function sleep(milliseconds) { return new Promise((done) => setTimeout(done, milliseconds)); }

async function again(what, act) {
  for (let turn = 1; ; turn++) {
    try { return await act(); } catch (error) {
      console.log(`${what}, try ${turn}: ${error.message}`);
      if (turn === 4) throw error;
      await sleep(1500 * turn);
    }
  }
}

async function exchange(directory) {
  const began = Date.now();
  const at = (name) => path.join(directory, name);
  const say = (text) => console.log(`${((Date.now() - began) / 1000).toFixed(1)} s: ${text}`);
  const machine = fs.readFileSync(at('machine'), 'utf8').trim();
  const machines = new Set(fs.readFileSync(at('plan'), 'utf8').split('\n').filter(Boolean).map((line) => line.split(' ')[1]));
  machines.delete(machine);
  const attempt = Number(process.env.GITHUB_RUN_ATTEMPT);
  const client = new DefaultArtifactClient();

  // The package says much of each call; only a failure is of interest.
  const write = process.stdout.write.bind(process.stdout);
  process.stdout.write = (text, ...rest) => (/^\d+\.\d s: |, try \d: |::(warning|error)/.test(text) ? write(text, ...rest) : true);

  const upload = (name, file) => again(name, () => client.uploadArtifact(name, [file], directory, { retentionDays: 1, compressionLevel: 0 }));

  const giving = async () => {
    let number = 0;
    // When the last products and the last artifact went out.
    let given = 0;
    let last = 0;
    for (;;) {
      // Read before the products, so that none made before the end is left out.
      const ended = fs.existsSync(at('end'));
      const made = fs.readdirSync(at('out')).sort();
      const now = Date.now();
      const many = number >= MANY;
      if (made.length && (ended || (many ? now - last >= EVERY_AFTER_MANY : now - given >= PIECE_EVERY))) {
        given = last = now;
        const file = at('piece.tar.zst');
        const packed = spawnSync('tar', ['-C', at('out'), '-I', 'zstd -T0 -1', '-cf', file, ...made]);
        if (packed.status !== 0) throw new Error(`tar: ${packed.stderr}`);
        const name = `proof-piece-${attempt}-${machine}-${++number}`;
        const { size } = await upload(name, file);
        for (const one of made) fs.rmSync(at(`out/${one}`), { recursive: true });
        say(`gave ${name}: ${made.length} modules, ${size} bytes, in ${((Date.now() - now) / 1000).toFixed(1)} s`);
      } else if (ended && !made.length) {
        await upload(`proof-end-${attempt}-${machine}`, at('machine'));
        say('gave the end');
        return;
      } else if (!ended && !made.length && now - last >= (many ? EVERY_AFTER_MANY : SIGN_EVERY)) {
        last = now;
        await upload(`proof-sign-${attempt}-${machine}-${++number}`, at('machine'));
      }
      await sleep(500);
    }
  };

  const taking = async () => {
    const heard = new Map([...machines].map((one) => [one, Date.now()]));
    const taken = new Set();
    let answered = Date.now();
    while (!fs.existsSync(at('end'))) {
      try {
        const listed = (await client.listArtifacts()).artifacts;
        answered = Date.now();
        const fresh = listed.map((one) => ({ one, name: /^proof-(piece|sign|end)-(\d+)-(\d+)(?:-\d+)?$/.exec(one.name) }))
          .filter(({ one, name }) => name && machines.has(name[3]) && !taken.has(one.name))
          .map(({ one, name }) => ({ one, kind: name[1], old: Number(name[2]) < attempt, from: name[3] }));
        const take = async ({ one, old, from }) => {
          const start = Date.now();
          const into = at(`unpacked-${one.name}`);
          fs.rmSync(into, { recursive: true, force: true });
          fs.mkdirSync(path.join(into, 'modules'), { recursive: true });
          const got = await client.downloadArtifact(one.id, { path: into, expectedHash: one.digest });
          if (got.digestMismatch) throw new Error(`${one.name} is not what was uploaded`);
          const unpacked = spawnSync('tar', ['-C', path.join(into, 'modules'), '-I', 'zstd', '-xf', path.join(into, 'piece.tar.zst')]);
          if (unpacked.status !== 0) throw new Error(`${one.name}: tar: ${unpacked.stderr}`);
          const modules = fs.readdirSync(path.join(into, 'modules'));
          for (const module of modules) {
            const product = path.join(into, 'modules', module);
            // What failed in an earlier attempt is tried again.
            if (old && fs.readFileSync(path.join(product, 'status'), 'utf8') !== '0') continue;
            if (!fs.existsSync(at(`in/${module}`))) fs.renameSync(product, at(`in/${module}`));
          }
          fs.rmSync(into, { recursive: true });
          taken.add(one.name);
          say(`took ${one.name} of machine ${from}: ${modules.length} modules, ${one.size} bytes, in ${((Date.now() - start) / 1000).toFixed(1)} s`);
        };
        // The list may name an artifact before it can be fetched. The next look
        // tries it again. Until then its machine has not ended and is not heard
        // of, so one that never can be fetched does not hold a build for ever.
        const missing = new Set();
        await Promise.all(fresh.filter(({ kind }) => kind === 'piece').map((piece) => take(piece).catch((error) => {
          missing.add(piece.from);
          say(`${piece.one.name} is not here yet: ${error.message}`);
        })));
        for (const { one, kind, from } of fresh) {
          if (missing.has(from)) continue;
          taken.add(one.name);
          // A machine that ended an earlier attempt may be at it again.
          heard.set(from, Date.now());
          if (kind !== 'end') fs.rmSync(at(`gone/${from}`), { force: true });
        }
        // Everything a machine that ended gave was listed with its end.
        for (const { from } of fresh.filter(({ kind, from }) => kind === 'end' && !missing.has(from))) {
          heard.delete(from);
          fs.writeFileSync(at(`gone/${from}`), 'ended without them');
          say(`machine ${from} ended`);
        }
      } catch (error) { say(`a look at the others' products failed: ${error.message}`); }
      for (const [one, time] of heard) {
        if (Date.now() - time > GIVE_UP && !fs.existsSync(at(`gone/${one}`))) {
          say(`machine ${one} was not heard of for ${GIVE_UP / 1000} s`);
          fs.writeFileSync(at(`gone/${one}`), `was not heard of for ${GIVE_UP / 1000} s`);
        }
      }
      // Without this sign for 180 s the modules of all are compiled here.
      if (Date.now() - answered < 60000) fs.writeFileSync(at('alive'), '');
      await sleep(PAUSE);
    }
  };
  fs.writeFileSync(at('alive'), '');
  const ends = await Promise.allSettled([giving(), taking()]);
  for (const { reason } of ends) if (reason) say(`failed: ${reason.stack}`);
  fs.writeFileSync(at('ended'), '');
}
