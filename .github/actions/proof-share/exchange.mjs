// The exchange of products between the machines of a divided Lean build, over the
// artifacts of the run (index.js). A machine's artifacts are named by
//
//   proof-piece-H-A-M-K  a compressed tar of products, a directory `ID/` each
//   proof-sign-H-A-M-K   says that the machine is there, after 120 s with no piece
//   proof-end-H-A-M-K    nothing follows
//
// H is a hash of the plan, A the attempt of the run, M the machine and K a count
// that every upload moves on. A product is known only by its line in the plan,
// and a run started again may divide its build anew, so a machine takes only what
// was made by its own plan. What an earlier attempt made by the same plan is
// taken too, as the sources of a run stay the same.
//
// The package lists at most 1000 artifacts of a run. An attempt that runs only the
// failed jobs again lists those of the attempts before it too, and one that runs
// all jobs again starts with none. So each machine counts at its start what the run has, and an equal
// share of what is left is its room, about 118 for each of eight machines in a
// first attempt. It leaves at least 10 s between two pieces, and more as the
// build goes on (`pause`), so that its room lasts as long as a part may take (the
// input `minutes` of action.yml) and the exchange never comes near to a stop:
// modules of other machines wait for each piece. An artifact past the
// 1000 may not be listed: its machine is then given up, as below.
//
// An upload that fails leaves its products in `out/`, and they go out with the
// next piece. A machine not heard of for 300 s is given up: `gone/M` holds why,
// and proof-share.pl compiles its modules here. So is one that ended without a
// module that is waited for. A fault of the exchange costs time and no result.
import fs from 'fs';
import path from 'path';
import { createHash } from 'crypto';
import { spawnSync } from 'child_process';

const PAUSE = 2000;
const SIGN_EVERY = 120000;
const AFTER = 200000;
const GIVE_UP = 300000;
// What the package lists, what the other jobs of the run upload at most, and what
// a machine keeps of its room for its end and for uploads that fail.
const LISTED = 1000;
const OTHERS = 50;
const KEPT = 8;

function sleep(milliseconds) { return new Promise((done) => setTimeout(done, milliseconds)); }

// The names of the artifacts of one plan, and what such a name says; a name of
// another plan says nothing.
export function names(plan) {
  const hash = createHash('sha256').update(plan).digest('hex').slice(0, 12);
  const form = new RegExp(`^proof-(piece|sign|end)-${hash}-(\\d+)-(\\d+)-\\d+$`);
  return {
    write: (kind, attempt, machine, count) => `proof-${kind}-${hash}-${attempt}-${machine}-${count}`,
    read: (name) => {
      const found = form.exec(name);
      return found && { kind: found[1], attempt: Number(found[2]), from: found[3] };
    },
  };
}

// The milliseconds to leave before the next artifact, `elapsed` after the start
// with room for `left` more. They grow with the time gone by, so that a build of
// any length has had its pieces about as close together as its length allows. The
// room is to last `lasts` milliseconds from the start.
export function pause(elapsed, left, least, lasts) {
  const gone = Math.max(elapsed, 60000);
  if (gone >= lasts || left <= KEPT) return Math.max(AFTER, least);
  // A machine is given up after 300 s with nothing from it.
  return Math.max(least, Math.min(AFTER, gone * Math.log(lasts / gone) / (left - KEPT)));
}

// The minutes a part may take, from the action's input.
export function minutesOf(text) {
  if (!/^[1-9]\d*$/.test(text ?? '')) throw new Error(`the input minutes is '${text ?? ''}', not a positive whole number`);
  return Number(text);
}

export async function exchange(directory, client, minutes, pieceEvery = 10000) {
  const began = Date.now();
  const at = (name) => path.join(directory, name);
  const say = (text) => console.log(`${((Date.now() - began) / 1000).toFixed(1)} s: ${text}`);
  const machine = fs.readFileSync(at('machine'), 'utf8').trim();
  const plan = fs.readFileSync(at('plan'), 'utf8');
  const name = names(plan);
  const machines = new Set(plan.split('\n').filter(Boolean).map((line) => line.split(' ')[1]));
  const all = machines.size;
  machines.delete(machine);
  const attempt = Number(process.env.GITHUB_RUN_ATTEMPT);

  // The package says much of each call; only a failure is of interest.
  const write = process.stdout.write.bind(process.stdout);
  process.stdout.write = (text, ...rest) => (/^\d+\.\d s: |::(warning|error)/.test(text) ? write(text, ...rest) : true);

  let before = attempt > 1 ? LISTED : 0;
  try { before = (await client.listArtifacts()).artifacts.length; } catch (error) { say(`the artifacts of the run were not counted: ${error.message}`); }
  const room = Math.floor((LISTED - OTHERS - before) / all);
  say(`the run has ${before} artifacts, which leaves this machine room for ${room} over ${minutes} minutes`);

  const giving = async () => {
    let count = 0;
    // When the last piece and the last artifact went out, or failed to.
    let given = 0;
    let last = 0;
    let failed = false;
    const give = async (kind, file) => {
      last = Date.now();
      const to = name.write(kind, attempt, machine, ++count);
      const { size } = await client.uploadArtifact(to, [file], directory, { retentionDays: 1, compressionLevel: 0 });
      return `gave ${to}, ${size} bytes, in ${((Date.now() - last) / 1000).toFixed(1)} s`;
    };
    for (;;) {
      // Read before the products, so that none made before the end is left out.
      const ended = fs.existsSync(at('end'));
      const made = fs.readdirSync(at('out')).sort();
      const now = Date.now();
      const wait = pause(now - began, room - count, pieceEvery, minutes * 60000);
      try {
        if (failed && now - last < pieceEvery) {
          // What failed is tried again a turn later, also once the build ended.
        } else if (made.length && (ended || now - given >= wait)) {
          given = last = now;
          const file = at('piece.tar.zst');
          const packed = spawnSync('tar', ['-C', at('out'), '-I', 'zstd -T0 -1', '-cf', file, ...made]);
          if (packed.status !== 0) throw new Error(`tar: ${packed.stderr}`);
          const said = await give('piece', file);
          for (const one of made) fs.rmSync(at(`out/${one}`), { recursive: true });
          failed = false;
          say(`${said}: ${made.length} modules`);
        } else if (ended && !made.length) {
          say(await give('end', at('machine')));
          return;
        } else if (!ended && !made.length && now - last >= Math.max(wait, SIGN_EVERY)) {
          await give('sign', at('machine'));
          failed = false;
        }
      } catch (error) {
        failed = true;
        last = Date.now();
        say(`an upload failed, and the next turn tries again: ${error.message}`);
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
        const fresh = listed.filter((one) => !taken.has(one.name))
          .map((one) => ({ one, ...name.read(one.name) }))
          .filter(({ from }) => machines.has(from));
        const take = async ({ one, attempt: made, from }) => {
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
            if (made < attempt && fs.readFileSync(path.join(product, 'status'), 'utf8') !== '0') continue;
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
        const pieces = fresh.filter(({ kind }) => kind === 'piece');
        // A later attempt finds all pieces of the one before at once.
        while (pieces.length) {
          await Promise.all(pieces.splice(0, 16).map((piece) => take(piece).catch((error) => {
            missing.add(piece.from);
            say(`${piece.one.name} is not here yet: ${error.message}`);
          })));
        }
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
