// The division of a Lean build and the exchange of products between its machines,
// over the artifacts of the run (index.js). A machine's artifacts are named by
//
//   proof-speed-B-A-M-K  the seconds the machine took for the sample, or `none`
//   proof-plan-B-A-K     the division, which machine 0 makes for all
//   proof-piece-H-A-M-K  a compressed tar of products, a directory `ID/` each
//   proof-sign-H-A-M-K   says that the machine is there, after 120 s with no piece
//   proof-end-H-A-M-K    nothing follows
//
// B is a hash of what is divided (`share` of .github/proof-sources.pl), H a hash
// of the plan, A the attempt of the run, M the machine and K a count that every
// upload of the machine moves on, so that it never uses a name twice.
//
// **The division.** Two machines must never build by different plans. An
// artifact's name settles nothing: several jobs can upload one name, and readers
// then see different contents. So machine 0 alone divides. It waits until every
// machine has told its speed, or DECIDE after its start whatever it could not
// fetch, runs `assign` once and uploads what that wrote; an upload that fails
// goes out again with the same bytes, and any copy will do. Where the run has a
// plan already, of an attempt before, it takes that one, and where it cannot list
// the artifacts it decides nothing. A call with no answer in CALL counts as
// failed. Every machine, machine 0 too, builds only by what it downloaded, and
// builds nothing where no plan comes (`wait` of .github/proof-share.pl).
//
// **The products.** A product is known only by its line in the plan,
// and a run started again may divide its build anew, so a machine takes only what
// was made by its own plan. What an earlier attempt made by the same plan is
// taken too, as the sources of a run stay the same.
//
// The package lists at most 1000 artifacts of a run. An attempt that runs only the
// failed jobs again lists those of the attempts before it too, and one that runs
// all jobs again starts with none. So each machine counts what the run has when it
// has the plan, and an equal share of what is left is its room, about 118 for each
// of eight machines in a first attempt. It spreads that room over the time it
// still expects to build (`pause`), since modules of other machines wait for each
// piece, and keeps enough of it for as long as a part may take (the input `minutes`
// of action.yml). An artifact past the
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
const LONGEST = 60000;
const AFTER = 200000;
const GIVE_UP = 300000;
const DECIDE = 60000;
const CALL = 30000;
const PLAN_DAYS = 30;
// What the package lists, what the other jobs of the run upload at most, and what
// a machine keeps of its room for its end and for uploads that fail.
const LISTED = 1000;
const OTHERS = 50;
const KEPT = 8;

function sleep(milliseconds) { return new Promise((done) => setTimeout(done, milliseconds)); }

// What `call` gives, or an error where it takes longer than `limit`. A call takes
// about a second, but the package waits minutes for a service that is silent.
function within(limit, call) {
  let timer;
  const late = new Promise((_, fail) => { timer = setTimeout(() => fail(new Error(`no answer in ${limit / 1000} s`)), limit); });
  return Promise.race([call, late]).finally(() => clearTimeout(timer));
}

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

// The names of what is said before there is a plan, of one build to divide.
export function openings(base) {
  const hash = createHash('sha256').update(base).digest('hex').slice(0, 12);
  const speed = new RegExp(`^proof-speed-${hash}-(\\d+)-(\\d+)-\\d+$`);
  const plan = new RegExp(`^proof-plan-${hash}-\\d+-\\d+$`);
  return {
    speed: (attempt, machine, count) => `proof-speed-${hash}-${attempt}-${machine}-${count}`,
    plan: (attempt, count) => `proof-plan-${hash}-${attempt}-${count}`,
    readSpeed: (name) => {
      const found = speed.exec(name);
      return found && { attempt: Number(found[1]), from: found[2] };
    },
    isPlan: (name) => plan.test(name),
  };
}

// The milliseconds to leave before the next piece. `done` is the part of its
// modules for others, by their last times, that the machine has made in `elapsed`,
// `remaining` how many it has still to make and `left` the room for more
// artifacts. An estimate cannot show that all machines are slow, so the machine's
// own pace says when it will end, with a tenth of the estimate added to both sides
// for the start, where little is done. What is left of the room is spread over a
// quarter more than that. Where every module can have a piece of its own there is
// nothing to save. A machine whose work is uneven can be far from its end when it
// looks near, so the pause is the longest as soon as what is left, but for a few
// uploads that fail, would only just last with such pauses until `lasts`, the
// longest a part may take. Replays: research/investigations/test-economy/lean-machine-speeds.md.
export function pause({ elapsed, estimate, done, remaining, left, lasts }, least) {
  const free = left - KEPT;
  if (free <= 0) return Math.max(AFTER, least);
  if (remaining <= free) return least;
  if (left - KEPT / 2 <= (lasts - elapsed) / AFTER) return Math.max(AFTER, least);
  const expected = (elapsed + estimate / 10) / (done + 0.1);
  // A machine is given up after 300 s with nothing from it.
  const most = free <= 4 ? AFTER : LONGEST;
  return Math.max(least, Math.min(most, (1.25 * expected - elapsed) / Math.max(1, free - 5)));
}

// The minutes a part may take, from the action's input.
export function minutesOf(text) {
  if (!/^[1-9]\d*$/.test(text ?? '')) throw new Error(`the input minutes is '${text ?? ''}', not a positive whole number`);
  return Number(text);
}

// Tells this machine's speed, and as machine 0 divides the build, until the plan
// is here. Writes `targets` and `estimate`, and `plan` last, which the build waits
// for. Returns whether the plan came before the job ended.
async function divide({ at, say, client, machine, attempt, decideAfter, callLimit, every }) {
  const base = fs.readFileSync(at('base'), 'utf8');
  const name = openings(base);
  const all = Number(/^machines (\d+)$/m.exec(base)[1]);
  const own = fs.existsSync(at('speed')) ? fs.readFileSync(at('speed'), 'utf8').trim() : 'none';
  const began = Date.now();
  let count = 0;
  let tries = 0;
  let told = false;
  let decided = false;
  let given = false;
  const speeds = new Map([[machine, own]]);
  const coming = new Set();
  const fetch = async (one, file) => {
    // An earlier try may still be writing to its own directory.
    const into = at(`unpacked-${one.name}-${++tries}`);
    fs.mkdirSync(into, { recursive: true });
    try {
      const got = await client.downloadArtifact(one.id, { path: into, expectedHash: one.digest });
      if (got.digestMismatch) throw new Error(`${one.name} is not what was uploaded`);
      return fs.readFileSync(path.join(into, file), 'utf8');
    } finally { fs.rmSync(into, { recursive: true, force: true }); }
  };
  fs.writeFileSync(at('speed.txt'), `${own}\n`);
  while (!fs.existsSync(at('end'))) {
    if (!told) {
      // Not waited for, as only machine 0 has a use for it and can do without.
      told = true;
      within(callLimit, client.uploadArtifact(name.speed(attempt, machine, ++count), [at('speed.txt')], at('.'), { retentionDays: 1, compressionLevel: 0 }))
        .then(() => say(`told this machine's speed, ${own}`))
        .catch((error) => {
          told = false;
          say(`the speed was not uploaded, and the next turn tries again: ${error.message}`);
        });
    }
    try {
      const listed = (await within(callLimit, client.listArtifacts())).artifacts;
      const plans = listed.filter((one) => name.isPlan(one.name));
      // Every one of them has the same bytes, so the first that comes will do.
      const read = await Promise.any(plans.map((one) => within(callLimit, fetch(one, 'plan.json')).then((text) => ({ one, text }))
        .catch((error) => { say(`${one.name} is not here yet: ${error.message}`); throw error; }))).catch(() => null);
      if (read) {
        const plan = JSON.parse(read.text);
        fs.writeFileSync(at('targets'), plan.targets[Number(machine)]);
        fs.writeFileSync(at('estimate'), plan.estimates[Number(machine)]);
        fs.writeFileSync(at('plan.new'), plan.plan);
        fs.renameSync(at('plan.new'), at('plan'));
        say(`took ${read.one.name}, the division by the speeds ${plan.speeds.join(' ')}`);
        return true;
      }
      if (machine === '0' && !decided && !plans.length) {
        for (const one of listed) {
          const said = name.readSpeed(one.name);
          if (!said || said.attempt !== attempt || speeds.has(said.from) || coming.has(said.from)) continue;
          // Not waited for: a speed that cannot be fetched holds up neither the
          // others nor the decision, and a later turn tries it again.
          coming.add(said.from);
          within(callLimit, fetch(one, 'speed.txt')).then((text) => {
            speeds.set(said.from, text.trim());
            say(`machine ${said.from} told its speed, ${text.trim()}`);
          }).catch((error) => say(`the speed of machine ${said.from} is not here yet: ${error.message}`))
            .finally(() => coming.delete(said.from));
        }
        if (speeds.size >= all || Date.now() - began >= decideAfter) {
          const missing = [...Array(all).keys()].filter((one) => !speeds.has(String(one)));
          if (missing.length) say(`no word of the speed of machines ${missing.join(' ')}`);
          const known = [...speeds].filter(([, seconds]) => seconds !== 'none');
          fs.writeFileSync(at('speeds'), known.map(([one, seconds]) => `${one} ${seconds}\n`).join(''));
          const made = spawnSync('perl', [at('proof-sources.pl'), 'assign', at('base'), at('speeds'), at('plan.json')],
            { cwd: process.env.GITHUB_WORKSPACE, encoding: 'utf8' });
          if (made.status !== 0) throw new Error(`the division failed: ${made.stderr}`);
          decided = true;
          for (const line of made.stdout.trim().split('\n')) say(line);
        }
      }
      if (decided && !given) {
        await within(callLimit, client.uploadArtifact(name.plan(attempt, ++count), [at('plan.json')], at('.'), { retentionDays: PLAN_DAYS, compressionLevel: 0 }));
        given = true;
        say('gave the division');
        continue;
      }
    } catch (error) { say(`a turn before the division failed: ${error.message}`); }
    await sleep(every);
  }
  say('the job ended before a division came');
  return false;
}

export async function exchange(directory, client, minutes, { pieceEvery = 5000, decideAfter = DECIDE, callLimit = CALL, lookEvery = PAUSE } = {}) {
  const start = Date.now();
  const at = (name) => path.join(directory, name);
  const say = (text) => console.log(`${((Date.now() - start) / 1000).toFixed(1)} s: ${text}`);
  const machine = fs.readFileSync(at('machine'), 'utf8').trim();
  const attempt = Number(process.env.GITHUB_RUN_ATTEMPT);

  // The package says much of each call; only a failure is of interest.
  const write = process.stdout.write.bind(process.stdout);
  process.stdout.write = (text, ...rest) => (/^\d+\.\d s: |::(warning|error)/.test(text) ? write(text, ...rest) : true);

  say(`a part may take ${minutes} minutes`);
  // The build's step may not have made them yet.
  for (const one of ['in', 'out', 'gone']) fs.mkdirSync(at(one), { recursive: true });
  if (!await divide({ at, say, client, machine, attempt, decideAfter, callLimit, every: lookEvery })) {
    fs.writeFileSync(at('ended'), '');
    return;
  }
  // The time of the build counts from here.
  const began = Date.now();
  const plan = fs.readFileSync(at('plan'), 'utf8');
  const estimate = 1000 * Number(fs.readFileSync(at('estimate'), 'utf8'));
  const name = names(plan);
  const lines = plan.split('\n').filter(Boolean).map((line) => line.split(' '));
  const machines = new Set(lines.map(([, one]) => one));
  const all = machines.size;
  machines.delete(machine);
  // What this machine makes for others, with the milliseconds of the last time.
  const times = new Map(fs.readFileSync(at('base'), 'utf8').split('\n').map((line) => /^(\d+) (.+)$/.exec(line)).filter(Boolean)
    .map(([, time, module]) => [module, Number(time)]));
  const awaited = new Map(lines.filter(([, one, kind]) => one === machine && kind === 'shared')
    .map(([id, , , ...module]) => [id, times.get(module.join(' ')) ?? 1000]));
  const whole = [...awaited.values()].reduce((sum, time) => sum + time, 0) || 1;
  let ready = 0;

  let before = attempt > 1 ? LISTED : 0;
  try { before = (await within(callLimit, client.listArtifacts())).artifacts.length; } catch (error) { say(`the artifacts of the run were not counted: ${error.message}`); }
  const room = Math.floor((LISTED - OTHERS - before) / all);
  say(`the run has ${before} artifacts, which leaves this machine room for ${room}`);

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
      for (const one of made) {
        ready += awaited.get(one) ?? 0;
        awaited.delete(one);
      }
      const wait = pause({ elapsed: now - began, estimate, done: ready / whole, remaining: awaited.size, left: room - count, lasts: minutes * 60000 }, pieceEvery);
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
      await sleep(lookEvery);
    }
  };
  fs.writeFileSync(at('alive'), '');
  const ends = await Promise.allSettled([giving(), taking()]);
  for (const { reason } of ends) if (reason) say(`failed: ${reason.stack}`);
  fs.writeFileSync(at('ended'), '');
}
