// Exchanges the products of a divided Lean build between the machines of a run
// (.github/proof-share.pl). A step of a workflow uploads only once it has
// ended, and a machine's build is one step, so this action leaves a process
// behind that uploads and downloads while the build goes on. It ends once
// `end` is in the directory and the last products are uploaded, or with the job.
//
// It talks to the run's artifact service as actions/upload-artifact and
// actions/download-artifact do. The service's address and token are given to
// an action and not to a script, and the process reads them from its input, so
// that the code being checked does not get them in its environment. This service
// is not counted in the limit of GitHub's REST requests.
//
// Machine M's artifacts are `proof-piece-M-1`, `proof-piece-M-2` and so on,
// each a compressed tar of `ID/` directories, and at the end `proof-piece-M-end`.
// A machine uploads at most one in 10 s, and one with nothing in it after 60 s,
// so one not heard of for 300 s is given up: `gone/M` tells proof-share.pl to
// compile its modules here. So is one that ended without a module that is waited
// for. A fault of the exchange therefore costs time and no result.
const fs = require('fs');
const path = require('path');
const { spawn, spawnSync } = require('child_process');

const PAUSE = 2000;
const PIECE_EVERY = 10000;
const SIGN_EVERY = 60000;
const GIVE_UP = 300000;

if (process.argv[2] !== 'exchange') {
  const directory = process.env.INPUT_DIRECTORY;
  const log = fs.openSync(path.join(directory, 'exchange.log'), 'a');
  const child = spawn(process.execPath, [__filename, 'exchange', directory],
    { detached: true, stdio: ['pipe', log, log], env: { PATH: process.env.PATH } });
  child.stdin.end(JSON.stringify({ url: process.env.ACTIONS_RESULTS_URL, token: process.env.ACTIONS_RUNTIME_TOKEN }));
  child.stdin.on('finish', () => { child.unref(); process.exit(0); });
} else {
  exchange(process.argv[3], JSON.parse(fs.readFileSync(0, 'utf8')))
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

async function exchange(directory, service) {
  const began = Date.now();
  const at = (name) => path.join(directory, name);
  const say = (text) => console.log(`${((Date.now() - began) / 1000).toFixed(1)} s: ${text}`);
  const machine = fs.readFileSync(at('machine'), 'utf8').trim();
  const machines = new Set(fs.readFileSync(at('plan'), 'utf8').split('\n').filter(Boolean).map((line) => line.split(' ')[1]));
  machines.delete(machine);
  // The token names the run and the job to the artifact service.
  const claims = JSON.parse(Buffer.from(service.token.split('.')[1], 'base64url').toString());
  const [, run, job] = claims.scp.split(' ').find((scope) => scope.startsWith('Actions.Results:')).split(':');
  const ids = { workflow_run_backend_id: run, workflow_job_run_backend_id: job };
  const call = async (method, body) => {
    const answer = await fetch(new URL(`/twirp/github.actions.results.api.v1.ArtifactService/${method}`, service.url), {
      method: 'POST', body: JSON.stringify({ ...ids, ...body }), signal: AbortSignal.timeout(30000),
      headers: { Authorization: `Bearer ${service.token}`, 'Content-Type': 'application/json' } });
    if (!answer.ok) throw new Error(`${method} answered ${answer.status}: ${(await answer.text()).slice(0, 200)}`);
    return answer.json();
  };

  const upload = async (name, file) => {
    const bytes = file ? fs.readFileSync(file) : Buffer.from('nothing');
    const expires = new Date(Date.now() + 24 * 3600 * 1000).toISOString();
    const made = await call('CreateArtifact', { name, version: 4, expires_at: expires });
    if (!made.ok) throw new Error(`${name} was not made`);
    const put = await fetch(made.signed_upload_url, { method: 'PUT', body: bytes, signal: AbortSignal.timeout(120000),
      headers: { 'x-ms-blob-type': 'BlockBlob', 'Content-Type': 'application/zip' } });
    if (!put.ok) throw new Error(`the upload of ${name} answered ${put.status}`);
    const done = await call('FinalizeArtifact', { name, size: String(bytes.length) });
    if (!done.ok) throw new Error(`${name} was not finished`);
    return bytes.length;
  };

  const giving = async () => {
    let number = 0;
    // When the last products and the last sign of life went out.
    let given = 0;
    let last = 0;
    for (;;) {
      // Read before the products, so that none made before the end is left out.
      const ended = fs.existsSync(at('end'));
      const made = fs.readdirSync(at('out')).sort();
      const now = Date.now();
      if (made.length ? ended || now - given >= PIECE_EVERY : !ended && now - last >= SIGN_EVERY) {
        last = now;
        if (made.length) given = now;
        const file = at('piece.tar.zst');
        if (made.length) {
          const packed = spawnSync('tar', ['-C', at('out'), '-I', 'zstd -T0 -1', '-cf', file, ...made]);
          if (packed.status !== 0) throw new Error(`tar: ${packed.stderr}`);
        }
        number++;
        const name = `proof-piece-${machine}-${number}`;
        const size = await again(name, () => upload(name, made.length ? file : null));
        for (const one of made) fs.rmSync(at(`out/${one}`), { recursive: true });
        say(`gave ${name}: ${made.length} modules, ${size} bytes, in ${((Date.now() - last) / 1000).toFixed(1)} s`);
      } else if (ended && !made.length) {
        await again('the end', () => upload(`proof-piece-${machine}-end`, null));
        say('gave the end');
        return;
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
        const listed = (await call('ListArtifacts', {})).artifacts || [];
        answered = Date.now();
        const fresh = listed.map((one) => ({ one, name: /^proof-piece-(\d+)-(\d+|end)$/.exec(one.name) }))
          .filter(({ one, name }) => name && machines.has(name[1]) && !taken.has(one.name));
        await Promise.all(fresh.filter(({ name }) => name[2] !== 'end').map(async ({ one, name }) => {
          const start = Date.now();
          const signed = await call('GetSignedArtifactURL', { name: one.name,
            workflow_run_backend_id: one.workflow_run_backend_id || one.workflowRunBackendId,
            workflow_job_run_backend_id: one.workflow_job_run_backend_id || one.workflowJobRunBackendId });
          const got = await fetch(signed.signed_url, { signal: AbortSignal.timeout(120000) });
          if (!got.ok) throw new Error(`${one.name} answered ${got.status}`);
          const bytes = Buffer.from(await got.arrayBuffer());
          if (bytes.toString() !== 'nothing') {
            const into = at(`unpacked-${one.name}`);
            fs.rmSync(into, { recursive: true, force: true });
            fs.mkdirSync(into);
            const unpacked = spawnSync('tar', ['-C', into, '-I', 'zstd', '-xf', '-'], { input: bytes });
            if (unpacked.status !== 0) throw new Error(`${one.name}: tar: ${unpacked.stderr}`);
            const modules = fs.readdirSync(into);
            for (const module of modules) fs.renameSync(path.join(into, module), at(`in/${module}`));
            fs.rmdirSync(into);
            say(`took ${one.name}: ${modules.length} modules, ${bytes.length} bytes, in ${((Date.now() - start) / 1000).toFixed(1)} s`);
          }
          taken.add(one.name);
          heard.set(name[1], Date.now());
          fs.rmSync(at(`gone/${name[1]}`), { force: true });
        }));
        // Everything a machine that ended gave was listed with its end.
        for (const { one, name } of fresh.filter(({ name }) => name[2] === 'end')) {
          taken.add(one.name);
          heard.delete(name[1]);
          fs.writeFileSync(at(`gone/${name[1]}`), 'ended');
          say(`machine ${name[1]} ended`);
        }
      } catch (error) { say(`a look at the others' products failed: ${error.message}`); }
      for (const [one, time] of heard) {
        if (Date.now() - time > GIVE_UP && !fs.existsSync(at(`gone/${one}`))) {
          say(`machine ${one} was not heard of for ${GIVE_UP / 1000} s`);
          fs.writeFileSync(at(`gone/${one}`), 'not heard of');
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
