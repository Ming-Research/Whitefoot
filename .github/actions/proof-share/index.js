// Divides a Lean build between the machines of a run and exchanges its products
// between them (.github/proof-share.pl). A step of a workflow uploads only once it has
// ended, and a machine's build is one step, so this action leaves a process
// behind that uploads and downloads while the build goes on. It ends once
// `end` is in the directory and the last products are uploaded, or with the job.
//
// It uploads, lists and downloads with GitHub's package @actions/artifact.
// `dist/index.js` is this file and `exchange.mjs` bundled with it: package.json says how, and
// `dist/licenses.txt` holds the licences. GitHub gives the package's token to an
// action and not to a script, and the process reads it from its input, so that
// the code being checked does not get it in its environment.
//
// `exchange.mjs` says what is exchanged and how.
import fs from 'fs';
import path from 'path';
import { spawn } from 'child_process';
import { DefaultArtifactClient } from '@actions/artifact';
import { exchange, minutesOf } from './exchange.mjs';

if (process.argv[2] !== 'exchange') {
  const directory = process.env.INPUT_DIRECTORY;
  const minutes = minutesOf(process.env.INPUT_MINUTES);
  const log = fs.openSync(path.join(directory, 'exchange.log'), 'a');
  const child = spawn(process.execPath, [process.argv[1], 'exchange', directory, String(minutes)],
    { detached: true, stdio: ['pipe', log, log], env: { PATH: process.env.PATH } });
  const given = Object.entries(process.env).filter(([name]) => /^(ACTIONS|GITHUB|RUNNER)_/.test(name));
  child.stdin.end(JSON.stringify(Object.fromEntries(given)));
  child.stdin.on('finish', () => { child.unref(); process.exit(0); });
} else {
  Object.assign(process.env, JSON.parse(fs.readFileSync(0, 'utf8')));
  exchange(process.argv[3], new DefaultArtifactClient(), minutesOf(process.argv[4]))
    .catch((error) => { console.log(`The exchange ended: ${error.stack}`); process.exit(1); });
}
