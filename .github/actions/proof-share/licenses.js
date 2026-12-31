// Writes dist/licenses.txt: the name, version and licence of every package that
// the bundle holds.
const fs = require('fs');
const path = require('path');

const bundled = JSON.parse(fs.readFileSync('node_modules/meta.json', 'utf8')).inputs;
const packages = new Set(Object.keys(bundled).map((file) => /^(.*node_modules\/(?:@[^/]+\/)?[^/]+)\//.exec(file)).filter(Boolean).map((found) => found[1]));
const texts = [...packages].sort().map((directory) => {
  const { name, version, license } = JSON.parse(fs.readFileSync(path.join(directory, 'package.json'), 'utf8'));
  const file = fs.readdirSync(directory).find((one) => /^(licen[sc]e|copying)/i.test(one));
  const text = file ? fs.readFileSync(path.join(directory, file), 'utf8').trim() : null;
  if (!text) console.error(`${name} ${version} (${license}) has no licence file`);
  return `${name} ${version} (${license})\n\n${text || 'The package holds no licence file.'}\n`;
});
fs.writeFileSync('dist/licenses.txt', texts.join(`\n${'-'.repeat(78)}\n\n`));
console.log(`${texts.length} packages`);
