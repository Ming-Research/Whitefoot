"""Elaborate the modules a plan of proof-sources.pl names, in import order.

A module with errors still writes its .olean, so the modules that import it
are elaborated too. Every error is printed with its file, line and column.
"""
import concurrent.futures as cf
import os
import re
import subprocess
import sys

DRIVER = r'''
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [src, mod, out] := args | return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let text ← IO.FS.readFile src
  let ctx := Parser.mkInputContext text src
  let (header, parserState, messages) ← Parser.parseHeader ctx
  let opts : Options := ({} : Options).setBool `autoImplicit false
  let (env, messages) ← Elab.processHeader header opts messages ctx
  let env := env.setMainModule mod.toName
  let state := Elab.Command.mkState env messages opts
  let s ← Elab.IO.processCommands ctx parserState state
  let mut bad : UInt32 := 0
  for m in s.commandState.messages.toList do
    unless m.severity == .information do
      IO.println (← m.toString)
      if m.severity == .error then bad := 1
  writeModule s.commandState.env out
  return bad
'''

os.chdir("proof")
plan = [line.split(" ", 1)[1].strip() for line in open(sys.argv[1])]
print("the plan's first names:", plan[:3], len(plan))
names = {}
for path in plan:
    path = path.removeprefix("proof/")
    if path.startswith(("Whitefoot/", "Fixtures/")) and os.path.exists(path):
        names[path[:-5].replace("/", ".")] = path
imports = {}
for name, path in names.items():
    text = open(path).read()
    imports[name] = {m for m in re.findall(r"^(?:public )?import (?:all )?(\S+)", text, re.M) if m in names}
lib = ".lake/build/lib/lean/"
os.makedirs("../probe", exist_ok=True)
open("../probe/Emit.lean", "w").write(DRIVER)
env = dict(os.environ, LEAN_PATH=os.path.abspath(lib))
for path in names.values():
    for end in ("olean", "ilean", "trace"):
        try:
            os.remove(lib + path[:-5] + "." + end)
        except FileNotFoundError:
            pass
toolchain = subprocess.run(["lake", "env", "which", "lean"], capture_output=True, text=True).stdout.strip() or "lean"
print("lean:", toolchain)


def build(name):
    path = names[name]
    out = lib + path[:-5] + ".olean"
    os.makedirs(os.path.dirname(out), exist_ok=True)
    said = subprocess.run([toolchain, "-DautoImplicit=false", "-o", out, path], capture_output=True, text=True, env=env)
    text = said.stdout + said.stderr
    if said.returncode and not os.path.exists(out):
        again = subprocess.run([toolchain, "--run", "../probe/Emit.lean", path, name, out], capture_output=True,
                               text=True, env=env)
        if not os.path.exists(out):
            text += "\nPROBE: no olean written: " + (again.stdout + again.stderr)[-1500:]
    keep, noise = [], 0
    for block in re.split(r"(?=^\S+\.lean:\d+:\d+: )", text, flags=re.M):
        if re.match(r"\S+: (error|warning)", block) or not re.match(r"\S+\.lean:\d+:\d+: ", block):
            if re.search("cannot evaluate code because|Aborting evaluation since|`decide` failed to reduce", block):
                noise += 1
                if noise > 2:
                    continue
            if block.strip():
                keep.append("\n".join(block.splitlines()[:30])[:1300])
    return name, said.returncode, "\n".join(keep)


done, running, bad, report = set(), {}, [], []
with cf.ThreadPoolExecutor(os.cpu_count()) as pool:
    while len(done) < len(names):
        for name in names:
            if name not in done and name not in running and imports[name] <= done:
                running[name] = pool.submit(build, name)
        finished, _ = cf.wait(running.values(), return_when=cf.FIRST_COMPLETED)
        for name in [n for n, f in running.items() if f in finished]:
            _, code, text = running.pop(name).result()
            done.add(name)
            if code or text:
                bad.append(name)
                if code:
                    report.append(f"== {name}\n{text}\n")
                else:
                    print(f"== {name} exit {code}\n{text[:600]}", flush=True)
print("modules:", len(names), "with errors:", len(report))
with open(sys.argv[2], "w") as out:
    out.write("".join(report))
