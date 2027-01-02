#!/usr/bin/env bash
# After a failed build of the proofs, compiles the modules that import a failed
# one too and prints the errors they have, so that one red check shows the errors
# of every layer and not the first one's alone:
#
#   proof-past.sh LOGDIR [LOG ...]
#
# Run it from the root of the checkout, after proof-check.sh LOGDIR ended red, or
# after proof-join.sh put together the parts of a divided build of which one failed.
# The errors already shown are those of the build's log in LOGDIR, or of each LOG.
# Where one machine built all it could and nothing wanted imports a module that
# failed, there is nothing to find.
# Where WHITEFOOT_PROOF_FILES names files, only they and what they import are compiled.
# Lake compiles nothing that imports a module with errors, since Lean writes no
# file for one. Here a stand-in for `lean` has .github/proof-past.lean write
# what such a module still holds: a proof with an error counts as given, and a
# definition with one is missing. An error printed here may therefore only
# follow from one above it. The build runs in namespaces of its own, where what
# it writes lies over the build directory. No other process sees that, and none
# of the build's outlives it, so that a file written past an error never gets into
# the directory that is kept.
#
# What it prints of them is also left in LOGDIR/past-errors, for the results of
# named files (junit.py lean-files).
#
# The check has failed already. This changes no verdict: it prints and exits 0,
# also where the host cannot mount or Lean cannot write a module. It stops once no
# module more had an error for 300 seconds, WHITEFOOT_PROOF_PAST_SECONDS where set,
# and after six times that in any case, or at WHITEFOOT_PROOF_DEADLINE if that is
# sooner: where errors are still found, each saves a check, and where none is,
# thousands of modules may follow for nothing.
set -u
logs=$1
shift
here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(awk '$1 ~ /^proof-build/ && $2 == 1 { print $1; exit }' "$logs/stages" 2>/dev/null)
[ -n "$build" ] || exit 0
[ "$(uname -s)" = Linux ] && sudo -n true 2>/dev/null || exit 0
[ "$#" -gt 0 ] || set -- "$logs/$build.log"
command -v elan > /dev/null || exit 0
past=$(mktemp -d "${RUNNER_TEMP:-/tmp}/proof-past.XXXXXX")
mkdir -p "$past/over" "$past/work" "$past/errors" "$past/lean/bin"
real=$(cd proof && dirname "$(dirname "$(elan which lean)")") || exit 0
# Lake takes the `lean` beside it, so it is copied and the rest is linked.
for entry in "$real"/*; do [ "$(basename "$entry")" = bin ] || ln -s "$entry" "$past/lean/"; done
for entry in "$real"/bin/*; do ln -s "$entry" "$past/lean/bin/"; done
rm "$past/lean/bin/lake" "$past/lean/bin/lean"
cp "$real/bin/lake" "$past/lean/bin/lake"
cat > "$past/lean/bin/lean" <<'LEAN'
#!/usr/bin/env bash
own=$(mktemp -d) || exit 1
"$PAST_REAL/bin/lean" "$@" > "$own/out" 2> "$own/err"
status=$?
if [ "$status" -eq 1 ] && [[ " $* " == *" --setup "* ]] && grep -q '"severity":"error"' "$own/out" \
    && "$PAST_REAL/bin/lean" --run "$PAST_WRITER" "$@" > /dev/null 2>&1; then
    mv "$own/out" "$(mktemp "$PAST_ERRORS/XXXXXXXX")"
    status=0
else
    cat "$own/out"
    cat "$own/err" >&2
fi
rm -rf "${own:?}"
exit "$status"
LEAN
chmod +x "$past/lean/bin/lean"
# The mount leaves a directory of root's in the work directory.
trap 'sudo -n rm -rf "${past:?}"' EXIT
# The model and each example, without the two files that only gather them.
if [ -n "${WHITEFOOT_PROOF_FILES:-}" ]; then
    read -r -a files <<< "$WHITEFOOT_PROOF_FILES"
else
    mapfile -t files < <(echo Whitefoot.lean; cd proof && find Fixtures -name '*.lean' | sort)
fi
mapfile -t targets < <(printf '%s\n' "${files[@]}" | sed 's#\.lean$##; s#/#.#g; s#^#+#; s#$#:olean#')
# Exits 3 where the one log is of a build that ended by itself, names the failed
# modules, and no wanted module imports one. Anything else goes on.
python3 -B - proof "${files[@]}" -- "$@" <<'IMPORTS'
import pathlib
import re
import sys

proof, *rest = sys.argv[1:]
files, logs = rest[:rest.index("--")], rest[rest.index("--") + 1:]
said = pathlib.Path(logs[0]).read_text(errors="replace") if len(logs) == 1 else ""
failed = set(re.findall(r"^✖ \[\d+/\d+\] \S+ ([^\s:]+)", said, re.M))
if not failed or "error: build failed" not in said:
    sys.exit(0)
imports = re.compile(r"^(?:public |private )?(?:meta )?import (?:all )?(\S+)", re.M)
seen, left = set(), [file.removesuffix(".lean").replace("/", ".") for file in files]
while left:
    module = left.pop()
    file = pathlib.Path(proof, module.replace(".", "/") + ".lean")
    if module in seen or not file.is_file():
        continue
    seen.add(module)
    found = imports.findall(file.read_text(errors="replace"))
    if failed.intersection(found):
        sys.exit(0)
    left += found
sys.exit(3)
IMPORTS
if [ $? -eq 3 ]; then
    echo
    echo "proof-past: nothing that was asked for imports a module that failed" | tee "$logs/past-errors"
    exit 0
fi
quiet=${WHITEFOOT_PROOF_PAST_SECONDS:-300}
most=$((6 * quiet))
if [ -n "${WHITEFOOT_PROOF_DEADLINE:-}" ]; then
    left=$((WHITEFOOT_PROOF_DEADLINE - $(date +%s)))
    [ "$left" -ge "$most" ] || most=$((left > quiet ? left : quiet))
fi
echo
echo "proof-past: compiling on past the modules that failed"
# sudo drops the environment.
mapfile -d "" -t environment < <(env -0)
sudo -n unshare --mount --pid --fork --kill-child --mount-proc bash -c '
    mount -t overlay overlay -o "lowerdir=$1/.lake,upperdir=$2/over,workdir=$2/work" "$1/.lake" || exit 125
    cd "$1" && user=$3 group=$4 && shift 4 && exec setpriv --reuid="$user" --regid="$group" --init-groups "$@"
' past "$PWD/proof" "$past" "$(id -u)" "$(id -g)" \
    env -i "${environment[@]}" PAST_REAL="$real" PAST_WRITER="$here/proof-past.lean" PAST_ERRORS="$past/errors" \
    bash -c '
        quiet=$1 most=$2 count=0 since=0
        shift 2
        "$@" &
        while kill -0 $! 2> /dev/null; do
            sleep 1
            now=$(ls "$PAST_ERRORS" | wc -l)
            [ "$now" -eq "$count" ] || { count=$now; since=$SECONDS; }
            # What still runs ends with this, the first process of its namespace.
            [ $((SECONDS - since)) -lt "$quiet" ] && [ "$SECONDS" -lt "$most" ] || exit 124
        done
        wait $!
    ' past "$quiet" "$most" "$past/lean/bin/lake" build "${targets[@]}" > "$past/log" 2>&1
status=$?
if [ "$status" -eq 125 ]; then
    echo "proof-past: this host cannot lay a build over the kept one: $(tail -1 "$past/log")"
    exit 0
fi
python3 -B - "$past/errors" "$PWD/proof" "$status" "$past/log" "$@" <<'PRINT' | tee "$logs/past-errors"
import json
import pathlib
import re
import sys

errors, proof, status, own, *logs = sys.argv[1:]
shown = {name for log in logs if pathlib.Path(log).is_file()
         for name in re.findall(r"^error: ([^:\s]+\.lean):\d", pathlib.Path(log).read_text(errors="replace"), re.M)}
found = {}
for file in sorted(pathlib.Path(errors).iterdir()):
    for line in file.read_text(errors="replace").splitlines():
        try:
            said = json.loads(line)
        except ValueError:
            continue
        # A check of axioms fails for every proof that rests on a failed one.
        if said.get("severity") != "error" or "sorry" in said["data"]:
            continue
        name = said["fileName"].removeprefix(proof + "/")
        if name not in shown:
            found.setdefault(name, []).append((said["pos"]["line"], said["pos"]["column"], said["data"]))
if found:
    count = sum(map(len, found.values()))
    print(f"proof-past: {count} more errors in {len(found)} modules that import a failed one; some may only follow from the errors above")
    for name in sorted(found):
        for line, column, text in sorted(found[name]):
            print(f"error: {name}:{line}:{column}: {text}")
else:
    print("proof-past: no more errors in the modules compiled")
if status == "124":
    print("proof-past: stopped at its time limit; modules it did not reach may have more")
elif status != "0":
    left = re.findall(r"^✖ \[\d+/\d+\] \S+ (\S+)", pathlib.Path(own).read_text(errors="replace"), re.M)
    print(f"proof-past: not compiled, nor what imports them: {' '.join(sorted(set(left))) or 'Lake failed'}")
PRINT
exit 0
