#!/usr/bin/env bash
# Temporary (#1820): built.sh LOGS [FROM]: the modules the driver said would be
# rebuilt against the modules Lake built.
logs=$1
names() { sed -E 's/^[0-9]+ //; s/\.lean$//; s#/#.#g; s/[«»]//g' | sort -u; }
names < "$logs/plan" > "$logs/predicted"
grep -hoE 'Built [^ :]+( |$)' "$logs"/proof-build*.log | sed 's/^Built //; s/ $//' | names > "$logs/built"
grep -hE '^✖ .*(Building|Running) ' "$logs"/proof-build*.log | cut -c1-160
echo "BUILT $(wc -l < "$logs/built") modules, predicted $(wc -l < "$logs/predicted"); all Built lines $(grep -hc ' Built ' "$logs"/proof-build*.log)"
echo "built, not predicted: $(comm -23 "$logs/built" "$logs/predicted" | tr '\n' ' ' | cut -c1-600)"
echo "predicted, not built: $(comm -13 "$logs/built" "$logs/predicted" | tr '\n' ' ' | cut -c1-1500)"
grep -h '^== END proof-build' "$logs"/proof-build*.log
