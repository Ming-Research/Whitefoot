#!/usr/bin/env bash
# Runs inside the parent disk's system at boot, as root: reads the one-job
# registration from the disk labelled RUNNERCFG and runs that job as the user
# `runner`. guest-runner.service powers the machine off when this ends.
set -eu
for _ in $(seq 60); do
    disk=$(blkid -L RUNNERCFG) && break
    sleep 1
done
[ -n "${disk:-}" ] || { echo "guest-runner: no disk labelled RUNNERCFG" >&2; exit 1; }
mkdir -p /run/runnercfg
mount -o ro "$disk" /run/runnercfg
config=$(cat /run/runnercfg/jitconfig)
umount /run/runnercfg
cd /home/runner/actions-runner
runuser -u runner -- env HOME=/home/runner USER=runner LOGNAME=runner ./run.sh --jitconfig "$config"
