# The 14900K's one-job virtual machines

For whoever installs and accepts the Windows host that runs
`.github/workflows/lean-14900k-trial.yml`. It is removed with that workflow.
Each job gets a new virtual machine from a read-only parent disk, deleted after
the job (`dispatch.ps1`). Nothing in this directory holds a credential, and
none belongs on the parent disk.

Change nothing on the host, the organization or its security settings without
the owner's agreement.

## Parent disk

Make an Ubuntu 24.04 Hyper-V generation 2 virtual machine with a dynamic disk of
200 GB, and in it:

1. Install `git curl perl python3 zstd jq gh tar`.
2. Make the user `runner`, with `sudo` without a password
   (`runner ALL=(ALL) NOPASSWD:ALL` in `/etc/sudoers.d/runner`).
3. Unpack the current GitHub Actions runner into
   `/home/runner/actions-runner`, run its `bin/installdependencies.sh`, and do
   not configure it.
4. Copy `guest-runner.sh` to `/usr/local/sbin/`, mode 0755, and
   `guest-runner.service` to `/etc/systemd/system/`, then
   `systemctl enable guest-runner`.
5. Turn off unattended upgrades. Shut down without starting the service.

Set the disk file read-only and delete the virtual machine that made it. Make a
new parent at least monthly: GitHub stops sending jobs to a runner 30 days after
a newer one is released unless it updates itself.

## Network and GitHub

The host, not the guest, keeps the machine off the local network: an internal
switch of its own with NAT, on which everything but public addresses' port 443
and name resolution is blocked, the host and private addresses included.

In the organization, make the runner group `lean-14900k`: the repository
Whitefoot only, public repositories allowed, and only the workflow
`<organization>/Whitefoot/.github/workflows/lean-14900k-trial.yml@refs/heads/main`.
Make a GitHub App whose only permission is the organization's "Self-hosted
runners: read and write", install it, and keep its private key in a file that
only `SYSTEM` and administrators can read.

## Scheduled task

With PowerShell 7.2 or later, register `dispatch.ps1` to start with the host, as
`SYSTEM`, with no time limit and no second instance. The values in angle
brackets are the host's and the App's own:

```powershell
$arguments = '-NoProfile -File <dir>\dispatch.ps1 -Organization <organization> -AppId <app id> ' +
    '-InstallationId <installation id> -KeyPath <key file> -ParentDisk <parent.vhdx> ' +
    '-SwitchName <switch> -WorkDirectory <work dir>'
Register-ScheduledTask -TaskName lean-14900k -User SYSTEM -RunLevel Highest `
    -Action (New-ScheduledTaskAction -Execute pwsh.exe -Argument $arguments) `
    -Trigger (New-ScheduledTaskTrigger -AtStartup) `
    -Settings (New-ScheduledTaskSettingsSet -ExecutionTimeLimit 0 -MultipleInstances IgnoreNew -RestartCount 999 -RestartInterval (New-TimeSpan -Minutes 5))
Start-ScheduledTask -TaskName lean-14900k
```

## Accept

Start the workflow on main with `machines: probe`:

1. Run it twice. Both pass: the second finds no file the first left, the host and
   the given local addresses (`probe_addresses`: the router and another machine
   of the local network) answer on no port, the needed tools are there, and the
   job saves no cache entry.
2. Run it with `probe_wait_minutes: 30` and turn the virtual machine off while
   it waits. The job fails on GitHub, note after how long, and a new machine
   takes the next job.
3. Restart the host while a machine waits. The task removes it and makes a new
   one.

Then, from a branch and from another repository, ask for the group once each:
no machine takes the job; cancel both.

## Stop

`Stop-ScheduledTask -TaskName lean-14900k`, then turn off and delete the
`wf-lean-*` virtual machines. To remove the trial for good, also delete the
task, the runner group, the App, the parent disk, the workflow,
`.github/lean-trial.sh` and this directory.
