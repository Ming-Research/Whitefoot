#requires -Version 7.2
<#
.SYNOPSIS
Runs each job of the 14900K's runner group on a new Hyper-V virtual machine
that is deleted after it (README.md beside this file).

.DESCRIPTION
One machine at a time. Each is a differencing disk on a read-only parent, with
a one-job runner registration on a small disk of its own. It is deleted when it
powers off, forced off and deleted MaxJobMinutes after it is first seen
running a job, and replaced after MaxIdleMinutes without one. Where GitHub
cannot be asked, it lives at most both times together. No credential is stored
here: the GitHub App's private key is a file on the host.
#>
param(
    [Parameter(Mandatory)][string]$Organization,
    [Parameter(Mandatory)][string]$AppId,
    [Parameter(Mandatory)][string]$InstallationId,
    [Parameter(Mandatory)][string]$KeyPath,
    [Parameter(Mandatory)][string]$ParentDisk,
    [Parameter(Mandatory)][string]$SwitchName,
    [Parameter(Mandatory)][string]$WorkDirectory,
    [string]$RunnerGroup = 'lean-14900k',
    [string]$Label = 'lean-14900k',
    # The name of every virtual machine, directory and runner this script makes,
    # and so of everything it deletes.
    [string]$Prefix = 'wf-lean',
    [int]$Processors = 32,
    [long]$MemoryBytes = 64GB,
    # Above the workflow's 350 minutes for a job.
    [int]$MaxJobMinutes = 390,
    [int]$MaxIdleMinutes = 720,
    [int]$PollSeconds = 30,
    # 0 runs until stopped.
    [int]$Cycles = 0
)

Set-StrictMode -Version 3
$ErrorActionPreference = 'Stop'
$script:Token = $null
$script:TokenAt = [datetime]::MinValue

function Get-Now { [datetime]::UtcNow }

function ConvertTo-Base64Url([byte[]]$Bytes) {
    [Convert]::ToBase64String($Bytes).TrimEnd('=').Replace('+', '-').Replace('/', '_')
}

function New-AppJwt {
    $now = [DateTimeOffset]::UtcNow.ToUnixTimeSeconds()
    $header = ConvertTo-Base64Url ([Text.Encoding]::UTF8.GetBytes('{"alg":"RS256","typ":"JWT"}'))
    $claims = @{ iat = $now - 60; exp = $now + 540; iss = $AppId } | ConvertTo-Json -Compress
    $body = "$header.$(ConvertTo-Base64Url ([Text.Encoding]::UTF8.GetBytes($claims)))"
    $rsa = [Security.Cryptography.RSA]::Create()
    try {
        $rsa.ImportFromPem((Get-Content -Raw -LiteralPath $KeyPath))
        $signature = $rsa.SignData([Text.Encoding]::ASCII.GetBytes($body),
            [Security.Cryptography.HashAlgorithmName]::SHA256, [Security.Cryptography.RSASignaturePadding]::Pkcs1)
    } finally {
        $rsa.Dispose()
    }
    "$body.$(ConvertTo-Base64Url $signature)"
}

# Every request to GitHub. Returns the status and the body; only a request that
# gets no answer throws.
function Invoke-GitHub([string]$Method, [string]$Path, $Body) {
    $headers = @{ Accept = 'application/vnd.github+json'; 'X-GitHub-Api-Version' = '2022-11-28' }
    if ($Path -like '/app/*') {
        $headers.Authorization = "Bearer $(New-AppJwt)"
    } else {
        if (((Get-Now) - $script:TokenAt).TotalMinutes -ge 50) {
            $answer = Invoke-GitHub POST "/app/installations/$InstallationId/access_tokens"
            if ($answer.Status -ne 201) { throw "GitHub gave no installation token: status $($answer.Status)" }
            $script:Token = $answer.Body.token
            $script:TokenAt = Get-Now
        }
        $headers.Authorization = "Bearer $($script:Token)"
    }
    $request = @{ Method = $Method; Uri = "https://api.github.com$Path"; Headers = $headers
        SkipHttpErrorCheck = $true; StatusCodeVariable = 'status'; TimeoutSec = 60 }
    if ($Body) { $request.Body = $Body | ConvertTo-Json -Compress; $request.ContentType = 'application/json' }
    $result = Invoke-RestMethod @request
    @{ Status = [int]$status; Body = $result }
}

function Test-Preconditions {
    if (-not (Get-VMSwitch -Name $SwitchName -ErrorAction SilentlyContinue)) { throw "there is no virtual switch $SwitchName" }
    if (-not (Test-Path -LiteralPath $ParentDisk -PathType Leaf)) { throw "there is no parent disk $ParentDisk" }
    if (-not (Get-Item -LiteralPath $ParentDisk).IsReadOnly) { throw "the parent disk $ParentDisk is not read-only" }
}

# Whether the runner is gone. GitHub refuses to delete one that runs a job.
function Remove-Registration($Id) {
    $answer = Invoke-GitHub DELETE "/orgs/$Organization/actions/runners/$Id"
    $answer.Status -in 204, 404
}

function Remove-Machine([string]$Name) {
    $machine = Get-VM -Name $Name -ErrorAction SilentlyContinue
    if ($machine) {
        if ($machine.State -ne 'Off') { Stop-VM -Name $Name -TurnOff -Force }
        Remove-VM -Name $Name -Force
    }
    $directory = Join-Path $WorkDirectory $Name
    if (Test-Path -LiteralPath $directory) {
        $config = Join-Path $directory 'config.vhdx'
        if (Test-Path -LiteralPath $config) { Dismount-VHD -Path $config -ErrorAction SilentlyContinue }
        Remove-Item -LiteralPath $directory -Recurse -Force
    }
}

# What an earlier cycle or a restart of the host left behind.
function Clear-Leftovers {
    $names = @(Get-VM | Where-Object { $_.Name -like "$Prefix-*" } | ForEach-Object Name)
    $names += @(Get-ChildItem -LiteralPath $WorkDirectory -Directory | Where-Object { $_.Name -like "$Prefix-*" } | ForEach-Object Name)
    foreach ($name in ($names | Sort-Object -Unique)) {
        Write-Host "removing the leftover machine $name"
        Remove-Machine $name
    }
    $answer = Invoke-GitHub GET "/orgs/$Organization/actions/runners?per_page=100"
    if ($answer.Status -ne 200) { throw "the runners could not be listed: status $($answer.Status)" }
    foreach ($runner in @($answer.Body.runners | Where-Object { $_.name -like "$Prefix-*" })) {
        if (-not (Remove-Registration $runner.id)) { Write-Warning "the leftover runner $($runner.name) was not removed" }
    }
}

function New-Registration([string]$Name) {
    $answer = Invoke-GitHub GET "/orgs/$Organization/actions/runner-groups?per_page=100"
    if ($answer.Status -ne 200) { throw "the runner groups could not be listed: status $($answer.Status)" }
    $group = @($answer.Body.runner_groups | Where-Object { $_.name -eq $RunnerGroup })
    if ($group.Count -ne 1) { throw "there is no runner group $RunnerGroup" }
    $answer = Invoke-GitHub POST "/orgs/$Organization/actions/runners/generate-jitconfig" @{
        name = $Name; runner_group_id = $group[0].id; labels = @('self-hosted', 'Linux', 'X64', $Label); work_folder = '_work' }
    if ($answer.Status -ne 201) { throw "GitHub gave no runner registration: status $($answer.Status)" }
    @{ Id = $answer.Body.runner.id; Config = $answer.Body.encoded_jit_config }
}

function New-Machine([string]$Name, [string]$Config) {
    $directory = Join-Path $WorkDirectory $Name
    New-Item -ItemType Directory -Path $directory | Out-Null
    $system = Join-Path $directory 'system.vhdx'
    New-VHD -Path $system -ParentPath $ParentDisk -Differencing | Out-Null

    # The registration reaches the guest on a disk of its own: the guest cannot
    # reach the host over the network.
    $disk = Join-Path $directory 'config.vhdx'
    New-VHD -Path $disk -SizeBytes 64MB -Dynamic | Out-Null
    try {
        $partition = Mount-VHD -Path $disk -Passthru | Initialize-Disk -PartitionStyle MBR -PassThru |
            New-Partition -UseMaximumSize -AssignDriveLetter
        $partition | Format-Volume -FileSystem FAT32 -NewFileSystemLabel RUNNERCFG -Confirm:$false | Out-Null
        Set-Content -LiteralPath "$($partition.DriveLetter):\jitconfig" -Value $Config -NoNewline
    } finally {
        Dismount-VHD -Path $disk
    }

    New-VM -Name $Name -Generation 2 -MemoryStartupBytes $MemoryBytes -VHDPath $system -SwitchName $SwitchName -Path $directory | Out-Null
    Set-VM -Name $Name -ProcessorCount $Processors -StaticMemory -AutomaticCheckpointsEnabled $false `
        -CheckpointType Disabled -AutomaticStartAction Nothing -AutomaticStopAction TurnOff
    Set-VMFirmware -VMName $Name -EnableSecureBoot On -SecureBootTemplate MicrosoftUEFICertificateAuthority
    Add-VMHardDiskDrive -VMName $Name -Path $disk
    Start-VM -Name $Name
}

# Waits until the machine is done with, and says why.
function Wait-Machine([string]$Name, $RunnerId) {
    $created = Get-Now
    $busySince = $null
    while ($true) {
        Start-Sleep -Seconds $PollSeconds
        $machine = Get-VM -Name $Name -ErrorAction SilentlyContinue
        if (-not $machine -or $machine.State -eq 'Off') { return 'powered off' }
        try {
            $answer = Invoke-GitHub GET "/orgs/$Organization/actions/runners/$RunnerId"
            if ($answer.Status -eq 200 -and $answer.Body.busy -and -not $busySince) { $busySince = Get-Now }
        } catch {
            Write-Warning "GitHub could not be asked: $_"
        }
        $age = ((Get-Now) - $created).TotalMinutes
        if ($busySince) {
            if (((Get-Now) - $busySince).TotalMinutes -ge $MaxJobMinutes) { return 'job over its time' }
        } elseif ($age -ge $MaxIdleMinutes) {
            # Deleting the registration first: no job can reach the machine
            # after that, and one that has taken a job is not deleted.
            try {
                if (Remove-Registration $RunnerId) { return 'idle' }
                $busySince = Get-Now
            } catch {
                Write-Warning "GitHub could not be asked: $_"
            }
        }
        if ($age -ge $MaxIdleMinutes + $MaxJobMinutes) { return 'machine over its time' }
    }
}

function Invoke-Cycle {
    Clear-Leftovers
    $name = "$Prefix-$((Get-Now).ToString('yyyyMMddHHmmss'))"
    $registration = New-Registration $name
    try {
        New-Machine $name $registration.Config
        Write-Host "$name is waiting for a job"
        $reason = Wait-Machine $name $registration.Id
        Write-Host "${name}: $reason"
    } finally {
        Remove-Machine $name
        try {
            Remove-Registration $registration.Id | Out-Null
        } catch {
            Write-Warning "the runner $name was not removed: $_"
        }
    }
}

function Invoke-Dispatch {
    Test-Preconditions
    New-Item -ItemType Directory -Force -Path $WorkDirectory | Out-Null
    $done = 0
    while ($Cycles -eq 0 -or $done -lt $Cycles) {
        try {
            Invoke-Cycle
        } catch {
            Write-Warning "the cycle failed: $_"
            Start-Sleep -Seconds 60
        }
        $done++
    }
}

# Dot-sourcing defines the functions and runs nothing, so that a test can stand
# in for Hyper-V and GitHub.
if ($MyInvocation.InvocationName -ne '.') { Invoke-Dispatch }
