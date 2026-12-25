# Temporary: dispatch.ps1 against stand-ins for Hyper-V and GitHub.
$rsa = [Security.Cryptography.RSA]::Create(2048)
$root = Join-Path ([IO.Path]::GetTempPath()) "dispatch-test-$([guid]::NewGuid())"
New-Item -ItemType Directory -Path $root | Out-Null
$key = Join-Path $root 'key.pem'
[IO.File]::WriteAllText($key, $rsa.ExportRSAPrivateKeyPem())
$parent = Join-Path $root 'parent.vhdx'
[IO.File]::WriteAllText($parent, 'parent')
(Get-Item $parent).IsReadOnly = $true

. "$PSScriptRoot/runner-14900k/dispatch.ps1" -Organization org -AppId 7 -InstallationId 1 -KeyPath $key `
    -ParentDisk $parent -SwitchName sw -WorkDirectory (Join-Path $root 'work') -Cycles 1 -PollSeconds 60

$script:failures = 0
function Check([bool]$Holds, [string]$What) {
    if ($Holds) { Write-Host "ok: $What" } else { Write-Host "FAILED: $What"; $script:failures++ }
}

function Get-Now { $script:now }
function Start-Sleep { param($Seconds) $script:now = $script:now.AddSeconds($Seconds); & $script:onTick }
function Get-VMSwitch { param($Name) if ($Name -eq 'sw') { 'sw' } }
function Get-VM { param($Name) if ($Name) { $script:vms[$Name] } else { $script:vms.Values } }
function Stop-VM { param($Name, [switch]$TurnOff, [switch]$Force) $script:vms[$Name].State = 'Off'; $script:log += "turnoff $Name" }
function Remove-VM { param($Name, [switch]$Force) $script:log += "removevm $Name state=$($script:vms[$Name].State)"; $script:vms.Remove($Name) }
function New-VHD { param($Path, $ParentPath, [switch]$Differencing, $SizeBytes, [switch]$Dynamic) [IO.File]::WriteAllText($Path, "$ParentPath") }
function Mount-VHD { param($Path, [switch]$Passthru) 'disk' }
function Dismount-VHD {}
function Initialize-Disk { 'disk' }
function New-Partition { [pscustomobject]@{ DriveLetter = 'Q' } }
function Format-Volume {}
function Set-Content { param($LiteralPath, $Value, [switch]$NoNewline) $script:written = "$LiteralPath=$Value" }
function New-VM {
    param($Name, $Generation, $MemoryStartupBytes, $VHDPath, $SwitchName, $Path)
    if ($script:failCreate) { throw 'New-VM refused' }
    $script:vms[$Name] = [pscustomobject]@{ Name = $Name; State = 'Off' }
    $script:created += $Name
}
function Set-VM {}
function Set-VMFirmware {}
function Add-VMHardDiskDrive {}
function Start-VM { param($Name) $script:vms[$Name].State = 'Running'; $script:startedAt = $script:now }

function Invoke-RestMethod {
    param($Method, $Uri, $Headers, [switch]$SkipHttpErrorCheck, $StatusCodeVariable, $TimeoutSec, $Body, $ContentType)
    if ($script:apiDown -and $script:startedAt) { throw 'no network' }
    $path = $Uri -replace '^https://api\.github\.com', ''
    $script:requests += "$Method $path"
    $status = 200
    $result = $null
    if ($path -eq '/app/installations/1/access_tokens') {
        $parts = ($Headers.Authorization -replace '^Bearer ', '').Split('.')
        $pad = { param($s) $s = $s.Replace('-', '+').Replace('_', '/'); [Convert]::FromBase64String($s + '=' * ((4 - $s.Length % 4) % 4)) }
        Check $rsa.VerifyData([Text.Encoding]::ASCII.GetBytes("$($parts[0]).$($parts[1])"), (& $pad $parts[2]),
            [Security.Cryptography.HashAlgorithmName]::SHA256, [Security.Cryptography.RSASignaturePadding]::Pkcs1) 'the JWT is signed by the key'
        $status = 201
        $result = [pscustomobject]@{ token = 'tok' }
    } else {
        if ($Headers.Authorization -ne 'Bearer tok') { throw 'no token' }
        if ($path -like '/orgs/org/actions/runner-groups*') {
            $result = [pscustomobject]@{ runner_groups = @([pscustomobject]@{ id = 5; name = 'lean-14900k' }) }
        } elseif ($path -eq '/orgs/org/actions/runners/generate-jitconfig') {
            $asked = $Body | ConvertFrom-Json
            Check ($asked.runner_group_id -eq 5 -and $asked.labels -contains 'lean-14900k') 'the registration is in the group with the label'
            $script:runners[42] = [pscustomobject]@{ id = 42; name = $asked.name; busy = $false }
            $status = 201
            $result = [pscustomobject]@{ runner = $script:runners[42]; encoded_jit_config = 'JIT' }
        } elseif ($path -like '/orgs/org/actions/runners?*') {
            $result = [pscustomobject]@{ runners = @($script:runners.Values) }
        } elseif ($path -match '^/orgs/org/actions/runners/(\d+)$') {
            $id = [int]$Matches[1]
            if (-not $script:runners.ContainsKey($id)) { $status = 404 }
            elseif ($Method -eq 'DELETE') {
                if ($script:runners[$id].busy -or $script:refuseDelete) { $status = 422; $script:runners[$id].busy = $true }
                else { $script:runners.Remove($id); $status = 204 }
            } else { $result = $script:runners[$id] }
        } else { throw "unexpected request $Method $path" }
    }
    Set-Variable -Name $StatusCodeVariable -Value $status -Scope 1
    $result
}

function Reset-World {
    $script:now = [datetime]::new(2026, 1, 1, 0, 0, 0)
    $script:vms = @{}; $script:runners = @{}; $script:log = @(); $script:requests = @(); $script:created = @()
    $script:written = ''; $script:failCreate = $false; $script:apiDown = $false; $script:refuseDelete = $false
    $script:startedAt = $null; $script:onTick = {}; $script:Token = $null; $script:TokenAt = [datetime]::MinValue
}
function Minutes { ($script:now - $script:startedAt).TotalMinutes }
function Gone([string]$What) {
    Check ($script:vms.Count -eq 0) "${What}: no virtual machine is left"
    Check (@(Get-ChildItem $WorkDirectory -Directory).Count -eq 0) "${What}: no disk directory is left"
    Check ($script:runners.Count -eq 0) "${What}: no registration is left"
}

# A job that ends: the guest powers off.
Reset-World
$script:onTick = { if ((Minutes) -ge 100) { foreach ($vm in $script:vms.Values) { $vm.State = 'Off' }; $script:runners.Clear() } }
Invoke-Dispatch
Check ($script:written -eq 'Q:\jitconfig=JIT') 'the registration is written to the config disk'
Check ($script:created.Count -eq 1 -and (Minutes) -eq 100) 'a finished job ends its machine at once'
Check (-not ($script:log -match '^turnoff')) 'a powered-off machine is not turned off again'
Gone 'finished job'

# A job over its time: forced off MaxJobMinutes after it is first seen busy.
Reset-World
if ($env:BREAK_LIMIT) { $MaxJobMinutes = 1000 }
$script:onTick = { if ((Minutes) -ge 100) { foreach ($r in $script:runners.Values) { $r.busy = $true } } }
Invoke-Dispatch
Check ((Minutes) -eq 100 + 390) "the busy machine lived $(Minutes) minutes, 390 after its job was seen"
Check ([bool]($script:log -match '^turnoff')) 'it was turned off by force'
Check ([bool]($script:log -match '^removevm .* state=Off')) 'it was removed'
Check ($script:vms.Count -eq 0) 'no virtual machine is left after a job over its time'
$MaxJobMinutes = 390
$script:runners.Clear()

# Idle: the registration goes first, then the machine.
Reset-World
Invoke-Dispatch
Check ((Minutes) -eq 720) "the idle machine was replaced after $(Minutes) minutes"
Gone 'idle'

# GitHub refuses to delete a runner that has just taken a job: it is kept.
Reset-World
$script:refuseDelete = $true
Invoke-Dispatch
Check ((Minutes) -eq 720 + 390) "a runner that could not be deleted lived $(Minutes) minutes"
Check ($script:vms.Count -eq 0) 'no virtual machine is left after a refused deletion'
$script:runners.Clear()

# GitHub cannot be asked: the hard limit holds.
Reset-World
$script:apiDown = $true
Invoke-Dispatch 3> $null
Check ((Minutes) -eq 720 + 390) "with no answer the machine lived $(Minutes) minutes"
Check ($script:vms.Count -eq 0) 'no virtual machine is left when GitHub cannot be asked'

# Creating the machine fails.
Reset-World
$script:failCreate = $true
Invoke-Dispatch 3> $null
Gone 'failed creation'

# What a restart of the host left is removed; other machines are not touched.
Reset-World
foreach ($name in 'wf-lean-old', 'other') { $script:vms[$name] = [pscustomobject]@{ Name = $name; State = 'Running' } }
New-Item -ItemType Directory (Join-Path $WorkDirectory 'wf-lean-old') | Out-Null
$script:runners[9] = [pscustomobject]@{ id = 9; name = 'wf-lean-old'; busy = $false }
$script:runners[10] = [pscustomobject]@{ id = 10; name = 'other'; busy = $false }
Clear-Leftovers
Check (-not $script:vms.ContainsKey('wf-lean-old') -and -not $script:runners.ContainsKey(9)) 'the leftover machine and registration are removed'
Check ($script:vms.ContainsKey('other') -and $script:vms['other'].State -eq 'Running' -and $script:runners.ContainsKey(10)) 'another machine is left alone'
Check (@(Get-ChildItem $WorkDirectory -Directory).Count -eq 0) 'the leftover directory is removed'

# A writable parent disk or a missing switch is refused before anything is made.
foreach ($case in 'writable parent', 'missing switch') {
    Reset-World
    if ($case -eq 'writable parent') { (Get-Item $parent).IsReadOnly = $false } else { $SwitchName = 'none' }
    $refused = $false
    try { Invoke-Dispatch } catch { $refused = $true; Write-Host "refused: $_" }
    Check ($refused -and $script:requests.Count -eq 0 -and $script:created.Count -eq 0) "$case is refused"
    (Get-Item $parent).IsReadOnly = $true
    $SwitchName = 'sw'
}

if ($script:failures) { Write-Host "$($script:failures) checks failed"; exit 1 }
Write-Host 'all checks passed'
